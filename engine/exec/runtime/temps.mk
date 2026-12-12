// Why: moving garbage collection relocates heap cells during native calls and runtime
// helpers, so live JS values must sit in scanned VM-stack slots rather than Mk locals.
// What: Temps, Reserve, ReserveTop, ReserveTopWith, Release, IsScopeFrame, Temps.Load,
// Temps.Store, TempsBody, WithTemps, NewListIn, SetItemIn, ItemIn, and MaxTemps.
// How: reserves undefined-initialized value cells above a native frame's arguments (or
// pushes a runtime scope frame via ReserveTop) and restores cell 3 on Release.

import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.elements
import oct_object.exotic
import std.build

/// A range of rooted cells on a native frame. A reservation records
/// the previous argument count and any scope frame to pop. Read-only
/// operands instead refer to the receiver and arguments already there.
export struct Temps {
    fp: u64
    prev: u64
    first: u64
    count: u64
    pushed: bool
}

// A native frame already traces this and every argument in adjacent
// slots. Helpers that only read them can use the same addressing as a
// temporary reservation. No cells were pushed and no release is needed.
// An omitted argument reads undefined through the bounds check in Load.
NativeOperands(env: &Env, fp: u64): Temps {
    argc := u64(ArgCount(env, fp))
    return Temps(fp: fp, prev: argc, first: stack.CellThis, count: 1 +% argc, pushed: false)
}

/// Reserves `n` value cells in the native frame at `fp`, the frame on top of the VM stack, above its first `arity`
/// argument cells (an argument the caller did not pass reads `undefined` there), each set to `undefined`: the token,
/// or none with a RangeError pending when the VM stack cannot hold them, or an internal error when
/// `fp` is not a native frame on top (G1). A body reserving again on the same frame passes `arity` 0.
export Reserve(env: mut Env, fp: u64, arity: u32, n: u64): ?Temps {
    prev := env.vs.ReadFrameCell(fp, stack.CellArgc)
    if !IsNativeTop(&*env, fp, prev) {
        _ = InternalIn(env)
        return none
    }
    return ReserveOnTop(env, fp, prev, arity, n)
}

// Both entry points check the native frame once. No stack mutation or
// safepoint occurs between checking its argument count and extending it.
ReserveOnTop(env: mut Env, fp: u64, prev: u64, arity: u32, n: u64): ?Temps {
    // The argument cells the caller did not write, then the temporaries: all value words before the scan sees them.
    args := if u64(arity) > prev { u64(arity) } else { prev }
    total := args - prev + n
    if total > MaxTemps {
        _ = ThrowIn(env, ErrorKind.RangeError, "Maximum call stack size exceeded")
        return none
    }
    sp := env.s.agent_cx.vm_sp
    bytes := total *% stack.VmStackCellBytes
    if bytes > Room(&*env.s.agent_cx, sp) {
        var h := roots.Heap.New(mut *env.s.agent_cx, env.pk) else {
            _ = InternalIn(env)
            return none
        }
        if word.IsSentinel(GrowVmStack(mut h, mut *env.vs, sp, bytes)) {
            MaterializePendingError(env)
            return none
        }
    }
    first := stack.CellArgsBase +% prev
    for cell in first..first +% total {
        env.vs.WriteFrameCell(fp, cell, word.Undefined)
    }
    env.vs.WriteFrameCell(fp, stack.CellArgc, prev +% total)
    env.s.agent_cx.vm_sp = sp +% bytes
    return some(Temps(fp: fp, prev: prev, first: stack.CellArgsBase +% args, count: n, pushed: false))
}

/// Reserves `n` value cells for a runtime helper, which has no frame of its own: on the native-kind frame
/// at `cx.lumen_fp` when it is on top of the VM stack (Reserve with arity 0), else on a runtime scope frame pushed for
/// them, a zero-argument native-kind frame of the table's scope entry (PushFrame: the depth check, `js_depth`,
/// `lumen_fp`, cells 5 to 7 undefined), its cells 8 to 7 + n the temporaries, each `undefined`. Room for the frame and
/// its temporaries is checked before anything is written: none with a RangeError pending and nothing pushed when the
/// depth, MaxTemps or the VM stack refuses them (CT1.7).
export ReserveTop(env: mut Env, n: u64): ?Temps {
    top := env.s.agent_cx.lumen_fp
    // An empty VM stack (`vm_sp` 0) has no frame at `lumen_fp`.
    if env.s.agent_cx.vm_sp != 0 {
        prev := env.vs.ReadFrameCell(top, stack.CellArgc)
        if IsNativeTop(&*env, top, prev) {
            return ReserveOnTop(env, top, prev, 0, n)
        }
    }
    if n > MaxTemps {
        _ = ThrowIn(env, ErrorKind.RangeError, "Maximum call stack size exceeded")
        return none
    }
    return PushScope(env, n)
}

// A synthetic native frame holding a traced list. Callers check their own count
// bound before entry. PushIn checks depth and stack room before committing it.
PushScope(env: mut Env, n: u64): ?Temps {
    fp := env.s.agent_cx.vm_sp
    // The frame's argc cell is its temporaries' count (zero arguments, then `n` temporaries),
    // so PushFrame checks the depth and the room of all 8 + n cells before it writes a cell.
    frame := CallFrame(
        fn_index: env.natives.ScopeIndex(),
        arity: 0,
        regs: 0,
        argc: Trunc[u32](n),
        return_state: 0,
        callee: word.Undefined,
        new_target: word.Undefined,
        this: word.Undefined,
        realm: env.s.agent_cx.realm,
    )
    if word.IsSentinel(PushIn(env, &frame)) {
        return none
    }
    // The temporaries hold `undefined` before the first safepoint, as a caller's arguments are written (CT1.1).
    for cell in stack.CellArgsBase..stack.CellArgsBase +% n {
        env.vs.WriteFrameCell(fp, cell, word.Undefined)
    }
    return some(Temps(fp: fp, prev: 0, first: stack.CellArgsBase, count: n, pushed: true))
}

/// ReserveTop for `init.Len()` temporaries holding `init`'s values in order: the form a helper roots its own operands
/// with. ReserveTop collects nothing (it commits VM-stack memory, and its refusals leave the values dead), so the
/// values are in their cells before the helper's first collection point.
export ReserveTopWith(env: mut Env, init: []word.Value): ?Temps {
    t := ReserveTop(env, Cast[u64](init.Len())) else {
        return none
    }
    for i in 0..init.Len() {
        t.Store(mut *env.vs, Cast[u64](i), init[i])
    }
    return some(t)
}

/// Save a call's fixed roots and its ordinary arguments before entering script.
/// A large argument list gets a checked scope frame of its own. It must fit the
/// VM stack and the frame argument field, independently of the native scratch cap.
export ReserveTopWith2(env: mut Env, head: []word.Value, tail: []word.Value): ?Temps {
    count := Cast[u64](head.Len()) +% Cast[u64](tail.Len())
    if count > u64(MaxArgs) {
        _ = ThrowIn(env, ErrorKind.RangeError, "Too many arguments")
        return none
    }
    slots := if count <= MaxTemps { ReserveTop(env, count) } else { PushScope(env, count) }
    t := slots else { return none }
    for i in 0..head.Len() {
        t.Store(mut *env.vs, Cast[u64](i), head[i])
    }
    base := Cast[u64](head.Len())
    for i in 0..tail.Len() {
        t.Store(mut *env.vs, base +% Cast[u64](i), tail[i])
    }
    return some(t)
}

/// Releases `t`, the frame's last reservation: cell 3 and `vm_sp` go back to what they were before Reserve, or, for
/// the scope frame ReserveTop pushed, the frame is popped (PopFrame: `vm_sp`, `lumen_fp`, `cx.realm` and `js_depth`
/// restored). `t` and its copies are dead after it.
export Release(env: mut Env, t: Temps) {
    cur := env.vs.ReadFrameCell(t.fp, stack.CellArgc)
    if build.Profile != build.ProfileKind.Release {
        // INVARIANT TEMPS: reservations nest; a body releases its own before its caller releases the outer one.
        Assert(cur == t.first -% stack.CellArgsBase +% t.count)
    }
    if t.pushed {
        // Only while the scope frame is the innermost frame: an out-of-order release (the checked build asserts it
        // above) must not pop a frame above it.
        if env.s.agent_cx.lumen_fp == t.fp {
            _ = PopFrame(mut *env.s.agent_cx, &*env.vs, t.fp)
        }
        return
    }
    // Lower only, in every build: after an out-of-order release the cells above cell 3 are dead, and a popped callee
    // frame may have left its untagged header words there, which CT1.1's scan must never cover.
    if t.prev < cur {
        env.vs.WriteFrameCell(t.fp, stack.CellArgc, t.prev)
        env.s.agent_cx.vm_sp = t.fp +% (stack.CellArgsBase +% t.prev) *% stack.VmStackCellBytes
    }
}

/// True when the frame at `fp` is a runtime scope frame (ReserveTop's): a stack-trace or debugger walker skips it, as
/// it is no call of a function.
export IsScopeFrame(env: &Env, fp: u64): bool {
    cell1 := env.vs.ReadFrameCell(fp, stack.CellCodeRecord)
    return !stack.IsNativeMarkerCell(cell1) && stack.DecodeFrameFnIndex(cell1) == env.natives.ScopeIndex()
}

/// The value in slot `i` of `t` (`undefined` for a missing argument), from the VM stack `vs`
/// (`&*env.vs`). Load and Store take the VM stack, not `Env`: neither allocates, and a call taking `mut Env` counts
/// as a collection point to oct_lint (CS38).
export Temps.Load(&self, vs: &stack.VmStack, i: u64): word.Value {
    if i >= self.count {
        return word.Undefined
    }
    return vs.ReadFrameCell(self.fp, self.first +% i)
}

/// Stores `v`, a value word, in temporary `i` of `t` (ignored past its count, which no caller reaches), in the VM
/// stack `vs` (`mut *env.vs`).
export Temps.Store(&self, vs: mut stack.VmStack, i: u64, v: word.Value) {
    if i < self.count {
        vs.WriteFrameCell(self.fp, self.first +% i, v)
    }
}

/// A native's body over its temporaries `t`, reserved in its frame at `fp`.
export type TempsBody = fn(env: mut Env, fp: u64, t: &Temps): word.Value

/// Runs `body` over `n` temporaries reserved in the native frame at `fp` above its first `arity` arguments (the
/// number of arguments the native reads, so Arg stays right for each), released on every exit.
export WithTemps(env: mut Env, fp: u64, arity: u32, n: u64, body: TempsBody): word.Value {
    t := Reserve(env, fp, arity, n) else {
        return word.Exc
    }
    defer Release(env, t)
    return body(env, fp, &t)
}

// ECMA-262 7.3.17 CreateArrayFromList (sec-createarrayfromlist)
/// CreateArrayFromList built in place: a new empty Array of the current realm (`ArrayCreate(0)`) in
/// temporary `at` of `t`, which the caller fills with SetItemIn: no List outlives the call, so nothing holds the
/// elements but the rooted Array. False with a sentinel pending.
export NewListIn(env: mut Env, t: &Temps, at: u64): bool {
    a := NewArrayIn(env)
    if word.IsSentinel(a) {
        return false
    }
    t.Store(mut *env.vs, at, a)
    return true
}

/// CreateArrayFromList step 3.a for element `i` of the Array NewListIn made in temporary `at` of `t`: Perform !
/// CreateDataPropertyOrThrow(array, ! ToString(i), v), the Array's own element store (a fresh Array: no setter runs),
/// its length growing past `i`. False with an internal error pending.
export SetItemIn(env: mut Env, t: &Temps, at: u64, i: u32, v: word.Value): bool {
    // `v` goes straight into the store call: HeapOf allocates nothing, so no raw word is held across it.
    _ = exotic.ArraySetIndex(mut HeapOf(mut *env.s), word.RefIndex(t.Load(&*env.vs, at)), i, v, true) else {
        _ = InternalIn(env)
        return false
    }
    return true
}

/// Element `i` of the Array in temporary `at` of `t`, a list the caller made and filled (SetItemIn): no allocation,
/// undefined past its end.
export ItemIn(env: mut Env, t: &Temps, at: u64, i: u32): word.Value {
    var h := HeapOf(mut *env.s)
    return elements.GetElement(&h, word.RefIndex(t.Load(&*env.vs, at)), i) else { word.Undefined }
}

/// The most cells one reservation takes (a target): a native that needs more keeps a heap store rooted from one cell
/// when more are needed.
export const MaxTemps: u64 = 4096

// True when the frame at `fp`, whose cell 3 is `argc`, is a native-kind frame on top of the VM stack: args-only,
// naming a native function entry, and ending at `vm_sp`.
IsNativeTop(env: &Env, fp: u64, argc: u64): bool {
    cell1 := env.vs.ReadFrameCell(fp, stack.CellCodeRecord)
    if !stack.IsArgsOnlyCell(cell1) || stack.IsNativeMarkerCell(cell1) {
        return false
    }
    if env.s.agent_cx.vm_sp != fp +% (stack.CellArgsBase +% argc) *% stack.VmStackCellBytes {
        return false
    }
    e := env.code.GetFunction(stack.DecodeFrameFnIndex(cell1)) else {
        return false
    }
    return e.Kind() == trusted.CodeKindNative
}
