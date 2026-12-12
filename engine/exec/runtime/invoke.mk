import oct_front.lumen
import oct_heap.cage
import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.realm
import oct_object.shape
import oct_platform.vm
import tuning

// [[Call]] and [[Construct]] of every callable kind (ECMA-262 10.2.1, 10.2.2, 10.3.1, 10.3.2, 10.4.1.1, 10.4.1.2),
// over the frame protocol of frames.mk (03 4.1.2; L1-65).

/// What a callee is, read from its shape and, for a function, its function entry (CT8.1).
enum Kind {
    /// Not callable (or not a constructor, for [[Construct]]): a TypeError.
    NotCallable
    /// A class constructor called without `new` (ECMA-262 10.2.1 step 2).
    ClassCall
    /// A bound function exotic object (EX2).
    Bound
    /// A function whose entry is Ray-kind: function index, A and R.
    Ray(fn_index: u32, arity: u16, regs: u16)
    /// A function whose entry is native-kind: its function index.
    Native(fn_index: u32)
    /// A function whose entry names generated JS code.
    Compiled(fn_index: u32, entry: trusted.CodeTableEntry)
    /// A function whose entry names a compiled WebAssembly function (`CodeKindFnWasm`, W1D).
    Wasm(fn_index: u32)
    /// A Proxy exotic object (EX3).
    Proxy
    /// A SharedStruct constructor function (`04 5`).
    SharedStruct
    /// A callee the engine cannot run yet, or a corrupt entry.
    Internal
}

// ECMA-262 7.3.13 Call (sec-call)
/// Calls `f` with `this` and `args` (CT9.1): its value, or EXC or TERM with `cx.pending` set. It has the form of
/// `Env.call`, the seam the accessor paths call a getter or setter through (PR2), so a realm's environment names it.
export Call(env: mut Env, f: word.Value, this: word.Value, args: []word.Value): word.Value {
    RayRt.Cov(&*env.s.agent_cx, CovCall)
    // 1. If argumentsList is not present, set argumentsList to a new empty List: `args` is the caller's list.
    // 2. If IsCallable(F) is false, throw a TypeError exception (Classify). 3. Return ? F.[[Call]](V, argumentsList).
    return Invoke(env, f, this, word.Undefined, args, NoRun, false)
}

// ECMA-262 7.3.14 Construct (sec-construct)
/// Constructs with `f`, `args` and `new_target` (`f` itself when the caller has no other): the new object, or EXC
/// or TERM with `cx.pending` set.
export Construct(env: mut Env, f: word.Value, args: []word.Value, new_target: word.Value): word.Value {
    RayRt.Cov(&*env.s.agent_cx, CovConstruct)
    // 1. If newTarget is not present, set newTarget to F: the caller passes it. 2. If argumentsList is not present,
    // set argumentsList to a new empty List. 3. Return ? F.[[Construct]](argumentsList, newTarget).
    return Invoke(env, f, word.Undefined, new_target, args, NoRun, true)
}

/// Calls `f` with no arguments (a getter, `valueOf`, `toString`).
export Call0(env: mut Env, f: word.Value, this: word.Value): word.Value {
    return Invoke(env, f, this, word.Undefined, &NoArgs, NoRun, false)
}

/// What a bound chain resolves to: the target past every bound function, the `this` and `new_target` the target is
/// called with, the number of bound functions and of the arguments they add.
struct Resolved {
    target: word.Value
    kind: Kind
    this: word.Value
    new_target: word.Value
    levels: u32
    extra: u64
}

/// A call's arguments that sit in a register run of a Lumen caller's frame (a Call op's `args`), which the callee's
/// frame takes straight from those registers, after any in a list (no list in between).
export struct ArgRun {
    export fp: u64
    export first: u32
    export count: u32
}

/// No register-run arguments.
export const NoRun: ArgRun = ArgRun(fp: 0, first: 0, count: 0)

// The shared body of Call and Construct: resolve the bound chain (ECMA-262 10.4.1.1 and 10.4.1.2, a loop), push the
// target's frame with the bound arguments then `args` and `run` (CT1), and run it by kind.
Invoke(env: mut Env, f: word.Value, this: word.Value, new_target: word.Value, args: []word.Value, run: ArgRun, construct: bool): word.Value {
    // Direct JS calls reserve their frame (or traced constructor arguments)
    // before any operation can collect. Bound functions still need Resolve.
    if NativeRoom(env.s.agent_cx.stack_limit, tuning.RecursionReserveBytes) {
        k := Classify(&*env, f, construct)
        ordinary := Resolved(target: f, kind: k, this: this, new_target: if construct { new_target } else { word.Undefined }, levels: 0, extra: 0)
        match k {
            Kind.Compiled(fn_index, entry) {
                if env.tier.IsSome() && !env.pk.Has(InterruptStepBit) {
                    if construct { return ConstructCompiled(env, f, &ordinary, args, run, fn_index, entry) }
                    return EnterJit(env, &ordinary, args, run, fn_index, entry)
                }
                return CallRay(env, f, &ordinary, args, run, fn_index, entry.Arity(), entry.Regs(), construct)
            }
            Kind.Native(fn_index) {
                return CallNative(env, f, &ordinary, args, run, fn_index, construct)
            }
            Kind.Ray(fn_index, arity, regs) {
                return CallRay(env, f, &ordinary, args, run, fn_index, arity, regs, construct)
            }
            _ {}
        }
    }
    f_r := elements.PushWordRoot(env.root_scope, f)
    defer f_r.Pop()
    this_r := elements.PushWordRoot(env.root_scope, this)
    defer this_r.Pop()
    nt_r := elements.PushWordRoot(env.root_scope, new_target)
    defer nt_r.Pop()
    // CT1.8: a call recurses in Mk (a builtin or a getter calling script through here, Ray's entry calling back), so
    // the native stack is checked before anything is pushed (03 4.1.2 step 5).
    if word.IsSentinel(StackIn(env)) {
        return word.Exc
    }
    r := Resolve(env, f_r.Get(), this_r.Get(), nt_r.Get(), construct) else err {
        return Fault(env, err)
    }
    return InvokeResolved(env, f_r.Get(), &r, args, run, construct)
}

// Runs resolved callee `r` of `f` by its kind with `args` then `run`.
InvokeResolved(env: mut Env, f: word.Value, r: &Resolved, args: []word.Value, run: ArgRun, construct: bool): word.Value {
    match r.kind {
        Kind.NotCallable {
            return ThrowIn(env, ErrorKind.TypeError, if construct { "not a constructor" } else { "not a function" })
        }
        Kind.ClassCall {
            // A class used as a function throws after entering the callee realm.
            prev := SwitchEnvToCalleeRealm(env, r.target)
            defer RestoreEnvFromCalleeRealm(env, prev)
            return ThrowIn(env, ErrorKind.TypeError, "class constructor cannot be invoked without 'new'")
        }
        Kind.Ray(fn_index, arity, regs) {
            return CallRay(env, f, r, args, run, fn_index, arity, regs, construct)
        }
        Kind.Native(fn_index) {
            return CallNative(env, f, r, args, run, fn_index, construct)
        }
        Kind.Compiled(fn_index, entry) {
            if construct {
                return ConstructCompiled(env, f, r, args, run, fn_index, entry)
            }
            return EnterJit(env, r, args, run, fn_index, entry)
        }
        Kind.Wasm(fn_index) {
            return CallWasm(env, f, r, args, run, fn_index, construct)
        }
        Kind.Proxy {
            return CallProxy(env, f, r, args, run, construct)
        }
        Kind.SharedStruct {
            if !construct {
                return ThrowIn(env, ErrorKind.TypeError, "Constructor SharedStruct requires 'new'")
            }
            return NewSharedStructIn(env, r.target, args)
        }
        _ {
            return InternalIn(env)
        }
    }
}

// Follows `f`'s bound chain to its target (EX2): each bound function replaces `this` with its [[BoundThis]]
// (10.4.1.1 step 3: the innermost one wins) and, in a [[Construct]], a `new_target` that is the bound function itself
// with its target (10.4.1.2 step 5), and counts its arguments.
Resolve(env: mut Env, f: word.Value, this: word.Value, new_target: word.Value, construct: bool): vm.Error!Resolved {
    var r := Resolved(target: f, kind: Kind.NotCallable, this: this, new_target: new_target, levels: 0, extra: 0)
    for {
        r.kind = Classify(&*env, r.target, construct)
        match r.kind {
            Kind.Bound {}
            Kind.Compiled(fn_index, entry) {
                // Keep bound-function chains, stepping agents (`InterruptStepBit`), and no-tier environments on Ray.
                // A Glint entry can also dispatch an agent-local Helios body.
                if r.levels != 0 || env.tier.IsNone() || env.pk.Has(InterruptStepBit) {
                    r.kind = Kind.Ray(fn_index: fn_index, arity: entry.Arity(), regs: entry.Regs())
                }
                return r
            }
            _ {
                return r
            }
        }
        var h := HeapOf(mut *env.s)
        b := word.RefIndex(r.target)
        // 10.4.1.1 1-3 and 10.4.1.2 1-3: target, boundThis and boundArgs.
        r.extra = r.extra +% u64(exotic.BoundArguments(&h, b).len)
        if !construct {
            r.this = exotic.BoundThis(&h, b)
        } else if r.new_target == r.target {
            // 10.4.1.2 5. If SameValue(F, newTarget) is true, set newTarget to target.
            r.new_target = exotic.BoundTarget(&h, b)
        }
        r.target = exotic.BoundTarget(&h, b)
        r.levels = r.levels +% 1
    }
}

/// Attempts to resolve `f` as a `Kind.Ray` function and push its frame args+prologue onto `env.vs`,
/// returning `some(fp)` for `StepWithDebug` / `RunInWithDebug`, or `none` if `f` is non-Ray or push fails (`L8-15`).
export TryPushRayCall(env: mut Env, f: word.Value, this: word.Value, args: []word.Value): ?u64 {
    t := ReserveTopWith(env, &[f, this]) else {
        return none
    }
    defer Release(env, t)
    if word.IsSentinel(StackIn(env)) {
        return none
    }
    r := Resolve(env, t.Load(&*env.vs, 0), t.Load(&*env.vs, 1), word.Undefined, false) else {
        return none
    }
    match r.kind {
        Kind.Ray(fn_index, arity, regs) {
            if env.code.States().Verified(fn_index).IsNone() {
                return none
            }
            fp := PushCallee(env, t.Load(&*env.vs, 0), &r, args, NoRun, fn_index, arity, regs, 0) else {
                return none
            }
            Prologue(mut *env.vs, fp, arity, regs, Trunc[u32](env.vs.ReadFrameCell(fp, stack.CellArgc)))
            return some(fp)
        }
        _ {
            return none
        }
    }
}

/// What `f` is for a [[Call]] (or a [[Construct]], `construct`): one shape read, and for a function one entry read.
Classify(env: &Env, f: word.Value, construct: bool): Kind {
    if !word.IsObject(f) {
        return Kind.NotCallable
    }
    object := env.s.bt.ReadCell(env.s.c, word.RefIndex(f), cage.ObjectHeaderBytes) else { return Kind.NotCallable }
    rec := env.ss.GetShape(object.U32(cage.OffShapeId))
    t := rec.instance_type
    if t == cell.InstanceProxy {
        if construct {
            if (rec.flags & shape.ShapeFlagConstructor) == 0 {
                return Kind.NotCallable
            }
            return Kind.Proxy
        }
        if (rec.flags & shape.ShapeFlagCallable) == 0 && !CallableTarget(env, f) {
            return Kind.NotCallable
        }
        return Kind.Proxy
    }
    need := if construct { shape.ShapeFlagConstructor } else { shape.ShapeFlagCallable }
    if (rec.flags & need) == 0 {
        return Kind.NotCallable
    }
    if t == cell.InstanceBoundFunction {
        return Kind.Bound
    }
    if !cell.IsFunctionType(t) {
        return Kind.Internal
    }
    // ECMA-262 10.2.1 [[Call]] 2. If F.[[IsClassConstructor]] is true, throw a TypeError.
    if !construct && t == cell.InstanceClassConstructor {
        return Kind.ClassCall
    }
    fn_cell := object.Resize(closure.OffCaptureCount) else { return Kind.Internal }
    idx := fn_cell.U32(closure.OffFunctionIndex)
    // SharedStruct constructors always carry `env.natives.ScopeIndex()` as their function index (`shared_struct.mk`);
    // gate the extra shape/capture check so regular JS and native calls skip `SharedStructShapeOfCtor` (`O09`).
    if idx == env.natives.ScopeIndex() && SharedStructShapeOfCtor(env, f).IsSome() {
        return Kind.SharedStruct
    }
    e := env.code.GetFunction(idx) else {
        return Kind.Internal
    }
    k := e.Kind()
    if k == trusted.CodeKindRay {
        return Kind.Ray(fn_index: idx, arity: e.Arity(), regs: e.Regs())
    }
    if k == trusted.CodeKindNative {
        return Kind.Native(fn_index: idx)
    }
    if k == trusted.CodeKindFnGlint || k == trusted.CodeKindFnHeliosO1 || k == trusted.CodeKindFnHeliosO2 {
        return Kind.Compiled(fn_index: idx, entry: e)
    }
    if k == trusted.CodeKindFnWasm {
        return Kind.Wasm(fn_index: idx)
    }
    return Kind.Internal
}

// 03 4.1.2 steps 2 and 3: pushes `r.target`'s frame args-only for function index `fn_index` with A `arity` and R
// `regs` and return state `return_state` (the caller's call-instruction offset for a Lumen caller Ray returns into,
// else 0), writes the bound arguments then `args` then `run` into it (CT1.1: before any safepoint), and returns its
// base; EXC with a RangeError pending when the depth or the VM stack refuses it (CT1.6, CT1.7).
PushCallee(env: mut Env, f: word.Value, r: &Resolved, args: []word.Value, run: ArgRun, fn_index: u32, arity: u16, regs: u16, return_state: u64): ?u64 {
    argc := r.extra +% Cast[u64](args.Len()) +% u64(run.count)
    if argc > u64(MaxArgs) {
        _ = ThrowIn(env, ErrorKind.RangeError, "too many arguments")
        return none
    }
    // Only a bound prefix needs the outer function after the push.
    bound := elements.PushWordRoot(env.root_scope, if r.extra != 0 { f } else { word.Undefined })
    defer bound.Pop()
    fp := env.s.agent_cx.vm_sp
    callee_realm_addr := CalleeRealmAddr(env, r.target)
    frame := CallFrame(
        fn_index: fn_index,
        arity: arity,
        regs: regs,
        argc: Trunc[u32](argc),
        return_state: return_state,
        callee: r.target,
        new_target: r.new_target,
        this: r.this,
        realm: callee_realm_addr,
    )
    if word.IsSentinel(PushIn(env, &frame)) {
        return none
    }
    if r.extra != 0 {
        WriteBoundArgs(env, bound.Get(), r, fp)
    }
    RjeWriteArgs(mut *env.vs, fp, r.extra, args, run)
    return some(fp)
}

// Returns the trusted-space realm record address for callable `target` (CT12.1), reading its owning realm id from
// `closure.OffFunctionRealm` when installed and syncing `env.realm` if it belongs to another peer realm of this agent.
CalleeRealmAddr(env: mut Env, target: word.Value): uint {
    if env.realm.SecondaryRealmCount() == 0 || !word.IsObject(target) {
        return env.s.agent_cx.realm
    }
    f_idx := word.RefIndex(target)
    rid := FunctionOwner(&*env, f_idx)
    if rid == env.realm.Id() {
        return env.s.agent_cx.realm
    }
    if env.realm.HasRealm(rid) {
        if prev := env.realm.SwitchActiveRealm(rid) {
            addr := Trunc[uint](env.realm.RecordAddr())
            _ = env.realm.SwitchActiveRealm(prev)
            return addr
        }
    }
    return env.s.agent_cx.realm
}

// Restores `env.realm` and `env.global_object` when a cross-realm closure call finishes (`CT12.5`).
SwitchEnvToCalleeRealm(env: mut Env, target: word.Value): ?u32 {
    if env.realm.SecondaryRealmCount() == 0 || !word.IsObject(target) {
        return none
    }
    f_idx := word.RefIndex(target)
    rid := FunctionOwner(&*env, f_idx)
    return SwitchToFunctionRealm(env, rid)
}

SwitchToFunctionRealm(env: mut Env, rid: u32): ?u32 {
    if rid == env.realm.Id() || !env.realm.HasRealm(rid) {
        return none
    }
    if env.realm.Subspace() == 0 {
        AttachPrimaryRealm(env)
    }
    prev := env.realm.SwitchActiveRealm(rid) else {
        return none
    }
    env.s.agent_cx.realm = Trunc[uint](env.realm.RecordAddr())
    SyncEnvGlobalObject(env)
    return some(prev)
}

RestoreEnvFromCalleeRealm(env: mut Env, prev_opt: ?u32) {
    if prev := prev_opt {
        if env.realm.Id() != prev {
            _ = env.realm.SwitchActiveRealm(prev)
            env.s.agent_cx.realm = Trunc[uint](env.realm.RecordAddr())
            SyncEnvGlobalObject(env)
        }
    }
}

// Copies the ordinary argument list followed by the Lumen register run into an args-only frame.
RjeWriteArgs(vs: mut stack.VmStack, fp: u64, extra: u64, args: []word.Value, run: ArgRun) {
    for i in 0..args.Len() {
        vs.WriteFrameCell(fp, stack.CellArgsBase +% extra +% Cast[u64](i), args[i])
    }
    at := stack.CellArgsBase +% extra +% Cast[u64](args.Len())
    for j in 0..run.count {
        vs.WriteFrameCell(fp, at +% u64(j), vs.ReadReg(run.fp, run.first +% j))
    }
}

// CheckStack (CT1.8) over the environment's Cx, with the reserve of one recursive runtime call.
StackIn(env: mut Env): word.Value {
    var h := roots.Heap.New(mut *env.s.agent_cx, env.pk) else {
        return InternalIn(env)
    }
    res := CheckStack(mut h, tuning.RecursionReserveBytes)
    if res == word.Exc {
        return ThrowIn(env, ErrorKind.RangeError, "Maximum call stack size exceeded")
    }
    return res
}

// PushFrame over the environment's Cx and VM stack.
PushIn(env: mut Env, frame: &CallFrame): word.Value {
    var h := roots.Heap.New(mut *env.s.agent_cx, env.pk) else {
        return InternalIn(env)
    }
    res := PushFrame(mut h, mut *env.vs, frame)
    if res == word.Exc {
        MaterializePendingError(env)
        return word.Exc
    }
    return res
}

/// The most arguments one call passes (a target): a frame's argc is a u32 cell, and the VM stack's reservation
/// refuses a frame far smaller than this anyway (CT1.7).
const MaxArgs: u32 = 0x0FFF_FFFF

// Writes the bound arguments of `f`'s chain into the frame at `fp`, cells 8 to 7 + r.extra: the innermost bound
// function's first (10.4.1.1 step 4, at every level: boundArgs then the outer list), so the outermost function's
// arguments end just before the call's own.
WriteBoundArgs(env: mut Env, f: word.Value, r: &Resolved, fp: u64) {
    var at := r.extra
    var b := f
    for _ in 0..r.levels {
        var h := HeapOf(mut *env.s)
        bi := word.RefIndex(b)
        list := exotic.BoundArguments(&h, bi)
        at = at -% u64(list.len)
        for j in 0..list.len {
            // A slot past the frozen store, which only a corrupt cell gives, reads as undefined (G1).
            v := elements.ReadSlot(&h, &list, j) else { word.Undefined }
            env.vs.WriteFrameCell(fp, stack.CellArgsBase +% at +% u64(j), v)
        }
        b = exotic.BoundTarget(&h, bi)
    }
}

FillProxyArgs(env: mut Env, f: word.Value, r: &Resolved, args: []word.Value, run: ArgRun, out: mut []word.Value) {
    var at := r.extra
    var b := f
    for _ in 0..r.levels {
        var h := HeapOf(mut *env.s)
        bi := word.RefIndex(b)
        list := exotic.BoundArguments(&h, bi)
        at = at -% u64(list.len)
        for j in 0..list.len {
            v := elements.ReadSlot(&h, &list, j) else { word.Undefined }
            out[Cast[int](at +% u64(j))] = v
        }
        b = exotic.BoundTarget(&h, bi)
    }
    off := Cast[int](r.extra)
    for j in 0..args.Len() {
        out[off + j] = args[j]
    }
    run_off := off + args.Len()
    for j in 0..u64(run.count) {
        out[run_off + Cast[int](j)] = env.vs.ReadReg(run.fp, run.first +% Trunc[u32](j))
    }
}

CallProxy(env: mut Env, f: word.Value, r: &Resolved, args: []word.Value, run: ArgRun, construct: bool): word.Value {
    if r.levels == 0 && run.count == 0 {
        if construct {
            return ProxyConstructHook(env, r.target, args, r.new_target)
        }
        return ProxyCallHook(env, r.target, r.this, args)
    }
    total := r.extra +% Cast[u64](args.Len()) +% u64(run.count)
    if total > u64(MaxArgs) {
        return ThrowIn(env, ErrorKind.RangeError, "Maximum call stack size exceeded")
    }
    n := Cast[int](total)
    if n <= 64 {
        var stack_buf: [64]word.Value = [word.Undefined; 64]
        FillProxyArgs(env, f, r, args, run, mut stack_buf[0..n])
        if construct {
            return ProxyConstructHook(env, r.target, stack_buf[0..n], r.new_target)
        }
        return ProxyCallHook(env, r.target, r.this, stack_buf[0..n])
    }
    var sc := env.scratch.Sub() else {
        return InternalIn(env)
    }
    defer sc.Free()
    buf := sc.Slice[word.Value](n) else {
        return Fault(env, OutOfMemory)
    }
    FillProxyArgs(env, f, r, args, run, buf)
    if construct {
        return ProxyConstructHook(env, r.target, buf[..], r.new_target)
    }
    return ProxyCallHook(env, r.target, r.this, buf[..])
}

// ECMA-262 10.2.1 [[Call]] and 10.2.2 [[Construct]] of an ECMAScript function object (sec-ecmascript-function-
// objects-call-thisargument-argumentslist, sec-ecmascript-function-objects-construct-argumentslist-newtarget), Ray's
// side: the frame is pushed, the prologue run and the body run through Ray's entry (03 4.1.2 step 3).
CallRay(env: mut Env, f: word.Value, r: &Resolved, args: []word.Value, run: ArgRun, fn_index: u32, arity: u16, regs: u16, construct: bool): word.Value {
    // 03 4.1.2 step 3: a body whose code pointer is null is built and verified first.
    // OCT: stub until L1-41's build function lands: a function with no verified code is an internal error.
    if env.code.States().Verified(fn_index).IsNone() {
        return InternalIn(env)
    }
    ray := env.ray else {
        // No Ray entry: the environment was made with none (a test, or a cluster `octavian` has not filled).
        return InternalIn(env)
    }
    if !construct {
        f_r := elements.PushWordRoot(env.root_scope, f)
        defer f_r.Pop()
        prev_realm := SwitchEnvToCalleeRealm(env, r.target)
        defer RestoreEnvFromCalleeRealm(env, prev_realm)
        fp := PushCallee(env, f_r.Get(), r, args, run, fn_index, arity, regs, 0) else {
            return word.Exc
        }
        Prologue(mut *env.vs, fp, arity, regs, Trunc[u32](env.vs.ReadFrameCell(fp, stack.CellArgc)))
        return ray.RunIn(env, fp, 0)
    }
    // [[Construct]] allocates thisArgument before the push: F, the target and newTarget wait in temporaries across it,
    // and thisArgument across the body, read back after Run's pop).
    // Reflect.construct and spread calls may supply a native slice. Root that
    // slice through prototype getters and field initializers just like compiled
    // construction. Register runs remain in their caller's traced frame.
    t := ReserveTopWith2(env, &[f, r.target, r.new_target, word.Undefined], args) else {
        return word.Exc
    }
    defer Release(env, t)
    return ConstructRay(env, &t, r, args.Len(), run, fn_index, arity, regs, &ray)
}

// ECMA-262 10.2.2 [[Construct]] steps 4-11. Return from the callee's
// context before validating its result. The popped frame still holds this
// until another call, so copy it immediately into the caller's traced slot.
RunDerivedBody(env: mut Env, t: &Temps, r: &Resolved, nargs: int, run: ArgRun, fn_index: u32, arity: u16, regs: u16, ray: &RayEntry): word.Value {
    prev := SwitchEnvToCalleeRealm(env, t.Load(&*env.vs, 1))
    defer RestoreEnvFromCalleeRealm(env, prev)
    var rr := *r
    rr.target = t.Load(&*env.vs, 1)
    rr.new_target = t.Load(&*env.vs, 2)
    rr.this = closure.TdzSpecial
    fp := PushCalleeTemps(env, &rr, t, nargs, run, fn_index, arity, regs) else {
        return word.Exc
    }
    Prologue(mut *env.vs, fp, arity, regs, Trunc[u32](env.vs.ReadFrameCell(fp, stack.CellArgc)))
    res := ray.RunIn(env, fp, 0)
    if !word.IsUndefined(res) {
        return res
    }
    // Save the binding, including an uninitialized one. ConstructRay
    // tests it after restoring the caller's realm (10.2.2 step 15).
    ctx := ContextOf(&*env, fp)
    var bound_this := ReceiverBinding(env, fp, &ctx)
    if ctx.SharedThis() {
        bound_this = LoadCellIn(env, bound_this, false)
    }
    if word.IsSentinel(bound_this) {
        return bound_this
    }
    t.Store(mut *env.vs, 3, bound_this)
    return word.Undefined
}

// CallRay's [[Construct]] with F, the target, newTarget and thisArgument in temporaries 0 to 3 of `t`.
ConstructRay(env: mut Env, t: &Temps, r: &Resolved, nargs: int, run: ArgRun, fn_index: u32, arity: u16, regs: u16, ray: &RayEntry): word.Value {
    var is_derived := false
    if img := env.code.States().Verified(fn_index) {
        if info := lumen.ImageFunction(img.Bytes()) {
            is_derived = info.kind == lumen.FunctionKind.DerivedCtor
        }
    }
    if is_derived {
        res := RunDerivedBody(env, t, r, nargs, run, fn_index, arity, regs, ray)
        if word.IsSentinel(res) || word.IsObject(res) {
            return res
        }
        if closure.IsTdz(res) {
            return ThrowIn(env, ErrorKind.ReferenceError, "Must call super constructor in derived class before accessing 'this' or returning from derived constructor")
        }
        if !word.IsUndefined(res) {
            return ThrowIn(env, ErrorKind.TypeError, "Derived constructors may only return object or undefined")
        }
        bound_this := t.Load(&*env.vs, 3)
        if closure.IsTdz(bound_this) {
            return ThrowIn(env, ErrorKind.ReferenceError, "Must call super constructor in derived class before accessing 'this' or returning from derived constructor")
        }
        return bound_this
    }
    prev_realm := SwitchEnvToCalleeRealm(env, t.Load(&*env.vs, 1))
    defer RestoreEnvFromCalleeRealm(env, prev_realm)
    // 10.2.2 3. If kind is base: a. Let thisArgument be ? OrdinaryCreateFromConstructor(newTarget,
    // "%Object.prototype%").
    width := ReceiverCapacity(env, fn_index, arity)
    this := CreateReceiver(env, t.Load(&*env.vs, 2), realm.IntrinsicId.ObjectProto, width)
    if word.IsSentinel(this) {
        return this
    }
    t.Store(mut *env.vs, 3, this)
    // 10.2.2 step 7 (base class): InitializeInstanceElements(thisArgument, F) before running constructor body.
    init_r := InitializeInstanceElements(env, t, 3, 1)
    if word.IsSentinel(init_r) {
        return init_r
    }
    var rr := *r
    rr.target = t.Load(&*env.vs, 1)
    rr.new_target = t.Load(&*env.vs, 2)
    rr.this = t.Load(&*env.vs, 3)
    fp := PushCalleeTemps(env, &rr, t, nargs, run, fn_index, arity, regs) else {
        return word.Exc
    }
    Prologue(mut *env.vs, fp, arity, regs, Trunc[u32](env.vs.ReadFrameCell(fp, stack.CellArgc)))
    res := ray.RunIn(env, fp, 0)
    if word.IsSentinel(res) || word.IsObject(res) {
        // 10.2.2 10. If result is a return completion: a. If result.[[Value]] is an Object, return it.
        return res
    }
    // 10.2.2 10.b-c and 12. Return thisArgument.
    return t.Load(&*env.vs, 3)
}

// ECMA-262 10.2.2 [[Construct]] entering compiled Glint/Helios JS constructors (`W4B`):
//   1. Derived constructors stay on `CallRay` (TDZ `this` + `super()` post-return `r0` protocol).
//   2. Roots `f`, `target`, `new_target`, `thisArgument`, and any caller `args` slice on `env.vs` across
//      `OrdinaryCreateFromConstructor` and `InitializeInstanceElements`.
//   3. Re-reads `env.code.GetFunction(fn_index)` after allocation/getters/field-initializers (which may run JS
//      and tier-up or demote `fn_index`), entering `EnterJitConstruct` with exact `CellNewTarget` and callee realm
//      if still compiled, or falling back cleanly to Ray if demoted.
//   4. Applies exact ES2025 10.2.2 step 10/12 return coercion: returns `res` if sentinel or Object, else `thisArgument`.
ConstructCompiled(
    env: mut Env,
    f: word.Value,
    r: &Resolved,
    args: []word.Value,
    run: ArgRun,
    fn_index: u32,
    entry: trusted.CodeTableEntry,
): word.Value {
    if NeedsRayConstructor(&*env, fn_index, entry) {
        return CallRay(env, f, r, args, run, fn_index, entry.Arity(), entry.Regs(), true)
    }
    t := ReserveTopWith2(env, &[f, r.target, r.new_target, word.Undefined], args) else {
        return word.Exc
    }
    defer Release(env, t)
    nargs := args.Len()
    prev_realm := SwitchEnvToCalleeRealm(env, t.Load(&*env.vs, 1))
    defer RestoreEnvFromCalleeRealm(env, prev_realm)
    // 10.2.2 3.a. Let thisArgument be ? OrdinaryCreateFromConstructor(newTarget, "%Object.prototype%").
    width := ReceiverCapacity(env, fn_index, entry.Arity())
    if env.jobs.record_ctor.count != 0 && r.levels == 0 {
        if fresh := CopyRecord(env, &t, nargs, run, width) {
            return fresh
        }
    }
    this := CreateReceiver(env, t.Load(&*env.vs, 2), realm.IntrinsicId.ObjectProto, width)
    if word.IsSentinel(this) {
        return this
    }
    t.Store(mut *env.vs, 3, this)
    // 10.2.2 step 7 (base class): InitializeInstanceElements(thisArgument, F) before running constructor body.
    init_r := InitializeInstanceElements(env, &t, 3, 1)
    if word.IsSentinel(init_r) {
        return init_r
    }
    var rr := *r
    rr.target = t.Load(&*env.vs, 1)
    rr.new_target = t.Load(&*env.vs, 2)
    rr.this = t.Load(&*env.vs, 3)
    cur_e := env.code.GetFunction(fn_index) else {
        return InternalIn(env)
    }
    k := cur_e.Kind()
    var res := word.Undefined
    if env.tier.IsSome() && !env.pk.Has(InterruptStepBit) &&
        (k == trusted.CodeKindFnGlint || k == trusted.CodeKindFnHeliosO1 || k == trusted.CodeKindFnHeliosO2) {
        res = EnterJitConstruct(env, &t, nargs, run, fn_index, cur_e)
    } else {
        ray := env.ray else {
            return InternalIn(env)
        }
        if env.code.States().Verified(fn_index).IsNone() {
            return InternalIn(env)
        }
        fp := PushCalleeTemps(env, &rr, &t, nargs, run, fn_index, cur_e.Arity(), cur_e.Regs()) else {
            return word.Exc
        }
        Prologue(mut *env.vs, fp, cur_e.Arity(), cur_e.Regs(), Trunc[u32](env.vs.ReadFrameCell(fp, stack.CellArgc)))
        res = ray.RunIn(env, fp, 0)
    }
    if word.IsSentinel(res) || word.IsObject(res) {
        return res
    }
    if env.jobs.record_ctor.count != 0 && r.levels == 0 {
        if guard := LearnRecordShape(&*env, t.Load(&*env.vs, 3), fn_index, width) {
            env.jobs.record_ctor.guard = guard
        }
    }
    return t.Load(&*env.vs, 3)
}

// Constructor temporaries hold the function, target, new target and receiver first.
const CtorArgsFirst: u64 = 4

// Writes `t[4..4+nargs]` followed by `run` into callee frame `fp` (reads GC-relocated words straight from `env.vs`).
WriteArgsFromTemps(vs: mut stack.VmStack, fp: u64, extra: u64, t: &Temps, nargs: int, run: ArgRun) {
    for i in 0..nargs {
        vs.WriteFrameCell(fp, stack.CellArgsBase +% extra +% Cast[u64](i), t.Load(&*vs, CtorArgsFirst +% Cast[u64](i)))
    }
    at := stack.CellArgsBase +% extra +% Cast[u64](nargs)
    for j in 0..run.count {
        vs.WriteFrameCell(fp, at +% u64(j), vs.ReadReg(run.fp, run.first +% j))
    }
}

// Push a Ray constructor frame, including any inner-to-outer bound argument prefix.
PushCalleeTemps(env: mut Env, r: &Resolved, t: &Temps, nargs: int, run: ArgRun, fn_index: u32, arity: u16, regs: u16): ?u64 {
    argc := r.extra +% Cast[u64](nargs) +% u64(run.count)
    if argc > u64(MaxArgs) {
        _ = ThrowIn(env, ErrorKind.RangeError, "too many arguments")
        return none
    }
    fp := env.s.agent_cx.vm_sp
    frame := CallFrame(
        fn_index: fn_index,
        arity: arity,
        regs: regs,
        argc: Trunc[u32](argc),
        return_state: 0,
        callee: r.target,
        new_target: r.new_target,
        this: r.this,
        realm: env.s.agent_cx.realm,
    )
    if word.IsSentinel(PushIn(env, &frame)) {
        return none
    }
    WriteBoundArgs(env, t.Load(&*env.vs, 0), r, fp)
    WriteArgsFromTemps(mut *env.vs, fp, r.extra, t, nargs, run)
    return some(fp)
}

// Enters a compiled Glint/Helios constructor frame with exact `CellNewTarget = t[2]`, `CellThis = t[3]`,
// active callee `realm`, and GC-rooted arguments from `t[4..4+nargs]` + `run` (`W4B`).
EnterJitConstruct(
    env: mut Env,
    t: &Temps,
    nargs: int,
    run: ArgRun,
    fn_index: u32,
    entry: trusted.CodeTableEntry,
): word.Value {
    argc := Cast[u64](nargs) +% u64(run.count)
    if argc > u64(MaxArgs) {
        return ThrowIn(env, ErrorKind.RangeError, "too many arguments")
    }
    marker := env.s.agent_cx.vm_sp
    caller_fp := env.s.agent_cx.lumen_fp
    caller_pc := env.s.agent_cx.lumen_pc
    callee_realm := env.s.agent_cx.realm
    bytes := stack.LumenFrameBytes(entry.Arity(), entry.Regs(), argc)
    if bytes +% RjeMarkerBytes > Room(&*env.s.agent_cx, marker) {
        res := GrowVmStackForEntry(env, marker +% RjeMarkerBytes +% bytes)
        if word.IsSentinel(res) {
            return res
        }
    }
    hooks := env.tier else { return InternalIn(env) }
    env.vs.WriteNativeMarker(marker, caller_fp, 0)
    env.s.agent_cx.lumen_fp = marker
    fp := marker +% RjeMarkerBytes
    frame := CallFrame(
        fn_index: fn_index,
        arity: entry.Arity(),
        regs: entry.Regs(),
        argc: Trunc[u32](argc),
        return_state: u64(caller_pc),
        callee: t.Load(&*env.vs, 1),
        new_target: t.Load(&*env.vs, 2),
        this: t.Load(&*env.vs, 3),
        realm: callee_realm,
    )
    WriteCalleeFrame(mut *env.s.agent_cx, mut *env.vs, fp, bytes, &frame)
    WriteArgsFromTemps(mut *env.vs, fp, 0, t, nargs, run)
    res := hooks.Enter(env, Trunc[uint](entry.EntryAddr()), fp)
    env.s.agent_cx.vm_sp = marker
    env.s.agent_cx.lumen_fp = caller_fp
    env.s.agent_cx.lumen_pc = caller_pc
    env.s.agent_cx.realm = callee_realm
    return res
}

// 10.3.1 [[Call]] and 10.3.2 [[Construct]] of a built-in function object (sec-built-in-function-objects-call-
// thisargument-argumentslist): its frame is pushed args-only and its Mk function called with it (03 4.1.2 step 5).
// A built-in [[Construct]] passes `this` undefined: the function makes its object from `new_target` (10.3.2).
CallNative(env: mut Env, f: word.Value, r: &Resolved, args: []word.Value, run: ArgRun, fn_index: u32, construct: bool): word.Value {
    native := env.natives.Lookup(fn_index) else {
        return InternalIn(env)
    }
    var rr := *r
    if construct {
        rr.this = word.Undefined
    }
    fp := PushCallee(env, f, &rr, args, run, fn_index, 0, 0, 0) else {
        return word.Exc
    }
    res := RunNativeInRealm(env, fp, native)
    _ = PopFrame(mut *env.s.agent_cx, &*env.vs, fp)
    if HeapLost(&*env) {
        return word.Term
    }
    return res
}

// Extracts the Wasm store instance id attached to a `CodeKindFnWasm` function cell, checking either
// `home_object` (`InstanceWasmInstance`) or capture 0 (`InstanceWasmInstance` or boxed i32 id).
WasmInstanceIdOf(env: &Env, target: word.Value): u32 {
    if !word.IsObject(target) {
        return 0
    }
    f_idx := word.RefIndex(target)
    home := env.s.bt.CellLoadValue(env.s.c, f_idx, closure.OffFirstCapture, closure.OffHomeObject)
    if word.IsObject(home) {
        h_idx := word.RefIndex(home)
        if LookShape(env, h_idx).instance_type == cell.InstanceWasmInstance {
            return Trunc[u32](env.s.bt.CellLoadValue(env.s.c, h_idx, cell.ObjectCellSize(2, 0), cell.OffWasmHandle))
        }
    }
    k := env.s.bt.CellLoadRef32(env.s.c, f_idx, closure.OffHomeObject, closure.OffCaptureCount)
    if k >= 1 {
        cap0 := env.s.bt.CellLoadValue(env.s.c, f_idx, closure.CaptureOffset(k), closure.OffFirstCapture)
        if word.IsObject(cap0) {
            c_idx := word.RefIndex(cap0)
            if LookShape(env, c_idx).instance_type == cell.InstanceWasmInstance {
                return Trunc[u32](env.s.bt.CellLoadValue(env.s.c, c_idx, cell.ObjectCellSize(2, 0), cell.OffWasmHandle))
            }
        } else if word.IsInt32(cap0) {
            return Trunc[u32](word.UnboxInt32(cap0))
        }
    }
    return 0
}

// Invokes a compiled `CodeKindFnWasm` function through the CS41 `env.WasmHooks()` seam (W1D).
// Matches `CallNative` frame protocol: `PushCallee` atomically roots all bound args, `args`, and `run` on
// `env.vs` before any safepoint, and preserves `InternalIn(env)` with untouched `env.vs` when no hooks are installed.
CallWasm(env: mut Env, f: word.Value, r: &Resolved, args: []word.Value, run: ArgRun, fn_index: u32, construct: bool): word.Value {
    hooks := env.WasmHooks() else {
        return InternalIn(env)
    }
    if construct {
        return ThrowIn(env, ErrorKind.TypeError, "WebAssembly exported function is not a constructor")
    }
    instance_id := WasmInstanceIdOf(&*env, r.target)
    var rr := *r
    rr.this = word.Undefined
    rr.new_target = word.Undefined
    fp := PushCallee(env, f, &rr, args, run, fn_index, 0, 0, 0) else {
        return word.Exc
    }
    res := hooks.CallWasm(env, fn_index, instance_id, fp)
    _ = PopFrame(mut *env.s.agent_cx, &*env.vs, fp)
    return res
}

// ECMA-262 10.1.13 OrdinaryCreateFromConstructor (sec-ordinarycreatefromconstructor)
/// A new ordinary object whose prototype is `constructor`'s `prototype` when that is an object, else the
/// constructor realm's `default_proto` (10.1.14 GetPrototypeFromConstructor): the object, or a sentinel (a getter's throw).
export OrdinaryCreateFromConstructor(env: mut Env, constructor: word.Value, default_proto: realm.IntrinsicId): word.Value {
    // 2. Let proto be ? GetPrototypeFromConstructor(constructor, intrinsicDefaultProto).
    return CreateReceiver(env, constructor, default_proto, DefaultReceiverSlots)
}

CreateReceiver(env: mut Env, constructor: word.Value, default_proto: realm.IntrinsicId, width: u8): word.Value {
    proto := ConstructorPrototype(env, constructor, default_proto)
    if word.IsSentinel(proto) {
        return proto
    }
    // 3. Return OrdinaryObjectCreate(proto, internalSlotsList).
    return NewReceiver(env, proto, default_proto, width) else err {
        Fault(env, err)
    }
}

// OrdinaryObjectCreate with explicit `null` prototype allowed (`proto == word.Null` -> `realm.ProtoNull`).
NewOrdinaryObjectWithNull(env: mut Env, proto: word.Value, fallback: realm.IntrinsicId): vm.Error!word.Value {
    if word.IsNull(proto) {
        var h := HeapOf(mut *env.s)
        sid := try env.ss.GetOrCreateRootShape(env.agent, shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.ProtoNull, 4, 0, env.realm.Subspace(), 0))
        rec := env.ss.GetShape(sid)
        o := try closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, &closure.NoSlots)
        return word.EncodeObject(o.idx) else {
            fail vm.RangeError
        }
    }
    return try NewOrdinaryObject(env, proto, fallback)
}

// OrdinaryObjectCreate's object side: the prototype enters the interned root key only after it is stable (S9, S12).
NewOrdinaryObject(env: mut Env, proto: word.Value, fallback: realm.IntrinsicId): vm.Error!word.Value {
    return try NewReceiver(env, proto, fallback, DefaultReceiverSlots)
}

NewReceiver(env: mut Env, proto: word.Value, fallback: realm.IntrinsicId, width: u8): vm.Error!word.Value {
    def_proto := env.realm.GetIntrinsic(fallback)
    proto_idx := if word.IsObject(proto) && proto != def_proto { some(word.RefIndex(proto)) } else { none }
    var h := HeapOf(mut *env.s)
    var key := realm.EncodeIntrinsicProto(fallback)
    var owner: u32 = 0
    if idx := proto_idx {
        info := try PrototypeKey(mut h, env.ss, idx)
        key = info.key
        if info.private {
            owner = env.realm.AgentId()
        }
    }
    sid := try env.ss.GetOrCreateRootShape(env.agent, shape.MakeRootShapeKey(cell.InstanceOrdinary, key, width, 0, env.realm.Subspace(), owner))
    // The first word holds the two ref32 halves, the rest are slots.
    var body: [RecordFieldLimit + 1]word.Value = [word.Undefined; RecordFieldLimit + 1]
    body[0] = 0
    if fresh := TryFreshObject(env.s.c, &*env.s.bt, mut *env.s.nursery, mut *env.s.agent_cx, sid, body[..1 + Cast[int](width)]) {
        return fresh
    }
    var target_heap := HeapOf(mut *env.s)
    rec := env.ss.GetShape(sid)
    o := try closure.NewObjectCell(mut target_heap, sid, &rec, elements.KindPackedInt32, &closure.NoSlots)
    return word.EncodeObject(o.idx) else {
        fail vm.RangeError
    }
}

/// Fails an operation the engine cannot complete in this environment: TERM on hard OOM/integrity loss, else EXC (G1).
export InternalIn(env: mut Env): word.Value {
    if HeapLost(&*env) {
        return word.Term
    }
    return ThrowIn(env, ErrorKind.Internal, "Internal error")
}

// ECMA-262 7.2.3 IsCallable (sec-iscallable)
/// True when `v` is an object with a [[Call]] internal method (its shape's callable flag S10, or a Proxy wrapping
/// a callable target).
export IsCallable(env: mut Env, v: word.Value): bool {
    return CallableTarget(&*env, v)
}

CallableTarget(env: &Env, v: word.Value): bool {
    var cur := v
    for word.IsObject(cur) {
        c_idx := word.RefIndex(cur)
        sid := env.s.bt.CellLoadShapeId(env.s.c, c_idx, cage.ObjectHeaderBytes)
        rec := env.ss.Table().Ref(sid).Header()
        if (rec.flags & shape.ShapeFlagCallable) != 0 {
            return true
        }
        if rec.instance_type != cell.InstanceProxy {
            return false
        }
        size := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
        cur = env.s.bt.CellLoadValue(env.s.c, c_idx, size, OffProxyTarget)
    }
    return false
}

// ECMA-262 7.2.4 IsConstructor (sec-isconstructor)
/// True when `v` is an object with a [[Construct]] internal method (its shape's constructor flag, S10).
export IsConstructor(env: mut Env, v: word.Value): bool {
    return HasFlag(&*env, v, shape.ShapeFlagConstructor)
}

// True when `v` is an object whose shape has `flag`: one shape read.
HasFlag(env: &Env, v: word.Value, flag: u16): bool {
    // 1. If argument is not an Object, return false.
    if !word.IsObject(v) {
        return false
    }
    // 2. If argument has the internal method, return true. 3. Return false.
    return (LookShape(env, word.RefIndex(v)).flags & flag) != 0
}
