// Why: ReserveTop must push a scanned runtime scope frame under Ray frames, reuse the
// top native frame when present, and leave the stack unchanged on RangeError refusal.
// What: unit tests for ReserveTop, Release, and scope-frame root rewriting.
// How: invokes ReserveTop from Ray, native, and empty stacks, verifies cell-3 counts and
// nesting, and tests root relocation via RewriteRoots.

import oct_heap.stack
import oct_heap.word
import oct_object.realm
import oct_object.string

/// Native 13: reserves with ReserveTop from inside its own frame: no scope frame is pushed, the temporaries are its
/// frame's, above its arguments, and the release gives its cell 3 back. True when every check held.
NativeScope(env: mut Env, fp: u64): word.Value {
    argc := ArgCount(&*env, fp)
    depth := env.s.agent_cx.js_depth
    t := ReserveTop(env, 2) else {
        return word.Exc
    }
    ok := !t.pushed && t.fp == fp && t.first == stack.CellArgsBase + u64(argc) && env.s.agent_cx.js_depth == depth && env.s.agent_cx.lumen_fp == fp
    Release(env, t)
    return word.BoxBool(ok && ArgCount(&*env, fp) == argc)
}

/// Native 14: a function whose own `from` property, while set, moves across every root to its `to` property once
/// (RewriteRoots; the count goes to its `moved`); it returns its `ret` property. A `valueOf`, `toString` or getter that
/// stands for a collection that moves objects.
NativeMove(env: mut Env, fp: u64): word.Value {
    from := CalleeProp(env, fp, "from")
    if word.IsObject(from) || word.IsString(from) {
        to := CalleeProp(env, fp, "to")
        n := RewriteRoots(env, from, to)
        _ = SetProp(env, CalleeArg(&*env, fp), "from", word.Undefined)
        _ = SetProp(env, CalleeArg(&*env, fp), "moved", word.BoxInt32(Trunc[i32](n)))
    }
    return CalleeProp(env, fp, "ret")
}

/// Property `name` of the callee of the native frame at `fp`.
CalleeProp(env: mut Env, fp: u64, name: str): word.Value {
    atom := Atom(env, name) else {
        return word.Exc
    }
    return GenericGetNamed(env, CalleeArg(&*env, fp), atom)
}

/// Defines property `name` of object `o` as `v`.
SetProp(env: mut Env, o: word.Value, name: str, v: word.Value): word.Value {
    atom := Atom(env, name) else {
        return word.Exc
    }
    return GenericDefineNamed(env, o, atom, v)
}

/// Property `name` of `o`.
Prop(env: mut Env, o: word.Value, name: str): word.Value {
    atom := Atom(env, name) else {
        return word.Exc
    }
    return GenericGetNamed(env, o, atom)
}

/// A new mover (NativeMove's function object) returning `ret`, moving `from` to `to` when `from` is not undefined.
Mover(env: mut Env, from: word.Value, to: word.Value, ret: word.Value): word.Value {
    m := Builtin(env, 14, false)
    _ = SetProp(env, m, "from", from)
    _ = SetProp(env, m, "to", to)
    _ = SetProp(env, m, "ret", ret)
    return m
}

/// True when mover `m` rewrote at least one cell.
Moved(env: mut Env, m: word.Value): bool {
    n := Prop(env, m, "moved")
    return word.IsInt32(n) && word.UnboxInt32(n) > 0
}

/// A new ordinary object whose property `name` is `v`, or undefined.
ObjWith(env: mut Env, name: str, v: word.Value): word.Value {
    o := NewObj(env) else {
        return word.Undefined
    }
    w := word.EncodeObjectUnchecked(o)
    _ = SetProp(env, w, name, v)
    return w
}

/// Pushes the fixture's Ray function's frame with one argument and runs its prologue, as Ray's entry leaves a frame
/// whose op drive.mk performs: its base, or none.
PushRayFrame(env: mut Env): ?u64 {
    f := FrameOf(&*env.code, TestRayIndex, 1, env.s.agent_cx.realm) else {
        return none
    }
    fp := env.s.agent_cx.vm_sp
    if PushIn(env, &f) != word.Undefined {
        return none
    }
    env.vs.WriteFrameCell(fp, stack.CellArgsBase, word.BoxInt32(1))
    Prologue(mut *env.vs, fp, f.arity, f.regs, f.argc)
    return some(fp)
}

/// Under a Ray frame: the scope frame is pushed at `vm_sp`, of the scope entry, scanned like a native's, holds its
/// temporaries across a nested call above it, takes a nested reservation without a second push, and its release pops
/// it, giving `lumen_fp`, `vm_sp` and `js_depth` back.
ScopeUnderRay(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    ray := PushRayFrame(env) else {
        ck.That(false)
        return
    }
    top := TopOf(env)
    t := ReserveTop(env, 2) else {
        ck.That(false)
        return
    }
    ck.That(t.pushed && t.fp == top.sp && env.s.agent_cx.lumen_fp == t.fp && env.s.agent_cx.js_depth == top.depth + 1)
    ck.That(IsScopeFrame(&*env, t.fp) && !IsScopeFrame(&*env, ray))
    ck.That(env.vs.ReadFrameCell(t.fp, stack.CellCallerVmSp) == ray && env.vs.ReadFrameCell(t.fp, stack.CellArgc) == 2)
    ck.That(env.vs.ReadFrameCell(t.fp, stack.CellThis) == word.Undefined && env.vs.ReadFrameCell(t.fp, stack.CellCallee) == word.Undefined)
    sr := stack.ComputeScanRange(&*env.vs, t.fp, &*env.code)
    ck.That(sr.args_only && sr.end_cell == stack.CellArgsBase + 2 && t.Load(&*env.vs, 0) == word.Undefined)
    t.Store(mut *env.vs, 0, word.BoxInt32(41))
    // A nested reservation finds the scope frame on top and reserves on it: no second push.
    inner := ReserveTop(env, 1) else {
        ck.That(false)
        return
    }
    ck.That(!inner.pushed && inner.fp == t.fp && inner.first == stack.CellArgsBase + 2 && env.s.agent_cx.js_depth == top.depth + 1)
    inner.Store(mut *env.vs, 0, word.BoxInt32(42))
    // A call pushes its frame above both and pops back to them.
    f_argc := Builtin(env, 1, false)
    ck.That(Call0(env, f_argc, word.Undefined) == word.BoxInt32(0))
    ck.That(t.Load(&*env.vs, 0) == word.BoxInt32(41) && inner.Load(&*env.vs, 0) == word.BoxInt32(42))
    Release(env, inner)
    // The inner release lowers cell 3 and pops nothing.
    ck.That(env.s.agent_cx.lumen_fp == t.fp && env.vs.ReadFrameCell(t.fp, stack.CellArgc) == 2)
    Release(env, t)
    ck.That(SameTop(env, top) && env.s.agent_cx.lumen_fp == ray)
    _ = PopFrame(mut *env.s.agent_cx, &*env.vs, ray)
}

test "L-384: ReserveTop under a Ray frame pushes a scope frame, scanned, nested and popped by its release" (sys: &System) {
    Assert(WithEnv(sys, ScopeUnderRay).Must())
}

/// Under a native frame (native 13), and on the empty VM stack, where the frame at `lumen_fp` is no frame.
ScopeUnderNative(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    top := TopOf(env)
    two := [word.BoxInt32(1), word.BoxInt32(2)]
    ck.That(Call(env, Builtin(env, 13, false), word.Undefined, two[..]) == word.True && SameTop(env, top))
    ck.That(top.sp == 0)
    t := ReserveTop(env, 1) else {
        ck.That(false)
        return
    }
    ck.That(t.pushed && t.fp == 0 && env.s.agent_cx.lumen_fp == 0 && env.s.agent_cx.js_depth == top.depth + 1)
    Release(env, t)
    ck.That(SameTop(env, top))
}

test "L-384: ReserveTop reserves on a native frame on top, and pushes on the empty VM stack" (sys: &System) {
    Assert(WithEnv(sys, ScopeUnderNative).Must())
}

/// True when a RangeError (an object of the realm, or a `roots.Heap` placeholder) is pending, which it clears.
PendingRangeError(env: mut Env): bool {
    p := env.s.agent_cx.pending
    env.s.agent_cx.pending = word.Undefined
    if !word.IsObject(p) {
        k := PlaceholderKind(p) else {
            return false
        }
        return k == ErrorKind.RangeError
    }
    return GetPrototypeOf(env, word.RefIndex(p)) == env.realm.GetIntrinsic(realm.IntrinsicId.RangeErrorProto)
}

/// The refusals (CT1.7): past MaxTemps, at the depth limit, and past the VM stack's reservation, each a RangeError with
/// nothing pushed and nothing written.
ScopeRefusals(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    ray := PushRayFrame(env) else {
        ck.That(false)
        return
    }
    top := TopOf(env)
    ck.That(ReserveTop(env, MaxTemps + 1).IsNone() && PendingRangeError(env) && SameTop(env, top) && env.s.agent_cx.lumen_fp == ray)
    limit := env.s.agent_cx.js_depth_limit
    env.s.agent_cx.js_depth_limit = env.s.agent_cx.js_depth
    ck.That(ReserveTop(env, 1).IsNone() && PendingRangeError(env) && SameTop(env, top) && env.s.agent_cx.lumen_fp == ray)
    env.s.agent_cx.js_depth_limit = limit
    // A frame whose base is past the reservation's usable end can never fit (GrowVmStack's first refusal): `vm_sp`
    // stands there for the test, so the frame on top is no native's and the push is tried.
    end := env.vs.ReserveBytes()
    env.s.agent_cx.vm_sp = end
    ck.That(ReserveTop(env, 1).IsNone() && PendingRangeError(env) && env.s.agent_cx.vm_sp == end)
    ck.That(env.s.agent_cx.lumen_fp == ray && env.s.agent_cx.js_depth == top.depth)
    env.s.agent_cx.vm_sp = top.sp
    _ = PopFrame(mut *env.s.agent_cx, &*env.vs, ray)
}

test "L-384: ReserveTop's refusals are RangeErrors with nothing pushed" (sys: &System) {
    Assert(WithEnv(sys, ScopeRefusals).Must())
}

/// A value in a scope-frame temporary is a root: the rewriter moves it, and the temporary reads the moved word.
ScopeRewrite(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    ray := PushRayFrame(env) else {
        ck.That(false)
        return
    }
    a := ObjWith(env, "v", word.BoxInt32(1))
    b := ObjWith(env, "v", word.BoxInt32(2))
    t := ReserveTop(env, 1) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 0, a)
    ck.That(RewriteRoots(env, a, b) == 1 && t.Load(&*env.vs, 0) == b)
    Release(env, t)
    _ = PopFrame(mut *env.s.agent_cx, &*env.vs, ray)
}

test "L-384: a scope-frame temporary is moved by the root rewriter" (sys: &System) {
    Assert(WithEnv(sys, ScopeRewrite).Must())
}
