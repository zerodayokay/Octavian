// Why: native functions reserving temporaries via Reserve must initialize them to
// undefined, preserve Arg lookups across nested calls, and reject non-native frames.
// What: unit tests for Reserve, Release, Temps.Load, Temps.Store, and Arg.
// How: reserves temporaries inside test natives across nested calls and stack exhaustion,
// and confirms Reserve refuses Ray frames on top of the stack.

import oct_heap.stack
import oct_heap.word
import oct_object.realm
import oct_object.string

/// Native 10: reserves 2 temporaries over 3 declared arguments and checks the route from inside its frame (NativeTempsBody);
/// returns argument 0 read back from temporary 0 after a nested call, or an internal error when a check failed.
NativeTemps(env: mut Env, fp: u64): word.Value {
    // The argument count is read before the reserve, which raises cell 3 (CT1.1).
    argc := ArgCount(&*env, fp)
    inputs := NativeOperands(&*env, fp)
    t := Reserve(env, fp, 3, 2) else {
        return word.Exc
    }
    r := NativeTempsBody(env, &t, argc)
    Release(env, t)
    // Release gave cell 3 and `vm_sp` back.
    if inputs.Load(&*env.vs, 0) != ThisArg(&*env, fp) || inputs.Load(&*env.vs, 1) != Arg(&*env, fp, 0) ||
        inputs.Load(&*env.vs, u64(argc) +% 1) != word.Undefined {
        return InternalIn(env)
    }
    if ArgCount(&*env, fp) != argc || env.s.agent_cx.vm_sp != fp + (stack.CellArgsBase + u64(argc)) * 8 {
        return InternalIn(env)
    }
    return r
}

// NativeTemps' body: the cells are set to undefined and scanned (CT1.1's args-only range grows by the fill and the
// temporaries), TempsArg reads the arguments and undefined for a missing one, a nested reservation stacks above the
// first and releases back to it, and a value set in a temporary survives a call that pushes a frame above them.
NativeTempsBody(env: mut Env, t: &Temps, argc: u32): word.Value {
    var ok := t.count == 2 && t.Load(&*env.vs, 0) == word.Undefined && t.Load(&*env.vs, 1) == word.Undefined
    padded := if argc > 3 { u64(argc) } else { 3 }
    sr := stack.ComputeScanRange(&*env.vs, t.fp, &*env.code)
    ok = ok && sr.args_only && sr.end_cell == stack.CellArgsBase + padded + 2 && t.first == stack.CellArgsBase + padded
    // Arg stays right below the arity given to Reserve: a missing third argument reads undefined, not a temporary.
    ok = ok && (argc > 2 || Arg(&*env, t.fp, 2) == word.Undefined)
    t.Store(mut *env.vs, 0, Arg(&*env, t.fp, 0))
    t.Store(mut *env.vs, 1, word.BoxInt32(5))
    inner := Reserve(env, t.fp, 0, 1) else {
        return word.Exc
    }
    ok = ok && inner.first == t.first + 2 && inner.Load(&*env.vs, 0) == word.Undefined
    inner.Store(mut *env.vs, 0, word.BoxInt32(6))
    // A nested call pushes its frame at `vm_sp`, above both reservations, and pops back to it.
    nested := Call0(env, Arg(&*env, t.fp, 1), word.Undefined)
    ok = ok && nested == word.BoxInt32(0) && inner.Load(&*env.vs, 0) == word.BoxInt32(6) && t.Load(&*env.vs, 1) == word.BoxInt32(5)
    Release(env, inner)
    ok = ok && u64(ArgCount(&*env, t.fp)) == t.first + 2 - stack.CellArgsBase
    return if ok { t.Load(&*env.vs, 0) } else { InternalIn(env) }
}

/// Native 11: asks for more temporaries than one reservation may take: a RangeError.
NativeTooMany(env: mut Env, fp: u64): word.Value {
    t := Reserve(env, fp, 0, MaxTemps + 1) else {
        return word.Exc
    }
    Release(env, t)
    return word.Undefined
}

/// Native 12: reserves MaxTemps cells again and again without releasing, until the VM stack refuses one: True when
/// that took the stack past its initial commit (Reserve's GrowVmStack path, CT1.7) and ended in GrowVmStack's
/// RangeError (a `roots.Heap` placeholder), which it clears. Its frame's pop gives every cell back.
NativeExhaust(env: mut Env, fp: u64): word.Value {
    committed := env.vs.CommittedBytes()
    var n: u64 = 0
    for {
        t := Reserve(env, fp, 0, MaxTemps) else {
            break
        }
        _ = t
        n += 1
    }
    p := env.s.agent_cx.pending
    env.s.agent_cx.pending = word.Undefined
    is_range := word.IsObject(p) && GetPrototypeOf(env, word.RefIndex(p)) == env.realm.GetIntrinsic(realm.IntrinsicId.RangeErrorProto)
    return word.BoxBool(n >= 3 && env.vs.CommittedBytes() > committed && is_range)
}

TempsRoute(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    top := TopOf(env)
    f_temps := Builtin(env, 10, false)
    f_argc := Builtin(env, 1, false)
    o := NewObj(env) else {
        ck.That(false)
        return
    }
    obj := word.EncodeObjectUnchecked(o)
    // Fewer, as many and more arguments than the 3 the native declares to Reserve.
    two := [obj, f_argc]
    ck.That(Call(env, f_temps, word.Undefined, &two) == obj && SameTop(env, top))
    three := [obj, f_argc, word.BoxInt32(3)]
    ck.That(Call(env, f_temps, word.Undefined, &three) == obj && SameTop(env, top))
    five := [obj, f_argc, word.BoxInt32(3), word.BoxInt32(4), word.BoxInt32(5)]
    ck.That(Call(env, f_temps, word.Undefined, &five) == obj && SameTop(env, top))
    // Past MaxTemps: a RangeError, nothing reserved.
    r := Call0(env, Builtin(env, 11, false), word.Undefined)
    p := env.s.agent_cx.pending
    env.s.agent_cx.pending = word.Undefined
    ck.That(r == word.Exc && word.IsObject(p) && SameTop(env, top))
    ck.That(GetPrototypeOf(env, word.RefIndex(p)) == env.realm.GetIntrinsic(realm.IntrinsicId.RangeErrorProto))
    // Reservations that outgrow the committed VM stack commit more, and the reservation's end is a RangeError.
    ck.That(Call0(env, Builtin(env, 12, false), word.Undefined) == word.True && SameTop(env, top))
}

test "L-367: a native reserves value cells in its own frame, scanned, set to undefined, nested and released" (sys: &System) {
    Assert(WithEnv(sys, TempsRoute).Must())
}

TempsRefusals(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    // No frame of a native on top (the base of the empty VM stack is no frame): an internal error, nothing changed.
    sp := env.s.agent_cx.vm_sp
    got := Reserve(env, sp, 0, 1)
    ck.That(got.IsNone() && IsInternal(env.s.agent_cx.pending) && env.s.agent_cx.vm_sp == sp)
    env.s.agent_cx.pending = word.Undefined
    // A Ray frame on top, its prologue run, as when drive.mk performs an op for it: refused too, since its cell 3 is
    // its real argument count.
    f := FrameOf(&*env.code, TestRayIndex, 1, env.s.agent_cx.realm) else {
        ck.That(false)
        return
    }
    fp := env.s.agent_cx.vm_sp
    ck.That(PushIn(env, &f) == word.Undefined)
    env.vs.WriteFrameCell(fp, stack.CellArgsBase, word.BoxInt32(1))
    Prologue(mut *env.vs, fp, f.arity, f.regs, f.argc)
    top := env.s.agent_cx.vm_sp
    ray := Reserve(env, fp, 0, 1)
    ck.That(ray.IsNone() && IsInternal(env.s.agent_cx.pending) && env.s.agent_cx.vm_sp == top)
    ck.That(env.vs.ReadFrameCell(fp, stack.CellArgc) == 1)
    env.s.agent_cx.pending = word.Undefined
    _ = PopFrame(mut *env.s.agent_cx, &*env.vs, fp)
    ck.That(env.s.agent_cx.vm_sp == sp)
}

test "L-367: Reserve refuses a frame that is not a native's on top of the VM stack" (sys: &System) {
    Assert(WithEnv(sys, TempsRefusals).Must())
}
