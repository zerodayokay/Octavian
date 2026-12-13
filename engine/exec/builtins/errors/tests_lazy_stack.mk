// Why: Verify lazy Error.prototype.stack capture, formatting, mutation, and GC root safety.
// What: Unit tests covering lazy stack materialization, custom stack overrides, and moving-GC preservation of packed frame records.
// How: Exercises Error construction under default and stress-evacuation modes and asserts parity with eager stack formatting.

import builtins.object
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.realm
import oct_object.string
import runtime

// P4 unit tests: inline-packed Error stack capture (runtime.ErrorStateInline) and zero-overhead default-constructor fast path.

test "P4 inline error stack packing round-trips and overflow fallbacks" {
    var out: [runtime.MaxStackFrames]runtime.FramePc = [runtime.FramePc(fn_index: 0, pc: 0); runtime.MaxStackFrames]
    zero := runtime.FramePc(fn_index: 0, pc: 0)

    // 0 frames -> runtime.ErrorStateUncaptured, Undefined.
    p0 := runtime.TryPackInlineFrames(0, zero, zero).Must()
    Assert(p0.data == runtime.ErrorStateUncaptured && !p0.has_f1 && word.IsUndefined(p0.Val()))

    // 1 frame with normal PC and with NoPc.
    f0 := runtime.FramePc(fn_index: 42, pc: 1234)
    p1 := runtime.TryPackInlineFrames(1, f0, zero).Must()
    Assert(runtime.IsInlineErrorState(p1.data) && !p1.has_f1 && word.IsUndefined(p1.Val()))
    Assert(runtime.DecodeInlineFrames(p1.data, p1.Val(), mut out) == 1)
    Assert(out[0].fn_index == 42 && out[0].pc == 1234)

    f0_nopc := runtime.FramePc(fn_index: 0x3FFF_FFFF, pc: runtime.NoPc)
    p1_nopc := runtime.TryPackInlineFrames(1, f0_nopc, zero).Must()
    Assert(runtime.DecodeInlineFrames(p1_nopc.data, p1_nopc.Val(), mut out) == 1)
    Assert(out[0].fn_index == 0x3FFF_FFFF && out[0].pc == runtime.NoPc)

    // 2 frames with normal PC, zero PC, max bounds, and NoPc.
    f1 := runtime.FramePc(fn_index: 0x7FFF, pc: 0xFFFF)
    p2 := runtime.TryPackInlineFrames(2, runtime.FramePc(fn_index: 7, pc: 0x7FFF_FFFF), f1).Must()
    Assert(runtime.IsInlineErrorState(p2.data) && p2.has_f1 && word.IsInt32(p2.Val()))
    Assert(runtime.DecodeInlineFrames(p2.data, p2.Val(), mut out) == 2)
    Assert(out[0].fn_index == 7 && out[0].pc == 0x7FFF_FFFF)
    Assert(out[1].fn_index == 0x7FFF && out[1].pc == 0xFFFF)

    p2_zero := runtime.TryPackInlineFrames(2, zero, zero).Must()
    Assert(runtime.DecodeInlineFrames(p2_zero.data, p2_zero.Val(), mut out) == 2)
    Assert(out[0].fn_index == 0 && out[0].pc == 0 && out[1].fn_index == 0 && out[1].pc == 0)

    p2_nopc := runtime.TryPackInlineFrames(2, f0, runtime.FramePc(fn_index: 99, pc: runtime.NoPc)).Must()
    Assert(runtime.DecodeInlineFrames(p2_nopc.data, p2_nopc.Val(), mut out) == 2)
    Assert(out[0].fn_index == 42 && out[0].pc == 1234 && out[1].fn_index == 99 && out[1].pc == runtime.NoPc)

    // Overflow & >2 frames return none so callers fall back to runtime.ErrorStateCaptured Array.
    Assert(runtime.TryPackInlineFrames(3, f0, f1).IsNone())
    Assert(runtime.TryPackInlineFrames(1, runtime.FramePc(fn_index: 0x4000_0000, pc: 0), zero).IsNone())
    Assert(runtime.TryPackInlineFrames(1, runtime.FramePc(fn_index: 1, pc: 0x8000_0000), zero).IsNone())
    Assert(runtime.TryPackInlineFrames(2, f0, runtime.FramePc(fn_index: 0x8000, pc: 0)).IsNone())
    Assert(runtime.TryPackInlineFrames(2, f0, runtime.FramePc(fn_index: 1, pc: 0x1_0000)).IsNone())
}

ReadErrorState(env: mut runtime.Env, err_w: word.Value): (state: u64, val: word.Value) {
    var h := runtime.HeapOf(mut *env.s)
    idx := word.RefIndex(err_w)
    rec := env.ss.GetShape(h.ShapeId(idx))
    size := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
    return (state: h.LoadValue(idx, size, runtime.OffErrorData), val: h.LoadValue(idx, size, runtime.OffErrorValue))
}

FastPathInlineBody(
    env: mut runtime.Env,
    a: &Arena,
    cap: &trusted.VerifyCap,
    store: &trusted.ClusterTrustedAlloc,
    ck: mut string.Checks,
) {
    // Install intrinsic Error constructor (native 0) so NativeErrorIn exercises TryConstructErrorFast.
    err_ctor := object.NativeFunction(env, 0, true) else {
        ck.That(false)
        return
    }
    ck.That(env.realm.SetIntrinsic(realm.IntrinsicId.Error, err_ctor))

    src := "function a() { return b(); }\nfunction b() { return c(); }\nfunction c() { return 1; }\na();"
    bodies := CompileScript(env, a, cap, store, src) else {
        ck.That(false)
        return
    }
    script_b := FindScriptBody(bodies) else {
        ck.That(false)
        return
    }
    a_b := FindBody(&*env, bodies, "a") else {
        ck.That(false)
        return
    }
    b_b := FindBody(&*env, bodies, "b") else {
        ck.That(false)
        return
    }

    // Attach nursery so young-string message + Error allocations exercise moving GC soundness.
    env.s.nursery.Attach(env.s.c, mut *env.s.agent_cx)

    saved_pc := env.s.agent_cx.lumen_pc
    fp0 := PushJsFrame(env, &script_b, word.Undefined, script_b.pc) else {
        ck.That(false)
        return
    }

    // 1. Single frame: default constructor with String message takes fast inline path (runtime.OffErrorValue == Undefined).
    msg1 := object.Str(env, "fast-1") else {
        ck.That(false)
        return
    }
    e1 := runtime.Construct(env, err_ctor, &[msg1], err_ctor)
    ck.That(word.IsObject(e1))
    d1 := ReadErrorState(env, e1)
    ck.That(runtime.IsInlineErrorState(d1.state) && word.IsUndefined(d1.val))
    ck.That(runtime.GetPrototypeOf(env, word.RefIndex(e1)) == env.realm.GetIntrinsic(realm.IntrinsicId.ErrorProto))
    ck.That(object.IsStr(env, OwnHidden(env, e1, "message", HiddenAttrs), "fast-1"))

    // 2. Single frame with undefined message: no own `message` property, inline packed.
    e_empty := runtime.Construct(env, err_ctor, &object.NoValues, err_ctor)
    ck.That(word.IsObject(e_empty))
    d_empty := ReadErrorState(env, e_empty)
    ck.That(runtime.IsInlineErrorState(d_empty.state) && word.IsUndefined(d_empty.val))
    ck.That(OwnHidden(env, e_empty, "message", HiddenAttrs) == word.Exc)

    // 3. Two frames: inline packed with BoxInt32 in runtime.OffErrorValue (zero Array allocation!).
    a_fn := MakeJsClosure(env, a_b.fn_index)
    fp1 := PushJsFrame(env, &a_b, a_fn, a_b.pc) else {
        ck.That(false)
        return
    }
    msg2 := object.Str(env, "fast-2") else {
        ck.That(false)
        return
    }
    e2 := runtime.Construct(env, err_ctor, &[msg2], err_ctor)
    ck.That(word.IsObject(e2))
    d2 := ReadErrorState(env, e2)
    ck.That(runtime.IsInlineErrorState(d2.state) && word.IsInt32(d2.val))

    // 4. Three frames: falls back cleanly to runtime.ErrorStateCaptured Array.
    b_fn := MakeJsClosure(env, b_b.fn_index)
    fp2 := PushJsFrame(env, &b_b, b_fn, b_b.pc) else {
        ck.That(false)
        return
    }
    msg3 := object.Str(env, "deep-3") else {
        ck.That(false)
        return
    }
    e3 := runtime.Construct(env, err_ctor, &[msg3], err_ctor)
    ck.That(word.IsObject(e3))
    d3 := ReadErrorState(env, e3)
    ck.That(d3.state == runtime.ErrorStateCaptured && word.IsObject(d3.val))

    // Pop all frames BEFORE reading .stack to verify lazy formatting survives frame unwinding!
    PopJsFrame(env, fp2, a_b.pc)
    PopJsFrame(env, fp1, script_b.pc)
    PopJsFrame(env, fp0, saved_pc)

    // Root e1, e2, e3, e_empty and force moving nursery GC BEFORE formatting .stack!
    t := runtime.ReserveTopWith(env, &[e1, e2, e3, e_empty]) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)
    env.s.agent_cx.collect_due = 1
    runtime.Safepoint(env)

    s1 := object.CallNative(env, 4, t.Load(&*env.vs, 0), &object.NoValues)
    want1 := a.Fmt("Error: fast-1\n    at <script> (source byte {p0})", (p0: script_b.source_pos)) else {
        ck.That(false)
        return
    }
    ck.That(object.IsStr(env, s1, want1))
    // Second read hits runtime.ErrorStateFormatted cache.
    d1_after := ReadErrorState(env, t.Load(&*env.vs, 0))
    ck.That(d1_after.state == runtime.ErrorStateFormatted && word.IsString(d1_after.val))
    ck.That(object.CallNative(env, 4, t.Load(&*env.vs, 0), &object.NoValues) == d1_after.val)

    s2 := object.CallNative(env, 4, t.Load(&*env.vs, 1), &object.NoValues)
    want2 := a.Fmt(
        "Error: fast-2\n    at a (source byte {p1})\n    at <script> (source byte {p0})",
        (p1: a_b.source_pos, p0: script_b.source_pos),
    ) else {
        ck.That(false)
        return
    }
    ck.That(object.IsStr(env, s2, want2))

    s3 := object.CallNative(env, 4, t.Load(&*env.vs, 2), &object.NoValues)
    want3 := a.Fmt(
        "Error: deep-3\n    at b (source byte {p2})\n    at a (source byte {p1})\n    at <script> (source byte {p0})",
        (p2: b_b.source_pos, p1: a_b.source_pos, p0: script_b.source_pos),
    ) else {
        ck.That(false)
        return
    }
    ck.That(object.IsStr(env, s3, want3))

    s_empty := object.CallNative(env, 4, t.Load(&*env.vs, 3), &object.NoValues)
    want_empty := a.Fmt("Error\n    at <script> (source byte {p0})", (p0: script_b.source_pos)) else {
        ck.That(false)
        return
    }
    ck.That(object.IsStr(env, s_empty, want_empty))

    // Verify heap integrity after inline fast path + moving GC + lazy formatting.
    ck.That(StackHeapOk(&*env, a))
}

test "P4 fast default Error constructor: 1/2-frame inline capture, 3-frame fallback, moving GC, lazy .stack" (sys: &System) {
    Assert(try WithVerifiedEnv(sys, FastPathInlineBody))
}
