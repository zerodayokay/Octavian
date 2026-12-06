// Why: JIT adapter entry paths must preserve Ray return values, exception sentinels,
// and native args-only depth ownership on both accepted and refused frames.
// What: unit tests verifying AdapterRunRay and AdapterCallNative frame dispatch.
// How: constructs prepared args-only frames on a test VmStack and checks stack marker,
// js_depth, and return values across normal and refused dispatches.

import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.string

AdpRayTerminal(run_frame: FrameLoop, h: mut roots.Heap, vs: mut stack.VmStack, ct: &trusted.CodeTable,
    ih: &trusted.InterruptHooks, base: u64, start_fp: u64, pc: u32, raise: word.Value, exit: mut EnvExit): word.Value {
    if h.Cx().lumen_pc != 0 {
        return InternalError(h)
    }
    h.CxMut().lumen_pc = Trunc[u32](vs.ReadFrameCell(base, stack.CellReturnState))
    val := TestRay(run_frame, h, vs, ct, ih, base, start_fp, pc, raise, exit)
    if val == word.True {
        h.CxMut().pending = word.Null
        return word.Exc
    }
    if val == word.Undefined {
        // NativeTemps calls with no arguments and checks that the nested body returned zero.
        return word.BoxInt32(0)
    }
    return if val == word.False { word.Term } else { val }
}

// Models a generated push followed by the adapter's depth increment.
AdpPushTest(env: mut Env, callee: word.Value, index: u32, arity: u16, regs: u16, args: []word.Value): u64 {
    fp := env.s.agent_cx.vm_sp
    f := CallFrame(fn_index: index, arity: arity, regs: regs, argc: Cast[u32](args.Len()), return_state: 0x1_0000_0010,
        callee: callee, new_target: word.Undefined, this: word.Null, realm: env.s.agent_cx.realm)
    // INVARIANT CT1.7: the fixture starts these small pushes from a fresh VM stack with the default limits.
    Assert(PushIn(env, &f) == word.Undefined)
    for i in 0..args.Len() {
        env.vs.WriteFrameCell(fp, stack.CellArgsBase + Cast[u64](i), args[i])
    }
    return fp
}

AdpRuntimeTest(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    top := TopOf(env)
    g := NewBuiltinFunction(env, TestRayIndex, env.names.name, 2, false) else {
        ck.That(false)
        return
    }
    one := [word.BoxInt32(45)]
    ck.That(Call(env, g, word.Null, one[..]) == one[0] && SameTop(env, top))
    // Test-only table values. Ray still dispatches by kind after the address changes.
    ck.That(env.code.PatchAdapters(0x1000, 0x2000) > 0)
    ck.That(Call(env, g, word.Null, one[..]) == one[0] && SameTop(env, top))

    env.ray = some(RayEntry(step: AdpRayTerminal, frame: NoFrameLoop, run_env: none))
    // A prologue poll can observe a tier install after the caller selected EnterRay.
    ck.That(env.code.UpdateFunctionTier(TestRayIndex, trusted.CodeKindFnGlint, 0x3000, 0))
    env.s.agent_cx.lumen_pc = 9
    for v in [one[0], word.True, word.False] {
        fp := AdpPushTest(env, g, TestRayIndex, 2, 1, [v][..])
        out := AdapterRunRay(env, fp)
        want := if v == word.True { word.Exc } else if v == word.False { word.Term } else { v }
        ck.That(out == want && SameTop(env, top))
        ck.That(env.s.agent_cx.pending == if want == word.Exc { word.Null } else { word.Undefined })
        ck.That(env.s.agent_cx.lumen_pc == 9)
        env.s.agent_cx.pending = word.Undefined
    }

    for i in [u32(0), 2, 3] {
        builtin := Builtin(env, i, false)
        fp := AdpPushTest(env, builtin, env.natives.Index(i), 0, 0, one[..])
        pushed := TopOf(env)
        res := AdapterCallNative(env, fp)
        ck.That(if i == 3 { ThrewTypeError(env, res) } else { res == if i == 0 { word.Null } else { one[0] } })
        ck.That(SameTop(env, pushed) && stack.IsArgsOnlyCell(env.vs.ReadFrameCell(fp, stack.CellCodeRecord)))
        _ = PopFrame(mut *env.s.agent_cx, &*env.vs, fp)
        ck.That(SameTop(env, top))
    }

    // Missing Ray is an exception and releases the depth count owned by the Ray adapter.
    env.ray = none
    fp := AdpPushTest(env, g, TestRayIndex, 2, 1, one[..])
    ck.That(AdapterRunRay(env, fp) == word.Exc && IsInternal(env.s.agent_cx.pending) && SameTop(env, top))
}

AdpRefusalTest(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    top := TopOf(env)
    g := NewBuiltinFunction(env, TestRayIndex, env.names.name, 2, false) else {
        ck.That(false)
        return
    }
    marker := env.s.agent_cx.vm_sp
    // Simulate a linked CT1.2 marker below the callee. The runtime body must leave its record untouched.
    record_addr: u64 = 0x1234_0000
    env.vs.WriteNativeMarker(marker, env.s.agent_cx.lumen_fp, record_addr)
    env.s.agent_cx.vm_sp = marker + stack.NativeMarkerCells * stack.VmStackCellBytes
    env.s.agent_cx.lumen_fp = marker
    under := TopOf(env)
    one := [word.BoxInt32(45)]
    fp := AdpPushTest(env, g, TestRayIndex, 2, 1, one[..])
    ck.That(AdapterRunRay(env, fp) == one[0] && SameTop(env, under))
    ck.That(env.s.agent_cx.lumen_fp == marker && env.vs.ReadFrameCell(marker, stack.CellReturnState) == record_addr)

    // A native callback can enter ordinary Ray while its generated caller's frame remains args-only.
    builtin := Builtin(env, 10, false) // NativeTemps calls its second argument.
    env.ray = some(RayEntry(step: AdpRayTerminal, frame: NoFrameLoop, run_env: none))
    nested := AdpPushTest(env, builtin, env.natives.Index(10), 0, 0, [one[0], g][..])
    pushed := TopOf(env)
    ck.That(AdapterCallNative(env, nested) == one[0] && SameTop(env, pushed) && env.s.agent_cx.lumen_fp == nested)
    ck.That(stack.IsArgsOnlyCell(env.vs.ReadFrameCell(nested, stack.CellCodeRecord)))
    _ = PopFrame(mut *env.s.agent_cx, &*env.vs, nested)
    ck.That(SameTop(env, under) && env.s.agent_cx.lumen_fp == marker)

    fp2 := AdpPushTest(env, g, TestRayIndex, 2, 1, one[..])
    // The Lumen layout is sound but its reservation is short. Ray's refusal releases its own frame and depth.
    env.s.agent_cx.vm_sp -= stack.VmStackCellBytes
    ck.That(AdapterRunRay(env, fp2) == word.Exc && IsInternal(env.s.agent_cx.pending) && SameTop(env, under))
    ck.That(env.s.agent_cx.lumen_fp == marker)

    fp3 := AdpPushTest(env, g, TestRayIndex, 2, 1, one[..])
    env.vs.WriteFrameCell(fp3, stack.CellCodeRecord, stack.FrameTagNativeMarker | stack.FrameTagArgsOnly)
    end := env.s.agent_cx.vm_sp
    ck.That(AdapterRunRay(env, fp3) == word.Exc && IsInternal(env.s.agent_cx.pending))
    ck.That(env.s.agent_cx.vm_sp == end && env.s.agent_cx.lumen_fp == fp3 && env.s.agent_cx.js_depth == under.depth)

    // Generated callers restore the VM top after the adapter returns, including when the header is refused.
    env.s.agent_cx.vm_sp = under.sp
    env.s.agent_cx.lumen_fp = marker
    fp4 := AdpPushTest(env, builtin, env.natives.Index(1), 0, 0, one[..])
    live := TopOf(env)
    ck.That(AdapterCallNative(env, fp4) == word.Exc && IsInternal(env.s.agent_cx.pending) && SameTop(env, live))
    env.vs.WriteFrameCell(fp4, stack.CellCodeRecord, stack.EncodeLumenCodeCell(env.natives.Index(10), true))
    env.vs.WriteFrameCell(fp4, stack.CellNewTarget, builtin)
    ck.That(AdapterCallNative(env, fp4) == word.Exc && IsInternal(env.s.agent_cx.pending) && SameTop(env, live))
    _ = PopFrame(mut *env.s.agent_cx, &*env.vs, fp4)
    env.s.agent_cx.vm_sp = marker
    ck.That(SameTop(env, top))
}

test "J45 prepared-frame dispatch preserves Ray results and native args-only ownership" (sys: &System) {
    Assert(WithEnv(sys, AdpRuntimeTest).Must())
}

test "J45 refused frames preserve the caller's marker and adapter depth ownership" (sys: &System) {
    Assert(WithEnv(sys, AdpRefusalTest).Must())
}
