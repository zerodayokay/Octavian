// Why: entering JIT code from a runtime call must reserve a NativeMarker and prepared
// args-only frame on VmStack before lending Env to the JIT hook.
// What: unit test verifying EnterJit stack framing, lumen_fp, and realm preservation.
// How: installs a fixture TierHooks.enter_fn that inspects NativeMarker, frame header,
// and arguments after EnterJit sets up the call.

import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.realm
import oct_object.string

const RjeFixtureAddr: u64 = 0x1000

RjeFixtureHook(ctx: uint, env: mut Env, addr: uint, fp: u64): word.Value {
    header := env.vs.ReadFrameHeader(fp)
    marker := env.vs.ReadNativeMarker(0)
    if ctx != 17 || u64(addr) != RjeFixtureAddr || fp != RjeMarkerBytes ||
        env.s.agent_cx.lumen_fp != fp || env.s.agent_cx.js_depth != 0 ||
        marker.caller_vm_sp != 0 || marker.entry_record != 0 ||
        env.vs.ReadFrameCell(0, stack.CellCodeRecord) != stack.EncodeNativeMarkerCell() ||
        header.code_cell != stack.EncodeLumenCodeCell(TestRayIndex, true) ||
        header.caller_vm_sp != 0 || header.argc != 3 || header.return_state != 17 ||
        env.s.agent_cx.vm_sp != fp + stack.LumenFrameBytes(2, 1, 3) ||
        ThisArg(&*env, fp) != word.Null || Arg(&*env, fp, 2) != word.BoxInt32(31) {
        return InternalIn(env)
    }
    env.s.agent_cx.lumen_pc = 42
    env.s.agent_cx.realm = env.s.agent_cx.realm ^ 8
    return Arg(&*env, fp, 0)
}

RjePreparedCall(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    top := TopOf(env)
    f := NewBuiltinFunction(env, TestRayIndex, env.names.name, 2, false) else {
        ck.That(false)
        return
    }
    var hooks := TierHooks.Default()
    hooks.ctx = 17
    hooks.enter_fn = RjeFixtureHook
    env.tier = some(hooks)
    env.s.agent_cx.lumen_pc = 17
    args := [word.BoxInt32(12), word.BoxInt32(23), word.BoxInt32(31)]
    for kind in [trusted.CodeKindFnHeliosO1, trusted.CodeKindFnHeliosO2, trusted.CodeKindFnGlint] {
        ck.That(env.code.UpdateFunctionTier(TestRayIndex, kind, RjeFixtureAddr, 0))
        ck.That(Call(env, f, word.Null, args[..]) == args[0])
        ck.That(SameTop(env, top) && env.s.agent_cx.lumen_pc == 17)
    }

    // This run cannot fit in the reservation. The check must fail before a marker becomes visible.
    env.vs.WriteFrameCell(0, stack.CellCodeRecord, word.Undefined)
    run := ArgRun(fp: 0, first: 0, count: MaxArgs)
    ck.That(Invoke(env, f, word.Null, word.Undefined, NoArgs[..], run, false) == word.Exc)
    pending := env.s.agent_cx.pending
    ck.That(word.IsObject(pending) && GetPrototypeOf(env, word.RefIndex(pending)) ==
        env.realm.GetIntrinsic(realm.IntrinsicId.RangeErrorProto))
    ck.That(SameTop(env, top) && env.s.agent_cx.lumen_pc == 17 && env.s.agent_cx.entry_top == 0)
    ck.That(env.vs.ReadFrameCell(0, stack.CellCodeRecord) == word.Undefined)

    ck.That(env.code.UpdateFunctionTier(TestRayIndex, trusted.CodeKindFnWasm, RjeFixtureAddr, 0))
    ck.That(Call(env, f, word.Null, args[..]) == word.Exc && IsInternal(env.s.agent_cx.pending))
    ck.That(SameTop(env, top) && env.vs.ReadFrameCell(0, stack.CellCodeRecord) == word.Undefined)
}

test "G03a reserves the marker and full args-only frame before lending Env" (sys: &System) {
    Assert(try WithEnv(sys, RjePreparedCall))
}
