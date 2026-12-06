// Why: Tests `ResolveDebugBreak` and `ResolveDispatchOpcode` across multi-agent breakpoints, quickened opcodes, and C-frame deferral.
// What: One `test` block covering `ResolveDebugBreak`, `ResolveDispatchOpcode`, and `CheckDeferredBreakAtPoll`.
// How: Publishes a quickened copy in `ClusterDebugState`, sets per-agent breakpoints/steps, and checks `Pause`, `PassThrough`, `DeferCFrame`, and `CheckDeferredBreakAtPoll`.

import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.cx
import runtime

test "ResolveDebugBreak isolates per-agent breakpoints, passes side-table quickened opcodes, and defers under C frames (K12, L-241, L-256)" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var cb := lumen.CodeBuilder.New(&a, lumen.FunctionKind.Normal, 0)
    cb.SetFlags(lumen.FlagStrict)
    cb.SetRegisters(2, 2)
    _ = try cb.Emit(ops.Op.LdInt, [lumen.OpReg(1), lumen.OpImm(7)][..])
    _ = try cb.Emit(ops.Op.LdInt, [lumen.OpReg(2), lumen.OpImm(-300)][..])
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(1)][..])
    rec := try cb.Build()
    base := rec.code.Items()
    pc0: u32 = 0
    pc1 := (try lumen.DecodeInstruction(base, pc0)).len

    var cluster := runtime.ClusterDebugState.New(&a)
    var agent1 := runtime.AgentDebugState.New(&a, 1)
    var agent2 := runtime.AgentDebugState.New(&a, 2)

    // Publish quickened opcode at pc0, then set breakpoints for agent1 at pc0 and pc1.
    var qbuf := List[u8].New(&a)
    for b in base {
        try qbuf.Push(b)
    }
    quick_op: u8 = 0xC4
    qbuf.ItemsMut()[Cast[int](pc0)] = quick_op
    Assert(try cluster.PublishQuickenedCopy(3, qbuf.Items()))
    try cluster.SetBreakpoint(mut agent1, 3, base, pc0)
    try cluster.SetBreakpoint(mut agent1, 3, base, pc1)

    var cx1 := cx.NewCx()
    cx1.agent_id = 1
    var cx2 := cx.NewCx()
    cx2.agent_id = 2

    // Agent 1 pauses at pc0, receiving the saved quickened opcode and resolving base opcode for dispatch.
    r1 := ResolveDebugBreak(&cluster, mut agent1, mut cx1, 3, pc0)
    Assert(r1.action == BreakActionKind.Pause)
    Assert(r1.orig_opcode == quick_op && r1.is_quickened && r1.is_breakpoint && !r1.is_step)
    Assert(cx1.lumen_pc == pc0)
    Assert(ResolveDispatchOpcode(base, r1.orig_opcode, pc0).Must() == ops.OpCode(ops.Op.LdInt))

    // Agent 2 executes the same shared debug copy without a matching breakpoint -> PassThrough (no pause!).
    r2 := ResolveDebugBreak(&cluster, mut agent2, mut cx2, 3, pc0)
    Assert(r2.action == BreakActionKind.PassThrough)
    Assert(r2.orig_opcode == quick_op && r2.is_quickened && !r2.is_breakpoint)

    // Agent 2 with a single-step target at pc1 under a live C frame -> DeferCFrame, firing at poll after C exit.
    agent2.SetStepTarget(3, pc1)
    agent2.EnterCFrame()
    Assert(agent2.InCFrame())
    r2_c := ResolveDebugBreak(&cluster, mut agent2, mut cx2, 3, pc1)
    Assert(r2_c.action == BreakActionKind.DeferCFrame && r2_c.is_step)
    Assert(r2_c.orig_opcode == ops.OpCode(ops.Op.LdInt))
    Assert(agent2.HasDeferredHit())
    Assert(CheckDeferredBreakAtPoll(mut agent2).IsNone())

    agent2.ExitCFrame()
    Assert(!agent2.InCFrame())
    deferred := CheckDeferredBreakAtPoll(mut agent2).Must()
    Assert(deferred.fn_index == 3 && deferred.pc == pc1 && deferred.orig_opcode == ops.OpCode(ops.Op.LdInt) && deferred.deferred)
    Assert(CheckDeferredBreakAtPoll(mut agent2).IsNone())

    // Unknown break site yields InternalError cleanly.
    r_bad := ResolveDebugBreak(&cluster, mut agent1, mut cx1, 99, 0)
    Assert(r_bad.action == BreakActionKind.InternalError)
}
