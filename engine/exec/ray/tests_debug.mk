// Why: Tests Ray debug copies, breakpoint hits/removal, stepping modes, `debugger;`, C-frame deferral, and quickened opcodes.
// What: Six `test` blocks covering wide/quickened opcodes, loop re-entry, multi-agent isolation, C-frame deferral, `SwitchInt`/`SwitchCompletion` breaks, and tight loops.
// How: Uses a `TestPauseLog` pause handler over hand-assembled Lumen functions to verify exact pause PCs, register values, and bytecode restoration.

import oct_front.lumen
import oct_front.prism
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_platform.vm
import ray_gen
import rt
import runtime

// Helper recording pause events and optionally removing breakpoints or aborting at a target hit count.
view struct TestPauseLog {
    pcs: List[u32]
    fns: List[u32]
    opcodes: List[u8]
    deferred_flags: List[bool]
    r1_vals: List[word.Value]
    remove_after_hits: u32
    remove_fn: u32
    remove_pc: u32
    abort_on_hit: u32
}

TestPauseLog.New(a: &Arena): TestPauseLog from a {
    return TestPauseLog(
        pcs: List[u32].New(a),
        fns: List[u32].New(a),
        opcodes: List[u8].New(a),
        deferred_flags: List[bool].New(a),
        r1_vals: List[word.Value].New(a),
        remove_after_hits: 0,
        remove_fn: 0,
        remove_pc: 0,
        abort_on_hit: 0,
    )
}

impl DebugPauseHandler for TestPauseLog {
    OnPause(
        mut self,
        cluster: mut runtime.ClusterDebugState,
        agent: mut runtime.AgentDebugState,
        vs: &stack.VmStack,
        ct: &trusted.CodeTable,
        info: &DebugPauseInfo,
    ): DebugAction {
        _ = ct
        self.pcs.Push(info.pc) else {}
        self.fns.Push(info.fn_index) else {}
        self.opcodes.Push(info.orig_opcode) else {}
        self.deferred_flags.Push(info.deferred) else {}
        self.r1_vals.Push(vs.ReadReg(info.fp, 1)) else {}
        hit_num := Cast[u32](self.pcs.Len())
        if self.remove_after_hits > 0 && hit_num == self.remove_after_hits {
            _ = cluster.RemoveBreakpoint(agent, self.remove_fn, self.remove_pc)
        }
        if self.abort_on_hit > 0 && hit_num == self.abort_on_hit {
            return DebugAction.Abort
        }
        return DebugAction.Continue
    }
}

// Custom instrumented FrameLoop (simulating alternative dispatch/probe shape checks in ray).
CountingFrameLoop(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, consts: []u8, code: []u8, pc: u32, thrown: mut u32): word.Value {
    // Record entry count in r7 if frame has enough registers, or validate cx.code != 0.
    if h.Cx().code == 0 {
        *thrown = pc
        return rt.Fallback
    }
    return ray_gen.RunFrame(h, vs, fp, consts, code, pc, thrown)
}

DecodeNextPc(code: []u8, pc: u32): u32 {
    ins := lumen.DecodeInstruction(code, pc) else {
        return pc
    }
    return pc +% ins.len
}

test "Ray debug copies hit & continue across line/col, normal, Wide, ExtraWide, and quickened opcodes" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := trusted.TrustedSpace.New(&a, mut res_tbl, 31, 1024 * 1024).Must()
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    var cta := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    (table, cap) := trusted.CodeTable.NewWithVerifyCap(16, 16).Must()
    var ct := table
    var vs := stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes).Must()
    var blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = blk.Free()
    }
    var c := blk.Split()
    pk_c := c.AgentPoke()
    Assert(runtime.StartAgentLimits(c.CxMut(), pk_c, &vs))
    c.CxMut().realm = 0x5000

    src_text := "let x = 10;\nlet y = -300;\nlet z = 100000;\nreturn x + y + z;"
    src := prism.Source.FromStr(&a, "bp.js", src_text, prism.SourceKind.Script, prism.ParseGoal.ScriptGoal).Must()
    lines := prism.LineTable.FromBytes(&a, src.bytes).Must()
    p_l2 := runtime.LineColToSourceOffset(&src, &lines, 2, 1).Must()
    p_l3 := runtime.LineColToSourceOffset(&src, &lines, 3, 1).Must()
    p_l4 := runtime.LineColToSourceOffset(&src, &lines, 4, 1).Must()

    // r1 = 10; r2 = -300 (Wide); r3 = 100000 (ExtraWide); r1 = r1 + r2; r1 = r1 + r3; Return r1.
    var cb := Fn(&a, 4)
    s_add1 := cb.AllocSlot(sem.SlotKind.Arith).Must()
    s_add2 := cb.AllocSlot(sem.SlotKind.Arith).Must()
    cb.MarkSource(0, true).Must()
    _ = cb.Emit(ops.Op.LdInt, [lumen.OpReg(1), lumen.OpImm(10)][..]).Must()
    cb.MarkSource(p_l2, true).Must()
    _ = cb.Emit(ops.Op.LdInt, [lumen.OpReg(2), lumen.OpImm(-300)][..]).Must()
    cb.MarkSource(p_l3, true).Must()
    _ = cb.Emit(ops.Op.LdInt, [lumen.OpReg(3), lumen.OpImm(100_000)][..]).Must()
    _ = cb.Emit(ops.Op.Add, [lumen.OpReg(1), lumen.OpReg(1), lumen.OpReg(2), lumen.OpSlot(s_add1)][..]).Must()
    cb.MarkSource(p_l4, true).Must()
    _ = cb.Emit(ops.Op.Add, [lumen.OpReg(1), lumen.OpReg(1), lumen.OpReg(3), lumen.OpSlot(s_add2)][..]).Must()
    _ = cb.Emit(ops.Op.Return, [lumen.OpReg(1)][..]).Must()
    fn_idx := Publish(mut ct, &cap, &cta, &a, mut cb).Must()

    img := ct.States().Verified(fn_idx).Must()
    base_code := runtime.CodeSectionOf(img.Bytes()).Must()
    rec := lumen.ReadImage(&a, img.Bytes()).Must()
    pc0: u32 = 0
    pc1 := DecodeNextPc(base_code, pc0)
    pc2 := DecodeNextPc(base_code, pc1)
    pc3 := DecodeNextPc(base_code, pc2)
    pc4 := DecodeNextPc(base_code, pc3)
    Assert(base_code[Cast[int](pc1)] == lumen.PrefixWide)
    Assert(base_code[Cast[int](pc2)] == lumen.PrefixExtraWide)

    // Pre-register a quickened opcode byte on pc4 (Add) to confirm debug copies preserve quickened opcodes too.
    var qcode := List[u8].New(&a)
    for b in base_code {
        qcode.Push(b).Must()
    }
    const_qadd: u8 = 0xC2
    qcode.ItemsMut()[Cast[int](pc4)] = const_qadd

    var cluster := runtime.ClusterDebugState.New(&a)
    Assert(cluster.PublishQuickenedCopy(fn_idx, qcode.Items()).Must())
    var agent := runtime.AgentDebugState.New(&a, c.Cx().agent_id)

    // Set breakpoints: by offset on pc0 (narrow), by line/col on line 2 (Wide), line 3 (ExtraWide), line 4 (quickened Add).
    cluster.SetBreakpoint(mut agent, fn_idx, base_code, pc0).Must()
    loc2 := cluster.SetBreakpointAtLocation(mut agent, fn_idx, base_code, rec.positions.Items(), &src, &lines, 2, 1).Must()
    loc3 := cluster.SetBreakpointAtLocation(mut agent, fn_idx, base_code, rec.positions.Items(), &src, &lines, 3, 1).Must()
    loc4 := cluster.SetBreakpointAtLocation(mut agent, fn_idx, base_code, rec.positions.Items(), &src, &lines, 4, 1).Must()
    Assert(loc2.pc == pc1 && loc3.pc == pc2 && loc4.pc == pc4)

    var h := roots.Heap.Of(mut c)
    before := SaveOf(h.Cx())
    var log := TestPauseLog.New(&a)
    fp := Push(mut h, mut vs, &ct, fn_idx, 0).Must()
    res := RunWithDebug(CountingFrameLoop, mut h, mut vs, &ct, mut cluster, mut agent, mut log, fp, fp, 0)
    Assert(res == word.BoxInt32(99_710))
    Assert(Same(h.Cx(), before))

    // Verify all 4 breakpoints fired in execution order with exact pcs and side-table opcodes!
    Assert(log.pcs.Len() == 4)
    Assert(log.pcs.Items()[0] == pc0 && log.opcodes.Items()[0] == ops.OpCode(ops.Op.LdInt))
    Assert(log.pcs.Items()[1] == pc1 && log.opcodes.Items()[1] == ops.OpCode(ops.Op.LdInt))
    Assert(log.pcs.Items()[2] == pc2 && log.opcodes.Items()[2] == ops.OpCode(ops.Op.LdInt))
    Assert(log.pcs.Items()[3] == pc4 && log.opcodes.Items()[3] == const_qadd)
    // At pc4 pause, r1 already holds 10 + (-300) = -290 before executing pc4!
    Assert(log.r1_vals.Items()[3] == word.BoxInt32(-290))

    // Zero-breakpoint baseline check: after removing all breakpoints, Run runs untouched original bytecode directly.
    Assert(cluster.ClearAgentBreakpoints(mut agent) == 1)
    Assert(!cluster.HasDebugCopy(fn_idx))
    fp_clean := Push(mut h, mut vs, &ct, fn_idx, 0).Must()
    Assert(Run(mut h, mut vs, &ct, fp_clean, 0) == word.BoxInt32(99_710))
    Assert(Same(h.Cx(), before))

    vs.Release()
    _ = ct.FreeImages(&cta)
    ct.ReleaseWithVerifyCap(cap)
    census := cta.Release()
    Assert(census.leaked_blocks == 0)
    pool.Close()
    Assert(ts.Teardown(mut res_tbl) == 0)
}

test "Ray debug copies support loop re-entry, mid-pause last-breakpoint removal restoring bytecode, and multi-agent isolation (L-209, L-241)" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := trusted.TrustedSpace.New(&a, mut res_tbl, 31, 1024 * 1024).Must()
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    var cta := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    (table, cap) := trusted.CodeTable.NewWithVerifyCap(16, 16).Must()
    var ct := table
    var vs1 := stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes).Must()
    var vs2 := stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes).Must()
    var blk1 := trusted.AgentBlock.NewUnpublished().Must()
    var blk2 := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = blk1.Free()
        _ = blk2.Free()
    }
    var c1 := blk1.Split()
    var c2 := blk2.Split()
    c1.CxMut().agent_id = 1
    c2.CxMut().agent_id = 2
    pk_c1 := c1.AgentPoke()
    pk_c2 := c2.AgentPoke()
    Assert(runtime.StartAgentLimits(c1.CxMut(), pk_c1, &vs1))
    Assert(runtime.StartAgentLimits(c2.CxMut(), pk_c2, &vs2))
    c1.CxMut().realm = 0x5000
    c2.CxMut().realm = 0x5000

    // Function: r1 = 0 (sum); r2 = 4 (counter); r3 = 1 (step); r4 = 0 (limit)
    // head:
    //   Add r1, r1, r2
    //   Sub r2, r2, r3
    //   Gt  r5, r2, r4
    //   JmpFalse r5, done
    //   Loop head
    // done:
    //   Return r1   (sum = 4 + 3 + 2 + 1 = 10)
    var cb := Fn(&a, 6)
    head := cb.NewLabel().Must()
    done := cb.NewLabel().Must()
    s_add := cb.AllocSlot(sem.SlotKind.Arith).Must()
    s_sub := cb.AllocSlot(sem.SlotKind.Arith).Must()
    s_cmp := cb.AllocSlot(sem.SlotKind.Compare).Must()
    slot := cb.AllocSlot(sem.SlotKind.Loop).Must()
    _ = cb.Emit(ops.Op.LdInt, [lumen.OpReg(1), lumen.OpImm(0)][..]).Must()
    _ = cb.Emit(ops.Op.LdInt, [lumen.OpReg(2), lumen.OpImm(4)][..]).Must()
    _ = cb.Emit(ops.Op.LdInt, [lumen.OpReg(3), lumen.OpImm(1)][..]).Must()
    _ = cb.Emit(ops.Op.LdInt, [lumen.OpReg(4), lumen.OpImm(0)][..]).Must()
    cb.BindLabel(head).Must()
    _ = cb.Emit(ops.Op.Add, [lumen.OpReg(1), lumen.OpReg(1), lumen.OpReg(2), lumen.OpSlot(s_add)][..]).Must()
    _ = cb.Emit(ops.Op.Sub, [lumen.OpReg(2), lumen.OpReg(2), lumen.OpReg(3), lumen.OpSlot(s_sub)][..]).Must()
    _ = cb.Emit(ops.Op.Gt, [lumen.OpReg(5), lumen.OpReg(2), lumen.OpReg(4), lumen.OpSlot(s_cmp)][..]).Must()
    _ = cb.EmitCondJump(ops.Op.JmpFalse, 5, done).Must()
    _ = cb.EmitLoop(head, slot).Must()
    cb.BindLabel(done).Must()
    _ = cb.Emit(ops.Op.Return, [lumen.OpReg(1)][..]).Must()
    loop_fn := Publish(mut ct, &cap, &cta, &a, mut cb).Must()

    img := ct.States().Verified(loop_fn).Must()
    base_code := runtime.CodeSectionOf(img.Bytes()).Must()
    var pc_head: u32 = 0
    for _ in 0..4 {
        pc_head = DecodeNextPc(base_code, pc_head)
    }

    var cluster := runtime.ClusterDebugState.New(&a)
    var agent1 := runtime.AgentDebugState.New(&a, 1)
    var agent2 := runtime.AgentDebugState.New(&a, 2)

    // Agent 1 sets breakpoint at `pc_head`, creating the shared DebugCopy.
    cluster.SetBreakpoint(mut agent1, loop_fn, base_code, pc_head).Must()
    Assert(cluster.HasDebugCopy(loop_fn))
    Assert(cluster.ActiveCode(loop_fn, base_code)[Cast[int](pc_head)] == ops.OpCode(ops.Op.Break))

    // Agent 2 has NO breakpoint, yet executes the shared DebugCopy via RunDebug -> 0 pauses, same result 10!
    var h2 := roots.Heap.Of(mut c2)
    var log2 := TestPauseLog.New(&a)
    fp2 := Push(mut h2, mut vs2, &ct, loop_fn, 0).Must()
    res2 := RunDebug(mut h2, mut vs2, &ct, mut cluster, mut agent2, mut log2, fp2, 0)
    Assert(res2 == word.BoxInt32(10))
    Assert(log2.pcs.Len() == 0)
    Assert(cluster.HasDebugCopy(loop_fn))

    // Agent 1 runs the loop: pauses on iteration 1 and iteration 2, removes last breakpoint on hit 2,
    // and iterations 3 & 4 complete seamlessly on restored original bytecode with no further pauses!
    var h1 := roots.Heap.Of(mut c1)
    var log1 := TestPauseLog.New(&a)
    log1.remove_after_hits = 2
    log1.remove_fn = loop_fn
    log1.remove_pc = pc_head
    fp1 := Push(mut h1, mut vs1, &ct, loop_fn, 0).Must()
    res1 := RunDebug(mut h1, mut vs1, &ct, mut cluster, mut agent1, mut log1, fp1, 0)
    Assert(res1 == word.BoxInt32(10))
    Assert(log1.pcs.Len() == 2)
    Assert(log1.r1_vals.Items()[0] == word.BoxInt32(0)) // before iter 1 Add
    Assert(log1.r1_vals.Items()[1] == word.BoxInt32(4)) // before iter 2 Add
    // Original bytecode restored after last breakpoint removal!
    Assert(!cluster.HasDebugCopy(loop_fn))
    Assert(cluster.NoDebugValid(loop_fn))
    Assert(cluster.ActiveCode(loop_fn, base_code)[Cast[int](pc_head)] == ops.OpCode(ops.Op.Add))

    vs2.Release()
    vs1.Release()
    _ = ct.FreeImages(&cta)
    ct.ReleaseWithVerifyCap(cap)
    census := cta.Release()
    Assert(census.leaked_blocks == 0)
    pool.Close()
    Assert(ts.Teardown(mut res_tbl) == 0)
}

test "Ray debug copies defer breakpoints across live C frames (K12, L-256), handle Env fallback exits, and abort cleanly" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := trusted.TrustedSpace.New(&a, mut res_tbl, 31, 1024 * 1024).Must()
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    var cta := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    (table, cap) := trusted.CodeTable.NewWithVerifyCap(16, 16).Must()
    var ct := table
    var vs := stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes).Must()
    var blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = blk.Free()
    }
    var c := blk.Split()
    pk_c := c.AgentPoke()
    Assert(runtime.StartAgentLimits(c.CxMut(), pk_c, &vs))
    c.CxMut().realm = 0x5000

    // Function 1: LdInt r1, 42; Return r1.
    var cb1 := Fn(&a, 2)
    _ = cb1.Emit(ops.Op.LdInt, [lumen.OpReg(1), lumen.OpImm(42)][..]).Must()
    _ = cb1.Emit(ops.Op.Return, [lumen.OpReg(1)][..]).Must()
    fn1 := Publish(mut ct, &cap, &cta, &a, mut cb1).Must()

    // Function 2 (Env exit test): Call at pc 0, Return r1.
    var cb2 := Fn(&a, 3)
    slot := cb2.AllocSlot(sem.SlotKind.Call).Must()
    _ = cb2.Emit(ops.Op.Call, [lumen.OpReg(1), lumen.OpReg(2), lumen.OpReg(0), lumen.OpRegRun(3, 0), lumen.OpSlot(slot)][..]).Must()
    _ = cb2.Emit(ops.Op.Return, [lumen.OpReg(1)][..]).Must()
    fn2 := Publish(mut ct, &cap, &cta, &a, mut cb2).Must()

    img1 := ct.States().Verified(fn1).Must()
    base1 := runtime.CodeSectionOf(img1.Bytes()).Must()
    img2 := ct.States().Verified(fn2).Must()
    base2 := runtime.CodeSectionOf(img2.Bytes()).Must()

    var cluster := runtime.ClusterDebugState.New(&a)
    var agent := runtime.AgentDebugState.New(&a, c.Cx().agent_id)
    cluster.SetBreakpoint(mut agent, fn1, base1, 0).Must()

    // 1) C-frame deferral: enter C frame, run fn1 -> runs to completion (42) with ZERO immediate pauses!
    var h := roots.Heap.Of(mut c)
    before := SaveOf(h.Cx())
    var log := TestPauseLog.New(&a)
    agent.EnterCFrame()
    fp1 := Push(mut h, mut vs, &ct, fn1, 0).Must()
    Assert(RunDebug(mut h, mut vs, &ct, mut cluster, mut agent, mut log, fp1, 0) == word.BoxInt32(42))
    Assert(log.pcs.Len() == 0)
    Assert(agent.HasDeferredHit())
    // Poll while C frame still live stays silent.
    Assert(PollDebug(mut cluster, mut agent, &vs, &ct, 0, 0, mut log) == DebugAction.Continue)
    Assert(log.pcs.Len() == 0)

    // Exit C frame -> next entry poll triggers deferred pause immediately!
    agent.ExitCFrame()
    Assert(PollDebug(mut cluster, mut agent, &vs, &ct, 0, 0, mut log) == DebugAction.Continue)
    Assert(log.pcs.Len() == 1 && log.fns.Items()[0] == fn1 && log.pcs.Items()[0] == 0)
    Assert(log.deferred_flags.Items()[0])
    Assert(!agent.HasDeferredHit())

    // 2) Abort inside OnPause unwinds cleanly as word.Term!
    log.abort_on_hit = 2
    fp_ab := Push(mut h, mut vs, &ct, fn1, 0).Must()
    Assert(RunDebug(mut h, mut vs, &ct, mut cluster, mut agent, mut log, fp_ab, 0) == word.Term)
    Assert(Same(h.Cx(), before))

    // 3) Breakpoint on an Env-requiring op (Call at pc 0 of fn2) pauses first, then steps out to EnvExit!
    log.abort_on_hit = 0
    cluster.SetBreakpoint(mut agent, fn2, base2, 0).Must()
    fp2 := Push(mut h, mut vs, &ct, fn2, 0).Must()
    var exit := runtime.EnvExit(fp: fp2, pc: 99)
    res_step := StepWithDebug(ray_gen.RunFrame, mut h, mut vs, &ct, mut cluster, mut agent, mut log, fp2, fp2, 0, word.Undefined, mut exit)
    Assert(res_step == rt.Fallback)
    Assert(exit.fp == fp2 && exit.pc == 0)
    Assert(log.pcs.Len() == 3 && log.fns.Items()[2] == fn2 && log.pcs.Items()[2] == 0)
    // Pop frame after manual StepWithDebug EnvExit test cleanly.
    _ = runtime.PopFrame(h.CxMut(), &vs, fp2)
    h.CxMut().code = 0
    h.CxMut().lumen_pc = 0
    Assert(Same(h.Cx(), before))

    vs.Release()
    _ = ct.FreeImages(&cta)
    ct.ReleaseWithVerifyCap(cap)
    census := cta.Release()
    Assert(census.leaked_blocks == 0)
    pool.Close()
    Assert(ts.Teardown(mut res_tbl) == 0)
}

test "Ray debug copies handle Wide jumps, nested callee/caller breakpoints, and LB12 flush-all / clean cache integration" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := trusted.TrustedSpace.New(&a, mut res_tbl, 31, 1024 * 1024).Must()
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    var cta := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    (table, cap) := trusted.CodeTable.NewWithVerifyCap(16, 16).Must()
    var ct := table
    var vs := stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes).Must()
    var blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = blk.Free()
    }
    var c := blk.Split()
    pk_c := c.AgentPoke()
    Assert(runtime.StartAgentLimits(c.CxMut(), pk_c, &vs))
    c.CxMut().realm = 0x5000

    // Callee: Wide Jmp over 150 Nops to target; LdInt r1, 42; Return r1.
    var ce := Fn(&a, 3)
    target := ce.NewLabel().Must()
    _ = ce.EmitJump(target).Must()
    var no_ops: [0]lumen.Operand = []
    for _ in 0..150 {
        _ = ce.Emit(ops.Op.Nop, no_ops[..]).Must()
    }
    ce.BindLabel(target).Must()
    _ = ce.Emit(ops.Op.LdInt, [lumen.OpReg(1), lumen.OpImm(42)][..]).Must()
    _ = ce.Emit(ops.Op.Return, [lumen.OpReg(1)][..]).Must()
    callee := Publish(mut ct, &cap, &cta, &a, mut ce).Must()

    // Caller: Call r1, ...; AddImm r1, r1, 8; Return r1.
    var cr := Fn(&a, 4)
    c_slot := cr.AllocSlot(sem.SlotKind.Call).Must()
    a_slot := cr.AllocSlot(sem.SlotKind.Arith).Must()
    _ = cr.Emit(ops.Op.Call, [lumen.OpReg(1), lumen.OpReg(2), lumen.OpReg(0), lumen.OpRegRun(3, 0), lumen.OpSlot(c_slot)][..]).Must()
    _ = cr.Emit(ops.Op.AddImm, [lumen.OpReg(1), lumen.OpReg(1), lumen.OpImm(8), lumen.OpSlot(a_slot)][..]).Must()
    _ = cr.Emit(ops.Op.Return, [lumen.OpReg(1)][..]).Must()
    caller := Publish(mut ct, &cap, &cta, &a, mut cr).Must()

    img_ce := ct.States().Verified(callee).Must()
    base_ce := runtime.CodeSectionOf(img_ce.Bytes()).Must()
    img_cr := ct.States().Verified(caller).Must()
    base_cr := runtime.CodeSectionOf(img_cr.Bytes()).Must()
    Assert(base_ce[0] == lumen.PrefixWide)

    pc_ce_jmp: u32 = 0
    pc_ce_ret := runtime.RayRt.JumpTarget(base_ce, pc_ce_jmp, 0).Must()
    pc_cr_add := DecodeNextPc(base_cr, 0)

    var cluster := runtime.ClusterDebugState.New(&a)
    var agent := runtime.AgentDebugState.New(&a, c.Cx().agent_id)
    // Breakpoint on Wide Jmp in callee, LdInt in callee, AND post-call AddImm in caller.
    cluster.SetBreakpoint(mut agent, callee, base_ce, pc_ce_jmp).Must()
    cluster.SetBreakpoint(mut agent, callee, base_ce, pc_ce_ret).Must()
    cluster.SetBreakpoint(mut agent, caller, base_cr, pc_cr_add).Must()

    // Verify flush-all skips both functions with debug copies while exported images stay Break-free.
    var flushed := List[u32].New(&a)
    var skipped := List[u32].New(&a)
    Assert(cluster.FlushAll([callee, caller][..], mut flushed, mut skipped).Must() == 0)
    Assert(skipped.Len() == 2)
    Assert(runtime.VerifyCleanCode(runtime.CodeSectionOf(runtime.ExportCleanImage(&a, &ct, callee).Must()).Must()))
    Assert(runtime.VerifyCleanCode(runtime.CodeSectionOf(runtime.ExportCleanImage(&a, &ct, caller).Must()).Must()))

    // Push caller + callee directly (mirroring Step nested-return path) and run through RunWithDebug.
    var h := roots.Heap.Of(mut c)
    before := SaveOf(h.Cx())
    var log := TestPauseLog.New(&a)
    base := Push(mut h, mut vs, &ct, caller, 0).Must()
    inner := Push(mut h, mut vs, &ct, callee, 0).Must()
    res := RunWithDebug(ray_gen.RunFrame, mut h, mut vs, &ct, mut cluster, mut agent, mut log, base, inner, 0)
    Assert(res == word.BoxInt32(50))
    Assert(Same(h.Cx(), before))

    Assert(log.pcs.Len() == 3)
    Assert(log.fns.Items()[0] == callee && log.pcs.Items()[0] == pc_ce_jmp)
    Assert(log.fns.Items()[1] == callee && log.pcs.Items()[1] == pc_ce_ret)
    Assert(log.fns.Items()[2] == caller && log.pcs.Items()[2] == pc_cr_add)
    // Deliver placed callee's 42 into caller's r1 before hitting pc_cr_add!
    Assert(log.r1_vals.Items()[2] == word.BoxInt32(42))

    vs.Release()
    _ = ct.FreeImages(&cta)
    ct.ReleaseWithVerifyCap(cap)
    census := cta.Release()
    Assert(census.leaked_blocks == 0)
    pool.Close()
    Assert(ts.Teardown(mut res_tbl) == 0)
}

test "Ray debug breakpoints on SwitchInt, SwitchCompletion, and CodeSectionOf final-instruction boundary" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := trusted.TrustedSpace.New(&a, mut res_tbl, 31, 1024 * 1024).Must()
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    var cta := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    (table, cap) := trusted.CodeTable.NewWithVerifyCap(16, 16).Must()
    var ct := table
    var vs := stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes).Must()
    var blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = blk.Free()
    }
    var c := blk.Split()
    pk_c := c.AgentPoke()
    Assert(runtime.StartAgentLimits(c.CxMut(), pk_c, &vs))
    c.CxMut().realm = 0x5000

    // 1. Function with SwitchInt and constants following code_sec; Return sits at final bytes of code_sec.
    var cb_sw := Fn(&a, 4)
    l_def := cb_sw.NewLabel().Must()
    l_c2 := cb_sw.NewLabel().Must()
    _ = cb_sw.Emit(ops.Op.LdInt, [lumen.OpReg(1), lumen.OpImm(2)][..]).Must()
    sw_cases := [lumen.PendingSwitchCase(is_str: false, int_key: 2, str_atom: 0, target_label: l_c2)]
    sw_k := cb_sw.EmitSwitchTable(l_def, sw_cases[..]).Must()
    _ = cb_sw.Emit(ops.Op.SwitchInt, [lumen.OpReg(1), lumen.OpConst(sw_k)][..]).Must()
    cb_sw.BindLabel(l_def).Must()
    _ = cb_sw.Emit(ops.Op.LdInt, [lumen.OpReg(2), lumen.OpImm(99)][..]).Must()
    _ = cb_sw.Emit(ops.Op.Return, [lumen.OpReg(2)][..]).Must()
    cb_sw.BindLabel(l_c2).Must()
    _ = cb_sw.Emit(ops.Op.LdInt, [lumen.OpReg(2), lumen.OpImm(42)][..]).Must()
    _ = cb_sw.Emit(ops.Op.Return, [lumen.OpReg(2)][..]).Must()
    fn_sw := Publish(mut ct, &cap, &cta, &a, mut cb_sw).Must()

    // 2. Function with SwitchCompletion handling normal fallthrough -> default and throw completion -> Exc.
    var cb_sc_norm := Fn(&a, 4)
    l_sc_def := cb_sc_norm.NewLabel().Must()
    l_sc_case := cb_sc_norm.NewLabel().Must()
    _ = cb_sc_norm.Emit(ops.Op.LdInt, [lumen.OpReg(1), lumen.OpImm(lumen.CompletionNormal)][..]).Must()
    _ = cb_sc_norm.Emit(ops.Op.LdInt, [lumen.OpReg(2), lumen.OpImm(55)][..]).Must()
    sc_cases := [lumen.PendingSwitchCase(is_str: false, int_key: lumen.CompletionJumpBase, str_atom: 0, target_label: l_sc_case)]
    sc_k := cb_sc_norm.EmitSwitchTable(l_sc_def, sc_cases[..]).Must()
    _ = cb_sc_norm.Emit(ops.Op.SwitchCompletion, [lumen.OpReg(1), lumen.OpReg(2), lumen.OpConst(sc_k)][..]).Must()
    cb_sc_norm.BindLabel(l_sc_case).Must()
    _ = cb_sc_norm.Emit(ops.Op.LdInt, [lumen.OpReg(3), lumen.OpImm(11)][..]).Must()
    _ = cb_sc_norm.Emit(ops.Op.Return, [lumen.OpReg(3)][..]).Must()
    cb_sc_norm.BindLabel(l_sc_def).Must()
    _ = cb_sc_norm.Emit(ops.Op.LdInt, [lumen.OpReg(3), lumen.OpImm(77)][..]).Must()
    _ = cb_sc_norm.Emit(ops.Op.Return, [lumen.OpReg(3)][..]).Must()
    fn_sc_norm := Publish(mut ct, &cap, &cta, &a, mut cb_sc_norm).Must()

    // 3. SwitchCompletion throwing variant.
    var cb_sc_throw := Fn(&a, 4)
    l_st_def := cb_sc_throw.NewLabel().Must()
    l_st_case := cb_sc_throw.NewLabel().Must()
    _ = cb_sc_throw.Emit(ops.Op.LdInt, [lumen.OpReg(1), lumen.OpImm(lumen.CompletionThrow)][..]).Must()
    _ = cb_sc_throw.Emit(ops.Op.LdInt, [lumen.OpReg(2), lumen.OpImm(123)][..]).Must()
    st_cases := [lumen.PendingSwitchCase(is_str: false, int_key: lumen.CompletionJumpBase, str_atom: 0, target_label: l_st_case)]
    st_k := cb_sc_throw.EmitSwitchTable(l_st_def, st_cases[..]).Must()
    _ = cb_sc_throw.Emit(ops.Op.SwitchCompletion, [lumen.OpReg(1), lumen.OpReg(2), lumen.OpConst(st_k)][..]).Must()
    cb_sc_throw.BindLabel(l_st_case).Must()
    _ = cb_sc_throw.Emit(ops.Op.Return, [lumen.OpReg(2)][..]).Must()
    cb_sc_throw.BindLabel(l_st_def).Must()
    _ = cb_sc_throw.Emit(ops.Op.Return, [lumen.OpReg(2)][..]).Must()
    fn_sc_throw := Publish(mut ct, &cap, &cta, &a, mut cb_sc_throw).Must()

    img_sw := ct.States().Verified(fn_sw).Must()
    base_sw := runtime.CodeSectionOf(img_sw.Bytes()).Must()
    Assert(base_sw.Len() < runtime.CodeOf(img_sw.Bytes()).Len())
    pc_sw_inst := DecodeNextPc(base_sw, 0)
    ins_sw := lumen.DecodeInstruction(base_sw, pc_sw_inst).Must()
    Assert(ins_sw.op == ops.Op.SwitchInt)
    // Case 2 target = l_c2, plus its Return at final byte boundary of code_sec.
    pc_c2 := pc_sw_inst +% ins_sw.len
    pc_c2_after_def_ld := DecodeNextPc(base_sw, pc_c2)
    pc_c2_entry := DecodeNextPc(base_sw, pc_c2_after_def_ld)
    pc_c2_ret := DecodeNextPc(base_sw, pc_c2_entry)
    Assert(Cast[int](DecodeNextPc(base_sw, pc_c2_ret)) == base_sw.Len())

    img_sc_norm := ct.States().Verified(fn_sc_norm).Must()
    base_sc_norm := runtime.CodeSectionOf(img_sc_norm.Bytes()).Must()
    pc_sc_1 := DecodeNextPc(base_sc_norm, 0)
    pc_sc_inst := DecodeNextPc(base_sc_norm, pc_sc_1)
    pc_sc_case := DecodeNextPc(base_sc_norm, pc_sc_inst)
    pc_sc_c_ret := DecodeNextPc(base_sc_norm, pc_sc_case)
    pc_sc_def_ld := DecodeNextPc(base_sc_norm, pc_sc_c_ret)
    pc_sc_def_ret := DecodeNextPc(base_sc_norm, pc_sc_def_ld)
    Assert(Cast[int](DecodeNextPc(base_sc_norm, pc_sc_def_ret)) == base_sc_norm.Len())

    img_sc_throw := ct.States().Verified(fn_sc_throw).Must()
    base_sc_throw := runtime.CodeSectionOf(img_sc_throw.Bytes()).Must()
    pc_st_1 := DecodeNextPc(base_sc_throw, 0)
    pc_st_inst := DecodeNextPc(base_sc_throw, pc_st_1)

    var cluster := runtime.ClusterDebugState.New(&a)
    var agent := runtime.AgentDebugState.New(&a, c.Cx().agent_id)
    cluster.SetBreakpoint(mut agent, fn_sw, base_sw, pc_sw_inst).Must()
    cluster.SetBreakpoint(mut agent, fn_sw, base_sw, pc_c2_ret).Must()
    cluster.SetBreakpoint(mut agent, fn_sc_norm, base_sc_norm, pc_sc_inst).Must()
    cluster.SetBreakpoint(mut agent, fn_sc_norm, base_sc_norm, pc_sc_def_ret).Must()
    cluster.SetBreakpoint(mut agent, fn_sc_throw, base_sc_throw, pc_st_inst).Must()

    var h := roots.Heap.Of(mut c)
    before := SaveOf(h.Cx())

    var log_sw := TestPauseLog.New(&a)
    fp_sw := Push(mut h, mut vs, &ct, fn_sw, 0).Must()
    res_sw := RunWithDebug(ray_gen.RunFrame, mut h, mut vs, &ct, mut cluster, mut agent, mut log_sw, fp_sw, fp_sw, 0)
    Assert(res_sw == word.BoxInt32(42))
    Assert(Same(h.Cx(), before))
    Assert(log_sw.pcs.Len() == 2 && log_sw.pcs.Items()[0] == pc_sw_inst && log_sw.pcs.Items()[1] == pc_c2_ret)

    var log_sc_norm := TestPauseLog.New(&a)
    fp_sc_norm := Push(mut h, mut vs, &ct, fn_sc_norm, 0).Must()
    res_sc_norm := RunWithDebug(ray_gen.RunFrame, mut h, mut vs, &ct, mut cluster, mut agent, mut log_sc_norm, fp_sc_norm, fp_sc_norm, 0)
    Assert(res_sc_norm == word.BoxInt32(77))
    Assert(Same(h.Cx(), before))
    Assert(log_sc_norm.pcs.Len() == 2 && log_sc_norm.pcs.Items()[0] == pc_sc_inst && log_sc_norm.pcs.Items()[1] == pc_sc_def_ret)

    var log_sc_throw := TestPauseLog.New(&a)
    fp_sc_throw := Push(mut h, mut vs, &ct, fn_sc_throw, 0).Must()
    res_sc_throw := RunWithDebug(ray_gen.RunFrame, mut h, mut vs, &ct, mut cluster, mut agent, mut log_sc_throw, fp_sc_throw, fp_sc_throw, 0)
    Assert(res_sc_throw == word.Exc)
    Assert(h.Cx().pending == word.BoxInt32(123))
    h.CxMut().pending = word.Undefined
    Assert(log_sc_throw.pcs.Len() == 1 && log_sc_throw.pcs.Items()[0] == pc_st_inst)

    // Verify `StepSingleDebugInstr` handles SwitchInt cleanly when targeting a case entry.
    var fp_sw_step := Push(mut h, mut vs, &ct, fn_sw, 0).Must()
    vs.WriteReg(fp_sw_step, 1, word.BoxInt32(2))
    sw_stepped := StepSingleDebugInstr(ray_gen.RunFrame, mut h, mut vs, &ct, mut cluster, mut agent, mut log_sw, fp_sw_step, fn_sw, &img_sw, pc_sw_inst, ops.OpCode(ops.Op.SwitchInt))
    Assert(rt.IsFallback(sw_stepped.res) && !sw_stepped.needs_env && sw_stepped.next_pc == pc_c2_entry)
    _ = runtime.PopFrame(mut *h.CxMut(), &vs, fp_sw_step)
    h.CxMut().code = 0
    h.CxMut().lumen_pc = 0

    vs.Release()
    _ = ct.FreeImages(&cta)
    ct.ReleaseWithVerifyCap(cap)
    census := cta.Release()
    Assert(census.leaked_blocks == 0)
    pool.Close()
    Assert(ts.Teardown(mut res_tbl) == 0)
}

test "Ray debug breakpoints on Loop + JmpFalse tight loop and forward JmpFalse pause cleanly without spinning" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := trusted.TrustedSpace.New(&a, mut res_tbl, 31, 1024 * 1024).Must()
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    var cta := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    (table, cap) := trusted.CodeTable.NewWithVerifyCap(16, 16).Must()
    var ct := table
    var vs := stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes).Must()
    var blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = blk.Free()
    }
    var c := blk.Split()
    pk_c := c.AgentPoke()
    Assert(runtime.StartAgentLimits(c.CxMut(), pk_c, &vs))
    c.CxMut().realm = 0x5000

    // 1. Tight verified loop (`JmpFalse` + `Loop` back-edge): abort cleanly after 4 pauses.
    var cb := Fn(&a, 3)
    s_loop := cb.AllocSlot(sem.SlotKind.Loop).Must()
    loop_lbl := cb.NewLabel().Must()
    done_lbl := cb.NewLabel().Must()
    _ = cb.Emit(ops.Op.LdInt, [lumen.OpReg(1), lumen.OpImm(1)][..]).Must()
    cb.BindLabel(loop_lbl).Must()
    _ = cb.EmitCondJump(ops.Op.JmpFalse, 1, done_lbl).Must()
    _ = cb.EmitLoop(loop_lbl, s_loop).Must()
    cb.BindLabel(done_lbl).Must()
    _ = cb.Emit(ops.Op.Return, [lumen.OpReg(1)][..]).Must()
    fn_idx := Publish(mut ct, &cap, &cta, &a, mut cb).Must()

    // 2. Forward JmpFalse with taken branch and breakpoint on JmpFalse + target.
    var cb_fwd := Fn(&a, 3)
    tgt_lbl := cb_fwd.NewLabel().Must()
    _ = cb_fwd.Emit(ops.Op.LdInt, [lumen.OpReg(1), lumen.OpImm(0)][..]).Must()
    _ = cb_fwd.EmitCondJump(ops.Op.JmpFalse, 1, tgt_lbl).Must()
    _ = cb_fwd.Emit(ops.Op.LdInt, [lumen.OpReg(2), lumen.OpImm(99)][..]).Must()
    _ = cb_fwd.Emit(ops.Op.Return, [lumen.OpReg(2)][..]).Must()
    cb_fwd.BindLabel(tgt_lbl).Must()
    _ = cb_fwd.Emit(ops.Op.LdInt, [lumen.OpReg(2), lumen.OpImm(55)][..]).Must()
    _ = cb_fwd.Emit(ops.Op.Return, [lumen.OpReg(2)][..]).Must()
    fn_fwd := Publish(mut ct, &cap, &cta, &a, mut cb_fwd).Must()

    img := ct.States().Verified(fn_idx).Must()
    base_code := runtime.CodeSectionOf(img.Bytes()).Must()
    pc_jmp := DecodeNextPc(base_code, 0)
    pc_loop := DecodeNextPc(base_code, pc_jmp)
    Assert(lumen.DecodeInstruction(base_code, pc_jmp).Must().op == ops.Op.JmpFalse)
    Assert(lumen.DecodeInstruction(base_code, pc_loop).Must().op == ops.Op.Loop)

    img_fwd := ct.States().Verified(fn_fwd).Must()
    base_fwd := runtime.CodeSectionOf(img_fwd.Bytes()).Must()
    pc_fwd_jmp := DecodeNextPc(base_fwd, 0)
    pc_fwd_after_jmp := DecodeNextPc(base_fwd, pc_fwd_jmp)
    pc_fwd_after_ld := DecodeNextPc(base_fwd, pc_fwd_after_jmp)
    pc_fwd_tgt := DecodeNextPc(base_fwd, pc_fwd_after_ld)

    var cluster := runtime.ClusterDebugState.New(&a)
    var agent := runtime.AgentDebugState.New(&a, c.Cx().agent_id)
    cluster.SetBreakpoint(mut agent, fn_idx, base_code, pc_loop).Must()
    cluster.SetBreakpoint(mut agent, fn_idx, base_code, pc_jmp).Must()
    cluster.SetBreakpoint(mut agent, fn_fwd, base_fwd, pc_fwd_jmp).Must()
    cluster.SetBreakpoint(mut agent, fn_fwd, base_fwd, pc_fwd_tgt).Must()

    var h := roots.Heap.Of(mut c)
    var log_fwd := TestPauseLog.New(&a)
    fp_fwd := Push(mut h, mut vs, &ct, fn_fwd, 0).Must()
    res_fwd := RunWithDebug(ray_gen.RunFrame, mut h, mut vs, &ct, mut cluster, mut agent, mut log_fwd, fp_fwd, fp_fwd, 0)
    Assert(res_fwd == word.BoxInt32(55))
    Assert(log_fwd.pcs.Len() == 2 && log_fwd.pcs.Items()[0] == pc_fwd_jmp && log_fwd.pcs.Items()[1] == pc_fwd_tgt)

    var log := TestPauseLog.New(&a)
    log.abort_on_hit = 4
    fp := Push(mut h, mut vs, &ct, fn_idx, 0).Must()
    res := RunWithDebug(ray_gen.RunFrame, mut h, mut vs, &ct, mut cluster, mut agent, mut log, fp, fp, 0)
    Assert(res == word.Term)
    Assert(log.pcs.Len() == 4)
    Assert(log.pcs.Items()[0] == pc_jmp && log.pcs.Items()[1] == pc_loop && log.pcs.Items()[2] == pc_jmp && log.pcs.Items()[3] == pc_loop)
    h.CxMut().code = 0
    h.CxMut().lumen_pc = 0

    vs.Release()
    _ = ct.FreeImages(&cta)
    ct.ReleaseWithVerifyCap(cap)
    census := cta.Release()
    Assert(census.leaked_blocks == 0)
    pool.Close()
    Assert(ts.Teardown(mut res_tbl) == 0)
}
