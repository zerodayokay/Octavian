// Why: Tests Ray interrupt polling on `Run` entry and `Loop` back-edges, collection requests, soft deadlines, and crash-record updates.
// What: Five `test` blocks covering mid-loop `TERM`, entry `TERM`, non-poked GC loops, `PollSlow` interrupt handlers, and crash-record slots.
// How: Runs call-free loop bytecode under custom `InterruptHooks` and `AgentPoke` bits to verify poll cadence and exception delivery.

import oct_base.sync
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.roots
import oct_heap.stack
import oct_heap.trace
import oct_heap.trusted
import oct_heap.word
import oct_platform.fault
import oct_platform.vm
import ray_gen
import rt
import runtime
import std.fs
import tuning

// The interrupt bits the tests raise (`oct_exec.agents` constants, above this module).
const TermBit: u32 = 1 << 0
const SoftBit: u32 = 1 << 5
const YieldBit: u32 = 1 << 7

// The spinner's layout: head: Nop; Loop head; Return r1. Its one-byte loop body spends one unit.
const SpinLoop: u32 = 1
const SpinWeight: i32 = 1

// The pending word a frame loop leaves when it saw ray_gen's arms leave at the Loop for a poll (the Fallback word with
// the Loop's offset): what TermMidLoop records, read after Run returned.
const SawLoopExit: i32 = 77

// A frame loop that raises TERM on its own agent, as another task's poke would land, after Run's entry poll and
// before ray_gen's arms run the frame: so only the Loop's poll can see it (a call-free `while(true){}`).
TermMidLoop(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, consts: []u8, code: []u8, pc: u32, thrown: mut u32): word.Value {
    var s := sync.EngineSync.New()
    _ = h.AgentPoke().RaiseForTest(mut s, TermBit)
    res := ray_gen.RunFrame(h, vs, fp, consts, code, pc, thrown)
    if rt.IsFallback(res) && *thrown == SpinLoop {
        h.CxMut().pending = word.BoxInt32(SawLoopExit)
    }
    return res
}

// The spinner: head: Nop; Loop head; Return r1 (never reached).
Spinner(a: &Arena): lumen.LumenError!lumen.CodeBuilder from a {
    var cb := Fn(a, 1)
    head := try cb.NewLabel()
    slot := try cb.AllocSlot(sem.SlotKind.Loop)
    var no_ops: [0]lumen.Operand = []
    try cb.BindLabel(head)
    _ = try cb.Emit(ops.Op.Nop, &no_ops)
    _ = try cb.EmitLoop(head, slot)
    _ = try cb.Emit(ops.Op.Return, &[lumen.OpReg(1)])
    return cb
}

// Function `idx`'s budget in the agent's table.
// A stand-in interrupt handler that ends the job, as HandleAtPoll does on TERM.
TermHandler(ctx: uint, views: trusted.Agent): word.Value {
    _ = ctx
    _ = views
    return word.Term
}

// A stand-in for HandleAtPoll's SOFT row: takes the bits and throws the soft deadline's RangeError
// when SOFT was among them.
SoftHandler(ctx: uint, views: trusted.Agent): word.Value {
    _ = ctx
    var a := views
    var s := sync.EngineSync.New()
    if (a.Take(mut s) & SoftBit) == 0 {
        return word.Undefined
    }
    var h := roots.Heap.Of(mut a)
    return runtime.ThrowRangeError(mut h, "soft deadline passed")
}

test "Ray's Loop poll: a call-free infinite loop ends with TERM raised while it runs, at the frame loop's exit (RY4)" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 31, 1024 * 1024)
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
    {
        budgets := trusted.TierBudgetTable.New(pk_c, 16, 16).Must()
        defer budgets.Release()
        Assert(budgets.Install(c.CxMut()))

        var sp := Spinner(&a).Must()
        spinner := Publish(mut ct, &cap, &cta, &a, mut sp).Must()

        var h := roots.Heap.WithBudget(c.CxMut(), pk_c, &budgets).Must()
        before := SaveOf(h.Cx())
        fp := Push(mut h, mut vs, &ct, spinner, 0).Must()
        Assert(RunWith(TermMidLoop, mut h, mut vs, &ct, fp, fp, 0) == word.Term)
        // The arms left at the Loop for the poll, then Step's entry poll at the header raised TERM; every frame popped.
        Assert(h.Cx().pending == word.BoxInt32(SawLoopExit))
        Assert(Same(h.Cx(), before))
        // The budget: the entry spent 1 from the fresh 0, the default hook refilled it, and the one back-edge
        // spent the Loop's weight.
        Assert(h.BudgetSlot(spinner).Load().budget == tuning.BudgetRefill - SpinWeight)

        Assert(budgets.Uninstall(c.CxMut()))
    }
    vs.Release()
    _ = ct.FreeImages(&cta)
    ct.ReleaseWithVerifyCap(cap)
    census := cta.Release()
    Assert(census.leaked_blocks == 0)
    pool.Close()
    Assert(ts.Teardown(mut res_tbl) == 0)
}

test "Run's entry poll: a pending TERM ends the run before any step, and other bits go on" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 31, 1024 * 1024)
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    var cta := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    (table, cap) := trusted.CodeTable.NewWithVerifyCap(16, 16).Must()
    var ct := table
    {
        var vs := stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes).Must()
        defer vs.Release()

        // LdInt r1, 5; Return r1.
        var fv := Fn(&a, 1)
        _ = fv.Emit(ops.Op.LdInt, &[lumen.OpReg(1), lumen.OpImm(5)]).Must()
        _ = fv.Emit(ops.Op.Return, &[lumen.OpReg(1)]).Must()
        five := Publish(mut ct, &cap, &cta, &a, mut fv).Must()

        // A pending bit other than TERM, with no handler installed, stays pending and the run goes on (the agent loop's
        // own poll takes it).
        var blk := trusted.AgentBlock.NewUnpublished().Must()
        var c := blk.Split()
        pk_c := c.AgentPoke()
        Assert(runtime.StartAgentLimits(c.CxMut(), pk_c, &vs))
        var s := sync.EngineSync.New()
        _ = pk_c.RaiseForTest(mut s, YieldBit)
        var h := roots.Heap.Of(mut c)
        before := SaveOf(h.Cx())
        fp := Push(mut h, mut vs, &ct, five, 0).Must()
        Assert(Run(mut h, mut vs, &ct, fp, 0) == word.BoxInt32(5))
        Assert(h.AgentPoke().Has(YieldBit) && Same(h.Cx(), before))

        // TERM pending at Run's entry: the run ends with TERM and the frame is popped.
        _ = h.AgentPoke().RaiseForTest(mut s, TermBit)
        fp2 := Push(mut h, mut vs, &ct, five, 0).Must()
        Assert(Run(mut h, mut vs, &ct, fp2, 0) == word.Term)
        Assert(Same(h.Cx(), before) && !h.AgentPoke().Pending())

        _ = blk.Free()
    }
    _ = ct.FreeImages(&cta)
    ct.ReleaseWithVerifyCap(cap)
    census := cta.Release()
    Assert(census.leaked_blocks == 0)
    pool.Close()
    Assert(ts.Teardown(mut res_tbl) == 0)
}

test "Ray's Loop returns to the frame loop for a collection request without a poke" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var cb := Fn(&a, 1)
    head := cb.NewLabel().Must()
    done := cb.NewLabel().Must()
    slot := cb.AllocSlot(sem.SlotKind.Loop).Must()
    _ = cb.Emit(ops.Op.LdTrue, &[lumen.OpReg(1)]).Must()
    cb.BindLabel(head).Must()
    _ = cb.EmitCondJump(ops.Op.JmpFalse, 1, done).Must()
    _ = cb.Emit(ops.Op.LdFalse, &[lumen.OpReg(1)]).Must()
    loop_index := cb.EmitLoop(head, slot).Must()
    cb.BindLabel(done).Must()
    _ = cb.Emit(ops.Op.Return, &[lumen.OpReg(1)]).Must()
    fn_image := cb.Build().Must()
    code := fn_image.code.Items()
    var loop_pc: u32 = 0
    for _ in 0..loop_index {
        loop_pc += lumen.DecodeInstruction(code, loop_pc).Must().len
    }

    var block := trusted.AgentBlock.NewUnpublished().Must()
    var agent := block.Split()
    var h := roots.Heap.Of(mut agent)
    var vs := stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes).Must()
    defer vs.Release()
    fp := h.Cx().vm_sp
    h.CxMut().collect_due = 1
    var thrown: u32 = 0
    var consts: [0]u8 = []
    Assert(!h.AgentPoke().Pending())
    Assert(ray_gen.RunFrame(mut h, mut vs, fp, &consts, code, 0, mut thrown) == rt.Fallback)
    Assert(thrown == loop_pc && h.Cx().lumen_pc == loop_pc && h.Cx().collect_due == 1)
    // RunIn clears the request at the safepoint, then runs from the verified loop header.
    h.CxMut().collect_due = 0
    header := runtime.RayRt.JumpTarget(code, loop_pc, 0).Must()
    Assert(ray_gen.RunFrame(mut h, mut vs, fp, &consts, code, header, mut thrown) == word.False)
    _ = block.Free()
}

test "the poll's slow side: the handler's TERM ends the job, its EXC (SOFT's RangeError) is thrown at the poll" {
    var blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = blk.Free()
    }
    var c := blk.Split()
    var h := roots.Heap.Of(mut c)
    term := trusted.InterruptHooks(ctx: 0, handle: some(TermHandler))
    soft := trusted.InterruptHooks(ctx: 0, handle: some(SoftHandler))
    var s := sync.EngineSync.New()

    // Nothing for SOFT to throw: the handler takes no SOFT and Ray goes on.
    Assert(rt.PollSlow(mut h, &soft, 1, 4) == word.Undefined)
    // SOFT taken by the handler: EXC with the RangeError pending, for Step to raise at the poll's pc, where a
    // `catch` around the loop catches it (catchable soft deadline).
    _ = h.AgentPoke().RaiseForTest(mut s, SoftBit)
    Assert(rt.PollSlow(mut h, &soft, 1, 4) == word.Exc)
    Assert(runtime.PlaceholderKind(h.Cx().pending).Must() == runtime.ErrorKind.RangeError)
    Assert(!h.AgentPoke().Pending())
    // The handler's TERM ends the job.
    Assert(rt.PollSlow(mut h, &term, 1, 4) == word.Term)
    // Without a handler, a lower-priority bit remains pending until the agent loop handles it.
    _ = h.AgentPoke().RaiseForTest(mut s, YieldBit)
    Assert(rt.PollSlow(mut h, &trusted.NoInterruptHooks, 1, 4) == word.Undefined)
    Assert(h.AgentPoke().Has(YieldBit))
    // TERM takes the poke word and drops lower-priority bits. The prior EXC's pending value is unchanged.
    _ = h.AgentPoke().RaiseForTest(mut s, TermBit)
    Assert(rt.PollSlow(mut h, &trusted.NoInterruptHooks, 1, 4) == word.Term && !h.AgentPoke().Pending())
    Assert(runtime.PlaceholderKind(h.Cx().pending).Must() == runtime.ErrorKind.RangeError)
    Assert(c.Tail().Terminated() && c.NativeLimit() == c.Cx().stack_limit)
}

test "a poll writes the agent's crash-record slot: the function and the bytecode offset (18 8, TL6; R2 #11)" (sys: &System) {
    (file: f, path: path) := fs.CreateTemp(sys.arena, sys.io, "", "oct_ray_poll_") else {
        Assert(false)
        return
    }
    f.Close(sys.io) else {
        f.Abandon()
        Assert(false)
        return
    }
    defer fs.Remove(sys.io, path) else {}
    Assert(fault.OpenCrashRecord(path, trace.CrashRecordTotalBytes))
    trace.InitCrashRecordHeader()
    var blk := trusted.AgentBlock.NewUnpublished().Must()
    var c := blk.Split()
    c.CxMut().agent_id = 5
    var h := roots.Heap.Of(mut c)
    Assert(rt.PollSlow(mut h, &trusted.NoInterruptHooks, 12, 44) == word.Undefined)
    _ = blk.Free()
    bytes := fs.ReadBytes(sys.arena, sys.io, path) else {
        _ = fault.CloseCrashRecord()
        Assert(false)
        return
    }
    Assert(fault.CloseCrashRecord())
    slot := trace.ReadAgentSlot(bytes, 5).Must()
    Assert(slot.running && slot.agent_id == 5 && slot.func_index == 12 && slot.pc == 44 && slot.last_poll_ns > 0)
}
