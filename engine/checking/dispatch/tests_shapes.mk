// Why: all Ray dispatch shapes must compute identical results, registers, and abrupt-exit PCs.
// What: tests verifying parity across DispatchS, DispatchT4, DispatchT4p, and DispatchT6 plus pre-decoded operand bounds and thrown PCs.
// How: executes shared Lumen fixtures through ShapeLoop for every shape id and compares outcome values and registers.

import oct_exec.ray
import oct_exec.ray_gen
import oct_exec.rt
import oct_exec.runtime
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.tuning
import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_platform.vm

// The ids of every dispatch shape (oct_front.tuning).
const ShapeIds: [4]int = [tuning.DispatchS, tuning.DispatchT4, tuning.DispatchT4p, tuning.DispatchT6]

// True iff `x` and `y` are the same outcome: result and every compared register.
SameOutcome(x: &Outcome, y: &Outcome): bool {
    if x.res != y.res {
        return false
    }
    for r in 0..Regs {
        if x.regs[r] != y.regs[r] {
            return false
        }
    }
    return true
}

test "L1-59: every dispatch shape runs the fixtures as ray_gen's RunFrame does" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 33, 1024 * 1024)
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    var cta := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    (table, cap) := trusted.CodeTable.NewWithVerifyCap(8, 8).Must()
    var ct := table
    fx := MakeFixtures(mut ct, &cap, &cta, &a).Must()
    fns: [4]u32 = [fx.moves, fx.add, fx.jump, fx.wide_jump]
    want: [4]word.Value = [word.Box(1.25), word.BoxInt32(42), word.BoxInt32(2), word.BoxInt32(2)]

    var vs := stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes).Must()
    var c_blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = c_blk.Free()
    }
    var c := c_blk.Split()
    pk_c := c.AgentPoke()
    Assert(runtime.StartAgentLimits(c.CxMut(), pk_c, &vs))
    var h := roots.Heap.Of(mut c)

    // The default shape is ray_gen's own loop; another id has none.
    Assert(ShapeLoop(4).IsNone() && ShapeLoop(-1).IsNone())
    for id in ShapeIds {
        run := ShapeLoop(id).Must()
        for k in 0..fns.Len() {
            base := RunIn(ray_gen.RunFrame, mut h, mut vs, &ct, fns[k]).Must()
            got := RunIn(run, mut h, mut vs, &ct, fns[k]).Must()
            Assert(base.res == want[k])
            Assert(SameOutcome(&got, &base))
            // Run gives back an empty stack and depth whatever the shape (RY5).
            Assert(h.Cx().vm_sp == 0 && h.Cx().js_depth == 0)
        }
    }

    vs.Release()
    _ = ct.FreeImages(&cta)
    ct.ReleaseWithVerifyCap(cap)
    _ = cta.Release()
    pool.Close()
    Assert(ts.Teardown(mut res_tbl) == 0)
}

test "L1-59: a pre-decoded operand byte past the code's end reads as 0, and T4p refuses an fp its packing cannot hold" {
    var vs := stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes).Must()
    var c_blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = c_blk.Free()
    }
    var c := c_blk.Split()
    pk_c := c.AgentPoke()
    Assert(runtime.StartAgentLimits(c.CxMut(), pk_c, &vs))
    var h := roots.Heap.Of(mut c)
    var consts: [0]u8 = []
    // LdInt r1, 5; Return r1, and nothing after: dispatching Return at pc 3, T6 pre-reads pc 5, past the slice.
    code: [5]u8 = [ops.OpCode(ops.Op.LdInt), 1, 5, ops.OpCode(ops.Op.Return), 1]
    for id in ShapeIds {
        Assert(RunCode(ShapeLoop(id).Must(), mut h, mut vs, consts[..], code[..]) == word.BoxInt32(5))
    }
    // T4p packs fp into 32 bits: a larger one is the Fallback word before any read (never a truncated fp).
    t4p := ShapeLoop(tuning.DispatchT4p).Must()
    var thrown: u32 = Untouched
    Assert(t4p(mut h, mut vs, u64(1) << 32, consts[..], code[..], 0, mut thrown) == rt.Fallback)
    Assert(thrown == 0)
    vs.Release()
}

// A value no frame loop writes to `thrown`: no fixture's code is this long.
const Untouched: u32 = 0xFFFF_FFFF

// Runs function `idx` from pc 0 by calling frame loop `run` directly, with `thrown` preset to Untouched, in a pushed
// frame popped after; its result and what the loop left in `thrown`.
RunDirect(run: ray.FrameLoop, h: mut roots.Heap, vs: mut stack.VmStack, ct: &trusted.CodeTable, idx: u32): (res: word.Value, thrown: u32) {
    // Callers pass an index MakeFixtures published and verified ('s tests).
    // INVARIANT TEST-RUNDIRECT: a published fixture has a code-table entry.
    e := ct.GetFunction(idx).Must()
    // INVARIANT TEST-RUNDIRECT: a published fixture has a verified image.
    img := ct.States().Verified(idx).Must()
    bytes := img.Bytes()
    fp := h.Cx().vm_sp
    f := runtime.CallFrame(
        fn_index: idx,
        arity: e.Arity(),
        regs: e.Regs(),
        argc: 0,
        return_state: 0,
        callee: word.Undefined,
        new_target: word.Undefined,
        this: word.Undefined,
        realm: 0,
    )
    // INVARIANT TEST-RUNDIRECT: a fixture's frame of at most five registers fits the tests' fresh VmStack.
    Assert(runtime.PushFrame(h, vs, &f) == word.Undefined)
    runtime.Prologue(vs, fp, e.Arity(), e.Regs(), 0)
    h.CxMut().code = img.Ref().Addr() +% Cast[uint](lumen.ImageCodeOffset)
    var thrown: u32 = Untouched
    res := run(h, vs, fp, runtime.RayRt.Consts(bytes), bytes[lumen.ImageCodeOffset..], 0, mut thrown)
    _ = runtime.PopFrame(h.CxMut(), &*vs, fp)
    return (res: res, thrown: thrown)
}

test "L1-68: every dispatch shape writes the abrupt exit's pc to thrown, and leaves it untouched on a return" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 33, 1024 * 1024)
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    var cta := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    (table, cap) := trusted.CodeTable.NewWithVerifyCap(8, 8).Must()
    var ct := table
    fx := MakeFixtures(mut ct, &cap, &cta, &a).Must()
    Assert(ct.States().Verified(fx.self_catch).Must().Bytes()[lumen.ImageCodeOffset + Cast[int](SelfThrowPc)] == ops.OpCode(ops.Op.Throw))

    var vs := stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes).Must()
    var c_blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = c_blk.Free()
    }
    var c := c_blk.Split()
    pk_c := c.AgentPoke()
    Assert(runtime.StartAgentLimits(c.CxMut(), pk_c, &vs))
    var h := roots.Heap.Of(mut c)
    for id in ShapeIds {
        run := ShapeLoop(id).Must()
        // The Throw's case leaves the loop with EXC and hands its own offset over.
        h.CxMut().pending = word.Undefined
        t := RunDirect(run, mut h, mut vs, &ct, fx.self_catch)
        Assert(t.res == word.Exc && t.thrown == SelfThrowPc && h.Cx().pending == word.BoxInt32(SelfThrown))
        // A frame that returns writes nothing.
        m := RunDirect(run, mut h, mut vs, &ct, fx.moves)
        Assert(m.res == word.Box(1.25) && m.thrown == Untouched)
        Assert(h.Cx().vm_sp == 0 && h.Cx().js_depth == 0)
    }

    vs.Release()
    _ = ct.FreeImages(&cta)
    ct.ReleaseWithVerifyCap(cap)
    _ = cta.Release()
    pool.Close()
    Assert(ts.Teardown(mut res_tbl) == 0)
}
