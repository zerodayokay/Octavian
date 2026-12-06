// Why: The full Helios O1 and O2 stepped compilation pipelines must be budget-invariant, preserve interpreter outcomes, fail cleanly on resource limits, and catch malformed IR or post-alloc verifier violations.
// What: `PipeTestCallees`, `PipeTestLowering`, `PipeBuildArithBranch`, `PipeBuildLoopCall`, `PipeBuildSwitch`, `PipeBuildNestedLoop`, `PipeBuildFixture`, and 6 `test` blocks covering O1/O2 pipeline parity, limit errors, `VerifyRel`, bytecode builds, and regressions.
// How: Runs `HeliosO1Run`/`HeliosO2Run` and `HeliosO1BuildPipeline`/`HeliosO2BuildPipeline` at budget 1 vs unbounded, checks `LoopSameOutcomes`, exhausts budgets to verify `CompileErrorKind.Limit`, and injects verifier faults.

import helios_ir
import layout
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.word

// Simple inline callee table for pipeline build tests (1 callee at index 1).
view struct PipeTestCallees {
    rec: &lumen.CodeRecord
    profs: []SiteProfile
}

impl InlineCallees for PipeTestCallees {
    Callee(&self, fn_index: u32): ?InlineCallee from self {
        if fn_index != 1 {
            return none
        }
        return some(InlineCallee(input: CompileInput(rec: self.rec, profiles: self.profs), has_feedback: true, rest: false, no_debug: BuildNoCell, closure_shape: NoFunctionShape))
    }
}

// Spectrum-like test lowering handling `LdInt`, `Add`, `AddImm`, `Return`, and generic calls.
struct PipeTestLowering {
    unused: u8
}

impl BuildLowering for PipeTestLowering {
    Lower[V: ValidityCells](mut self, b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr): layout.CompileError!helios_ir.NodeId {
        blk := b.Block()
        match ins.op {
            ops.Op.LdInt {
                c := try g.AddImm(blk, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.BoxInt32(Trunc[i32](ins.operands[1].val)), helios_ir.NoInputs)
                try b.SetReg(int(ins.operands[0].val), c)
                return helios_ir.NoNode
            }
            ops.Op.AddImm {
                v := try b.Reg(int(ins.operands[1].val))
                sg := SpecGuard(helios_ir.CheckKind.Int32, helios_ir.Op.CheckTag, v, u64(u8(helios_ir.TagKind.Int32)))
                rg := try b.Speculate(g, cells, &sg)
                if rg.outcome == SpecOutcome.Generic {
                    return try BldLowerGeneric(b, g, ins)
                }
                ux := try g.Add(b.Block(), helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [v][..])
                k := try g.AddImm(b.Block(), helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, Trunc[u64](ins.operands[2].val) & 0xFFFF_FFFF, helios_ir.NoInputs)
                sa := Speculation(kind: helios_ir.CheckKind.NoOverflow, op: helios_ir.Op.Int32AddChecked, ins: [ux, k], nins: 2, imm: 0, cell: Assumption(cluster: false, cell: BuildNoCell))
                ra := try b.Speculate(g, cells, &sa)
                if ra.outcome != SpecOutcome.Guarded {
                    return try BldLowerGeneric(b, g, ins)
                }
                boxed := try g.Add(b.Block(), helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [ra.node][..])
                try b.SetReg(int(ins.operands[0].val), boxed)
                return helios_ir.NoNode
            }
            _ {
                return try BldLowerGeneric(b, g, ins)
            }
        }
    }
}

// Builds a graph with arithmetic, branch diamond, phi, and guarded overflow check.
PipeBuildArithBranch(a: &Arena): layout.CompileError!helios_ir.Graph from a {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    b3 := try g.AddBlock()

    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    argc := try g.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 1, helios_ir.NoInputs)
    nt := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    th := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
    arg0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    fs0 := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p0, argc, nt, th, arg0][..])
    chk := try g.AddImm(b0, helios_ir.Op.CheckTag, helios_ir.Rep.None, u64(u8(helios_ir.TagKind.Int32)), [arg0][..])
    try g.SetCheckKind(chk, helios_ir.CheckKind.Int32)
    try g.SetFrameState(chk, fs0)
    x := try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [arg0][..])
    c1 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    add_chk := try g.Add(b0, helios_ir.Op.Int32AddChecked, helios_ir.Rep.Int32, [x, c1][..])
    try g.SetCheckKind(add_chk, helios_ir.CheckKind.NoOverflow)
    try g.SetFrameState(add_chk, fs0)
    c0 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    cond := try g.Add(b0, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [c0, x][..])
    _ = try g.SetBranch(b0, cond, b1, b2)

    m1 := try g.Add(b1, helios_ir.Op.Int32Mul, helios_ir.Rep.Int32, [add_chk, c1][..])
    _ = try g.SetJump(b1, b3)

    c10 := try g.AddImm(b2, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 10, helios_ir.NoInputs)
    a2 := try g.Add(b2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [add_chk, c10][..])
    _ = try g.SetJump(b2, b3)

    phi := try g.AddPhi(b3, helios_ir.Rep.Int32)
    try g.SetInput(phi, 0, m1)
    try g.SetInput(phi, 1, a2)
    res := try g.Add(b3, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [phi][..])
    _ = try g.SetReturn(b3, res)
    return g
}

// Builds a graph with a counted loop, bounds check, cage load, runtime call, and poll.
PipeBuildLoopCall(a: &Arena): layout.CompileError!helios_ir.Graph from a {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    b3 := try g.AddBlock()

    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    argc := try g.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 1, helios_ir.NoInputs)
    nt := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    th := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
    arg0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    c0 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    fs0 := try g.InternFrameState(0, 4, helios_ir.NoFrameState, helios_ir.NoReg, [p0, argc, nt, th, arg0][..])
    chk := try g.AddImm(b0, helios_ir.Op.CheckTag, helios_ir.Rep.None, u64(u8(helios_ir.TagKind.Int32)), [arg0][..])
    try g.SetCheckKind(chk, helios_ir.CheckKind.Int32)
    try g.SetFrameState(chk, fs0)
    lim := try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [arg0][..])
    c1 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    clim := try g.AddImm(b0, helios_ir.Op.ConstUint32, helios_ir.Rep.Uint32, 8, helios_ir.NoInputs)
    cidx := try g.AddImm(b0, helios_ir.Op.ConstIndex32, helios_ir.Rep.Index32, 4, helios_ir.NoInputs)
    cb_lim := try g.Add(b0, helios_ir.Op.CheckBounds, helios_ir.Rep.None, [lim, clim][..])
    try g.SetCheckKind(cb_lim, helios_ir.CheckKind.Bounds)
    try g.SetFrameState(cb_lim, fs0)
    _ = try g.SetJump(b0, b1)

    iv := try g.AddPhi(b1, helios_ir.Rep.Int32)
    acc := try g.AddPhi(b1, helios_ir.Rep.Int32)
    poll := try g.Add(b1, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
    try g.SetFrameState(poll, fs0)
    cond := try g.Add(b1, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [iv, lim][..])
    _ = try g.SetBranch(b1, cond, b2, b3)

    cb := try g.Add(b2, helios_ir.Op.CheckBounds, helios_ir.Rep.None, [iv, clim][..])
    try g.SetCheckKind(cb, helios_ir.CheckKind.Bounds)
    try g.SetFrameState(cb, fs0)
    ld := try g.AddImm(b2, helios_ir.Op.LoadElement, helios_ir.Rep.Int32, 0, [cidx, iv][..])
    _ = try g.AddImm(b2, helios_ir.Op.CallRuntime, helios_ir.Rep.Tagged, 1, [arg0][..])
    next_acc := try g.Add(b2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [acc, ld][..])
    next_iv := try g.Add(b2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [iv, c1][..])
    _ = try g.SetJump(b2, b1)

    try g.SetInput(iv, 0, c0)
    try g.SetInput(iv, 1, next_iv)
    try g.SetInput(acc, 0, c0)
    try g.SetInput(acc, 1, next_acc)

    res := try g.Add(b3, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [acc][..])
    _ = try g.SetReturn(b3, res)
    return g
}

// Builds a graph with a multi-way switch and default arm.
PipeBuildSwitch(a: &Arena): layout.CompileError!helios_ir.Graph from a {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    b3 := try g.AddBlock()
    b4 := try g.AddBlock()
    b5 := try g.AddBlock()

    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    argc := try g.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 1, helios_ir.NoInputs)
    nt := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    th := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
    arg0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    fs0 := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p0, argc, nt, th, arg0][..])
    chk := try g.AddImm(b0, helios_ir.Op.CheckTag, helios_ir.Rep.None, u64(u8(helios_ir.TagKind.Int32)), [arg0][..])
    try g.SetCheckKind(chk, helios_ir.CheckKind.Int32)
    try g.SetFrameState(chk, fs0)
    x := try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [arg0][..])
    cases := [u32(0), u32(1), u32(2)]
    targets := [b1, b2, b3]
    _ = try g.SetSwitch(b0, x, cases[..], targets[..], b4)

    v1 := try g.AddImm(b1, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 100, helios_ir.NoInputs)
    _ = try g.SetJump(b1, b5)
    v2 := try g.AddImm(b2, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 200, helios_ir.NoInputs)
    _ = try g.SetJump(b2, b5)
    v3 := try g.AddImm(b3, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 300, helios_ir.NoInputs)
    _ = try g.SetJump(b3, b5)
    v4 := try g.Add(b4, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [x, x][..])
    _ = try g.SetJump(b4, b5)

    phi := try g.AddPhi(b5, helios_ir.Rep.Int32)
    try g.SetInput(phi, 0, v1)
    try g.SetInput(phi, 1, v2)
    try g.SetInput(phi, 2, v3)
    try g.SetInput(phi, 3, v4)
    res := try g.Add(b5, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [phi][..])
    _ = try g.SetReturn(b5, res)
    return g
}

// Builds a placed two-level nested loop graph (no floating nodes, valid for both O1 and O2).
PipeBuildNestedLoop(a: &Arena): layout.CompileError!helios_ir.Graph from a {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    b3 := try g.AddBlock()
    b4 := try g.AddBlock()
    b5 := try g.AddBlock()

    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    n := try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p][..])
    c0 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    c1 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    _ = try g.SetJump(b0, b1)

    i := try g.AddPhi(b1, helios_ir.Rep.Int32)
    acc := try g.AddPhi(b1, helios_ir.Rep.Int32)
    lt1 := try g.Add(b1, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [i, n][..])
    _ = try g.SetBranch(b1, lt1, b2, b5)

    j := try g.AddPhi(b2, helios_ir.Rep.Int32)
    jacc := try g.AddPhi(b2, helios_ir.Rep.Int32)
    lt2 := try g.Add(b2, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [j, n][..])
    _ = try g.SetBranch(b2, lt2, b3, b4)

    next_jacc := try g.Add(b3, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [jacc, j][..])
    next_j := try g.Add(b3, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [j, c1][..])
    _ = try g.SetJump(b3, b2)

    next_i := try g.Add(b4, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [i, c1][..])
    _ = try g.SetJump(b4, b1)

    try g.SetInput(i, 0, c0)
    try g.SetInput(i, 1, next_i)
    try g.SetInput(acc, 0, c0)
    try g.SetInput(acc, 1, jacc)
    try g.SetInput(j, 0, c0)
    try g.SetInput(j, 1, next_j)
    try g.SetInput(jacc, 0, acc)
    try g.SetInput(jacc, 1, next_jacc)

    res := try g.Add(b5, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [acc][..])
    _ = try g.SetReturn(b5, res)
    return g
}

PipeBuildFixture(a: &Arena, kind: int): layout.CompileError!helios_ir.Graph from a {
    return match kind {
        0 { try PipeBuildArithBranch(a) }
        1 { try PipeBuildLoopCall(a) }
        2 { try PipeBuildSwitch(a) }
        _ { try PipeBuildNestedLoop(a) }
    }
}

test "Pipeline O1/O2: budget=1 stepped execution matches unstepped PrintGraph and allocation parity" (sys: &System) {
    a := sys.arena
    empty := ReprLedger.Empty()
    for kind in 0..4 {
        for abi in [helios_ir.Abi.Win64, helios_ir.Abi.SysV] {
            // O1 parity
            var g1_full := try PipeBuildFixture(a, kind)
            var g1_step := try PipeBuildFixture(a, kind)
            p1_full := try HeliosO1Run(a, mut g1_full, abi, PipelineLimits.O1(), &empty, 1 << 30)
            p1_step := try HeliosO1Run(a, mut g1_step, abi, PipelineLimits.O1(), &empty, 1)
            Assert(p1_full.IsDone() && p1_step.IsDone())
            Assert(p1_full.Work() == p1_step.Work())
            Assert((try PrintGraph(a, &g1_full)) == (try PrintGraph(a, &g1_step)))
            Assert(LsraSameAlloc(try p1_full.Func(), try p1_full.Alloc(), try p1_step.Alloc()))

            // O2 parity
            var g2_full := try PipeBuildFixture(a, kind)
            var g2_step := try PipeBuildFixture(a, kind)
            p2_full := try HeliosO2Run(a, mut g2_full, abi, PipelineLimits.O2(), &empty, 1 << 30)
            p2_step := try HeliosO2Run(a, mut g2_step, abi, PipelineLimits.O2(), &empty, 1)
            Assert(p2_full.IsDone() && p2_step.IsDone())
            Assert(p2_full.Work() == p2_step.Work())
            Assert((try PrintGraph(a, &g2_full)) == (try PrintGraph(a, &g2_step)))
            Assert(LsraSameAlloc(try p2_full.Func(), try p2_full.Alloc(), try p2_step.Alloc()))
        }
    }

    // LoopBuildNest (O2 skeleton form with detached pure node) parity on O2
    var n2_full := helios_ir.Graph.New(a)
    var n2_step := helios_ir.Graph.New(a)
    _ = try LoopBuildNest(mut n2_full)
    _ = try LoopBuildNest(mut n2_step)
    pn2_f := try HeliosO2Run(a, mut n2_full, helios_ir.Abi.Win64, PipelineLimits.O2(), &empty, 1 << 30)
    pn2_s := try HeliosO2Run(a, mut n2_step, helios_ir.Abi.Win64, PipelineLimits.O2(), &empty, 1)
    Assert(pn2_f.Work() == pn2_s.Work())
    Assert((try PrintGraph(a, &n2_full)) == (try PrintGraph(a, &n2_step)))
    Assert(LsraSameAlloc(try pn2_f.Func(), try pn2_f.Alloc(), try pn2_s.Alloc()))
}

test "Pipeline O1/O2: LoopSameOutcomes interpreter equivalence across loops, guards, branches, switches, and calls" (sys: &System) {
    a := sys.arena
    empty := ReprLedger.Empty()
    for kind in 0..4 {
        orig := try PipeBuildFixture(a, kind)
        var g_o1 := try PipeBuildFixture(a, kind)
        var g_o2 := try PipeBuildFixture(a, kind)
        p1 := try HeliosO1Run(a, mut g_o1, helios_ir.Abi.Win64, PipelineLimits.O1(), &empty, DefaultStepBudget)
        p2 := try HeliosO2Run(a, mut g_o2, helios_ir.Abi.Win64, PipelineLimits.O2(), &empty, DefaultStepBudget)
        Assert(p1.IsDone() && p2.IsDone())
        Assert(try LoopSameOutcomes(a, &orig, &g_o1))
        Assert(try LoopSameOutcomes(a, &orig, &g_o2))
    }

    // Nested and peelable O2-skeleton loop fixtures from loop_shape / lopt test suite.
    var nest_orig := helios_ir.Graph.New(a)
    var nest_o2 := helios_ir.Graph.New(a)
    _ = try LoopBuildNest(mut nest_orig)
    _ = try LoopBuildNest(mut nest_o2)
    _ = try HeliosO2Run(a, mut nest_o2, helios_ir.Abi.Win64, PipelineLimits.O2(), &empty, 1)
    Assert(try LoopSameOutcomes(a, &nest_orig, &nest_o2))

    var peel_orig := helios_ir.Graph.New(a)
    var peel_o2 := helios_ir.Graph.New(a)
    _ = try LoopBuildPeel(mut peel_orig)
    _ = try LoopBuildPeel(mut peel_o2)
    _ = try HeliosO2Run(a, mut peel_o2, helios_ir.Abi.SysV, PipelineLimits.O2(), &empty, DefaultStepBudget)
    Assert(try LoopSameOutcomes(a, &peel_orig, &peel_o2))
}

test "Pipeline O1/O2: budget exhaustion fails cleanly with CompileError.Limit and latches errors (G1)" (sys: &System) {
    a := sys.arena
    empty := ReprLedger.Empty()
    // Measure exact unit counts first, then check multiple tight limits below work.
    var g1_ref := try PipeBuildFixture(a, 1)
    p1_ref := try HeliosO1Run(a, mut g1_ref, helios_ir.Abi.Win64, PipelineLimits.O1(), &empty, 1)
    w1 := p1_ref.Work()
    Assert(w1 > 5)

    for cap in [0, 1, 3, w1 - 1] {
        lim := PipelineLimits(work_limit: cap, max_nodes: 20_000, bta_limit: 0)
        for budget in [1, 1 << 20] {
            var g := try PipeBuildFixture(a, 1)
            var p := try HeliosO1Pipeline.New(a, helios_ir.Abi.Win64, lim, &empty)
            match RunStepped(mut p, mut g, budget) {
                ok(_) { Assert(false) }
                err(e) { Assert(e.kind == layout.CompileErrorKind.Limit) }
            }
            Assert(!p.IsDone())
            // Repeated Step after failure latches cleanly and never panics.
            match p.Step(mut g, 1) {
                ok(_) { Assert(false) }
                err(e) { Assert(e.kind == layout.CompileErrorKind.Limit) }
            }
        }
    }

    var g2_ref := try PipeBuildFixture(a, 1)
    p2_ref := try HeliosO2Run(a, mut g2_ref, helios_ir.Abi.Win64, PipelineLimits.O2(), &empty, 1)
    w2 := p2_ref.Work()
    Assert(w2 > 10)
    for cap in [0, 1, 10, w2 - 1] {
        lim := PipelineLimits(work_limit: cap, max_nodes: 100_000, bta_limit: BacktrackWorkLimit)
        for budget in [1, 1 << 20] {
            var g := try PipeBuildFixture(a, 1)
            var p := try HeliosO2Pipeline.New(a, helios_ir.Abi.Win64, lim, &empty)
            match RunStepped(mut p, mut g, budget) {
                ok(_) { Assert(false) }
                err(e) { Assert(e.kind == layout.CompileErrorKind.Limit) }
            }
            Assert(!p.IsDone())
            match p.Step(mut g, 1) {
                ok(_) { Assert(false) }
                err(e) { Assert(e.kind == layout.CompileErrorKind.Limit) }
            }
        }
    }

    // Node limit exhaustion.
    var gn := try PipeBuildFixture(a, 0)
    node_lim := PipelineLimits(work_limit: 100_000, max_nodes: 3, bta_limit: BacktrackWorkLimit)
    match HeliosO1Run(a, mut gn, helios_ir.Abi.Win64, node_lim, &empty, 1) {
        ok(_) { Assert(false) }
        err(e) { Assert(e.kind == layout.CompileErrorKind.Limit) }
    }

    // O2 BacktrackAlloc work limit exhaustion.
    var gb := try PipeBuildFixture(a, 1)
    bta_lim := PipelineLimits(work_limit: 500_000, max_nodes: 100_000, bta_limit: 1)
    match HeliosO2Run(a, mut gb, helios_ir.Abi.Win64, bta_lim, &empty, 1) {
        ok(_) { Assert(false) }
        err(e) { Assert(e.kind == layout.CompileErrorKind.Limit) }
    }
}

test "Pipeline VerifyRel: malformed graphs and post-alloc violations fail cleanly with CompileError.Verify" (sys: &System) {
    a := sys.arena
    empty := ReprLedger.Empty()

    // 1. Empty graph (0 blocks).
    var g_empty := helios_ir.Graph.New(a)
    match HeliosO1Run(a, mut g_empty, helios_ir.Abi.Win64, PipelineLimits.O1(), &empty, 1) {
        ok(_) { Assert(false) }
        err(e) { Assert(e.kind == layout.CompileErrorKind.Verify) }
    }
    var g_empty2 := helios_ir.Graph.New(a)
    match HeliosO2Run(a, mut g_empty2, helios_ir.Abi.Win64, PipelineLimits.O2(), &empty, 1) {
        ok(_) { Assert(false) }
        err(e) { Assert(e.kind == layout.CompileErrorKind.Verify) }
    }

    // 2. Block missing a terminator.
    var g_noterm := helios_ir.Graph.New(a)
    b0 := try g_noterm.AddBlock()
    _ = try g_noterm.AddImm(b0, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.Undefined, helios_ir.NoInputs)
    match HeliosO1Run(a, mut g_noterm, helios_ir.Abi.Win64, PipelineLimits.O1(), &empty, 1) {
        ok(_) { Assert(false) }
        err(e) { Assert(e.kind == layout.CompileErrorKind.Verify) }
    }

    // 3. Pure-node invariant violation: pure node with non-Pure effect payload.
    var g_j30 := try PipeBuildFixture(a, 0)
    bad_pure := g_j30.First(1)
    Assert(helios_ir.Info(g_j30.Op(bad_pure)).pure)
    try g_j30.SetEffect(bad_pure, helios_ir.Effect.Call)
    match HeliosO2Run(a, mut g_j30, helios_ir.Abi.Win64, PipelineLimits.O2(), &empty, 1) {
        ok(_) { Assert(false) }
        err(e) { Assert(e.kind == layout.CompileErrorKind.Verify) }
    }

    // 3b. O1 rejects graphs with detached floating nodes cleanly with CompileError.Verify.
    var g_float := helios_ir.Graph.New(a)
    _ = try LoopBuildNest(mut g_float)
    match HeliosO1Run(a, mut g_float, helios_ir.Abi.Win64, PipelineLimits.O1(), &empty, 1) {
        ok(_) { Assert(false) }
        err(e) { Assert(e.kind == layout.CompileErrorKind.Verify) }
    }

    // 4. VerifyRel catches out-of-frame slot in Exit recipe.
    var g_ok := try PipeBuildFixture(a, 0)
    p_ok := try HeliosO1Run(a, mut g_ok, helios_ir.Abi.Win64, PipelineLimits.O1(), &empty, DefaultStepBudget)
    var bad_f := helios_ir.MachFunc.New(a, helios_ir.Abi.Win64)
    v := try bad_f.AddVreg(helios_ir.Rep.Tagged, helios_ir.NoNode)
    _ = try bad_f.StartBlock(0)
    _ = try bad_f.AddInst(1, 0, helios_ir.InstTerminator | helios_ir.InstExit, helios_ir.RegSet.None())
    try bad_f.Use(v, helios_ir.Constraint.Any)
    try bad_f.Finish(a)
    var bad_ab := try helios_ir.MachAllocBuild.New(a, &bad_f)
    try bad_ab.SetOperandLoc(&bad_f, 0, 0, helios_ir.Location.InSlot(-10))
    bad_rec := helios_ir.Recipe.FromLocation(helios_ir.Location.InSlot(-10), helios_ir.Rep.Tagged, helios_ir.TagKind.Int32).Must()
    _ = try bad_ab.AddExit(0, 0, 1, [bad_rec][..])
    bad_al := try bad_ab.Finish(a)
    match VerifyRel(a, &g_ok, &bad_f, &bad_al) {
        ok(_) { Assert(false) }
        err(e) { Assert(e.kind == layout.CompileErrorKind.Verify) }
    }
    _ = p_ok
}

test "Pipeline bytecode build: HeliosO1BuildPipeline and HeliosO2BuildPipeline with inlining and budget=1 parity" (sys: &System) {
    a := sys.arena
    // Callee: fn(x) { return x + 1 }
    var cb_callee := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    cb_callee.SetRegisters(2, 2)
    sc := try cb_callee.AllocSlot(sem.SlotKind.Arith)
    _ = try cb_callee.Emit(ops.Op.AddImm, [lumen.OpReg(2), lumen.OpReg(1), lumen.OpImm(1), lumen.OpSlot(sc)][..])
    _ = try cb_callee.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
    rec_callee := try cb_callee.Build()
    var prof_c := [BuildEmptyProfile()]
    prof_c[0].types = sem.FbInt32

    // Caller: r2 = 17; r2 = r2 + 19; return r2 (plus unused second register to keep BuildClean shapes simple)
    var cb_caller := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 0)
    cb_caller.SetRegisters(2, 2)
    s0 := try cb_caller.AllocSlot(sem.SlotKind.Arith)
    _ = try cb_caller.Emit(ops.Op.LdInt, [lumen.OpReg(1), lumen.OpImm(17)][..])
    _ = try cb_caller.Emit(ops.Op.AddImm, [lumen.OpReg(1), lumen.OpReg(1), lumen.OpImm(19), lumen.OpSlot(s0)][..])
    _ = try cb_caller.Emit(ops.Op.Return, [lumen.OpReg(1)][..])
    rec_caller := try cb_caller.Build()
    var prof_r := [BuildEmptyProfile()]
    prof_r[0].types = sem.FbInt32

    input := CompileInput(rec: &rec_caller, profiles: prof_r[..])
    callees := PipeTestCallees(rec: &rec_callee, profs: prof_c[..])
    cells := PipelineNoCells(unused: 0)
    low := PipeTestLowering(unused: 0)

    var g1_full := helios_ir.Graph.New(a)
    var g1_step := helios_ir.Graph.New(a)
    b1_f := try HeliosO1BuildRun(a, mut g1_full, &input, low, &callees, cells, helios_ir.Abi.Win64, PipelineLimits.O1(), 0, 0, 1 << 30)
    b1_s := try HeliosO1BuildRun(a, mut g1_step, &input, low, &callees, cells, helios_ir.Abi.Win64, PipelineLimits.O1(), 0, 0, 1)
    Assert(b1_f.IsDone() && b1_s.IsDone())
    Assert(b1_f.Work() == b1_s.Work())
    Assert((try PrintGraph(a, &g1_full)) == (try PrintGraph(a, &g1_step)))
    Assert(LsraSameAlloc(try b1_f.Func(), try b1_f.Alloc(), try b1_s.Alloc()))

    var g2_full := helios_ir.Graph.New(a)
    var g2_step := helios_ir.Graph.New(a)
    lay := PipelineNoPeaLayout(unused: 0)
    b2_f := try HeliosO2BuildRun(a, mut g2_full, &input, low, &callees, cells, lay, helios_ir.Abi.Win64, PipelineLimits.O2(), 0, 0, 1 << 30)
    b2_s := try HeliosO2BuildRun(a, mut g2_step, &input, low, &callees, cells, lay, helios_ir.Abi.Win64, PipelineLimits.O2(), 0, 0, 1)
    Assert(b2_f.IsDone() && b2_s.IsDone())
    Assert(b2_f.Work() == b2_s.Work())
    Assert((try PrintGraph(a, &g2_full)) == (try PrintGraph(a, &g2_step)))
    Assert(LsraSameAlloc(try b2_f.Func(), try b2_f.Alloc(), try b2_s.Alloc()))

    // Verify constant folded result in the final IR graph.
    o1 := try LoopRunOn(a, &g1_full, word.Undefined)
    o2 := try LoopRunOn(a, &g2_full, word.Undefined)
    Assert(o1.kind == OutcomeKind.Returned && o1.value == word.BoxInt32(36))
    Assert(o2.kind == OutcomeKind.Returned && o2.value == word.BoxInt32(36))

    // Budget exhaustion on BuildPipeline.
    var g_lim := helios_ir.Graph.New(a)
    tight := PipelineLimits(work_limit: 2, max_nodes: 20_000, bta_limit: BacktrackWorkLimit)
    match HeliosO2BuildRun(a, mut g_lim, &input, low, &callees, cells, lay, helios_ir.Abi.Win64, tight, 0, 0, 1) {
        ok(_) { Assert(false) }
        err(e) { Assert(e.kind == layout.CompileErrorKind.Limit) }
    }
}

test "Pipeline regression: Refine rep-mismatch, O2 Refine stripping + parity, effect mismatch, dead-pred Verify, and O1 Index32/Argc exits" (sys: &System) {
    a := sys.arena
    empty := ReprLedger.Empty()

    // 1. Effect mismatch caught cleanly by VerifyIrBasic and HeliosO1Run (never panics).
    var g_eff := try PipeBuildFixture(a, 0)
    var eff_target: helios_ir.NodeId = helios_ir.NoNode
    for ni in 0..g_eff.NodeCount() {
        n := Trunc[u32](ni)
        if helios_ir.IsLiveNode(&g_eff, n) && g_eff.Op(n) == helios_ir.Op.Int32Add {
            eff_target = n
            break
        }
    }
    Assert(eff_target != helios_ir.NoNode)
    try g_eff.SetEffect(eff_target, helios_ir.Effect.Call)
    match VerifyIrBasic(a, &g_eff) {
        ok(_) { Assert(false) }
        err(e) { Assert(e.kind == layout.CompileErrorKind.Verify) }
    }

    // 2. Dead block still referenced as successor/predecessor caught cleanly by VerifyIrBasic.
    var g_dead := helios_ir.Graph.New(a)
    db0 := try g_dead.AddBlock()
    db1 := try g_dead.AddBlock()
    dc := try g_dead.AddImm(db0, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.BoxInt32(7), helios_ir.NoInputs)
    _ = try g_dead.SetJump(db0, db1)
    _ = try g_dead.SetReturn(db1, dc)
    try g_dead.RemoveBlock(db1)
    match VerifyIrBasic(a, &g_dead) {
        ok(_) { Assert(false) }
        err(e) { Assert(e.kind == layout.CompileErrorKind.Verify) }
    }

    // 3. Hand-constructed Op.Refine with Rep mismatch fails O2 with CompileErrorKind.Verify.
    var g_ref_bad := helios_ir.Graph.New(a)
    rb0 := try g_ref_bad.AddBlock()
    rp0 := try g_ref_bad.AddImm(rb0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    rc0 := try g_ref_bad.AddImm(rb0, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.BoxInt32(0), helios_ir.NoInputs)
    rbad := try g_ref_bad.AddImm(rb0, helios_ir.Op.Refine, helios_ir.Rep.Int32, u64(u8(helios_ir.CmpCode.Lt)), [rp0, rc0][..])
    rbd := try g_ref_bad.Add(rb0, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [rbad][..])
    _ = try g_ref_bad.SetReturn(rb0, rbd)
    match HeliosO2Run(a, mut g_ref_bad, helios_ir.Abi.Win64, PipelineLimits.O2(), &empty, 1) {
        ok(_) { Assert(false) }
        err(e) { Assert(e.kind == layout.CompileErrorKind.Verify) }
    }

    // 4. O2 loop with RangeRefine + BCE strips all Op.Refine cleanly, matches stepped/unstepped & interpreter parity.
    var g_ref_orig := try PipeBuildFixture(a, 1)
    var g_ref_step := try PipeBuildFixture(a, 1)
    var g_ref_full := try PipeBuildFixture(a, 1)
    po2_s := try HeliosO2Run(a, mut g_ref_step, helios_ir.Abi.Win64, PipelineLimits.O2(), &empty, 1)
    po2_f := try HeliosO2Run(a, mut g_ref_full, helios_ir.Abi.Win64, PipelineLimits.O2(), &empty, 1 << 30)
    Assert(po2_s.Work() == po2_f.Work())
    Assert((try PrintGraph(a, &g_ref_step)) == (try PrintGraph(a, &g_ref_full)))
    for ni in 0..g_ref_step.NodeCount() {
        n := Trunc[u32](ni)
        Assert(!helios_ir.IsLiveNode(&g_ref_step, n) || g_ref_step.Op(n) != helios_ir.Op.Refine)
    }
    Assert(try LoopSameOutcomes(a, &g_ref_orig, &g_ref_step))

    // 5. O1 PipelineAttachExits rejects non-alloc Index32 in FrameState with Unsupported (never panics).
    var g_idx := helios_ir.Graph.New(a)
    ib0 := try g_idx.AddBlock()
    icl := try g_idx.AddImm(ib0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    iargc := try g_idx.AddImm(ib0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 1, helios_ir.NoInputs)
    intg := try g_idx.AddImm(ib0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    ith := try g_idx.AddImm(ib0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
    ipidx := try g_idx.AddImm(ib0, helios_ir.Op.Param, helios_ir.Rep.Index32, helios_ir.ParamArg0, helios_ir.NoInputs)
    ic0 := try g_idx.AddImm(ib0, helios_ir.Op.Param, helios_ir.Rep.Int32, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    ic1 := try g_idx.AddImm(ib0, helios_ir.Op.ConstUint32, helios_ir.Rep.Uint32, 8, helios_ir.NoInputs)
    ifs := try g_idx.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [icl, iargc, intg, ith, ipidx][..])
    icb := try g_idx.Add(ib0, helios_ir.Op.CheckBounds, helios_ir.Rep.None, [ic0, ic1][..])
    try g_idx.SetCheckKind(icb, helios_ir.CheckKind.Bounds)
    try g_idx.SetFrameState(icb, ifs)
    irv := try g_idx.AddImm(ib0, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.Undefined, helios_ir.NoInputs)
    _ = try g_idx.SetReturn(ib0, irv)
    match HeliosO1Run(a, mut g_idx, helios_ir.Abi.Win64, PipelineLimits.O1(), &empty, 1) {
        ok(_) { Assert(false) }
        err(e) { Assert(e.kind == layout.CompileErrorKind.Unsupported) }
    }

    // 6. O1 PipelineAttachExits rejects huge ConstWord64 FsArgc (> 0x0FFF_FFFF) cleanly with Unsupported.
    var g_big_argc := helios_ir.Graph.New(a)
    ab0 := try g_big_argc.AddBlock()
    acl := try g_big_argc.AddImm(ab0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    abig := try g_big_argc.AddImm(ab0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 0x1_0000_0000, helios_ir.NoInputs)
    ant := try g_big_argc.AddImm(ab0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    ath := try g_big_argc.AddImm(ab0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
    ap0 := try g_big_argc.AddImm(ab0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    ac0 := try g_big_argc.Add(ab0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [ap0][..])
    ac1 := try g_big_argc.AddImm(ab0, helios_ir.Op.ConstUint32, helios_ir.Rep.Uint32, 8, helios_ir.NoInputs)
    afs := try g_big_argc.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [acl, abig, ant, ath, ap0][..])
    acb := try g_big_argc.Add(ab0, helios_ir.Op.CheckBounds, helios_ir.Rep.None, [ac0, ac1][..])
    try g_big_argc.SetCheckKind(acb, helios_ir.CheckKind.Bounds)
    try g_big_argc.SetFrameState(acb, afs)
    arv := try g_big_argc.AddImm(ab0, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.Undefined, helios_ir.NoInputs)
    _ = try g_big_argc.SetReturn(ab0, arv)
    match HeliosO1Run(a, mut g_big_argc, helios_ir.Abi.Win64, PipelineLimits.O1(), &empty, 1) {
        ok(_) { Assert(false) }
        err(e) { Assert(e.kind == layout.CompileErrorKind.Unsupported) }
    }
}
