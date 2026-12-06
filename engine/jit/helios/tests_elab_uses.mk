// Why: Elaboration after e-graph extraction must re-intern detached values in frame states, rematerialize addresses per use, respect dominance in the scoped map, and stay deterministic when stepped.
// What: `ElabBuildGuard`, `ElabBuildAddr`, `ElabAddLoad`, `ElabBuildDiamond`, `ElabBuildShape`, `ElabBuildSwitch`, `ElabBuildRematBranches`, `ElabBuildPeaSample`, `ElabRematGraph`, and 11 `test` blocks covering elaboration uses, rematerialization recipes, and full pipeline parity.
// How: Builds synthetic IR graphs with detached values, addresses across safepoints, multi-edge switches, and `RematObject`/`RematArguments` recipes, then compares stepped budget-1 runs against unstepped runs and IR interpreter outcomes.

import helios_ir
import layout
import tuning

// for (i = 0; i < y; i++) { t = x + i; guard t < 100; guard i < 100 } return i. Both guards' frame state is an
// inlined frame naming t in register 0 under a caller frame naming x * 5.
ElabBuildGuard(g: mut helios_ir.Graph): layout.CompileError!void {
    var b := [helios_ir.NoBlock; 4]
    for k in 0..4 {
        b[k] = try g.AddBlock()
    }
    e := try ElabBuildEntry(g, b[0])
    c100 := try g.AddImm(b[0], helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 100, helios_ir.NoInputs)
    c5 := try g.AddImm(b[0], helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 5, helios_ir.NoInputs)
    _ = try g.SetJump(b[0], b[1])
    i := try g.AddPhi(b[1], helios_ir.Rep.Int32)
    lt := try g.Add(b[1], helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [i, e.y][..])
    _ = try g.SetBranch(b[1], lt, b[2], b[3])
    t := try g.Add(b[2], helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [e.x, i][..])
    ok := try g.Add(b[2], helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [t, c100][..])
    // An inlined frame: the caller's frame (code 1) names x * 5 in register 0, waiting for the call's result there.
    u := try g.Add(b[2], helios_ir.Op.Int32Mul, helios_ir.Rep.Int32, [e.x, c5][..])
    caller := try g.InternFrameState(1, 5, helios_ir.NoFrameState, 0, [e.p0, e.p0, e.p0, e.p0, u][..])
    fs := try g.InternFrameState(0, 9, caller, helios_ir.NoReg, [e.p0, e.p0, e.p0, e.p0, t][..])
    guard := try g.Add(b[2], helios_ir.Op.Guard, helios_ir.Rep.None, [ok][..])
    try g.SetCheckKind(guard, helios_ir.CheckKind.Bounds)
    try g.SetFrameState(guard, fs)
    // A second guard on the same state in the same block (i < 100 always holds here).
    ok2 := try g.Add(b[2], helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [i, c100][..])
    guard2 := try g.Add(b[2], helios_ir.Op.Guard, helios_ir.Rep.None, [ok2][..])
    try g.SetCheckKind(guard2, helios_ir.CheckKind.Bounds)
    try g.SetFrameState(guard2, fs)
    i2 := try g.Add(b[2], helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [i, e.c1][..])
    _ = try g.SetJump(b[2], b[1])
    r := try g.Add(b[3], helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [i][..])
    _ = try g.SetReturn(b[3], r)
    try ElabSetPhi(g, i, b[1], b[0], e.c0, b[2], i2)
}

// s = 0; for (i = 0; i < y; i++) s += raw[x + 8]; return s + raw[x + 8]: the address is computed again after the
// loop (one e-graph class for both), its base x is invariant.
ElabBuildAddr(g: mut helios_ir.Graph): layout.CompileError!void {
    var b := [helios_ir.NoBlock; 4]
    for k in 0..4 {
        b[k] = try g.AddBlock()
    }
    e := try ElabBuildEntry(g, b[0])
    c8 := try g.AddImm(b[0], helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 8, helios_ir.NoInputs)
    _ = try g.SetJump(b[0], b[1])
    i := try g.AddPhi(b[1], helios_ir.Rep.Int32)
    s := try g.AddPhi(b[1], helios_ir.Rep.Int32)
    lt := try g.Add(b[1], helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [i, e.y][..])
    _ = try g.SetBranch(b[1], lt, b[2], b[3])
    ld := try ElabAddLoad(g, b[2], e.x, c8)
    s2 := try g.Add(b[2], helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [s, ld][..])
    i2 := try g.Add(b[2], helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [i, e.c1][..])
    _ = try g.SetJump(b[2], b[1])
    ld2 := try ElabAddLoad(g, b[3], e.x, c8)
    sum := try g.Add(b[3], helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [s, ld2][..])
    r := try g.Add(b[3], helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [sum][..])
    _ = try g.SetReturn(b[3], r)
    try ElabSetPhi(g, i, b[1], b[0], e.c0, b[2], i2)
    try ElabSetPhi(g, s, b[1], b[0], e.c0, b[2], s2)
}

// Appends `LoadRaw:I32 (AddrAdd (DataAddr (Int32ToWord64 x)) off)` to block `b`.
ElabAddLoad(g: mut helios_ir.Graph, b: helios_ir.BlockId, x: helios_ir.NodeId, off: helios_ir.NodeId): layout.CompileError!helios_ir.NodeId {
    w := try g.Add(b, helios_ir.Op.Int32ToWord64, helios_ir.Rep.Word64, [x][..])
    da := try g.Add(b, helios_ir.Op.DataAddr, helios_ir.Rep.Addr, [w][..])
    at := try g.Add(b, helios_ir.Op.AddrAdd, helios_ir.Rep.Addr, [da, off][..])
    return try g.AddImm(b, helios_ir.Op.LoadRaw, helios_ir.Rep.Int32, 0, [at][..])
}

// return Box((x < y ? x * 3 : x * 3) + x * 3 + x * 3), with x * 3 also in the entry's branch condition when
// `in_entry` (then one copy serves every block, else each arm and the join get their own).
ElabBuildDiamond(g: mut helios_ir.Graph, in_entry: bool): layout.CompileError!void {
    var b := [helios_ir.NoBlock; 4]
    for k in 0..4 {
        b[k] = try g.AddBlock()
    }
    e := try ElabBuildEntry(g, b[0])
    c3 := try g.AddImm(b[0], helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 3, helios_ir.NoInputs)
    var cond := try g.Add(b[0], helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [e.x, e.y][..])
    if in_entry {
        m0 := try g.Add(b[0], helios_ir.Op.Int32Mul, helios_ir.Rep.Int32, [e.x, c3][..])
        cond = try g.Add(b[0], helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [m0, e.y][..])
    }
    _ = try g.SetBranch(b[0], cond, b[1], b[2])
    m1 := try g.Add(b[1], helios_ir.Op.Int32Mul, helios_ir.Rep.Int32, [e.x, c3][..])
    _ = try g.SetJump(b[1], b[3])
    m2 := try g.Add(b[2], helios_ir.Op.Int32Mul, helios_ir.Rep.Int32, [e.x, c3][..])
    _ = try g.SetJump(b[2], b[3])
    ph := try g.AddPhi(b[3], helios_ir.Rep.Int32)
    try g.SetInput(ph, LoopTestSlot(&*g, b[3], b[1]), m1)
    try g.SetInput(ph, LoopTestSlot(&*g, b[3], b[2]), m2)
    m3 := try g.Add(b[3], helios_ir.Op.Int32Mul, helios_ir.Rep.Int32, [e.x, c3][..])
    m4 := try g.Add(b[3], helios_ir.Op.Int32Mul, helios_ir.Rep.Int32, [e.x, c3][..])
    s := try g.Add(b[3], helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [ph, m3][..])
    s2 := try g.Add(b[3], helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [s, m4][..])
    r := try g.Add(b[3], helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [s2][..])
    _ = try g.SetReturn(b[3], r)
}

// The number of live placed `Int32Mul` nodes of `g`, and of them in block `b`.
ElabTestMuls(g: &helios_ir.Graph, b: helios_ir.BlockId): [2]int {
    var all := 0
    for k in 0..g.BlockCount() {
        all += ElabTestCount(g, helios_ir.Op.Int32Mul, Trunc[u32](k))
    }
    return [all, ElabTestCount(g, helios_ir.Op.Int32Mul, b)]
}

test "L7-05 elaboration: a frame state naming a detached value is re-interned with the placed one" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var orig := helios_ir.Graph.New(&arena)
    var g := helios_ir.Graph.New(&arena)
    try ElabBuildGuard(mut orig)
    try ElabBuildGuard(mut g)
    try ElabTestPipeline(&arena, mut g, EgTestNoRules, 1 << 20)
    Assert(try ElabTestClean(&arena, &g))
    Assert(try LoopSameOutcomes(&arena, &orig, &g))
    var guards := 0
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(&g, n) && g.Op(n) == helios_ir.Op.Guard {
            guards += 1
            fs := g.NodeAt(n).frame_state
            t := g.FrameStateValue(fs, helios_ir.FsRegs)
            Assert(g.Op(t) == helios_ir.Op.Int32Add && !g.IsFloating(t) && g.NodeAt(t).block == g.NodeAt(n).block)
            // The caller's frame was re-interned too: x * 5 is placed, hoisted to the preheader (b0).
            caller := g.FrameStateAt(fs).parent
            Assert(caller != helios_ir.NoFrameState && g.FrameStateAt(caller).code == 1 && g.FrameStateAt(caller).pending == 0)
            u := g.FrameStateValue(caller, helios_ir.FsRegs)
            Assert(g.Op(u) == helios_ir.Op.Int32Mul && !g.IsFloating(u) && g.NodeAt(u).block == 0)
        }
    }
    Assert(guards == 2)
    // The exit is real: 2^31 - 1 + 0 is not below 100, so the guard leaves with t in register 0 of the inlined
    // frame and x * 5 (wrapped) in register 0 of the caller's.
    o := try LoopRunOn(&arena, &g, HtW(2147483647))
    Assert(o.kind == OutcomeKind.Exited && o.check == helios_ir.CheckKind.Bounds && o.frames.Len() == 2)
    Assert(o.frames[0].code == 0 && o.frames[0].values[helios_ir.FsRegs] == HtW(0x7FFF_FFFF))
    Assert(o.frames[1].code == 1 && o.frames[1].values[helios_ir.FsRegs] == HtW(0x7FFF_FFFB))
    Assert((try LoopRunOn(&arena, &g, HtW(1))).kind == OutcomeKind.Returned)
}

test "L7-05 elaboration: addresses are rematerialized in each user's block; their invariant base is hoisted" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var orig := helios_ir.Graph.New(&arena)
    var g := helios_ir.Graph.New(&arena)
    try ElabBuildAddr(mut orig)
    try ElabBuildAddr(mut g)
    try ElabTestPipeline(&arena, mut g, EgTestNoRules, 1 << 20)
    Assert(try ElabTestClean(&arena, &g))
    Assert(try LoopSameOutcomes(&arena, &orig, &g))
    tree := try LoopTestTree(&g, &arena)
    pre := tree.LoopAt(0).preheader
    Assert(pre == 0)
    // b2 is the loop body, b3 the exit: each load has its own address and offset, the conversion is made once.
    blocks: [2]helios_ir.BlockId = [2, 3]
    for b in blocks {
        Assert(ElabTestCount(&g, helios_ir.Op.DataAddr, b) == 1 && ElabTestCount(&g, helios_ir.Op.AddrAdd, b) == 1)
        Assert(ElabTestCount(&g, helios_ir.Op.ConstWord64, b) == 1 && ElabTestCount(&g, helios_ir.Op.Int32ToWord64, b) == 0)
    }
    Assert(ElabTestCount(&g, helios_ir.Op.Int32ToWord64, pre) == 1 && ElabTestCount(&g, helios_ir.Op.DataAddr, pre) == 0)
    Assert(ElabTestCount(&g, helios_ir.Op.ConstWord64, pre) == 0)
}

test "L7-05 elaboration: the scoped map reuses a value in the blocks its block dominates, and only there" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    for in_entry in [false, true] {
        var orig := helios_ir.Graph.New(&arena)
        var g := helios_ir.Graph.New(&arena)
        try ElabBuildDiamond(mut orig, in_entry)
        try ElabBuildDiamond(mut g, in_entry)
        try ElabTestPipeline(&arena, mut g, EgTestNoRules, 1 << 20)
        Assert(try ElabTestClean(&arena, &g))
        Assert(try LoopSameOutcomes(&arena, &orig, &g))
        muls := ElabTestMuls(&g, 3)
        if in_entry {
            // One x * 3 in the entry serves both arms and the join.
            Assert(muls[0] == 1 && ElabTestCount(&g, helios_ir.Op.Int32Mul, 0) == 1)
        } else {
            // Neither arm dominates the join: a copy in each arm and one in the join, shared by its two uses.
            Assert(muls[0] == 3 && muls[1] == 1)
            Assert(ElabTestCount(&g, helios_ir.Op.Int32Mul, 1) == 1 && ElabTestCount(&g, helios_ir.Op.Int32Mul, 2) == 1)
        }
    }
}

test "L7-05 intake, extraction and elaboration keep the interpreter's Outcome under the e-graph's rules" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    orig := ParseGraph(&arena, EgTestLoop) else { Panic("the e-graph test graph does not parse") }
    var g := ParseGraph(&arena, EgTestLoop) else { Panic("the e-graph test graph does not parse") }
    try ElabTestPipeline(&arena, mut g, EgTestMatch, 1 << 20)
    Assert(try ElabTestClean(&arena, &g))
    // The rules' cheaper forms were placed: 1 * (x + 0) is x, -(-y) is y and y - y is 0, so no multiply and no
    // negation is left.
    for b in 0..g.BlockCount() {
        bb := Trunc[u32](b)
        Assert(ElabTestCount(&g, helios_ir.Op.Int32Mul, bb) == 0 && ElabTestCount(&g, helios_ir.Op.Int32Neg, bb) == 0)
    }
    bounds: [5]i32 = [0, -1, 1, 0x7FFF_FFFF, -0x7FFF_FFFF - 1]
    for x in bounds {
        for y in bounds {
            before := try EgTestRun(&arena, &orig, x, y)
            after := try EgTestRun(&arena, &g, x, y)
            Assert(before.kind == OutcomeKind.Returned && before.Same(&after))
        }
    }
}

// Builds test graph `shape` (0 to 5) into `g`: the nest, the address loop, the guarded loop, the alternating
// constant, the unboxed index, the irreducible region in a loop.
ElabBuildShape(g: mut helios_ir.Graph, shape: int): layout.CompileError!void {
    match shape {
        0 { try ElabBuildNest(g) }
        1 { try ElabBuildAddr(g) }
        2 { try ElabBuildGuard(g) }
        3 { try ElabBuildAlternate(g) }
        4 { try ElabBuildUnbox(g) }
        _ { try ElabBuildIrreducibleInLoop(g) }
    }
}

test "L7-05 elaboration stepped one item at a time equals one unbounded step, and repeated runs give one graph" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    for shape in 0..6 {
        var g1 := helios_ir.Graph.New(&arena)
        var g2 := helios_ir.Graph.New(&arena)
        var g3 := helios_ir.Graph.New(&arena)
        try ElabBuildShape(mut g1, shape)
        try ElabBuildShape(mut g2, shape)
        try ElabBuildShape(mut g3, shape)
        try ElabTestPipeline(&arena, mut g1, EgTestMatch, 1)
        try ElabTestPipeline(&arena, mut g2, EgTestMatch, 1 << 20)
        try ElabTestPipeline(&arena, mut g3, EgTestMatch, 1 << 20)
        t2 := try PrintGraph(&arena, &g2)
        Assert(t2 == try PrintGraph(&arena, &g1))
        Assert(t2 == try PrintGraph(&arena, &g3))
    }
}

test "L7-05 elaboration counts every item as a unit of budget" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    try ElabBuildNest(mut g)
    var split := SkelSplit.New(&g)
    _ = try RunStepped(mut split, mut g, 1 << 20)
    var shape := try LoopShape.New(&arena, &g)
    _ = try RunStepped(mut shape, mut g, 1 << 20)
    var eg := try Egraph.New(&arena, &g, EgTestNoRules)
    _ = try RunStepped(mut eg, mut g, 1 << 20)
    var ext := try Extraction.New(&arena, eg, tuning.OpCostsX64)
    _ = try RunStepped(mut ext, mut g, 1 << 20)
    var el := try Elaborate.New(&arena, &g, ext)
    steps := try RunStepped(mut el, mut g, 1)
    // More steps than placed nodes: the walk, the values and the rewrites are items too.
    Assert(el.Placed() > 10 && steps > el.Placed())
}

// switch (x) { case 1: case 2: (two edges into b1) } b1 takes x * 3 on the first edge, x * 5 on the second, 0 from
// the default's block: return Box(phi).
ElabBuildSwitch(g: mut helios_ir.Graph): layout.CompileError!void {
    var b := [helios_ir.NoBlock; 3]
    for k in 0..3 {
        b[k] = try g.AddBlock()
    }
    e := try ElabBuildEntry(g, b[0])
    c3 := try g.AddImm(b[0], helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 3, helios_ir.NoInputs)
    c5 := try g.AddImm(b[0], helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 5, helios_ir.NoInputs)
    m3 := try g.Add(b[0], helios_ir.Op.Int32Mul, helios_ir.Rep.Int32, [e.x, c3][..])
    m5 := try g.Add(b[0], helios_ir.Op.Int32Mul, helios_ir.Rep.Int32, [e.x, c5][..])
    cases: [2]u32 = [1, 2]
    targets: [2]helios_ir.BlockId = [b[1], b[1]]
    _ = try g.SetSwitch(b[0], e.x, cases[..], targets[..], b[2])
    _ = try g.SetJump(b[2], b[1])
    ph := try g.AddPhi(b[1], helios_ir.Rep.Int32)
    try g.SetInput(ph, 0, m3)
    try g.SetInput(ph, 1, m5)
    try g.SetInput(ph, 2, e.c0)
    r := try g.Add(b[1], helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [ph][..])
    _ = try g.SetReturn(b[1], r)
}

test "L7-05 elaboration: a block named twice by a Switch gets each edge's own phi operand" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var orig := helios_ir.Graph.New(&arena)
    var g := helios_ir.Graph.New(&arena)
    try ElabBuildSwitch(mut orig)
    try ElabBuildSwitch(mut g)
    Assert(g.Preds(1).Len() == 3 && g.Preds(1)[0] == 0 && g.Preds(1)[1] == 0)
    try ElabTestPipeline(&arena, mut g, EgTestNoRules, 1 << 20)
    Assert(try ElabTestClean(&arena, &g))
    Assert(try LoopSameOutcomes(&arena, &orig, &g))
    Assert((try LoopRunOn(&arena, &g, HtW(1))).value == HtW(3) && (try LoopRunOn(&arena, &g, HtW(2))).value == HtW(10))
    Assert((try LoopRunOn(&arena, &g, HtW(7))).value == HtW(0))
}

// Clean check allowing floating `RematObject`/`RematArguments` frame-state recipes while rejecting any other live
// detached nodes or detached non-recipe recipe operands.
ElabTestCleanWithRemat(a: &Arena, g: &helios_ir.Graph): layout.CompileError!bool {
    if !(try LoopTestSsa(g, a)) {
        return false
    }
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if !helios_ir.IsLiveNode(g, n) || g.Resolve(n) != n {
            continue
        }
        op := g.Op(n)
        recipe := op == helios_ir.Op.RematObject || op == helios_ir.Op.RematArguments
        if g.IsFloating(n) {
            if !recipe {
                return false
            }
            for k in 0..g.InputCount(n) {
                d := g.Input(n, k)
                if d != helios_ir.NoNode && g.IsFloating(d) {
                    dop := g.Op(d)
                    if dop != helios_ir.Op.RematObject && dop != helios_ir.Op.RematArguments {
                        return false
                    }
                }
            }
            continue
        }
        for k in 0..g.InputCount(n) {
            d := g.Input(n, k)
            if d != helios_ir.NoNode && g.RepOf(d) == helios_ir.Rep.Addr && g.NodeAt(d).block != g.NodeAt(n).block {
                return false
            }
        }
    }
    return true
}

test "L7-05 elaboration: addresses are rematerialized across a safepoint and in consecutive guards sharing a state" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    b := try g.AddBlock()
    e := try ElabBuildEntry(mut g, b)
    w := try g.Add(b, helios_ir.Op.Int32ToWord64, helios_ir.Rep.Word64, [e.x][..])
    da := try g.Add(b, helios_ir.Op.DataAddr, helios_ir.Rep.Addr, [w][..])
    t1 := try g.AddImm(b, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Int32)), [e.p0][..])
    fs := try g.InternFrameState(0, 1, helios_ir.NoFrameState, helios_ir.NoReg, [e.p0, e.p0, e.p0, e.p0, da][..])
    g1 := try g.Add(b, helios_ir.Op.Guard, helios_ir.Rep.None, [t1][..])
    try g.SetCheckKind(g1, helios_ir.CheckKind.Int32)
    try g.SetFrameState(g1, fs)
    g2 := try g.Add(b, helios_ir.Op.Guard, helios_ir.Rep.None, [t1][..])
    try g.SetCheckKind(g2, helios_ir.CheckKind.Int32)
    try g.SetFrameState(g2, fs)
    call := try g.AddImm(b, helios_ir.Op.CallRuntime, helios_ir.Rep.Tagged, 0, [e.p0][..])
    ld := try g.AddImm(b, helios_ir.Op.LoadRaw, helios_ir.Rep.Int32, 0, [da][..])
    box := try g.Add(b, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [ld][..])
    _ = try g.SetReturn(b, box)

    try ElabTestPipeline(&arena, mut g, EgTestNoRules, 1 << 20)
    Assert(try ElabTestClean(&arena, &g))
    // One fresh DataAddr before each guard and one after the safepoint call (neither memoized nor crossing call).
    Assert(ElabTestCount(&g, helios_ir.Op.DataAddr, b) == 3)
    pos := try helios_ir.ComputePositions(&g, &arena)
    da1 := g.FrameStateValue(g.NodeAt(g1).frame_state, helios_ir.FsRegs)
    da2 := g.FrameStateValue(g.NodeAt(g2).frame_state, helios_ir.FsRegs)
    da3 := g.Input(ld, 0)
    Assert(da1 != da2 && da2 != da3 && da1 != da3)
    Assert(pos[int(da1)] < pos[int(g1)] && pos[int(g1)] < pos[int(da2)])
    Assert(pos[int(da2)] < pos[int(g2)] && pos[int(g2)] < pos[int(call)])
    Assert(pos[int(call)] < pos[int(da3)] && pos[int(da3)] < pos[int(ld)])
}

// Sibling branches `b1`/`b2` sharing a frame-state chain with nested/repeated `RematObject` and `RematArguments`
// recipes (and one already-placed unchanged recipe), plus detached pure expressions inside recipes.
struct ElabRematGraph {
    r_inner: helios_ir.NodeId
    r_outer: helios_ir.NodeId
    r_args: helios_ir.NodeId
    r_keep: helios_ir.NodeId
    g1: helios_ir.NodeId
    g1_dup: helios_ir.NodeId
    g2: helios_ir.NodeId
}

ElabBuildRematBranches(g: mut helios_ir.Graph): layout.CompileError!ElabRematGraph {
    var b := [helios_ir.NoBlock; 4]
    for k in 0..4 {
        b[k] = try g.AddBlock()
    }
    e := try ElabBuildEntry(g, b[0])
    cond := try g.Add(b[0], helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [e.x, e.y][..])
    _ = try g.SetBranch(b[0], cond, b[1], b[2])

    c2 := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 2, helios_ir.NoInputs)
    undef := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.ConstBit, helios_ir.Rep.Tagged, 0, helios_ir.NoInputs)
    sum := try g.Add(helios_ir.NoBlock, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [e.x, c2][..])
    boxed := try g.Add(helios_ir.NoBlock, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [sum][..])
    r_inner := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.RematObject, helios_ir.Rep.Tagged, 10, [boxed, undef][..])
    r_outer := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.RematObject, helios_ir.Rep.Tagged, 11, [r_inner, boxed][..])
    r_args := try g.Add(helios_ir.NoBlock, helios_ir.Op.RematArguments, helios_ir.Rep.Tagged, [r_outer, r_inner, e.p0][..])
    // All placed inputs: must remain untouched without churning.
    r_keep := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.RematObject, helios_ir.Rep.Tagged, 12, [e.p0][..])

    parent_fs := try g.InternFrameState(1, 4, helios_ir.NoFrameState, 0, [e.p0, e.p0, e.p0, e.p0, boxed][..])
    shared_fs := try g.InternFrameState(0, 7, parent_fs, helios_ir.NoReg, [e.p0, e.p0, e.p0, e.p0, r_args, r_keep, r_outer][..])
    ok1 := try g.Add(b[1], helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [e.x, e.y][..])
    g1 := try g.Add(b[1], helios_ir.Op.Guard, helios_ir.Rep.None, [ok1][..])
    try g.SetCheckKind(g1, helios_ir.CheckKind.Bounds)
    try g.SetFrameState(g1, shared_fs)
    g1_dup := try g.Add(b[1], helios_ir.Op.Guard, helios_ir.Rep.None, [ok1][..])
    try g.SetCheckKind(g1_dup, helios_ir.CheckKind.Bounds)
    try g.SetFrameState(g1_dup, shared_fs)
    _ = try g.SetJump(b[1], b[3])

    ok2 := try g.Add(b[2], helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [e.y, e.x][..])
    g2 := try g.Add(b[2], helios_ir.Op.Guard, helios_ir.Rep.None, [ok2][..])
    try g.SetCheckKind(g2, helios_ir.CheckKind.Bounds)
    try g.SetFrameState(g2, shared_fs)
    _ = try g.SetJump(b[2], b[3])

    out := try g.AddPhi(b[3], helios_ir.Rep.Int32)
    ret := try g.Add(b[3], helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [out][..])
    _ = try g.SetReturn(b[3], ret)
    try ElabSetPhi(g, out, b[3], b[1], e.c1, b[2], e.c0)
    return ElabRematGraph(r_inner: r_inner, r_outer: r_outer, r_args: r_args, r_keep: r_keep, g1: g1, g1_dup: g1_dup, g2: g2)
}

ElabRunRematEgraph(a: &Arena, g: mut helios_ir.Graph, budget: int): layout.CompileError!void {
    var eg := try Egraph.New(a, &*g, EgTestNoRules)
    _ = try RunStepped(mut eg, g, budget)
    var ext := try Extraction.New(a, eg, tuning.OpCostsX64)
    _ = try RunStepped(mut ext, g, budget)
    var el := try Elaborate.New(a, &*g, ext)
    _ = try RunStepped(mut el, g, budget)
    var dce := try DeadNodes.New(a, &*g)
    _ = try RunStepped(mut dce, g, budget)
}

test "L7-05 elaboration: RematObject and RematArguments frame-state recipes re-intern detached operands deterministically" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var orig := helios_ir.Graph.New(&arena)
    var g_unbounded := helios_ir.Graph.New(&arena)
    var g_step1 := helios_ir.Graph.New(&arena)
    _ = try ElabBuildRematBranches(mut orig)
    info := try ElabBuildRematBranches(mut g_unbounded)
    _ = try ElabBuildRematBranches(mut g_step1)

    // Run Egraph -> Extraction -> Elaborate -> DeadNodes on already-split/shaped form, both unbounded and budget=1.
    try ElabRunRematEgraph(&arena, mut g_unbounded, 1 << 20)
    try ElabRunRematEgraph(&arena, mut g_step1, 1)

    Assert(try ElabTestCleanWithRemat(&arena, &g_unbounded))
    Assert(try ElabTestCleanWithRemat(&arena, &g_step1))
    Assert(g_unbounded.NodeCount() == g_step1.NodeCount())
    for i in 0..g_unbounded.NodeCount() {
        n := Trunc[u32](i)
        Assert(g_unbounded.Op(n) == g_step1.Op(n) && g_unbounded.IsDead(n) == g_step1.IsDead(n))
        Assert(g_unbounded.NodeAt(n).frame_state == g_step1.NodeAt(n).frame_state)
        Assert(g_unbounded.InputCount(n) == g_step1.InputCount(n))
        for k in 0..g_unbounded.InputCount(n) {
            Assert(g_unbounded.Input(n, k) == g_step1.Input(n, k))
        }
    }
    // Replaced old recipes were swept; unchanged recipe was preserved; b1 consecutive guards share fs; sibling b2 rebuilds.
    Assert(g_unbounded.IsDead(info.r_inner) && g_unbounded.IsDead(info.r_outer) && g_unbounded.IsDead(info.r_args))
    Assert(!g_unbounded.IsDead(info.r_keep))
    fs1 := g_unbounded.NodeAt(info.g1).frame_state
    fs1_dup := g_unbounded.NodeAt(info.g1_dup).frame_state
    fs2 := g_unbounded.NodeAt(info.g2).frame_state
    Assert(fs1 == fs1_dup && fs1 != fs2)
    Assert(g_unbounded.FrameStateValue(fs1, helios_ir.FsRegs + 1) == info.r_keep)
    // Inside one exit (`fs1`), `r_args` (holding `r_outer`, `r_inner`) and slot `FsRegs + 2` (`r_outer`) deduplicate!
    rebuilt_args1 := g_unbounded.FrameStateValue(fs1, helios_ir.FsRegs)
    rebuilt_outer1 := g_unbounded.FrameStateValue(fs1, helios_ir.FsRegs + 2)
    Assert(g_unbounded.Input(rebuilt_args1, 0) == rebuilt_outer1)
    rebuilt_inner1 := g_unbounded.Input(rebuilt_outer1, 0)
    Assert(g_unbounded.Input(rebuilt_args1, 1) == rebuilt_inner1)
    Assert(try LoopSameOutcomes(&arena, &orig, &g_unbounded))
}

test "L7-05 elaboration: cyclic RematObject fails Internal cleanly and NoNode recipe slots stay NoNode" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    // 1. Cycle between RematObject recipes fails with CompileError.Internal without infinite work.
    var g_cyc := helios_ir.Graph.New(&arena)
    b0 := try g_cyc.AddBlock()
    e := try ElabBuildEntry(mut g_cyc, b0)
    r1 := try g_cyc.AddImm(helios_ir.NoBlock, helios_ir.Op.RematObject, helios_ir.Rep.Tagged, 1, [e.p0][..])
    r2 := try g_cyc.AddImm(helios_ir.NoBlock, helios_ir.Op.RematObject, helios_ir.Rep.Tagged, 2, [r1][..])
    try g_cyc.SetInput(r1, 0, r2)
    fs_cyc := try g_cyc.InternFrameState(0, 1, helios_ir.NoFrameState, helios_ir.NoReg, [e.p0, e.p0, e.p0, e.p0, r2][..])
    gd := try g_cyc.Add(b0, helios_ir.Op.Guard, helios_ir.Rep.None, [e.c1][..])
    try g_cyc.SetCheckKind(gd, helios_ir.CheckKind.Int32)
    try g_cyc.SetFrameState(gd, fs_cyc)
    _ = try g_cyc.SetReturn(b0, e.p0)
    var eg_cyc := try Egraph.New(&arena, &g_cyc, EgTestNoRules)
    _ = try RunStepped(mut eg_cyc, mut g_cyc, 1 << 20)
    var ext_cyc := try Extraction.New(&arena, eg_cyc, tuning.OpCostsX64)
    _ = try RunStepped(mut ext_cyc, mut g_cyc, 1 << 20)
    var el_cyc := try Elaborate.New(&arena, &g_cyc, ext_cyc)
    var cyc_err := false
    _ = RunStepped(mut el_cyc, mut g_cyc, 1000) else err {
        Assert(err.kind == layout.CompileErrorKind.Internal)
        cyc_err = true
    }
    Assert(cyc_err)

    // 2. A RematObject with a literal `NoNode` slot and a detached constant keeps the literal `NoNode` unset.
    var g_nonode := helios_ir.Graph.New(&arena)
    bn := try g_nonode.AddBlock()
    en := try ElabBuildEntry(mut g_nonode, bn)
    c9 := try g_nonode.AddImm(helios_ir.NoBlock, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 9, helios_ir.NoInputs)
    box9 := try g_nonode.Add(helios_ir.NoBlock, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [c9][..])
    rn := try g_nonode.AddImm(helios_ir.NoBlock, helios_ir.Op.RematObject, helios_ir.Rep.Tagged, 3, [box9, helios_ir.NoNode][..])
    fs_nn := try g_nonode.InternFrameState(0, 1, helios_ir.NoFrameState, helios_ir.NoReg, [en.p0, en.p0, en.p0, en.p0, rn][..])
    gdn := try g_nonode.Add(bn, helios_ir.Op.Guard, helios_ir.Rep.None, [en.c1][..])
    try g_nonode.SetCheckKind(gdn, helios_ir.CheckKind.Int32)
    try g_nonode.SetFrameState(gdn, fs_nn)
    _ = try g_nonode.SetReturn(bn, en.p0)
    var eg_nn := try Egraph.New(&arena, &g_nonode, EgTestNoRules)
    _ = try RunStepped(mut eg_nn, mut g_nonode, 1 << 20)
    var ext_nn := try Extraction.New(&arena, eg_nn, tuning.OpCostsX64)
    _ = try RunStepped(mut ext_nn, mut g_nonode, 1 << 20)
    var el_nn := try Elaborate.New(&arena, &g_nonode, ext_nn)
    _ = try RunStepped(mut el_nn, mut g_nonode, 1 << 20)
    new_rn := g_nonode.FrameStateValue(g_nonode.NodeAt(gdn).frame_state, helios_ir.FsRegs)
    Assert(g_nonode.Op(new_rn) == helios_ir.Op.RematObject && g_nonode.IsDead(rn))
    Assert(g_nonode.Input(new_rn, 0) != helios_ir.NoNode && !g_nonode.IsFloating(g_nonode.Input(new_rn, 0)))
    Assert(g_nonode.Input(new_rn, 1) == helios_ir.NoNode)
}

ElabBuildPeaSample(cur: mut helios_ir.Graph): layout.CompileError!void {
    b0 := try cur.AddBlock()
    e := try ElabBuildEntry(cur, b0)
    v1 := try cur.Add(b0, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [e.x, e.c1][..])
    vb := try cur.Add(b0, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [v1][..])
    // Shape 102 in `PeaTFake` has 1 field at offset 16 with `PeaTField` (`LocSet(bits: 1)`).
    ao := try cur.AddImm(b0, helios_ir.Op.AllocObject, helios_ir.Rep.Index32, 102, helios_ir.NoInputs)
    st := try cur.AddImm(b0, helios_ir.Op.StoreField, helios_ir.Rep.None, 16, [ao, vb][..])
    try cur.SetLocs(st, PeaTField)
    try cur.SetFlags(st, helios_ir.StoreInit)
    box_ao := try cur.AddImm(b0, helios_ir.Op.BoxIndex, helios_ir.Rep.Tagged, 6, [ao][..])
    fs := try cur.InternFrameState(0, 2, helios_ir.NoFrameState, helios_ir.NoReg, [e.p0, e.p0, e.p0, e.p0, box_ao][..])
    ck := try cur.AddImm(b0, helios_ir.Op.CheckTag, helios_ir.Rep.None, u64(u8(helios_ir.TagKind.Int32)), [e.p0][..])
    try cur.SetCheckKind(ck, helios_ir.CheckKind.Int32)
    try cur.SetFrameState(ck, fs)
    ld := try cur.AddImm(b0, helios_ir.Op.LoadField, helios_ir.Rep.Tagged, 16, [ao][..])
    try cur.SetLocs(ld, PeaTField)
    _ = try cur.SetReturn(b0, ld)
}

test "L7-05 elaboration: full SkelSplit -> LoopShape -> PeaRun -> Egraph -> Extraction -> Elaborate -> DeadNodes pipeline" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var orig := helios_ir.Graph.New(a)
    var g := helios_ir.Graph.New(a)
    try ElabBuildPeaSample(mut orig)
    try ElabBuildPeaSample(mut g)
    var split := SkelSplit.New(&g)
    _ = try RunStepped(mut split, mut g, 1 << 20)
    var shape := try LoopShape.New(a, &g)
    _ = try RunStepped(mut shape, mut g, 1 << 20)
    fake := PeaTFake(unused: 0)
    _ = try PeaRun(a, mut g, &fake, 1 << 20)
    Assert(PeaTCount(&g, helios_ir.Op.AllocObject) == 0 && PeaTCount(&g, helios_ir.Op.RematObject) == 1)
    var eg := try Egraph.New(a, &g, EgTestNoRules)
    _ = try RunStepped(mut eg, mut g, 1 << 20)
    var ext := try Extraction.New(a, eg, tuning.OpCostsX64)
    _ = try RunStepped(mut ext, mut g, 1 << 20)
    var el := try Elaborate.New(a, &g, ext)
    _ = try RunStepped(mut el, mut g, 1 << 20)
    var dce := try DeadNodes.New(a, &g)
    _ = try RunStepped(mut dce, mut g, 1 << 20)
    Assert(try ElabTestCleanWithRemat(a, &g))
    Assert(PeaTCount(&g, helios_ir.Op.RematObject) == 1)
    Assert(try PeaTAgree(a, &orig, &g))
}
