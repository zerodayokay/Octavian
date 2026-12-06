// Why: Loop unrolling by 4 or 2 must transform counted loops with exact remainder-loop trip tests, per-copy poll/exit frame states, and boundary-safe countdown handling.
// What: `LoptUnrollText`, `LoptEdgeText`, `LoptBreakText`, `LoptUnrollCase`, `LoptEdgeCase`, helpers (`LoptUpCase`, `LoptUnrollGraph`, `LoptRunUnroll`, `LoptRunAll`, `LoptSameMN`), and 8 `test` blocks.
// How: Tests unrolling across all trip-count residues (`0`, `1`, `f-1`, `f`, `f+1`, int32 extremes), checks stepped vs unstepped equality over the full loop-opt pipeline, and verifies exit frame states at every residue.

import helios_ir
import layout

// `for (i = START; COND; i += STEP) { guard i != m; s += i * i; EXTRA }; return s` with m argument 0, n argument 1;
// the guard's frame state names i (register 0) and s (register 1).
const LoptUnrollText: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxInt32:I32 v0
      v2 = Param:T #0x5
      v3 = UnboxInt32:I32 v2
      v4 = ConstInt32:I32
      v5 = ConstInt32:I32 #0x1
      v6 = ConstInt32:I32 #0xffffffff
      Jump -> b1
    b1 <- b0, b2:
      v7 = Phi:I32 START, v10
      v20 = Phi:I32 v4, v22
      v8 = COND
      Branch v8 -> b2, b3
    b2 <- b1:
      v30 = Int32Ne:B v7, v1
      v31 = Guard:- v30 !Int32 @fs0
      v21 = Int32Mul:I32 v7, v7
      v22 = Int32Add:I32 v20, v21
      EXTRA
      v10 = Int32Add:I32 v7, STEP
      Jump -> b1
    b3 <- b1:
      v12 = BoxInt32:T v20
      Return v12
    fs0 = 0 4 - - [v0, v0, v0, v0, v7, v20]
    """

// One loop shape: the placeholders' text.
struct LoptUnrollCase {
    start: str
    cond: str
    step: str
    extra: str
}

// The counting-up loop `i = 0; i < n; i++`.
LoptUpCase(extra: str): LoptUnrollCase {
    return LoptUnrollCase(start: "v4", cond: "Int32Lt:B v7, v3", step: "v5", extra: extra)
}

// The shaped graph of case `k`.
LoptUnrollGraph(a: &Arena, k: LoptUnrollCase): layout.CompileError!helios_ir.Graph from a {
    var g := try LoptParse(a, LoptUnrollText, ["START", "COND", "STEP", "EXTRA"][..], [k.start, k.cond, k.step, k.extra][..])
    try LoopTestShape(mut g, a)
    return g
}

// Runs unrolling over `g` with `budget`; the pass, for its counts.
LoptRunUnroll(a: &Arena, g: mut helios_ir.Graph, budget: int): layout.CompileError!LoptUnroll from a {
    var p := try LoptUnroll.New(a, &*g)
    _ = try RunStepped(mut p, g, budget)
    return p
}

// Runs `g` with m = argument 0 and n = argument 1.
LoptRunMN(a: &Arena, g: &helios_ir.Graph, m: i32, n: i32): layout.CompileError!Outcome from a {
    inputs := HtInputs(HtW(m), HtW(n))
    var model := try Model.New(a, 13, 6000)
    return try Run(a, g, inputs[..], mut model)
}

// True when `g1` and `g2` agree for every trip count of `ns` and every exit iteration of `ms` (-1: none).
LoptSameMN(a: &Arena, g1: &helios_ir.Graph, g2: &helios_ir.Graph, ns: []i32, ms: []i32): layout.CompileError!bool {
    for n in ns {
        for m in ms {
            o1 := try LoptRunMN(a, g1, m, n)
            o2 := try LoptRunMN(a, g2, m, n)
            if o1.kind == OutcomeKind.Malformed || o1.kind == OutcomeKind.Unsupported || !RngSame(&o1, &o2) {
                return false
            }
        }
    }
    return true
}

test "L7-11 unrolling by 4: trip counts 0, 1, 3, 4, 5 and more, exits at every residue and in the remainder, run alike" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    k := LoptUpCase("// no extra node")
    before := try LoptUnrollGraph(a, k)
    var g := try LoptUnrollGraph(a, k)
    p := try LoptRunUnroll(a, mut g, DefaultStepBudget)
    Assert(p.Unrolled() == 1 && p.Factors()[0] == 4 && (try LoopTestSsa(&g, a)))
    // Four copies in the unrolled loop and one in the remainder: five guards.
    Assert(RngCount(&g, helios_ir.Op.Guard) == 5)
    ns := [i32(0), 1, 3, 4, 5, 7, 8, 9, 10, 13, -1, -2147483648, 2147483647]
    ms := [i32(-1), 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12]
    Assert(try LoptSameMN(a, &before, &g, ns[..], ms[..]))
    // With n = 10, iterations 0 to 7 run in the unrolled loop (two passes of four) and 8, 9 in the remainder: the
    // exit at iteration m is copy m % 4's guard, or the remainder's, and reports i = m and s = 0 + 1 + ... (m-1)^2.
    var nodes: [10]helios_ir.NodeId = [helios_ir.NoNode; 10]
    for m in 0..10 {
        o := try LoptRunMN(a, &g, Trunc[i32](m), 10)
        Assert(o.kind == OutcomeKind.Exited && o.check == helios_ir.CheckKind.Int32 && o.frames.Len() == 1)
        Assert(o.frames[0].values[4] == HtW(Trunc[i32](m)) && o.frames[0].values[5] == HtW(Trunc[i32]((m - 1) * m * (2 * m - 1) / 6)))
        nodes[m] = o.node
    }
    for m in 0..4 {
        Assert(nodes[m] == nodes[m + 4])
        for j in 0..4 {
            Assert(j == m || nodes[m] != nodes[j])
        }
        Assert(nodes[m] != nodes[8])
    }
    Assert(nodes[8] == nodes[9])
}

test "L7-11 unrolling by 2 for a larger body; i <= n and the countdown unroll too" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    extra := "v40 = Int32Add:I32 v7, v5\n      v41 = Int32Add:I32 v40, v5\n      v42 = Int32Add:I32 v41, v5\n      v43 = Int32Add:I32 v42, v5\n      v44 = Int32Add:I32 v43, v5\n      v45 = Int32Add:I32 v44, v5"
    cases := [
        LoptUpCase(extra),
        LoptUnrollCase(start: "v4", cond: "Int32Le:B v7, v3", step: "v5", extra: "// no extra node"),
        // i = n; 0 < i; i--.
        LoptUnrollCase(start: "v3", cond: "Int32Lt:B v4, v7", step: "v6", extra: "// no extra node"),
    ]
    want := [2, 4, 4]
    ns := [i32(0), 1, 2, 3, 4, 5, 6, -1, 2147483647, -2147483648]
    ms := [i32(-1), 0, 1, 2, 3, 4, 5, 6]
    for i in 0..3 {
        before := try LoptUnrollGraph(a, cases[i])
        var g := try LoptUnrollGraph(a, cases[i])
        p := try LoptRunUnroll(a, mut g, DefaultStepBudget)
        Assert(p.Unrolled() == 1 && p.Factors()[0] == want[i] && (try LoopTestSsa(&g, a)))
        Assert(try LoptSameMN(a, &before, &g, ns[..], ms[..]))
    }
}

test "L7-11 unrolling leaves a loop with a call, a body above 50 nodes and a loop with no counted test" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    // A call in the body.
    var call := try LoptUnrollGraph(a, LoptUpCase("v40 = CallRuntime:T v0 #0x3"))
    Assert((try LoptRunUnroll(a, mut call, DefaultStepBudget)).Unrolled() == 0)
    // The test compares s, not an induction variable.
    var other := try LoptUnrollGraph(a, LoptUnrollCase(start: "v4", cond: "Int32Lt:B v20, v3", step: "v5", extra: "v40 = ConstInt32:I32"))
    Assert((try LoptRunUnroll(a, mut other, DefaultStepBudget)).Unrolled() == 0)
    // 50 more nodes in the body.
    var big := try LoptUnrollGraph(a, LoptUpCase("// no extra node"))
    t := big.Terminator(2)
    for _ in 0..LoptUnrollLimit {
        _ = try big.InsertBefore(t, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, helios_ir.NoInputs)
    }
    Assert((try LoptRunUnroll(a, mut big, DefaultStepBudget)).Unrolled() == 0)
}

// Loop optimization passes over `g` in pipeline order, each stepped with `budget`: peeling, then `LoopShape` again when
// it peeled (step 3), then overflow-check removal, strength reduction, load motion and unrolling (step 8).
LoptRunAll(a: &Arena, g: mut helios_ir.Graph, budget: int): layout.CompileError!void {
    var peel := try LoptPeel.New(a, &*g)
    _ = try RunStepped(mut peel, g, budget)
    if peel.Peeled() > 0 {
        var shape := try LoopShape.New(a, &*g)
        _ = try RunStepped(mut shape, g, budget)
    }
    _ = try LoptRunOverflow(a, g, budget)
    _ = try LoptRunStrength(a, g, budget)
    _ = try LoptRunLicm(a, g, budget)
    _ = try LoptRunUnroll(a, g, budget)
}

test "L7-11 unrolling stepped with budget 1 equals unstepped; the five passes in order keep the Outcome" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    k := LoptUpCase("// no extra node")
    var g1 := try LoptUnrollGraph(a, k)
    var g2 := try LoptUnrollGraph(a, k)
    _ = try LoptRunUnroll(a, mut g1, 1)
    _ = try LoptRunUnroll(a, mut g2, DefaultStepBudget)
    Assert((try PrintGraph(a, &g1)) == (try PrintGraph(a, &g2)))
    // The whole loop-optimization pipeline over the same loop, stepped and unstepped.
    before := try LoptUnrollGraph(a, k)
    var r1 := try LoptUnrollGraph(a, k)
    var r2 := try LoptUnrollGraph(a, k)
    try LoptRunAll(a, mut r1, 1)
    try LoptRunAll(a, mut r2, DefaultStepBudget)
    Assert((try PrintGraph(a, &r1)) == (try PrintGraph(a, &r2)) && (try LoopTestSsa(&r1, a)))
    ns := [i32(0), 1, 3, 4, 5, 9, 2147483647]
    ms := [i32(-1), 0, 1, 2, 3, 4, 8]
    Assert(try LoptSameMN(a, &before, &r1, ns[..], ms[..]))
}

// `for (i = s; COND; i += STEP) c++; return c` with s argument 0 and n argument 1, the header's branch BRANCH: the
// loops of the int32-end tests, which start next to 2^31 - 1 or -2^31 so their last iterations run within fuel.
const LoptEdgeText: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxInt32:I32 v0
      v2 = Param:T #0x5
      v3 = UnboxInt32:I32 v2
      v4 = ConstInt32:I32
      v5 = ConstInt32:I32 #0x1
      v6 = ConstInt32:I32 #STEP
      Jump -> b1
    b1 <- b0, b2:
      v7 = Phi:I32 v1, v10
      v20 = Phi:I32 v4, v22
      v8 = COND
      BRANCH
    b2 <- b1:
      v22 = Int32Add:I32 v20, v5
      v10 = Int32Add:I32 v7, v6
      Jump -> b1
    b3 <- b1:
      v12 = BoxInt32:T v20
      Return v12
    """

// One int32-end case: the placeholders, and a start and bound where the loop runs once but a 32-bit "f iterations
// remain" test (`i + 3c` wrapped) would let four iterations run.
struct LoptEdgeCase {
    cond: str
    step: str
    branch: str
    s: i32
    n: i32
}

test "L7-11 unrolling: the f-iterations-remain test is exact at int32's ends, for < > >=, steps 1 and 3, either edge" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    stay0 := "Branch v8 -> b2, b3"
    max: i32 = 2147483647
    min: i32 = -2147483648
    cases := [
        LoptEdgeCase(cond: "Int32Lt:B v7, v3", step: "0x1", branch: stay0, s: max - 1, n: max),
        LoptEdgeCase(cond: "Int32Lt:B v7, v3", step: "0x3", branch: stay0, s: max - 5, n: max - 2),
        // n < i: i > n, counting down.
        LoptEdgeCase(cond: "Int32Lt:B v3, v7", step: "0xffffffff", branch: stay0, s: min + 1, n: min),
        // n <= i: i >= n, counting down by 3.
        LoptEdgeCase(cond: "Int32Le:B v3, v7", step: "0xfffffffd", branch: stay0, s: min + 5, n: min + 3),
        // The staying edge second: leave when n <= i, so stay while i < n.
        LoptEdgeCase(cond: "Int32Le:B v3, v7", step: "0x1", branch: "Branch v8 -> b3, b2", s: max - 1, n: max),
    ]
    for c in cases {
        olds := ["COND", "STEP", "BRANCH"]
        news := [c.cond, c.step, c.branch]
        var before := try LoptParse(a, LoptEdgeText, olds[..], news[..])
        try LoopTestShape(mut before, a)
        var g := try LoptParse(a, LoptEdgeText, olds[..], news[..])
        try LoopTestShape(mut g, a)
        p := try LoptRunUnroll(a, mut g, DefaultStepBudget)
        Assert(p.Unrolled() == 1 && p.Factors()[0] == 4 && (try LoopTestSsa(&g, a)))
        // At the end: one iteration, as before.
        o := try LoptRunMN(a, &g, c.s, c.n)
        Assert(o.kind == OutcomeKind.Returned && o.value == HtW(1))
        // Trip counts 0 to 9 from the end and from 0, alike before and after.
        up := c.n > c.s
        for d in 0..10 {
            k := Trunc[i32](d)
            ends := if up { [c.n - k, c.n] } else { [c.n + k, c.n] }
            mids := if up { [i32(0), k] } else { [k, i32(0)] }
            for pair in [ends, mids] {
                o1 := try LoptRunMN(a, &before, pair[0], pair[1])
                o2 := try LoptRunMN(a, &g, pair[0], pair[1])
                Assert(o1.kind == OutcomeKind.Returned && RngSame(&o1, &o2))
            }
        }
    }
}

test "L7-11 unrolling: a header check runs once more into the remainder; a header write and a second exit refuse" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    ns := [i32(0), 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
    ms := [i32(-1), 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
    // A guard i != m in the header, before the test: it fails at i = m, the final test's visit (m = n) included.
    check := try LoptUnrollText.Replace(a, "v8 = COND", "v50 = Int32Ne:B v7, v1\n      v51 = Guard:- v50 !Int32 @fs0\n      v8 = COND")
    k := LoptUpCase("// no extra node")
    olds := ["START", "COND", "STEP", "EXTRA"]
    news := [k.start, k.cond, k.step, k.extra]
    var before := try LoptParse(a, check, olds[..], news[..])
    try LoopTestShape(mut before, a)
    var g := try LoptParse(a, check, olds[..], news[..])
    try LoopTestShape(mut g, a)
    Assert(RngCount(&g, helios_ir.Op.Guard) == 2 && (try LoptRunUnroll(a, mut g, DefaultStepBudget)).Unrolled() == 1)
    Assert(try LoptSameMN(a, &before, &g, ns[..], ms[..]))
    // A store in the header would run twice on the way into the remainder loop.
    store := try LoptUnrollText.Replace(a, "v8 = COND", "v50 = StoreGlobal:- v0 #0x1 {0x100000000000000}\n      v8 = COND")
    var w := try LoptParse(a, store, olds[..], news[..])
    try LoopTestShape(mut w, a)
    Assert((try LoptRunUnroll(a, mut w, DefaultStepBudget)).Unrolled() == 0)
    // A body that leaves the loop at i = m: two exits, so no single counted test.
    var two := RngParse(a, LoptBreakText)
    try LoopTestShape(mut two, a)
    Assert((try LoptRunUnroll(a, mut two, DefaultStepBudget)).Unrolled() == 0)
}

// `for (i = 0; i < n; i++) { if (i == m) return i; s += i * i }; return s`: a loop with two exits.
const LoptBreakText: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxInt32:I32 v0
      v2 = Param:T #0x5
      v3 = UnboxInt32:I32 v2
      v4 = ConstInt32:I32
      v5 = ConstInt32:I32 #0x1
      Jump -> b1
    b1 <- b0, b4:
      v7 = Phi:I32 v4, v10
      v20 = Phi:I32 v4, v22
      v8 = Int32Lt:B v7, v3
      Branch v8 -> b2, b3
    b2 <- b1:
      v30 = Int32Eq:B v7, v1
      Branch v30 -> b5, b4
    b4 <- b2:
      v21 = Int32Mul:I32 v7, v7
      v22 = Int32Add:I32 v20, v21
      v10 = Int32Add:I32 v7, v5
      Jump -> b1
    b3 <- b1:
      v12 = BoxInt32:T v20
      Return v12
    b5 <- b2:
      v13 = BoxInt32:T v7
      Return v13
    """

test "L7-11 unrolling a loop with its Poll: each copy keeps a poll whose frame state names that copy's i" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    k := LoptUpCase("v40 = Poll:- {0x0} @fs0")
    before := try LoptUnrollGraph(a, k)
    var g := try LoptUnrollGraph(a, k)
    p := try LoptRunUnroll(a, mut g, DefaultStepBudget)
    // The poll makes the body 11 nodes, so the factor is 2.
    Assert(p.Unrolled() == 1 && p.Factors()[0] == 2 && (try LoopTestSsa(&g, a)))
    // Two copies and the remainder: three polls, each naming its own i (register 0 of the frame state).
    Assert(RngCount(&g, helios_ir.Op.Poll) == 3)
    var named: [3]helios_ir.NodeId = [helios_ir.NoNode; 3]
    for j in 0..3 {
        poll := RngFind(&g, helios_ir.Op.Poll, j)
        named[j] = g.FrameStateValue(g.NodeAt(poll).frame_state, 4)
        Assert(g.Op(named[j]) == helios_ir.Op.Phi)
        for q in 0..j {
            Assert(named[q] != named[j])
        }
    }
    ns := [i32(0), 1, 3, 4, 5, 9, 10]
    ms := [i32(-1), 0, 1, 2, 3, 4, 8]
    Assert(try LoptSameMN(a, &before, &g, ns[..], ms[..]))
}

test "L7-11 unrolling: step Int32Min countdown stays exact in LoptRemainTest" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    olds := ["COND", "STEP", "BRANCH"]
    for step_hex in ["0x80000000", "0xc0000000"] {
        news := ["Int32Lt:B v3, v7", step_hex, "Branch v8 -> b2, b3"]
        var before := try LoptParse(a, LoptEdgeText, olds[..], news[..])
        try LoopTestShape(mut before, a)
        var g := try LoptParse(a, LoptEdgeText, olds[..], news[..])
        try LoopTestShape(mut g, a)
        p := try LoptRunUnroll(a, mut g, DefaultStepBudget)
        Assert(p.Unrolled() == 1 && (try LoopTestSsa(&g, a)))
        max: i32 = 2147483647
        min: i32 = -2147483648
        // Terminating cases: step preserves signed exit count.
        for pair in [[max, i32(0)], [max, i32(-1)], [i32(0), min]] {
            o1 := try LoptRunMN(a, &before, pair[0], pair[1])
            o2 := try LoptRunMN(a, &g, pair[0], pair[1])
            Assert(o1.kind == OutcomeKind.Returned && RngSame(&o1, &o2))
        }
        // Exhaustive boundary equivalence (including two's-complement period-2 wraparound loops).
        for s in [i32(0), 1, max - 1, max] {
            for n in [min, min + 1, -2, -1, 0, 1] {
                o1 := try LoptRunMN(a, &before, s, n)
                o2 := try LoptRunMN(a, &g, s, n)
                Assert(RngSame(&o1, &o2))
            }
        }
    }
}

LoptBuildBadChunkGraph(a: &Arena): layout.CompileError!helios_ir.Graph from a {
    var bad := helios_ir.Graph.New(a)
    b0 := try bad.AddBlock()
    b1 := try bad.AddBlock()
    b2 := try bad.AddBlock()
    b3 := try bad.AddBlock()
    b4 := try bad.AddBlock()
    b5 := try bad.AddBlock()
    b6 := try bad.AddBlock()
    p_n := try bad.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    n_i := try bad.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p_n][..])
    c0 := try bad.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    c1 := try bad.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    kneg := try bad.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 0xFFFF_FFFF_8000_0000, helios_ir.NoInputs)
    _ = try bad.SetJump(b0, b1)

    oi := try bad.AddPhi(b1, helios_ir.Rep.Int32)
    oc := try bad.AddPhi(b1, helios_ir.Rep.Int32)
    ocond := try bad.Add(b1, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [oi, n_i][..])
    _ = try bad.SetBranch(b1, ocond, b2, b5)

    // Inner preheader `b2`: computes `bound = oi + (-2147483648)` via Word64Add (NOT TryStripMine!)
    oi64 := try bad.Add(b2, helios_ir.Op.Int32ToWord64, helios_ir.Rep.Word64, [oi][..])
    sum64 := try bad.Add(b2, helios_ir.Op.Word64Add, helios_ir.Rep.Word64, [oi64, kneg][..])
    bnd := try bad.Add(b2, helios_ir.Op.Word64ToInt32, helios_ir.Rep.Int32, [sum64][..])
    _ = try bad.SetJump(b2, b3)

    // Inner header `b3`
    ii := try bad.AddPhi(b3, helios_ir.Rep.Int32)
    ic := try bad.AddPhi(b3, helios_ir.Rep.Int32)
    icond := try bad.Add(b3, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [ii, bnd][..])
    _ = try bad.SetBranch(b3, icond, b4, b6)

    ii_next := try bad.Add(b4, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [ii, c1][..])
    ic_next := try bad.Add(b4, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [ic, c1][..])
    _ = try bad.SetJump(b4, b3)
    try bad.SetInputs(ii, [oi, ii_next][..])
    try bad.SetInputs(ic, [oc, ic_next][..])

    oi_next := try bad.Add(b6, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [oi, c1][..])
    _ = try bad.SetJump(b6, b1)
    try bad.SetInputs(oi, [c0, oi_next][..])
    try bad.SetInputs(oc, [c0, ic][..])

    ret_v := try bad.Add(b5, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [oc][..])
    _ = try bad.SetReturn(b5, ret_v)
    return bad
}

test "V1 review [B5]: LoptIsNonNegChunkBound rejects arbitrary Word64Add bounds and accepts real TryStripMine chunks" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    var before := try LoptBuildBadChunkGraph(a)
    var bad := try LoptBuildBadChunkGraph(a)
    try LoopTestShape(mut bad, a)
    _ = try LoptRunUnroll(a, mut bad, DefaultStepBudget)
    // At N = 1: outer runs once with oi = 0, bnd = INT32_MIN, inner must execute 0 times and return 0!
    o1 := try LoptRunMN(a, &before, 1, 0)
    o2 := try LoptRunMN(a, &bad, 1, 0)
    Assert(o1.kind == OutcomeKind.Returned && o1.value == HtW(0) && RngSame(&o1, &o2))

    // Positive case: a real `TryStripMine` inner chunk loop starting at 0 activates the exact 32-bit `Int32Sub`
    // preheader remain-test path and matches the original loop across chunk boundaries.
    sm_text := """
        b0:
          v0 = Param:T #0x4
          v1 = UnboxInt32:I32 v0
          v2 = Param:T #0x5
          v3 = UnboxInt32:I32 v2
          v4 = ConstInt32:I32
          v5 = ConstInt32:I32 #0x1
          Jump -> b1
        b1 <- b0, b2:
          v7 = Phi:I32 v4, v10
          v20 = Phi:I32 v4, v22
          v8 = Int32Lt:B v7, v3
          Branch v8 -> b2, b3
        b2 <- b1:
          v22 = Int32Add:I32 v20, v7
          v10 = Int32Add:I32 v7, v5
          v60 = Poll:- {0x0} @fs1
          Jump -> b1
        b3 <- b1:
          v12 = BoxInt32:T v20
          Return v12
        fs1 = 0 4 - - [v0, v0, v0, v0, v10, v22]
        """
    var sm_orig := RngParse(a, sm_text)
    var sm := RngParse(a, sm_text)
    try LoopTestShape(mut sm, a)
    var sink := try LoptGlobalSink.New(a, &sm)
    _ = try RunStepped(mut sink, mut sm, DefaultStepBudget)
    Assert(sink.Sunk() == 1)
    try LoopTestShape(mut sm, a)
    sfacts := try LoptFacts.Build(a, &sm)
    var matched_inner := false
    for li in 0..sfacts.tree.Count() {
        if plan := LoptCountedPlan(&sm, &sfacts, Trunc[u32](li)) {
            if plan.bound_nonneg {
                matched_inner = true
            }
        }
    }
    Assert(matched_inner)
    pu := try LoptRunUnroll(a, mut sm, DefaultStepBudget)
    Assert(pu.Unrolled() >= 1 && (try LoopTestSsa(&sm, a)))
    for n in [i32(0), 1, 3, 4, 5, 1023, 1024, 1025] {
        inputs := HtInputs(HtW(0), HtW(n))
        var m1 := try Model.New(a, 13, 50_000)
        var m2 := try Model.New(a, 13, 50_000)
        r1 := try Run(a, &sm_orig, inputs[..], mut m1)
        r2 := try Run(a, &sm, inputs[..], mut m2)
        Assert(r1.kind == OutcomeKind.Returned && RngSame(&r1, &r2))
    }
}
