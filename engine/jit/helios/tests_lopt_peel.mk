// Why: Loop peeling must peel one iteration when an invariant check runs on every iteration or a header phi mixes boxed representations, while skipping unprofitable or oversized loops.
// What: `LoptPeelText`, `LoptPeelEvery`, `LoptMixedText`, helpers (`LoptShapedParse`, `LoptPeelGraph`, `LoptRunPeel`, `LoptSameBoth`), and 5 `test` blocks.
// How: Runs `LoopShape` followed by loop peeling on text-IR fixtures, asserting peeled dominance, representation-mismatch triggers, 200-node size caps, stepped parity, and identical interpreter outcomes.

import helios_ir
import layout
import oct_heap.word

// `for (i = 0; i < n; i++) { EVERY; if (i & 1) CHECK }; return i` with x argument 0, n argument 1: EVERY runs on
// every iteration, CHECK on odd ones.
const LoptPeelText: str = """
    b0:
      v0 = Param:T #0x4
      v2 = Param:T #0x5
      v3 = UnboxInt32:I32 v2
      v4 = ConstInt32:I32
      v5 = ConstInt32:I32 #0x1
      Jump -> b1
    b1 <- b0, b5:
      v7 = Phi:I32 v4, v10
      v8 = Int32Lt:B v7, v3
      Branch v8 -> b2, b6
    b2 <- b1:
      EVERY
      v13 = Int32And:I32 v7, v5
      v14 = Int32Eq:B v13, v5
      Branch v14 -> b3, b4
    b3 <- b2:
      CHECK
      Jump -> b5
    b4 <- b2:
      Jump -> b5
    b5 <- b3, b4:
      v10 = Int32Add:I32 v7, v5
      Jump -> b1
    b6 <- b1:
      v12 = BoxInt32:T v7
      Return v12
    floating:
      v32 = TagTest:B v0 #0x0
      v33 = TagTest:B v7 #0x0
    fs0 = 0 4 - - [v0, v0, v0, v0, v7]
    """

// The guard on x every iteration runs, below the exit test.
const LoptPeelEvery: str = "v31 = Guard:- v32 !Int32 @fs0"

// `x = 0; for (i = 0; i < n; i++) x = i + 0.0; return x`: the phi x enters as a boxed int32 and comes back a boxed
// double.
const LoptMixedText: str = """
    b0:
      v2 = Param:T #0x5
      v3 = UnboxInt32:I32 v2
      v4 = ConstInt32:I32
      v5 = ConstInt32:I32 #0x1
      v6 = BoxInt32:T v4
      Jump -> b1
    b1 <- b0, b2:
      v7 = Phi:I32 v4, v10
      v20 = Phi:T v6, v22
      v8 = Int32Lt:B v7, v3
      Branch v8 -> b2, b3
    b2 <- b1:
      v21 = Int32ToFloat64:F64 v7
      v22 = BoxFloat64:T v21
      v10 = Int32Add:I32 v7, v5
      Jump -> b1
    b3 <- b1:
      Return v20
    """

// Parses `text` and shapes its loops.
LoptShapedParse(a: &Arena, text: str): layout.CompileError!helios_ir.Graph from a {
    var g := RngParse(a, text)
    try LoopTestShape(mut g, a)
    return g
}

// The shaped peeling graph with `every` and `check` in place of EVERY and CHECK.
LoptPeelGraph(a: &Arena, every: str, check: str): layout.CompileError!helios_ir.Graph from a {
    var g := try LoptParse(a, LoptPeelText, ["EVERY", "CHECK"][..], [every, check][..])
    try LoopTestShape(mut g, a)
    return g
}

// Runs peeling over `g` with `budget`, then `LoopShape`; the number of loops peeled.
LoptRunPeel(a: &Arena, g: mut helios_ir.Graph, budget: int): layout.CompileError!int {
    var p := try LoptPeel.New(a, &*g)
    _ = try RunStepped(mut p, g, budget)
    if p.Peeled() > 0 {
        try LoopTestShape(g, a)
    }
    return p.Peeled()
}

// True when `g1` and `g2` agree for x an int32 and x undefined, over `LoptSameOn`'s trip counts.
LoptSameBoth(a: &Arena, g1: &helios_ir.Graph, g2: &helios_ir.Graph): layout.CompileError!bool {
    return (try LoptSameOn(a, g1, g2, HtW(5))) && (try LoptSameOn(a, g1, g2, word.Undefined))
}

test "L7-11 peeling: an invariant check every iteration runs peels one iteration, whose copy dominates the loop's" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    before := try LoptPeelGraph(a, LoptPeelEvery, "v34 = ConstInt32:I32")
    var g := try LoptPeelGraph(a, LoptPeelEvery, "v34 = ConstInt32:I32")
    nb := g.BlockCount()
    Assert((try LoptRunPeel(a, mut g, DefaultStepBudget)) == 1 && g.BlockCount() > nb && (try LoopTestSsa(&g, a)))
    // The loop still has its preheader and dedicated exits after reshaping.
    f := try LoptFacts.Build(a, &g)
    Assert(f.tree.Count() == 1 && LoptShaped(&g, &f.tree, 0))
    // Two copies of the guard: the peeled iteration's, outside the loop, dominates the loop's (so check elimination removes it).
    Assert(RngCount(&g, helios_ir.Op.Guard) == 2)
    g0 := g.NodeAt(RngFind(&g, helios_ir.Op.Guard, 0)).block
    g1 := g.NodeAt(RngFind(&g, helios_ir.Op.Guard, 1)).block
    inner := if f.tree.Contains(0, g0) { g0 } else { g1 }
    outer := if inner == g0 { g1 } else { g0 }
    Assert(f.tree.Contains(0, inner) && !f.tree.Contains(0, outer) && f.dom.Dominates(outer, inner))
    Assert(try LoptSameBoth(a, &before, &g))
    // On a non-int32 x, both exit at i = 0, in the peeled iteration.
    inputs := HtInputs(word.Undefined, HtW(5))
    var m := try Model.New(a, 13, 6000)
    e := try Run(a, &g, inputs[..], mut m)
    Assert(e.kind == OutcomeKind.Exited && e.check == helios_ir.CheckKind.Int32 && e.frames[0].values[4] == HtW(0))
}

test "L7-11 peeling: no peel for a check on some iterations, on a varying value, with none, or above 200 nodes" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    nothing := "v30 = ConstInt32:I32"
    // The invariant check on odd iterations only: its peeled copy would dominate nothing in the loop.
    var odd := try LoptPeelGraph(a, nothing, "v31 = Guard:- v32 !Int32 @fs0")
    Assert((try LoptRunPeel(a, mut odd, DefaultStepBudget)) == 0)
    // The check on a varying value (i's tag) on every iteration.
    var vary := try LoptPeelGraph(a, "v31 = Guard:- v33 !Int32 @fs0", "v34 = ConstInt32:I32")
    Assert((try LoptRunPeel(a, mut vary, DefaultStepBudget)) == 0)
    // No check at all.
    var bare := try LoptPeelGraph(a, nothing, "v31 = ConstInt32:I32")
    Assert((try LoptRunPeel(a, mut bare, DefaultStepBudget)) == 0)
    // The candidate with 200 more placed nodes in its body.
    var big := try LoptPeelGraph(a, LoptPeelEvery, "v34 = ConstInt32:I32")
    t := big.Terminator(4)
    for _ in 0..LoptPeelLimit {
        _ = try big.InsertBefore(t, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, helios_ir.NoInputs)
    }
    Assert((try LoptRunPeel(a, mut big, DefaultStepBudget)) == 0)
    // The candidate with 200 detached pure nodes over i, which a copy of the loop holds too (step 3 runs before
    // elaboration places them).
    var pure := try LoptPeelGraph(a, LoptPeelEvery, "v34 = ConstInt32:I32")
    var x := pure.FirstPhi(1)
    one := RngFind(&pure, helios_ir.Op.ConstInt32, 1)
    for _ in 0..LoptPeelLimit {
        x = try pure.Add(helios_ir.NoBlock, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [x, one][..])
    }
    Assert((try LoptRunPeel(a, mut pure, DefaultStepBudget)) == 0)
}

test "L7-11 peeling: a tagged phi entering as an int32 box and coming back a double box peels one iteration" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    before := try LoptShapedParse(a, LoptMixedText)
    var g := try LoptShapedParse(a, LoptMixedText)
    Assert((try LoptRunPeel(a, mut g, DefaultStepBudget)) == 1 && (try LoopTestSsa(&g, a)))
    Assert(try LoptSameOn(a, &before, &g, HtObj(9)))
    // After the peel the loop's x phi enters with the peeled copy's double.
    f := try LoptFacts.Build(a, &g)
    Assert(!LoptHasMixedPhi(&g, &f.tree, 0))
}

test "L7-11 peeling: no peel for a value carried unchanged, a back-edge value that is no box, or an unboxed phi" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    phi := "v20 = Phi:T v6, v22"
    box := "v22 = BoxFloat64:T v21"
    cases := [
        // x's back-edge value is x itself: the loop carries the int32 box unchanged.
        [phi, "v20 = Phi:T v6, v20", box, box],
        // x's back-edge value is a tagged parameter, boxed from nothing a peel could make uniform.
        [phi, phi, box, "v22 = Copy:T v2"],
        // x is a double phi: its entry is converted once, before the loop, and nothing in the loop is boxed.
        [phi, "v20 = Phi:F64 v6, v22", box, "v22 = Float64Add:F64 v21, v6"],
    ]
    for k in 0..3 {
        c := cases[k]
        var text := try LoptMixedText.Replace(a, c[0], c[1])
        text = try text.Replace(a, c[2], c[3])
        if k == 2 {
            text = try text.Replace(a, "v6 = BoxInt32:T v4", "v6 = Int32ToFloat64:F64 v4")
            text = try text.Replace(a, "Return v20", "v23 = BoxFloat64:T v20\n      Return v23")
        }
        before := try LoptShapedParse(a, text)
        var g := try LoptShapedParse(a, text)
        Assert((try LoptRunPeel(a, mut g, DefaultStepBudget)) == 0)
        Assert(try LoptSameOn(a, &before, &g, HtObj(9)))
    }
}

test "L7-11 peeling stepped with budget 1 equals unstepped" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var every := try LoptPeelText.Replace(a, "EVERY", LoptPeelEvery)
    every = try every.Replace(a, "CHECK", "v34 = ConstInt32:I32")
    for text in [every, LoptMixedText] {
        var g1 := try LoptShapedParse(a, text)
        var g2 := try LoptShapedParse(a, text)
        Assert((try LoptRunPeel(a, mut g1, 1)) == (try LoptRunPeel(a, mut g2, DefaultStepBudget)))
        Assert((try PrintGraph(a, &g1)) == (try PrintGraph(a, &g2)))
    }
}
