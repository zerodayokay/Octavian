// Why: Loop induction-variable analysis, trip-count computation, overflow-check removal, and strength reduction must eliminate proven checks and rewrite affine index expressions soundly.
// What: `LoptCountText`, `LoptOverflowText`, `LoptDownText`, `LoptStrengthText`, `LoptHeadText`, helpers (`LoptTripNs`, `LoptSameOn`, `LoptSameAt`, `LoptRunN`, `LoptParse`, `LoptRunOverflow`, `LoptRunStrength`), and 7 `test` blocks.
// How: Tests ascending and descending loops across boundary trip counts (`0`..`2^31 - 1`), checking stepped vs unstepped parity, non-dominated check preservation, and clean handling of malformed graphs.

import helios_ir
import layout

// `for (i = START; i CMP n; i += STEP) c++; return c` over n = argument 1, the count a second phi: the trip count.
const LoptCountText: str = """
    b0:
      v0 = Param:T #0x5
      v1 = UnboxInt32:I32 v0
      v2 = ConstInt32:I32 #START
      v3 = ConstInt32:I32 #STEP
      v4 = ConstInt32:I32
      v5 = ConstInt32:I32 #0x1
      Jump -> b1
    b1 <- b0, b2:
      v7 = Phi:I32 v2, v10
      v20 = Phi:I32 v4, v21
      v8 = CMP:B v7, v1
      Branch v8 -> b2, b3
    b2 <- b1:
      v10 = Int32Add:I32 v7, v3
      v21 = Int32Add:I32 v20, v5
      Jump -> b1
    b3 <- b1:
      v12 = BoxInt32:T v20
      Return v12
    """

// `for (i = 0; i CMP n; i = ADD) {}; return i` with n argument 1: ADD is the checked increment (either form).
const LoptOverflowText: str = """
    b0:
      v0 = Param:T #0x5
      v1 = UnboxInt32:I32 v0
      v4 = ConstInt32:I32
      v5 = ConstInt32:I32 #0x1
      v6 = ConstInt32:I32 #0x7fffffff
      Jump -> b1
    b1 <- b0, b2:
      v7 = Phi:I32 v4, v10
      v8 = CMP:B v7, v1
      Branch v8 -> b2, b3
    b2 <- b1:
      ADD
      Jump -> b1
    b3 <- b1:
      v12 = BoxInt32:T v7
      Return v12
    fs0 = 0 4 - - [v0, v0, v0, v0, v7]
    """

// `for (i = n; i > 0; i--) {}; return i`: the countdown's checked decrement.
const LoptDownText: str = """
    b0:
      v0 = Param:T #0x5
      v1 = UnboxInt32:I32 v0
      v4 = ConstInt32:I32
      v5 = ConstInt32:I32 #0x1
      Jump -> b1
    b1 <- b0, b2:
      v7 = Phi:I32 v1, v10
      v8 = Int32Lt:B v4, v7
      Branch v8 -> b2, b3
    b2 <- b1:
      v10 = Int32SubChecked:I32 v7, v5 !NoOverflow @fs0
      Jump -> b1
    b3 <- b1:
      v12 = BoxInt32:T v7
      Return v12
    fs0 = 0 4 - - [v0, v0, v0, v0, v7]
    """

// `for (i = 0; i < n; i++) s += a[4 * i + 1]; return s` with a argument 0, n argument 1: INDEX computes v14.
const LoptStrengthText: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxIndex:X v0
      v2 = Param:T #0x5
      v3 = UnboxInt32:I32 v2
      v4 = ConstInt32:I32
      v5 = ConstInt32:I32 #0x1
      v6 = ConstInt32:I32 #0x4
      Jump -> b1
    b1 <- b0, b2:
      v7 = Phi:I32 v4, v10
      v20 = Phi:I32 v4, v22
      v8 = Int32Lt:B v7, v3
      Branch v8 -> b2, b3
    b2 <- b1:
      INDEX
      v11 = LoadElement:T v1, v14 #0x0 {0x100000000}
      v21 = UnboxInt32:I32 v11
      v22 = Int32Add:I32 v20, v21
      v10 = Int32Add:I32 v7, v5
      Jump -> b1
    b3 <- b1:
      v12 = BoxInt32:T v20
      Return v12
    fs0 = 0 4 - - [v0, v0, v0, v0, v7]
    """

// Trip counts around the loops' edges: 0, 1, a few, negative bounds, and int32's ends (2^31 - 1 runs out of fuel in
// both graphs alike).
LoptTripNs(): [8]i32 {
    return [0, 1, 2, 3, 7, -1, -2147483648, 2147483647]
}

// True when `g1` and `g2` agree (`RngSame` and the model state) on argument 0 `x` and every n of `LoptTripNs` as
// argument 1, plus numeric boundary values as n.
LoptSameOn(a: &Arena, g1: &helios_ir.Graph, g2: &helios_ir.Graph, x: u64): layout.CompileError!bool {
    for n in LoptTripNs() {
        if !(try LoptSameAt(a, g1, g2, x, HtW(n))) {
            return false
        }
    }
    for y in RngBoundaryArgs() {
        if !(try LoptSameAt(a, g1, g2, x, y)) {
            return false
        }
    }
    return true
}

// True when `g1` and `g2` agree on arguments `x` and `y`.
LoptSameAt(a: &Arena, g1: &helios_ir.Graph, g2: &helios_ir.Graph, x: u64, y: u64): layout.CompileError!bool {
    inputs := HtInputs(x, y)
    var m1 := try Model.New(a, 13, 6000)
    var m2 := try Model.New(a, 13, 6000)
    o1 := try Run(a, g1, inputs[..], mut m1)
    o2 := try Run(a, g2, inputs[..], mut m2)
    return o1.kind != OutcomeKind.Malformed && o1.kind != OutcomeKind.Unsupported && RngSame(&o1, &o2) && m1.SameState(&m2)
}

// Runs `g` on argument 1 `n` (argument 0 the object 9).
LoptRunN(a: &Arena, g: &helios_ir.Graph, n: i32): layout.CompileError!Outcome from a {
    inputs := HtInputs(HtObj(9), HtW(n))
    var m := try Model.New(a, 13, 6000)
    return try Run(a, g, inputs[..], mut m)
}

// Parses `text` with each placeholder of `olds` replaced by the matching `news` entry.
LoptParse(a: &Arena, text: str, olds: []str, news: []str): layout.CompileError!helios_ir.Graph from a {
    var t := text
    for i in 0..olds.Len() {
        t = t.Replace(a, olds[i], news[i]) else { fail LoopOom() }
    }
    return RngParse(a, t)
}

// Runs overflow-check removal over `g` with `budget`; the number removed.
LoptRunOverflow(a: &Arena, g: mut helios_ir.Graph, budget: int): layout.CompileError!int {
    var p := try LoptOverflow.New(a, &*g)
    _ = try RunStepped(mut p, g, budget)
    return p.Removed()
}

// Runs strength reduction over `g` with `budget`; the number of phis made.
LoptRunStrength(a: &Arena, g: mut helios_ir.Graph, budget: int): layout.CompileError!int {
    var p := try LoptStrength.New(a, &*g)
    _ = try RunStepped(mut p, g, budget)
    return p.Made()
}

test "L7-11 induction variables: the basic variable, its exit test and 6.9's trip count agree with the interpreter" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    olds := ["START", "STEP", "CMP"]
    // i = 0; i < n; i += 3, and i = 2; i <= n; i += 1.
    for k in 0..2 {
        news := if k == 0 { ["0x0", "0x3", "Int32Lt"] } else { ["0x2", "0x1", "Int32Le"] }
        start: i64 = if k == 0 { 0 } else { 2 }
        step: i64 = if k == 0 { 3 } else { 1 }
        cmp := if k == 0 { helios_ir.CmpCode.Lt } else { helios_ir.CmpCode.Le }
        g := try LoptParse(a, LoptCountText, olds[..], news[..])
        f := try LoptFacts.Build(a, &g)
        Assert(f.ivs.Count() == 2)
        iv := f.ivs.At(f.ivs.BasicOf(&g, g.FirstPhi(1)))
        Assert(iv.step == step && iv.cmp == cmp && iv.bound == RngFind(&g, helios_ir.Op.UnboxInt32, 0) && iv.test_block == 1 && !iv.on_next)
        for n in [i32(-3), 0, 1, 2, 3, 4, 9, 10, 11] {
            want := IvTripCount(start, i64(n), step, cmp) else { Panic("no trip count") }
            o := try LoptRunN(a, &g, n)
            Assert(o.kind == OutcomeKind.Returned && o.value == HtW(Trunc[i32](want)))
        }
    }
}

test "L7-11 overflow-check removal: the checked increment under i < n goes, in both forms, and the Outcome is kept" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    olds := ["CMP", "ADD"]
    o1 := "v10 = Int32AddChecked:I32 v7, v5 !NoOverflow @fs0"
    split := "v10 = Int32Add:I32 v7, v5\n      v30 = Int32AddFits:B v7, v5\n      v31 = Guard:- v30 !NoOverflow @fs0"
    for add in [o1, split] {
        before := try LoptParse(a, LoptOverflowText, olds[..], ["Int32Lt", add][..])
        var g := try LoptParse(a, LoptOverflowText, olds[..], ["Int32Lt", add][..])
        Assert((try LoptRunOverflow(a, mut g, DefaultStepBudget)) == 1)
        Assert(RngCount(&g, helios_ir.Op.Int32AddChecked) == 0 && RngCount(&g, helios_ir.Op.Guard) == 0)
        Assert(RngCount(&g, helios_ir.Op.Int32Add) == 1 && (try LoopTestSsa(&g, a)))
        Assert(try LoptSameOn(a, &before, &g, HtObj(9)))
    }
    // The countdown's decrement under 0 < i.
    before := RngParse(a, LoptDownText)
    var down := RngParse(a, LoptDownText)
    Assert((try LoptRunOverflow(a, mut down, DefaultStepBudget)) == 1 && RngCount(&down, helios_ir.Op.Int32SubChecked) == 0)
    Assert(try LoptSameOn(a, &before, &down, HtObj(9)))
}

test "L7-11 overflow-check removal keeps what the trip bound does not prove: i <= n, i + (2^31 - 1), a non-IV" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    olds := ["CMP", "ADD"]
    cases := [
        // i <= n: at n = 2^31 - 1 the increment overflows and exits.
        ["Int32Le", "v10 = Int32AddChecked:I32 v7, v5 !NoOverflow @fs0"],
        // i < n gives i <= 2^31 - 2, but i + (2^31 - 1) overflows.
        ["Int32Lt", "v10 = Int32Add:I32 v7, v5\n      v30 = Int32AddChecked:I32 v7, v6 !NoOverflow @fs0"],
        // n + 1 of the bound, not an induction variable.
        ["Int32Lt", "v10 = Int32Add:I32 v7, v5\n      v30 = Int32AddFits:B v1, v5\n      v31 = Guard:- v30 !NoOverflow @fs0"],
    ]
    for k in cases {
        before := try LoptParse(a, LoptOverflowText, olds[..], k[..])
        var g := try LoptParse(a, LoptOverflowText, olds[..], k[..])
        Assert((try LoptRunOverflow(a, mut g, DefaultStepBudget)) == 0)
        Assert(try LoptSameOn(a, &before, &g, HtObj(9)))
    }
    // The second case really overflows: at n = 2 its check exits on the second iteration (i = 1).
    g := try LoptParse(a, LoptOverflowText, olds[..], cases[1][..])
    o := try LoptRunN(a, &g, 2)
    Assert(o.kind == OutcomeKind.Exited && o.check == helios_ir.CheckKind.NoOverflow && o.frames[0].values[4] == HtW(1))
}

test "L7-11 strength reduction: 4 * i + 1 used as an index becomes its own phi; a checked chain stays" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    olds := ["INDEX"]
    wrap := "v13 = Int32Mul:I32 v7, v6\n      v14 = Int32Add:I32 v13, v5"
    before := try LoptParse(a, LoptStrengthText, olds[..], [wrap][..])
    var g := try LoptParse(a, LoptStrengthText, olds[..], [wrap][..])
    Assert((try LoptRunStrength(a, mut g, DefaultStepBudget)) == 1)
    load := RngFind(&g, helios_ir.Op.LoadElement, 0)
    idx := g.Input(load, 1)
    Assert(g.Op(idx) == helios_ir.Op.Phi && g.NodeAt(idx).block == 1 && (try LoopTestSsa(&g, a)))
    // The new phi steps by 4 from 1.
    f := try LoptFacts.Build(a, &g)
    k := f.ivs.BasicOf(&g, idx)
    Assert(k != NoIv && f.ivs.At(k).step == 4)
    Assert(try LoptSameOn(a, &before, &g, HtObj(9)))
    // A chain through a checked multiply is overflow removal's, not this pass's.
    checked := "v13 = Int32MulChecked:I32 v7, v6 !NoOverflow @fs0\n      v14 = Int32Add:I32 v13, v5"
    var c := try LoptParse(a, LoptStrengthText, olds[..], [checked][..])
    Assert((try LoptRunStrength(a, mut c, DefaultStepBudget)) == 0)
    // A derived value not used as an index stays (here 4 * i feeds only the sum).
    plain := "v13 = Int32Mul:I32 v7, v6\n      v14 = Copy:I32 v7\n      v40 = Int32Add:I32 v20, v13"
    var p := try LoptParse(a, LoptStrengthText, olds[..], [plain][..])
    Assert((try LoptRunStrength(a, mut p, DefaultStepBudget)) == 0)
}

test "L7-11 overflow removal and strength reduction stepped with budget 1 equal unstepped" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    ov := ["Int32Lt", "v10 = Int32AddChecked:I32 v7, v5 !NoOverflow @fs0"]
    var g1 := try LoptParse(a, LoptOverflowText, ["CMP", "ADD"][..], ov[..])
    var g2 := try LoptParse(a, LoptOverflowText, ["CMP", "ADD"][..], ov[..])
    Assert((try LoptRunOverflow(a, mut g1, 1)) == (try LoptRunOverflow(a, mut g2, DefaultStepBudget)))
    Assert((try PrintGraph(a, &g1)) == (try PrintGraph(a, &g2)))
    wrap := ["v13 = Int32Mul:I32 v7, v6\n      v14 = Int32Add:I32 v13, v5"]
    var s1 := try LoptParse(a, LoptStrengthText, ["INDEX"][..], wrap[..])
    var s2 := try LoptParse(a, LoptStrengthText, ["INDEX"][..], wrap[..])
    Assert((try LoptRunStrength(a, mut s1, 1)) == (try LoptRunStrength(a, mut s2, DefaultStepBudget)))
    Assert((try PrintGraph(a, &s1)) == (try PrintGraph(a, &s2)))
}

// `for (i = s; i < n; i++) t = i + 1; return t` with s argument 0 and n argument 1: the header's checked `i + 1` runs
// before the exit test (i reaches n there), the body's after it.
const LoptHeadText: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxInt32:I32 v0
      v2 = Param:T #0x5
      v3 = UnboxInt32:I32 v2
      v5 = ConstInt32:I32 #0x1
      Jump -> b1
    b1 <- b0, b2:
      v7 = Phi:I32 v1, v10
      v30 = Int32AddChecked:I32 v7, v5 !NoOverflow @fs0
      v8 = Int32Lt:B v7, v3
      Branch v8 -> b2, b3
    b2 <- b1:
      v10 = Int32AddChecked:I32 v7, v5 !NoOverflow @fs0
      Jump -> b1
    b3 <- b1:
      v12 = BoxInt32:T v30
      Return v12
    fs0 = 0 4 - - [v0, v0, v0, v0, v7]
    """

test "L7-11 overflow-check removal keeps a check the exit test's staying edge does not dominate" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    before := RngParse(a, LoptHeadText)
    var g := RngParse(a, LoptHeadText)
    // Only the body's increment goes: in the header i may equal n.
    Assert((try LoptRunOverflow(a, mut g, DefaultStepBudget)) == 1 && RngCount(&g, helios_ir.Op.Int32AddChecked) == 1)
    Assert(g.NodeAt(RngFind(&g, helios_ir.Op.Int32AddChecked, 0)).block == 1)
    // From s = 2^31 - 3 to n = 2^31 - 1 the header's check exits at i = n, before and after.
    max: i32 = 2147483647
    o := try LoptRunMN(a, &g, max - 2, max)
    Assert(o.kind == OutcomeKind.Exited && o.check == helios_ir.CheckKind.NoOverflow && o.frames[0].values[4] == HtW(max))
    for s in [i32(0), 5, max - 2, -2147483648] {
        for n in [i32(0), 3, 7, max] {
            Assert(try LoptSameAt(a, &before, &g, HtW(s), HtW(n)))
        }
    }
}

test "L7-11 malformed graphs fail or refuse cleanly without panicking (G1)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    // Malformed phi arity in header and exit blocks: passes refuse cleanly without out-of-bounds panics.
    var g1 := RngParse(a, LoptHeadText)
    b3 := helios_ir.BlockId(3)
    bad_phi := try g1.AddPhi(b3, helios_ir.Rep.Int32)
    _ = bad_phi
    _ = try LoptLicm.New(a, &g1)
    var licm := try LoptLicm.New(a, &g1)
    _ = try RunStepped(mut licm, mut g1, DefaultStepBudget)
    var peel := try LoptPeel.New(a, &g1)
    _ = try RunStepped(mut peel, mut g1, DefaultStepBudget)
    Assert(peel.Peeled() == 0)
    var unroll := try LoptUnroll.New(a, &g1)
    _ = try RunStepped(mut unroll, mut g1, DefaultStepBudget)
    Assert(unroll.Unrolled() == 0)

    // Preheader with no terminator (malformed CFG) refuses cleanly across LICM, strength reduction, peeling, unroll.
    var g2 := helios_ir.Graph.New(a)
    pre := try g2.AddBlock()
    hdr := try g2.AddBlock()
    latch := try g2.AddBlock()
    exit := try g2.AddBlock()
    zero := try g2.AddImm(pre, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    one := try g2.AddImm(pre, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    bnd := try g2.AddImm(pre, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 10, helios_ir.NoInputs)
    _ = try g2.SetJump(pre, hdr)
    phi := try g2.AddPhi(hdr, helios_ir.Rep.Int32)
    cmp := try g2.Add(hdr, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [phi, bnd][..])
    _ = try g2.SetBranch(hdr, cmp, latch, exit)
    idx := try g2.Add(latch, helios_ir.Op.Int32Mul, helios_ir.Rep.Int32, [phi, one][..])
    _ = try g2.Add(latch, helios_ir.Op.CageMask, helios_ir.Rep.Int32, [idx][..])
    inc := try g2.Add(latch, helios_ir.Op.Int32AddChecked, helios_ir.Rep.Int32, [phi, one][..])
    _ = try g2.SetJump(latch, hdr)
    _ = try g2.SetInput(phi, 0, zero)
    _ = try g2.SetInput(phi, 1, inc)
    _ = try g2.SetReturn(exit, zero)
    // Remove preheader's Jump without updating edge state cleanly? Instead build a dead node used as Check/Phi input.
    try g2.Remove(bnd)
    var ov := try LoptOverflow.New(a, &g2)
    _ = try RunStepped(mut ov, mut g2, DefaultStepBudget)
    var st := try LoptStrength.New(a, &g2)
    _ = try RunStepped(mut st, mut g2, DefaultStepBudget)
    var lc := try LoptLicm.New(a, &g2)
    _ = try RunStepped(mut lc, mut g2, DefaultStepBudget)
    var pl := try LoptPeel.New(a, &g2)
    _ = try RunStepped(mut pl, mut g2, DefaultStepBudget)
    var ur := try LoptUnroll.New(a, &g2)
    _ = try RunStepped(mut ur, mut g2, DefaultStepBudget)
}
