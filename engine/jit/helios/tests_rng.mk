// Why: Range analysis, edge-refinement insertion, widening/narrowing, and induction-variable/trip-count detection must compute sound integer bounds across loops and preserve execution outcomes.
// What: Text-IR fixtures (`RngLoopText`, `RngWrapText`, `RngCheckedText`, `RngDownText`, `RngLengthText`, `RngChainText`), helpers (`RngParse`, `RngFind`, `RngRefineIn`, `RngRefineAll`, `RngSameOutcomes`, `RngIs`), and 10 `test` blocks.
// How: Tests interval arithmetic at i32/u32/i64 boundaries, loop widening/narrowing, length loads, induction variables, chained refinements, and budget-1 stepping against IR interpreter runs.

import helios_ir
import layout
import oct_heap.word

// A counted loop: `for (i = 0; i < n; i++) {}` with n argument 0, returning i; b2 also computes `(i + 2) * 4`.
const RngLoopText: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxInt32:I32 v0
      v2 = ConstInt32:I32
      v3 = ConstInt32:I32 #0x1
      v9 = ConstInt32:I32 #0x2
      v10 = ConstInt32:I32 #0x4
      Jump -> b1
    b1 <- b0, b2:
      v4 = Phi:I32 v2, v6
      v5 = Int32Lt:B v4, v1
      Branch v5 -> b2, b3
    b2 <- b1:
      v6 = Int32Add:I32 v4, v3
      v8 = Int32Add:I32 v4, v9
      v11 = Int32Mul:I32 v8, v10
      Jump -> b1
    b3 <- b1:
      v7 = BoxInt32:T v4
      Return v7
    """

// A loop whose exit does not test i: the increment wraps at 2^31.
const RngWrapText: str = """
    b0:
      v0 = Param:T #0x4
      v2 = ConstInt32:I32
      v3 = ConstInt32:I32 #0x1
      Jump -> b1
    b1 <- b0, b2:
      v4 = Phi:I32 v2, v6
      v5 = TagTest:B v0 #0x7
      Branch v5 -> b2, b3
    b2 <- b1:
      v6 = Int32Add:I32 v4, v3
      Jump -> b1
    b3 <- b1:
      v7 = BoxInt32:T v4
      Return v7
    """

// The same loop with an increment that exits at 2^31 instead.
const RngCheckedText: str = """
    b0:
      v0 = Param:T #0x4
      v2 = ConstInt32:I32
      v3 = ConstInt32:I32 #0x1
      Jump -> b1
    b1 <- b0, b2:
      v4 = Phi:I32 v2, v6
      v5 = TagTest:B v0 #0x7
      Branch v5 -> b2, b3
    b2 <- b1:
      v6 = Int32AddChecked:I32 v4, v3 !NoOverflow @fs0
      Jump -> b1
    b3 <- b1:
      v7 = BoxInt32:T v4
      Return v7
    fs0 = 0 4 - - [v0, v0, v0, v0]
    """

// A countdown: `for (i = n; i > 0; i--) {}`.
const RngDownText: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxInt32:I32 v0
      v2 = ConstInt32:I32
      v3 = ConstInt32:I32 #0x1
      Jump -> b1
    b1 <- b0, b2:
      v4 = Phi:I32 v1, v6
      v5 = Int32Lt:B v2, v4
      Branch v5 -> b2, b3
    b2 <- b1:
      v6 = Int32Sub:I32 v4, v3
      Jump -> b1
    b3 <- b1:
      v7 = BoxInt32:T v4
      Return v7
    """

// Lengths and conversions at the uint32 edge.
const RngLengthText: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxIndex:X v0
      v2 = LoadField:U32 v1 #0x10 {0x200000000000000}
      v3 = Uint32ToInt32:I32 v2
      v4 = LoadField:U32 v1 #0x18 {0x400000000000000}
      v5 = ConstInt32:I32 #0xffffffff
      v6 = Int32ToUint32:U32 v5
      v7 = LoadField:U32 v1 #0x20
      v8 = Uint32ToWord64:W v2
      v9 = ConstWord64:W #0x1
      v10 = Word64Add:W v8, v9
      v11 = BoxInt32:T v3
      Return v11
    """

// Parses `text`, which must parse.
RngParse(a: &Arena, text: str): helios_ir.Graph from a {
    // INVARIANT RNG2: a test helper over the suite's own fixed test graphs, which parse and hold the node asked for; a failure is a test failure.
    return ParseGraph(a, text) else { Panic("a test graph does not parse") }
}

// The `k`-th live node (by id) whose op is `op`.
RngFind(g: &helios_ir.Graph, op: helios_ir.Op, k: int): helios_ir.NodeId {
    var seen := 0
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(g, n) && g.Op(n) == op {
            if seen == k {
                return n
            }
            seen += 1
        }
    }
    // INVARIANT RNG2: a test helper over the suite's own fixed test graphs, which parse and hold the node asked for; a failure is a test failure.
    Panic("no such node in the test graph")
}

// The `Refine` placed first in block `b`.
RngRefineIn(g: &helios_ir.Graph, b: helios_ir.BlockId): helios_ir.NodeId {
    n := g.First(b)
    // INVARIANT RNG2: a test helper over the suite's own fixed test graphs, which parse and hold the node asked for; a failure is a test failure.
    Assert(n != helios_ir.NoNode && g.Op(n) == helios_ir.Op.Refine)
    return n
}

// Runs the refinement pass over `g` with `budget`.
RngRefineAll(a: &Arena, g: mut helios_ir.Graph, budget: int): layout.CompileError!int {
    var p := try RangeRefine.New(a, &*g)
    _ = try RunStepped(mut p, g, budget)
    return p.Made()
}

// True when two runs agree: `Outcome.Same`, or both out of fuel (a refinement node costs fuel, so a loop that never
// ends runs out at another node).
RngSame(x: &Outcome, y: &Outcome): bool {
    if x.kind == OutcomeKind.OutOfFuel && y.kind == OutcomeKind.OutOfFuel {
        return true
    }
    return x.Same(y)
}

// Standard int32 boundary inputs, plus a non-number.
RngBoundaryArgs(): [9]u64 {
    return [HtW(0), HtW(1), HtW(7), HtW(-1), HtW(-2147483648), HtW(2147483647), HtW(2147483646), HtW(1073741824), word.Undefined]
}

// True when `g1` and `g2` run alike on every boundary value of argument 0 (argument 1 is 3).
RngSameOutcomes(a: &Arena, g1: &helios_ir.Graph, g2: &helios_ir.Graph): layout.CompileError!bool {
    for x in RngBoundaryArgs() {
        inputs := HtInputs(x, HtW(3))
        var m1 := try Model.New(a, 7, 5000)
        var m2 := try Model.New(a, 7, 5000)
        o1 := try Run(a, g1, inputs[..], mut m1)
        o2 := try Run(a, g2, inputs[..], mut m2)
        if o1.kind == OutcomeKind.Malformed || o1.kind == OutcomeKind.Unsupported || !RngSame(&o1, &o2) || !m1.SameState(&m2) {
            return false
        }
    }
    return true
}

// True when `x` is exactly [lo, hi].
RngIs(x: Interval, lo: i64, hi: i64): bool {
    return !x.IsEmpty() && x.lo == lo && x.hi == hi
}

test "L7-09 intervals: add, subtract, negate and multiply at int32's and i64's ends" (sys: &System) {
    _ = sys
    i32r := Interval.Int32()
    // Exact arithmetic past 2^31; the wrap is the transfer function's (WrapTo).
    Assert(RngIs(Interval.Const(RangeInt32Max).Add(Interval.Const(1)), 2147483648, 2147483648))
    Assert(Interval.Const(RangeInt32Max).Add(Interval.Const(1)).WrapTo(i32r).Same(i32r))
    Assert(RngIs(Interval.Of(0, 10).Add(Interval.Const(1)).WrapTo(i32r), 1, 11))
    Assert(RngIs(Interval.Const(RangeInt32Min).Sub(Interval.Const(1)), -2147483649, -2147483649))
    // i64's ends saturate to every value, never panic.
    full := Interval.Full()
    Assert(full.Add(Interval.Const(1)).Same(full) && full.Sub(Interval.Const(1)).Same(full))
    Assert(Interval.Const(full.lo).Neg().Same(full) && RngIs(Interval.Const(full.hi).Neg(), -full.hi, -full.hi))
    Assert(full.Mul(Interval.Const(2)).Same(full) && RngIs(full.Mul(Interval.Const(0)), 0, 0))
    // The corner products of two int32 ranges: (-2^31)^2 = 2^62 and -2^31 * (2^31 - 1).
    Assert(RngIs(i32r.Mul(i32r), -4611686016279904256, 4611686018427387904))
    Assert(RngIs(Interval.Of(-3, 2).Mul(Interval.Of(-5, 4)), -12, 15))
    // Empty is absorbing for arithmetic and the identity of join.
    e := Interval.Empty()
    Assert(e.IsEmpty() && e.Add(i32r).IsEmpty() && e.Mul(i32r).IsEmpty() && e.Join(i32r).Same(i32r) && i32r.Join(e).Same(i32r))
    Assert(e.Same(Interval.Of(5, 3)) && !e.Same(Interval.Const(0)) && e.Within(Interval.Const(0)))
    Assert(RngIs(Interval.Of(0, 10).Meet(Interval.Of(5, 20)), 5, 10) && Interval.Of(0, 1).Meet(Interval.Of(2, 3)).IsEmpty())
    Assert(RngIs(Interval.Of(-1, 4).Min(Interval.Of(2, 3)), -1, 3) && RngIs(Interval.Of(-1, 4).Max(Interval.Of(2, 3)), 2, 4))
    Assert(Interval.ForRep(helios_ir.Rep.Uint32).Same(Interval.Uint32()) && RngIs(Interval.ForRep(helios_ir.Rep.Bit), 0, 1))
    Assert(Interval.ForRep(helios_ir.Rep.Tagged).Same(full) && !RangeTracks(helios_ir.Rep.Float64) && RangeTracks(helios_ir.Rep.Word64))
}

test "L7-09 intervals: widening goes to the type's bound, conversions at 2^31 and 2^32" (sys: &System) {
    _ = sys
    i32r := Interval.Int32()
    Assert(RngIs(Interval.Of(0, 1).Widen(Interval.Of(0, 2), i32r), 0, RangeInt32Max))
    Assert(RngIs(Interval.Of(0, 1).Widen(Interval.Of(-1, 1), i32r), RangeInt32Min, 1))
    Assert(RngIs(Interval.Of(0, 1).Widen(Interval.Of(0, 1), i32r), 0, 1))
    Assert(RngIs(Interval.Empty().Widen(Interval.Of(3, 4), i32r), 3, 4))
    // int32 -> uint32: -1 is 2^32 - 1; a range across 0 is every uint32.
    Assert(RngIs(RngToUint32(Interval.Const(-1)), RangeUint32Max, RangeUint32Max))
    Assert(RngIs(RngToUint32(Interval.Const(RangeInt32Min)), 2147483648, 2147483648))
    Assert(RngToUint32(Interval.Of(-1, 0)).Same(Interval.Uint32()) && RngIs(RngToUint32(Interval.Of(0, 5)), 0, 5))
    // uint32 -> int32: 2^31 is -2^31, 2^32 - 1 is -1; a range across 2^31 is every int32.
    Assert(RngIs(RngToInt32(Interval.Const(2147483648)), RangeInt32Min, RangeInt32Min))
    Assert(RngIs(RngToInt32(Interval.Const(RangeUint32Max)), -1, -1))
    Assert(RngToInt32(Interval.Of(RangeInt32Max, 2147483648)).Same(i32r) && RngToInt32(Interval.Uint32()).Same(i32r))
    Assert(RngToInt32(Interval.Const(4294967296)).Same(i32r))
}

test "L7-09 intervals: division, remainder, logic and shifts on boundary values" (sys: &System) {
    _ = sys
    i32r := Interval.Int32()
    // -2^31 / -1 is -2^31 (the op's definition); x / 0 is 0.
    Assert(RngDiv(Interval.Const(RangeInt32Min), Interval.Const(-1)).Has(RangeInt32Min))
    Assert(RngDiv(Interval.Of(0, 100), Interval.Of(0, 7)).Has(0) && RngIs(RngDiv(Interval.Of(0, 100), Interval.Of(0, 7)), 0, 100))
    Assert(RngDiv(Interval.Full(), Interval.Const(3)).Within(Interval.Of(RangeInt32Min, 2147483648)))
    // x % 0 is 0; the remainder keeps the dividend's sign and stays below the divisor.
    Assert(RngIs(RngMod(i32r, Interval.Const(0)), 0, 0))
    Assert(RngIs(RngMod(Interval.Of(-7, 7), Interval.Const(2)), -1, 1))
    Assert(RngIs(RngMod(Interval.Of(0, 3), Interval.Const(RangeInt32Min)), 0, 3))
    Assert(RngMod(i32r, Interval.Const(RangeInt32Min)).Within(i32r))
    Assert(RngIs(RngAnd(i32r, Interval.Const(255), i32r), 0, 255) && RngAnd(Interval.Const(-1), Interval.Const(-2), i32r).Same(i32r))
    Assert(RngIs(RngOrXor(Interval.Of(1, 4), Interval.Of(8, 8), true, i32r), 8, 15) && RngIs(RngOrXor(Interval.Of(0, 4), Interval.Of(0, 8), false, i32r), 0, 15))
    Assert(RangeOnes(0) == 0 && RangeOnes(255) == 255 && RangeOnes(256) == 511 && RangeOnes(Interval.Full().hi) == Interval.Full().hi)
    Assert(RngIs(RngNot(Interval.Of(RangeInt32Min, -1)), 0, RangeInt32Max) && RngNot(Interval.Full()).Same(i32r))
    // Shift amounts are masked: 32 is 0, 31 is 31.
    Assert(RngIs(RngSar(Interval.Const(RangeInt32Min), Interval.Const(31)), -1, -1))
    Assert(RngIs(RngSar(Interval.Of(-8, 8), Interval.Const(32)), -8, 8) && RngIs(RngSar(Interval.Of(-8, 8), i32r), -8, 8))
    Assert(RngIs(RngShr32(Interval.Const(-1), Interval.Const(0)), RangeUint32Max, RangeUint32Max))
    Assert(RngIs(RngShr32(Interval.Const(-1), Interval.Const(31)), 1, 1) && RngIs(RngShr32(Interval.Const(-1), Interval.Const(32)), RangeUint32Max, RangeUint32Max))
    Assert(RngIs(RngShlBy(Interval.Const(1), Interval.Const(31), 31), 2147483648, 2147483648))
    Assert(RngShlBy(Interval.Const(1), Interval.Const(31), 31).WrapTo(i32r).Same(i32r) && RngIs(RngShlBy(Interval.Const(3), Interval.Const(33), 31), 6, 6))
    Assert(RngShlBy(Interval.Const(1), Interval.Const(63), 63).Same(Interval.Full()))
    Assert(RngIs(RngShr64(Interval.Of(0, 1024), Interval.Const(66)), 0, 256) && RngShr64(Interval.Const(-1), Interval.Const(1)).Same(Interval.Full()))
    // The Cage's clamp: an index of length n lands in [0, n - 1], 0 for an empty length.
    Assert(RngIs(RngClamp(i32r, Interval.Of(0, 10)), 0, 9) && RngIs(RngClamp(Interval.Full(), Interval.Const(0)), 0, 0))
    Assert(RngIs(RngClamp(Interval.Of(2, 3), Interval.Of(10, 10)), 0, 3))
}

test "L7-09 trip counts: 6.9's formula at its edges" (sys: &System) {
    _ = sys
    lt := helios_ir.CmpCode.Lt
    Assert((IvTripCount(0, 10, 1, lt) else { -1 }) == 10)
    Assert((IvTripCount(0, 10, 3, lt) else { -1 }) == 4)
    Assert((IvTripCount(10, 0, 1, lt) else { -1 }) == 0 && (IvTripCount(5, 5, 1, lt) else { -1 }) == 0)
    Assert((IvTripCount(0, 10, 1, helios_ir.CmpCode.Le) else { -1 }) == 11)
    Assert((IvTripCount(10, 0, -1, helios_ir.CmpCode.Gt) else { -1 }) == 10)
    Assert((IvTripCount(10, 0, -3, helios_ir.CmpCode.Ge) else { -1 }) == 4)
    Assert((IvTripCount(0, RangeInt32Max, 1, lt) else { -1 }) == RangeInt32Max)
    Assert((IvTripCount(RangeInt32Min, RangeInt32Max, 1, lt) else { -1 }) == RangeUint32Max)
    full := Interval.Full()
    Assert(IvTripCount(full.lo, full.hi, 1, lt).IsNone() && IvTripCount(0, full.hi, 1, helios_ir.CmpCode.Le).IsNone())
    Assert(IvTripCount(0, 10, 0, lt).IsNone() && IvTripCount(0, 10, -1, lt).IsNone() && IvTripCount(0, 10, 1, helios_ir.CmpCode.Eq).IsNone())
}

test "L7-09 refinement nodes: the counted loop's index is below n, widening stops the phi, the Outcome is kept" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    before := RngParse(a, RngLoopText)
    var g := RngParse(a, RngLoopText)
    // Two refinements per edge out of the loop test: i < n and n > i into the body, i >= n and n <= i out.
    Assert((try RngRefineAll(a, mut g, DefaultStepBudget)) == 4)
    body := RngRefineIn(&g, 2)
    exit := RngRefineIn(&g, 3)
    Assert(RangeRefineHolds(&g, body) && RangeRefineHolds(&g, exit) && RangeRefineHolds(&g, g.Next(body)))
    // The body's uses read the refinement; the increment's operand is it.
    inc := RngFind(&g, helios_ir.Op.Int32Add, 0)
    Assert(g.Input(inc, 0) == body)
    ra := try RangeAnalysis.Run(a, &g)
    phi := g.FirstPhi(1)
    Assert(RngIs(ra.RangeOf(phi), 0, RangeInt32Max))
    Assert(RngIs(ra.RangeOf(body), 0, RangeInt32Max - 1))
    Assert(RngIs(ra.RangeOf(inc), 1, RangeInt32Max))
    Assert(ra.RangeOf(g.Input(body, 1)).Same(Interval.Int32()))
    // Unknown and later nodes are every value; a non-integer one its bound.
    Assert(ra.RangeOf(Trunc[u32](g.NodeCount() + 5)).Same(Interval.Full()))
    Assert(try RngSameOutcomes(a, &before, &g))
    // A refinement moved out of its block, or one with the wrong code, is only a copy.
    var forged := RngParse(a, RngLoopText)
    _ = try RngRefineAll(a, mut forged, DefaultStepBudget)
    fb := RngRefineIn(&forged, 2)
    try forged.SetImm(fb, u64(u8(helios_ir.CmpCode.Le)))
    Assert(!RangeRefineHolds(&forged, fb))
    fra := try RangeAnalysis.Run(a, &forged)
    // Without the bound, the increment wraps at 2^31 and the index is every int32.
    Assert(fra.RangeOf(fb).Same(Interval.Int32()))
    try forged.SetImm(fb, u64(u8(helios_ir.CmpCode.Lt)))
    try forged.Unlink(fb)
    Assert(!RangeRefineHolds(&forged, fb))
}

test "L7-09 widening at 2^31: a wrapping increment makes the phi every int32, a checked one stops at 2^31 - 1" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    wrap := RngParse(a, RngWrapText)
    wa := try RangeAnalysis.Run(a, &wrap)
    Assert(wa.RangeOf(wrap.FirstPhi(1)).Same(Interval.Int32()))
    checked := RngParse(a, RngCheckedText)
    ca := try RangeAnalysis.Run(a, &checked)
    Assert(RngIs(ca.RangeOf(checked.FirstPhi(1)), 0, RangeInt32Max))
    Assert(RngIs(ca.RangeOf(RngFind(&checked, helios_ir.Op.Int32AddChecked, 0)), 1, RangeInt32Max))
    // The countdown: i starts anywhere and only falls below n's start in the body, where it is above 0.
    var down := RngParse(a, RngDownText)
    _ = try RngRefineAll(a, mut down, DefaultStepBudget)
    da := try RangeAnalysis.Run(a, &down)
    // In the body, `0 < i`: the refinement of i there (the constant gets none) is [1, 2^31 - 1].
    Assert(RngIs(da.RangeOf(RngRefineIn(&down, 2)), 1, RangeInt32Max))
}

test "L7-09 length loads and the uint32 edge" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g := RngParse(a, RngLengthText)
    ra := try RangeAnalysis.Run(a, &g)
    arr := RngFind(&g, helios_ir.Op.LoadField, 0)
    typed := RngFind(&g, helios_ir.Op.LoadField, 1)
    other := RngFind(&g, helios_ir.Op.LoadField, 2)
    Assert(RngIs(ra.RangeOf(arr), 0, RangeUint32Max) && RngIs(ra.RangeOf(typed), 0, RangeUint32Max))
    Assert(ra.RangeOf(other).Same(Interval.Uint32()))
    // A length as an int32 spans 2^31, so it is every int32; -1 as a uint32 is 2^32 - 1.
    Assert(ra.RangeOf(RngFind(&g, helios_ir.Op.Uint32ToInt32, 0)).Same(Interval.Int32()))
    Assert(RngIs(ra.RangeOf(RngFind(&g, helios_ir.Op.Int32ToUint32, 0)), RangeUint32Max, RangeUint32Max))
    Assert(RngIs(ra.RangeOf(RngFind(&g, helios_ir.Op.Word64Add, 0)), 1, 4294967296))
}

test "L7-09 induction variables: the basic one, its exit test and trip, a derived one; the countdown" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var g := RngParse(a, RngLoopText)
    _ = try RngRefineAll(a, mut g, DefaultStepBudget)
    rpo := try helios_ir.ComputeRpo(&g, a)
    dom := try helios_ir.ComputeDominators(&g, &rpo, a)
    tree := try LoopTree.Build(&g, &rpo, &dom, a)
    ivs := try IvTable.Build(&g, &dom, &tree, a)
    Assert(ivs.Count() == 1)
    iv := ivs.At(0)
    phi := g.FirstPhi(1)
    Assert(iv.phi == phi && iv.step == 1 && !iv.checked && g.Op(iv.start) == helios_ir.Op.ConstInt32)
    Assert(iv.bound == RngFind(&g, helios_ir.Op.UnboxInt32, 0) && iv.cmp == helios_ir.CmpCode.Lt && iv.test_block == 1 && !iv.on_next)
    // The body's refinement renames the phi.
    Assert(ivs.BasicOf(&g, RngRefineIn(&g, 2)) == 0 && ivs.BasicOf(&g, iv.bound) == NoIv)
    lin := ivs.LinearOf(&g, RngFind(&g, helios_ir.Op.Int32Mul, 0)) else { Panic("(i + 2) * 4 is a derived variable") }
    Assert(lin.basic == 0 && lin.scale == 4 && lin.offset == 8)
    Assert(ivs.LinearOf(&g, iv.bound).IsNone())
    var down := RngParse(a, RngDownText)
    drpo := try helios_ir.ComputeRpo(&down, a)
    ddom := try helios_ir.ComputeDominators(&down, &drpo, a)
    dtree := try LoopTree.Build(&down, &drpo, &ddom, a)
    divs := try IvTable.Build(&down, &ddom, &dtree, a)
    Assert(divs.Count() == 1 && divs.At(0).step == -1 && divs.At(0).cmp == helios_ir.CmpCode.Gt)
    Assert(IvIsInvariant(&down, &dtree, 0, divs.At(0).bound) && !IvIsInvariant(&down, &dtree, 0, divs.At(0).phi))
}

test "L7-09 stepped with budget 1 equals unstepped: refinement and analysis" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var g1 := RngParse(a, RngLoopText)
    var g2 := RngParse(a, RngLoopText)
    _ = try RngRefineAll(a, mut g1, 1)
    _ = try RngRefineAll(a, mut g2, DefaultStepBudget)
    Assert((try PrintGraph(a, &g1)) == (try PrintGraph(a, &g2)))
    var stepped := try RangeAnalysis.New(a, &g1)
    steps := try RunStepped(mut stepped, mut g1, 1)
    whole := try RangeAnalysis.Run(a, &g2)
    Assert(steps > 1 && stepped.Finished())
    for i in 0..g1.NodeCount() {
        n := Trunc[u32](i)
        Assert(stepped.RangeOf(n).Same(whole.RangeOf(n)))
    }
}

const RngChainText: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxInt32:I32 v0
      v2 = ConstInt32:I32
      v3 = ConstInt32:I32 #0x4
      v4 = Int32Lt:B v1, v2
      Branch v4 -> b3, b1
    b1 <- b0:
      v5 = Int32Lt:B v1, v3
      Branch v5 -> b2, b3
    b2 <- b1:
      v6 = BoxInt32:T v1
      Return v6
    b3 <- b0, b1:
      v7 = BoxInt32:T v2
      Return v7
    """

test "L7-09 chained edge refinements, cyclic Copy in IvStrip, and interval corner cases" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    before := RngParse(a, RngChainText)
    var g := RngParse(a, RngChainText)
    made := try RngRefineAll(a, mut g, DefaultStepBudget)
    Assert(made == 2 && try RngSameOutcomes(a, &before, &g))
    r1 := RngRefineIn(&g, 1)
    r2 := RngRefineIn(&g, 2)
    Assert(r1 != helios_ir.NoNode && r2 != helios_ir.NoNode && r1 != r2)
    Assert(RangeRefineHolds(&g, r1) && RangeRefineHolds(&g, r2))
    Assert(g.Input(r2, 0) == r1)
    ra := try RangeAnalysis.Run(a, &g)
    Assert(RngIs(ra.RangeOf(r1), 0, RangeInt32Max) && RngIs(ra.RangeOf(r2), 0, 3))
    // A malformed self-cyclic Copy terminates and returns NoNode in IvStrip.
    var cyc := helios_ir.Graph.New(a)
    b0 := try cyc.AddBlock()
    c := try cyc.Add(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, helios_ir.NoInputs)
    cp := try cyc.Add(b0, helios_ir.Op.Copy, helios_ir.Rep.Int32, [c][..])
    try cyc.SetInput(cp, 0, cp)
    _ = try cyc.SetReturn(b0, cp)
    Assert(IvStrip(&cyc, cp) == helios_ir.NoNode)
    // Shift left on Empty stays Empty even for shift >= 62; RngToUint32 never collapses to Empty.
    Assert(RngShlBy(Interval.Empty(), Interval.Const(62), 63).IsEmpty())
    Assert(RngToUint32(Interval.Const(RangeUint32Max + 1)).Same(Interval.Uint32()))
}
