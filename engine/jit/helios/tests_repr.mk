// Why: The representation pass must unbox integer and double phis/loops, fold box-unbox pairs, canonicalize NaNs on float typed-array stores, preserve encodings when checked, and match when stepped.
// What: Helpers (`ReprW`, `ReprBoundary`, `ReprParse`, `ReprRunPasses`, `ReprRunPlain`, `ReprRun`, `ReprSameValue`, `ReprSameOutcome`, `ReprAgree`), fixtures (`ReprPhiInt`, `ReprPhiNum`, `ReprLoop`, `ReprLoopMerge`, `ReprPhiDoubles`), and 10 `test` blocks.
// How: Compares pre- and post-pass IR interpreter runs across numeric boundary inputs (`-0`, NaN, infinities, int32 limits, `2^31`, `2^32 - 1`, `2^53`) using JavaScript numeric equality and double-arithmetic reference graphs when overflow checks change.

import helios_ir
import layout
import oct_heap.word
import std.math

// The value word of int32 `n`.
ReprW(n: i32): u64 {
    return word.BoxInt32(n)
}

// Boundary inputs covering int32, `-0`, NaN, infinities, and high-magnitude number classes.
ReprBoundary(): [14]u64 {
    return [
        ReprW(0), ReprW(1), ReprW(-1), ReprW(5), ReprW(2147483647), ReprW(-2147483648), word.Box(-0.0), word.Box(math.Nan),
        word.Box(math.Inf), word.Box(-math.Inf), word.Box(2147483648.0), word.Box(4294967295.0), word.Box(9007199254740992.0),
        word.Box(-1.5),
    ]
}

// Parses `text`; a text that does not parse fails the test with an error.
ReprParse(a: &Arena, text: str): layout.CompileError!helios_ir.Graph from a {
    g := ParseGraph(a, text) else { fail layout.CompileError.Internal() }
    return g
}

// Runs the ledger rewrite and the representation pass over `g` in steps of `budget`.
ReprRunPasses(a: &Arena, g: mut helios_ir.Graph, ledger: &ReprLedger, budget: int): layout.CompileError!ReprPass from a {
    var f := try ReprFloatPass.New(a, &*g, ledger)
    _ = try RunStepped(mut f, g, budget)
    var r := try ReprPass.New(a, &*g)
    _ = try RunStepped(mut r, g, budget)
    return r
}

// The two passes with an empty ledger.
ReprRunPlain(a: &Arena, g: mut helios_ir.Graph, budget: int): layout.CompileError!ReprPass from a {
    e := ReprLedger.Empty()
    return try ReprRunPasses(a, g, &e, budget)
}

// Runs `g` on arguments `x` and `y` with a fresh model.
ReprRun(a: &Arena, g: &helios_ir.Graph, x: u64, y: u64): layout.CompileError!Outcome from a {
    var m := try Model.New(a, 7, 10000)
    ins: [6]u64 = [word.Undefined, word.Undefined, 2, word.Undefined, x, y]
    return try Run(a, g, ins[..], mut m)
}

// The number value word `w` holds, when it is a number.
ReprNumber(w: u64): ?f64 {
    if word.IsInt32(w) {
        return some(f64(word.UnboxInt32(w)))
    }
    if word.IsDouble(w) {
        return some(word.UnboxDouble(w))
    }
    return none
}

// True when `x` and `y` are the same JavaScript value: the same word, or the same number (-0 apart from +0, every
// NaN alike).
ReprSameValue(x: u64, y: u64): bool {
    if x == y {
        return true
    }
    p := ReprNumber(x) else { return false }
    q := ReprNumber(y) else { return false }
    if p != p && q != q {
        return true
    }
    return p == q && p.Bits() == q.Bits()
}

// True when two runs ended alike, values compared by `ReprSameValue`.
ReprSameOutcome(x: &Outcome, y: &Outcome): bool {
    if x.kind != y.kind {
        return false
    }
    if x.kind == OutcomeKind.Returned || x.kind == OutcomeKind.Sentinel {
        return ReprSameValue(x.value, y.value)
    }
    if x.kind != OutcomeKind.Exited {
        return true
    }
    if x.check != y.check || x.frames.Len() != y.frames.Len() {
        return false
    }
    for i in 0..x.frames.Len() {
        fx := &x.frames[i]
        fy := &y.frames[i]
        if fx.code != fy.code || fx.offset != fy.offset || fx.values.Len() != fy.values.Len() {
            return false
        }
        for k in 0..fx.values.Len() {
            if !ReprSameValue(fx.values[k], fy.values[k]) {
                return false
            }
        }
    }
    return true
}

// Fails (`CompileError.Verify`, which fails the test) unless `before` and `after` agree on every pair of boundary inputs, except that where `before` exits with
// `dropped` (when `ref` is given), `after` must agree with `ref`. Returns how many pairs used `ref`.
ReprAgree(a: &Arena, before: &helios_ir.Graph, after: &helios_ir.Graph, ref: ?&helios_ir.Graph, dropped: helios_ir.CheckKind): layout.CompileError!int {
    ins := ReprBoundary()
    var used := 0
    for x in ins {
        for y in ins {
            o1 := try ReprRun(a, before, x, y)
            o2 := try ReprRun(a, after, x, y)
            if o1.kind == OutcomeKind.Malformed || o2.kind == OutcomeKind.Malformed {
                fail layout.CompileError.Verify()
            }
            if r := ref {
                if o1.kind == OutcomeKind.Exited && o1.check == dropped {
                    o3 := try ReprRun(a, r, x, y)
                    if !ReprSameOutcome(&o2, &o3) {
                        fail layout.CompileError.Verify()
                    }
                    used += 1
                    continue
                }
            }
            if !ReprSameOutcome(&o1, &o2) {
                fail layout.CompileError.Verify()
            }
        }
    }
    return used
}

// The live phis of block `b`.
ReprPhis(g: &helios_ir.Graph, b: helios_ir.BlockId): int {
    var k := 0
    var n := g.FirstPhi(b)
    for n != helios_ir.NoNode {
        k += 1
        n = g.Next(n)
    }
    return k
}

// The number of live nodes of op `op` on the block lists.
ReprCount(g: &helios_ir.Graph, op: helios_ir.Op): int {
    var k := 0
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(g, n) && !g.IsFloating(n) && g.Op(n) == op {
            k += 1
        }
    }
    return k
}

// A phi of Int32 inputs: an `Int32AddChecked`'s box and an int32 constant.
const ReprPhiInt: str = """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = CheckTag:- v0 #0x0 !Int32 @fs0
      v3 = UnboxInt32:I32 v0
      v4 = TagTest:B v1 #0x0
      Branch v4 -> b1, b2
    b1 <- b0:
      v5 = ConstInt32:I32 #0x1
      v6 = Int32AddChecked:I32 v3, v5 !NoOverflow @fs0
      v7 = BoxInt32:T v6
      Jump -> b3
    b2 <- b0:
      v8 = ConstTagged:T #0xfff9000000000007
      Jump -> b3
    b3 <- b1, b2:
      v9 = Phi:T v7, v8
      Return v9
    fs0 = 0 0 - - [v0, v0, v0, v0, v0, v1]
    """

test "L5-06 repr: a phi whose inputs are all Int32 is Int32" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    before := try ReprParse(&arena, ReprPhiInt)
    var g := try ReprParse(&arena, ReprPhiInt)
    r := try ReprRunPlain(&arena, mut g, 1 << 30)
    Assert(ReprPhis(&g, 3) == 1)
    np := g.FirstPhi(3)
    Assert(g.RepOf(np) == helios_ir.Rep.Int32 && r.Types().TypeOf(np).IsInt32())
    Assert(g.Op(g.Input(np, 0)) == helios_ir.Op.Int32AddChecked && g.Op(g.Input(np, 1)) == helios_ir.Op.ConstInt32)
    // The return takes a box of the new phi; the add is not truncated, so it keeps its check.
    ret := g.Terminator(3)
    Assert(g.Op(g.Input(ret, 0)) == helios_ir.Op.BoxInt32 && g.Input(g.Input(ret, 0), 0) == np)
    _ = try ReprAgree(&arena, &before, &g, none, helios_ir.CheckKind.Unreached)
}

// A phi of Number inputs: an int32 add's box and a checked double.
const ReprPhiNum: str = """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = CheckTag:- v0 #0x0 !Int32 @fs0
      v3 = UnboxInt32:I32 v0
      v4 = TagTest:B v1 #0x0
      Branch v4 -> b1, b2
    b1 <- b0:
      v5 = ConstInt32:I32 #0x1
      v6 = Int32AddChecked:I32 v3, v5 !NoOverflow @fs0
      v7 = BoxInt32:T v6
      Jump -> b3
    b2 <- b0:
      v8 = CheckTag:- v1 #0x2 !Number @fs0
      v9 = UnboxFloat64:F64 v1
      v10 = BoxFloat64:T v9
      Jump -> b3
    b3 <- b1, b2:
      v11 = Phi:T v7, v10
      Return v11
    fs0 = 0 0 - - [v0, v0, v0, v0, v0, v1]
    """

test "L5-06 repr: a phi of Number inputs is Float64, Int32ToFloat64 on its int32 input; its box needs no NaN fix (J6)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    before := try ReprParse(&arena, ReprPhiNum)
    var g := try ReprParse(&arena, ReprPhiNum)
    r := try ReprRunPlain(&arena, mut g, 1 << 30)
    np := g.FirstPhi(3)
    Assert(ReprPhis(&g, 3) == 1 && g.RepOf(np) == helios_ir.Rep.Float64)
    // cvtsi2sd at the end of the int32 edge's predecessor; the double edge takes the unboxed double.
    conv := g.Input(np, 0)
    Assert(g.Op(conv) == helios_ir.Op.Int32ToFloat64 && g.NodeAt(conv).block == 1)
    Assert(g.Op(g.Input(np, 1)) == helios_ir.Op.UnboxFloat64)
    box := g.Input(g.Terminator(3), 0)
    Assert(g.Op(box) == helios_ir.Op.BoxFloat64)
    // Both inputs are V10 safe sources, so the box need not canonicalize.
    facts := r.Facts()
    Assert(facts.Safe(np) && !facts.Canonicalizes(&g, box))
    _ = try ReprAgree(&arena, &before, &g, none, helios_ir.CheckKind.Unreached)
}

// A loop phi over a checked parameter and the loop's add: the entry operand is unboxed behind its Int32 check.
const ReprLoop: str = """
    b0:
      v0 = Param:T #0x4
      v1 = CheckTag:- v0 #0x0 !Int32 @fs0
      v2 = ConstInt32:I32 #0x1
      v3 = ConstInt32:I32 #0xa
      Jump -> b1
    b1 <- b0, b2:
      v4 = Phi:T v0, v9
      v5 = CheckTag:- v4 #0x0 !Int32 @fs1
      v6 = UnboxInt32:I32 v4
      v7 = Int32Lt:B v6, v3
      Branch v7 -> b2, b3
    b2 <- b1:
      v8 = Int32AddChecked:I32 v6, v2 !NoOverflow @fs1
      v9 = BoxInt32:T v8
      Jump -> b1
    b3 <- b1:
      Return v4
    fs0 = 0 0 - - [v0, v0, v0, v0, v0]
    fs1 = 0 4 - - [v0, v0, v0, v0, v4]
    """

test "L5-06 repr: UnboxInt32 behind an Int32 check: a loop phi over a checked parameter is Int32" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    before := try ReprParse(&arena, ReprLoop)
    var g := try ReprParse(&arena, ReprLoop)
    _ = try ReprRunPlain(&arena, mut g, 1 << 30)
    np := g.FirstPhi(1)
    Assert(ReprPhis(&g, 1) == 1 && g.RepOf(np) == helios_ir.Rep.Int32)
    // The entry operand: an UnboxInt32 of the parameter at the end of b0, after the check that proves it.
    entry := g.Input(np, 0)
    Assert(g.Op(entry) == helios_ir.Op.UnboxInt32 && g.NodeAt(entry).block == 0 && g.Input(entry, 0) == 0)
    Assert(g.Op(g.Input(np, 1)) == helios_ir.Op.Int32AddChecked)
    // The loop's unbox of the old phi folded into the new phi: the compare reads it directly.
    cmp := g.Input(g.Terminator(1), 0)
    Assert(g.Input(cmp, 0) == np)
    _ = try ReprAgree(&arena, &before, &g, none, helios_ir.CheckKind.Unreached)
}

test "L5-06 repr: unbox of box folds (UnboxInt32, UnboxFloat64 of an int32 box)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    text := """
        b0:
          v0 = Param:T #0x4
          v1 = CheckTag:- v0 #0x0 !Int32 @fs0
          v2 = UnboxInt32:I32 v0
          v3 = BoxInt32:T v2
          v4 = UnboxInt32:I32 v3
          v5 = UnboxFloat64:F64 v3
          v6 = Float64Add:F64 v5, v5
          v7 = Int32ToFloat64:F64 v4
          v8 = Float64Add:F64 v6, v7
          v9 = BoxFloat64:T v8
          Return v9
        fs0 = 0 0 - - [v0, v0, v0, v0, v0]
        """
    before := try ReprParse(&arena, text)
    var g := try ReprParse(&arena, text)
    r := try ReprRunPlain(&arena, mut g, 1 << 30)
    Assert(ReprCount(&g, helios_ir.Op.UnboxInt32) == 1 && ReprCount(&g, helios_ir.Op.UnboxFloat64) == 0)
    Assert(ReprCount(&g, helios_ir.Op.Int32ToFloat64) == 2)
    // Every double is safe: sums of int32 conversions.
    Assert(!r.Facts().Canonicalizes(&g, g.Input(g.Terminator(0), 0)))
    _ = try ReprAgree(&arena, &before, &g, none, helios_ir.CheckKind.Unreached)
}

test "L5-06 repr: stepped with budget 1 gives the unstepped graph, types and facts" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    for text in [ReprPhiInt, ReprPhiNum, ReprLoop] {
        var g1 := try ReprParse(&arena, text)
        var g2 := try ReprParse(&arena, text)
        r1 := try ReprRunPlain(&arena, mut g1, 1)
        r2 := try ReprRunPlain(&arena, mut g2, 1 << 30)
        Assert(try PrintGraph(&arena, &g1) == try PrintGraph(&arena, &g2))
        Assert(g1.NodeCount() == g2.NodeCount())
        f1 := r1.Facts()
        f2 := r2.Facts()
        for i in 0..g1.NodeCount() {
            n := Trunc[u32](i)
            Assert(r1.Types().TypeOf(n).kinds == r2.Types().TypeOf(n).kinds)
            Assert(f1.Safe(n) == f2.Safe(n))
        }
    }
}

// A loop phi q, Int32 by its edges (a checked parameter, and on the back edge a Number merge x that a CheckTag(x,
// Int32) proves): x tests its encoding, so it stays Tagged (a Float64 x would box ints as doubles and fail that check
// on every run), and q's back-edge operand is x unboxed behind the check.
const ReprLoopMerge: str = """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = CheckTag:- v0 #0x0 !Int32 @fs0
      v3 = ConstInt32:I32 #0x3
      v4 = ConstInt32:I32 #0x1
      Jump -> b1
    b1 <- b0, b5:
      v5 = Phi:T v0, v14
      v6 = CheckTag:- v5 #0x0 !Int32 @fs0
      v7 = UnboxInt32:I32 v5
      v8 = Int32Lt:B v7, v3
      Branch v8 -> b2, b6
    b2 <- b1:
      v9 = TagTest:B v1 #0x0
      Branch v9 -> b3, b4
    b3 <- b2:
      v10 = Int32AddChecked:I32 v7, v4 !NoOverflow @fs0
      v11 = BoxInt32:T v10
      Jump -> b5
    b4 <- b2:
      v12 = ConstFloat64:F64 #0x4004000000000000
      v13 = BoxFloat64:T v12
      Jump -> b5
    b5 <- b3, b4:
      v14 = Phi:T v11, v13
      v15 = CheckTag:- v14 #0x0 !Int32 @fs0
      Jump -> b1
    b6 <- b1:
      Return v5
    fs0 = 0 0 - - [v0, v0, v0, v0, v0, v1]
    """

// The live node of op `op` (the first one).
ReprFind(g: &helios_ir.Graph, op: helios_ir.Op): helios_ir.NodeId {
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(g, n) && g.Op(n) == op {
            return n
        }
    }
    return helios_ir.NoNode
}

test "L5-06 repr: a float typed-array store canonicalizes every NaN, a safe one too (J6); a box of a safe NaN need not" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    // 0x7FF8_0000_0000_0000, the NaN a folded `0 / 0` constant is: safe to box, but a store writes
    // FFF8_0000_0000_0000 for every NaN. Kind 21 is Float64Array's.
    var g := try ReprParse(&arena, """
        b0:
          v0 = ConstFloat64:F64 #0x7ff8000000000000
          v1 = ConstWord64:W
          v2 = StoreTypedArray:- v1, v1, v0 #0x15
          v3 = BoxFloat64:T v0
          Return v3
        """)
    r := try ReprRunPlain(&arena, mut g, 1 << 30)
    facts := r.Facts()
    c := ReprFind(&g, helios_ir.Op.ConstFloat64)
    Assert(facts.Safe(c))
    Assert(!facts.Canonicalizes(&g, ReprFind(&g, helios_ir.Op.BoxFloat64)))
    Assert(facts.Canonicalizes(&g, ReprFind(&g, helios_ir.Op.StoreTypedArray)))
}

test "L5-06 repr: any other value stays Tagged (a phi of an unchecked parameter and an int32)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    text := """
        b0:
          v0 = Param:T #0x4
          v1 = TagTest:B v0 #0x0
          Branch v1 -> b1, b2
        b1 <- b0:
          Jump -> b3
        b2 <- b0:
          v2 = ConstTagged:T #0xfff9000000000007
          Jump -> b3
        b3 <- b1, b2:
          v3 = Phi:T v0, v2
          Return v3
        """
    before := try ReprParse(&arena, text)
    var g := try ReprParse(&arena, text)
    r := try ReprRunPlain(&arena, mut g, 1 << 30)
    np := g.FirstPhi(3)
    Assert(ReprPhis(&g, 3) == 1 && g.RepOf(np) == helios_ir.Rep.Tagged && r.Types().TypeOf(np).kinds == LatAny)
    Assert(ReprCount(&g, helios_ir.Op.UnboxInt32) == 0 && ReprCount(&g, helios_ir.Op.BoxInt32) == 0)
    _ = try ReprAgree(&arena, &before, &g, none, helios_ir.CheckKind.Unreached)
}

// A phi of two checked doubles, whose own use tests the encoding (`Double`): a Float64 phi boxes them as the same
// double words, so the test cannot fail where it did not.
const ReprPhiDoubles: str = """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = CheckTag:- v0 #0x1 !Number @fs0
      v3 = CheckTag:- v1 #0x1 !Number @fs0
      v4 = TagTest:B v0 #0x0
      Branch v4 -> b1, b2
    b1 <- b0:
      Jump -> b3
    b2 <- b0:
      Jump -> b3
    b3 <- b1, b2:
      v5 = Phi:T v0, v1
      v6 = CheckTag:- v5 #0x1 !Number @fs0
      v7 = UnboxFloat64:F64 v5
      v8 = Float64Add:F64 v7, v7
      v9 = BoxFloat64:T v8
      Return v9
    fs0 = 0 0 - - [v0, v0, v0, v0, v0, v1]
    """

test "L5-06 repr: a phi of double words only is Float64 even when a use tests its encoding" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    before := try ReprParse(&arena, ReprPhiDoubles)
    var g := try ReprParse(&arena, ReprPhiDoubles)
    _ = try ReprRunPlain(&arena, mut g, 1 << 30)
    np := g.FirstPhi(3)
    Assert(ReprPhis(&g, 3) == 1 && g.RepOf(np) == helios_ir.Rep.Float64)
    // The add reads the phi directly: its unbox folded with the phi's box.
    add := ReprFind(&g, helios_ir.Op.Float64Add)
    Assert(g.Input(add, 0) == np && g.Input(add, 1) == np)
    _ = try ReprAgree(&arena, &before, &g, none, helios_ir.CheckKind.Unreached)
}

test "L5-06 repr: a Number phi whose encoding a check tests stays Tagged; an Int32 phi over it unboxes behind the check" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    before := try ReprParse(&arena, ReprLoopMerge)
    var g := try ReprParse(&arena, ReprLoopMerge)
    _ = try ReprRunPlain(&arena, mut g, 1 << 30)
    q := g.FirstPhi(1)
    x := g.FirstPhi(5)
    Assert(g.RepOf(q) == helios_ir.Rep.Int32 && g.RepOf(x) == helios_ir.Rep.Tagged)
    back := g.Input(q, 1)
    Assert(g.Op(back) == helios_ir.Op.UnboxInt32 && g.Input(back, 0) == x && g.NodeAt(back).block == 5)
    _ = try ReprAgree(&arena, &before, &g, none, helios_ir.CheckKind.Unreached)
}

test "HI1 representation: a mixed Number phi keeps its encoding through a Copy" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := try ReprParse(&arena, ReprPhiNum)
    phi := g.FirstPhi(3)
    x := try g.Add(3, helios_ir.Op.Copy, helios_ir.Rep.Tagged, [phi][..])
    t := try g.AddImm(3, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Int32)), [x][..])
    val := try g.Add(3, helios_ir.Op.BoxBit, helios_ir.Rep.Tagged, [t][..])
    _ = try g.SetReturn(3, val)
    _ = try ReprRunPlain(&arena, mut g, DefaultStepBudget)
    Assert(g.RepOf(g.FirstPhi(3)) == helios_ir.Rep.Tagged)
    out := try ReprRun(&arena, &g, word.BoxInt32(3), word.BoxInt32(4))
    Assert(out.kind == OutcomeKind.Returned && out.value == word.True)
}
