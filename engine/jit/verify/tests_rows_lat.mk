// Why: representation verification must accept pass output and reject unsafe BoxFloat64 claims or unguarded unboxes.
//
// What: 4 unit tests covering FirstReprFinding, CheckBoxFloat64, and CheckUnboxes.
//
// How: runs representation selection on sample graphs to verify all SSA/repr rows pass, then plants
// invalid not-NaN claims and unguarded UnboxInt32/UnboxFloat64 nodes to verify exact finding locations.

import helios
import helios_ir
import layout

// Parses `text`; a text that does not parse fails the test with an error.
LatParse(a: &Arena, text: str): layout.CompileError!helios_ir.Graph from a {
    g := helios.ParseGraph(a, text) else { fail layout.CompileError.Internal() }
    return g
}

// Runs the ledger rewrite and the representation pass over `g`.
LatRunRepr(a: &Arena, g: mut helios_ir.Graph, ledger: &helios.ReprLedger): layout.CompileError!helios.ReprPass from a {
    var f := try helios.ReprFloatPass.New(a, &*g, ledger)
    _ = try helios.RunStepped(mut f, g, 1 << 30)
    var r := try helios.ReprPass.New(a, &*g)
    _ = try helios.RunStepped(mut r, g, 1 << 30)
    return r
}

// The first live node of op `op`.
LatFind(g: &helios_ir.Graph, op: helios_ir.Op): helios_ir.NodeId {
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(g, n) && g.Op(n) == op {
            return n
        }
    }
    return helios_ir.NoNode
}

// The graphs the pass is run over: an Int32 phi, a Float64 phi, a loop phi over a checked parameter, a wrapping
// `(a + b) | 0`, a `*` whose -0 a return can see, a loop phi over a Number merge that a check tests, a compare of
// two checked results (both Float64 under the ledger), a `-x` whose -0 a return can see, a phi of a new object and
// a shape-checked parameter, and an `x + x` with two truncating users (one truncation under the ledger).
const LatGraphs: [10]str = [
    """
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
    """,
    """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = CheckTag:- v0 #0x0 !Int32 @fs0
      v3 = UnboxInt32:I32 v0
      v4 = TagTest:B v1 #0x0
      Branch v4 -> b1, b2
    b1 <- b0:
      v5 = BoxInt32:T v3
      Jump -> b3
    b2 <- b0:
      v6 = CheckTag:- v1 #0x2 !Number @fs0
      v7 = UnboxFloat64:F64 v1
      v8 = BoxFloat64:T v7
      Jump -> b3
    b3 <- b1, b2:
      v9 = Phi:T v5, v8
      Return v9
    fs0 = 0 0 - - [v0, v0, v0, v0, v0, v1]
    """,
    """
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
    """,
    """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = CheckTag:- v0 #0x0 !Int32 @fs0
      v3 = CheckTag:- v1 #0x0 !Int32 @fs0
      v4 = UnboxInt32:I32 v0
      v5 = UnboxInt32:I32 v1
      v6 = Int32AddChecked:I32 v4, v5 !NoOverflow @fs0
      v7 = BoxInt32:T v6
      v8 = CheckTag:- v7 #0x0 !Int32 @fs1
      v9 = UnboxInt32:I32 v7
      v10 = ConstInt32:I32
      v11 = Int32Or:I32 v9, v10
      v12 = BoxInt32:T v11
      Return v12
    fs0 = 0 0 - - [v0, v0, v0, v0, v0, v1]
    fs1 = 0 6 - - [v0, v0, v0, v0, v7]
    """,
    """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = CheckTag:- v0 #0x0 !Int32 @fs0
      v3 = CheckTag:- v1 #0x0 !Int32 @fs0
      v4 = UnboxInt32:I32 v0
      v5 = UnboxInt32:I32 v1
      v6 = Int32MulChecked:I32 v4, v5 !NoOverflow @fs0
      v7 = BoxInt32:T v6
      Return v7
    fs0 = 0 0 - - [v0, v0, v0, v0, v0, v1]
    """,
    """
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
    """,
    """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = CheckTag:- v0 #0x0 !Int32 @fs0
      v3 = CheckTag:- v1 #0x0 !Int32 @fs0
      v4 = UnboxInt32:I32 v0
      v5 = UnboxInt32:I32 v1
      v6 = Int32AddChecked:I32 v4, v5 !NoOverflow @fs0
      v7 = Int32SubChecked:I32 v4, v5 !NoOverflow @fs0
      v8 = Int32Lt:B v6, v7
      v9 = BoxBit:T v8
      Return v9
    fs0 = 0 0 - - [v0, v0, v0, v0, v0, v1]
    """,
    """
    b0:
      v0 = Param:T #0x4
      v1 = CheckTag:- v0 #0x0 !Int32 @fs0
      v2 = UnboxInt32:I32 v0
      v3 = Int32NegChecked:I32 v2 !NoOverflow @fs0
      v4 = BoxInt32:T v3
      Return v4
    fs0 = 0 0 - - [v0, v0, v0, v0, v0]
    """,
    """
    b0:
      v0 = Param:T #0x4
      v1 = TagTest:B v0 #0x0
      Branch v1 -> b1, b2
    b1 <- b0:
      v2 = AllocObject:X #0xa
      v3 = BoxIndex:T v2 #0x6
      Jump -> b3
    b2 <- b0:
      v4 = CheckTag:- v0 #0x6 !Object @fs0
      v5 = UnboxIndex:X v0
      v6 = CheckShape:- v5 [20] !Shape @fs0
      Jump -> b3
    b3 <- b1, b2:
      v7 = Phi:T v3, v0
      Return v7
    fs0 = 0 0 - - [v0, v0, v0, v0, v0]
    """,
    """
    b0:
      v0 = Param:T #0x4
      v1 = CheckTag:- v0 #0x0 !Int32 @fs0
      v2 = UnboxInt32:I32 v0
      v3 = Int32AddChecked:I32 v2, v2 !NoOverflow @fs0
      v4 = ConstInt32:I32
      v5 = ConstInt32:I32 #0x1
      v6 = Int32Or:I32 v3, v4
      v7 = Int32Xor:I32 v3, v5
      v8 = Int32Add:I32 v6, v7
      v9 = BoxInt32:T v8
      Return v9
    fs0 = 0 0 - - [v0, v0, v0, v0, v0]
    """,
]

test "L5-06 verify: the representation pass's output passes every SSA row, J6's row and the conversion row" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    empty := helios.ReprLedger.Empty()
    sites: [1]helios.BuildSiteLedger = [helios.BuildSiteLedger(code: 0, offset: 0, bits: u32(1) << u32(u8(helios_ir.CheckKind.NoOverflow)))]
    ledger := try helios.ReprLedger.New(sites[..])
    for text in LatGraphs {
        for which in 0..2 {
            var g := try LatParse(&arena, text)
            Assert((try FirstFinding(&g, &arena)).IsNone())
            l := if which == 0 { &empty } else { &ledger }
            r := try LatRunRepr(&arena, mut g, l)
            facts := r.Facts()
            Assert((try FirstFinding(&g, &arena)).IsNone())
            Assert((try FirstReprFinding(&g, r.Types(), &facts, &arena)).IsNone())
            try VerifySsa(&g, &arena)
            try VerifyRepr(&g, r.Types(), &facts, &arena)
        }
    }
}

test "L5-06 verify: shape sets arise on a graph the SSA rows accept (an allocation, a shape check on an index)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := try LatParse(&arena, LatGraphs[8])
    Assert((try FirstFinding(&g, &arena)).IsNone())
    var lat := try helios.LatPass.New(&arena, &g)
    _ = try helios.RunStepped(mut lat, mut g, 1 << 30)
    // The new object's shape 10, and the parameter's 20 from the check on its index.
    t := lat.Types().TypeOf(g.FirstPhi(3))
    shapes := lat.Types().ShapesOf(t)
    Assert(t.kinds == helios.LatObject && shapes.Len() == 2 && shapes[0] == 10 && shapes[1] == 20)
}

// Doubles and their boxes: a converted int32, a typed-array load, their sum, a remainder, a signalling-NaN
// constant.
const LatJ6Graph: str = """
    b0:
      v0 = Param:T #0x4
      v1 = CheckTag:- v0 #0x0 !Int32 @fs0
      v2 = UnboxInt32:I32 v0
      v3 = Int32ToFloat64:F64 v2
      v4 = ConstWord64:W
      v5 = LoadTypedArray:F64 v4, v4 #0x15
      v6 = Float64Add:F64 v3, v5
      v7 = Float64Mod:F64 v3, v3
      v8 = ConstFloat64:F64 #0x7ff4000000000000
      v9 = Float64Add:F64 v3, v3
      v10 = BoxFloat64:T v6
      v11 = BoxFloat64:T v7
      v12 = BoxFloat64:T v8
      v13 = BoxFloat64:T v9
      Return v13
    fs0 = 0 0 - - [v0, v0, v0, v0, v0]
    """

test "L5-06 verify: J6's row catches each seeded unsafe claim at its node (V9 load, Mk-computed op, NaN constant, unsafe operand)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := try LatParse(&arena, LatJ6Graph)
    r := try LatRunRepr(&arena, mut g, &helios.ReprLedger.Empty())
    facts := r.Facts()
    Assert(CheckBoxFloat64(&g, &facts).IsNone())
    conv := LatFind(&g, helios_ir.Op.Int32ToFloat64)
    load := LatFind(&g, helios_ir.Op.LoadTypedArray)
    rem := LatFind(&g, helios_ir.Op.Float64Mod)
    nan := LatFind(&g, helios_ir.Op.ConstFloat64)
    // The pass's facts: the conversion and the sum of two conversions are safe, nothing that reads the load is.
    Assert(facts.Safe(conv) && !facts.Safe(load) && !facts.Safe(rem) && !facts.Safe(nan))
    for seeded in [load, rem, nan] {
        var claims := arena.Slice[bool](g.NodeCount()) else { Panic("oom") }
        for i in 0..g.NodeCount() {
            claims[i] = facts.Safe(Trunc[u32](i))
        }
        claims[int(seeded)] = true
        bad := helios.ReprFacts.Of(claims[..])
        f := CheckBoxFloat64(&g, &bad) else { Panic("no finding") }
        Assert(f.row == ReprRow.BoxFloat64 && f.node == seeded)
        failed := match VerifyRepr(&g, r.Types(), &bad, &arena) {
            ok(_) { false }
            err(e) { e.kind == layout.CompileErrorKind.Verify }
        }
        Assert(failed)
    }
    // A sum claimed safe over the unsafe load: the finding is at the sum, whose operand is not claimed.
    var claims := arena.Slice[bool](g.NodeCount()) else { Panic("oom") }
    for i in 0..g.NodeCount() {
        claims[i] = facts.Safe(Trunc[u32](i))
    }
    var sum := helios_ir.NoNode
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(&g, n) && g.Op(n) == helios_ir.Op.Float64Add && g.Input(n, 1) == load {
            sum = n
        }
    }
    claims[int(sum)] = true
    bad := helios.ReprFacts.Of(claims[..])
    f := CheckBoxFloat64(&g, &bad) else { Panic("no finding") }
    Assert(f.node == sum)
}

// Runs the lattice over `g` and the conversion row.
LatUnboxFinding(a: &Arena, text: str): layout.CompileError!?ReprFinding {
    var g := try LatParse(a, text)
    var lat := try helios.LatPass.New(a, &g)
    _ = try helios.RunStepped(mut lat, mut g, 1 << 30)
    return try CheckUnboxes(&g, lat.Types(), a)
}

test "L5-06 verify: the conversion row: an unbox needs a check, a branch or a type that proves its operand" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    // No check at all.
    f1 := try LatUnboxFinding(&arena, """
        b0:
          v0 = Param:T #0x4
          v1 = UnboxInt32:I32 v0
          v2 = BoxInt32:T v1
          Return v2
        """)
    x1 := f1 else { Panic("an unchecked unbox passed") }
    Assert(x1.row == ReprRow.Unbox && x1.node == 1)
    // A dominating CheckTag, and a CheckTag of Int32 before an UnboxFloat64: clean.
    f2 := try LatUnboxFinding(&arena, """
        b0:
          v0 = Param:T #0x4
          v1 = CheckTag:- v0 #0x0 !Int32 @fs0
          v2 = UnboxInt32:I32 v0
          v3 = UnboxFloat64:F64 v0
          v4 = BoxInt32:T v2
          Return v4
        fs0 = 0 0 - - [v0, v0, v0, v0]
        """)
    Assert(f2.IsNone())
    // A CheckTag of Number does not prove an int32.
    f3 := try LatUnboxFinding(&arena, """
        b0:
          v0 = Param:T #0x4
          v1 = CheckTag:- v0 #0x2 !Number @fs0
          v2 = UnboxInt32:I32 v0
          v3 = BoxInt32:T v2
          Return v3
        fs0 = 0 0 - - [v0, v0, v0, v0]
        """)
    Assert(f3.IsSome())
    // The true edge of a Branch on TagTest(Int32): clean; the false edge: a finding.
    f4 := try LatUnboxFinding(&arena, """
        b0:
          v0 = Param:T #0x4
          v1 = TagTest:B v0 #0x0
          Branch v1 -> b1, b2
        b1 <- b0:
          v2 = UnboxInt32:I32 v0
          v3 = BoxInt32:T v2
          Return v3
        b2 <- b0:
          Return v0
        """)
    Assert(f4.IsNone())
    f5 := try LatUnboxFinding(&arena, """
        b0:
          v0 = Param:T #0x4
          v1 = TagTest:B v0 #0x0
          Branch v1 -> b1, b2
        b1 <- b0:
          Return v0
        b2 <- b0:
          v2 = UnboxInt32:I32 v0
          v3 = BoxInt32:T v2
          Return v3
        """)
    Assert(f5.IsSome())
    // A check in a sibling branch does not dominate.
    f6 := try LatUnboxFinding(&arena, """
        b0:
          v0 = Param:T #0x4
          v1 = Param:T #0x5
          v2 = TagTest:B v1 #0x0
          Branch v2 -> b1, b2
        b1 <- b0:
          v3 = CheckTag:- v0 #0x0 !Int32 @fs0
          Jump -> b3
        b2 <- b0:
          Jump -> b3
        b3 <- b1, b2:
          v4 = UnboxInt32:I32 v0
          v5 = BoxInt32:T v4
          Return v5
        fs0 = 0 0 - - [v0, v0, v0, v0]
        """)
    Assert(f6.IsSome())
    // An operand the lattice types as an int32 needs no check.
    f7 := try LatUnboxFinding(&arena, """
        b0:
          v0 = ConstTagged:T #0xfff9000000000003
          v1 = UnboxInt32:I32 v0
          v2 = BoxInt32:T v1
          Return v2
        """)
    Assert(f7.IsNone())
    // An unbox with no operand at all (a malformed graph) is a finding, never a read past the operand list.
    var g := helios_ir.Graph.New(&arena)
    b := try g.AddBlock()
    u := try g.Add(b, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, helios_ir.NoInputs)
    _ = try g.SetReturnSentinel(b, helios_ir.SentinelExc)
    var lat := try helios.LatPass.New(&arena, &g)
    _ = try helios.RunStepped(mut lat, mut g, 1 << 30)
    f8 := try CheckUnboxes(&g, lat.Types(), &arena)
    x8 := f8 else { Panic("an unbox with no operand passed") }
    Assert(x8.row == ReprRow.Unbox && x8.node == u)
}
