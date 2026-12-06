// Why: E-graph extraction must pick the lowest-cost equivalent form deterministically, break ties consistently, saturate overflowing costs, and reject invalid inputs.
// What: Six unit tests (ElabTestMatch, ElabTestEgraph) verifying cost selection, determinism, budget=1 stepping, saturation, commutative matching, and error handling.
// How: Constructs small e-graphs with competing equivalent forms and runs ExtractPass both unstepped and stepped one node at a time.

import helios_ir
import layout
import std.mem
import tuning

// Test rules over Int32 (sound; no proof is needed of a test matcher):
//   (Int32Mul x (ConstInt32 2)) -> (Int32Shl x (ConstInt32 1))   cost 3 against 1
//   (Int32Shl x (ConstInt32 1)) -> (Int32Add x x)                equal cost, one node against two
//   (Int32Xor x (ConstInt32 0)) -> (Int32Or x (ConstInt32 0))    equal cost and nodes
ElabTestMatch(eg: mut Egraph, n: EgraphId): layout.CompileError!void {
    match eg.Op(n) {
        .Int32Mul {
            x := EgTestOtherThanConst(&*eg, n, helios_ir.Op.ConstInt32, 2)
            if x != EgraphNone {
                one := try eg.Make(helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, EgraphNoArgs)
                shl := try eg.Make(helios_ir.Op.Int32Shl, helios_ir.Rep.Int32, 0, [x, one][..])
                _ = try eg.Rewrite(n, shl)
            }
        }
        .Int32Shl {
            if EgTestIsConst(&*eg, eg.Arg(n, 1), helios_ir.Op.ConstInt32, 1) {
                x := eg.Arg(n, 0)
                add := try eg.Make(helios_ir.Op.Int32Add, helios_ir.Rep.Int32, 0, [x, x][..])
                _ = try eg.Rewrite(n, add)
            }
        }
        .Int32Xor {
            x := EgTestOtherThanConst(&*eg, n, helios_ir.Op.ConstInt32, 0)
            if x != EgraphNone {
                zero := try eg.Make(helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, EgraphNoArgs)
                alt := try eg.Make(helios_ir.Op.Int32Or, helios_ir.Rep.Int32, 0, [x, zero][..])
                _ = try eg.Rewrite(n, alt)
            }
        }
        _ {}
    }
}

// An e-graph over a one-block graph whose first node is leaf `x` (an Int32 skeleton value), under `ElabTestMatch`.
ElabTestEgraph(a: &Arena, g: mut helios_ir.Graph): layout.CompileError!Egraph from a {
    b := try g.AddBlock()
    p := try g.AddImm(b, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    for _ in 0..63 {
        _ = try g.AddImm(b, helios_ir.Op.LoadField, helios_ir.Rep.Int32, 8, [p][..])
    }
    _ = try g.SetReturn(b, p)
    return try Egraph.New(a, &*g, ElabTestMatch)
}

test "L7-05 extraction: the cheaper form wins; ties go to fewer nodes, then to the lower id" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    var eg := try ElabTestEgraph(&arena, mut g)
    x := try eg.MakeLeaf(1, helios_ir.Op.LoadField, helios_ir.Rep.Int32)
    two := try eg.Make(helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 2, EgraphNoArgs)
    zero := try eg.Make(helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, EgraphNoArgs)
    // x * 2 = x << 1 = x + x: the add (cost 1, one node) beats the shift (cost 1, two nodes) and the multiply (3).
    mul := try eg.Make(helios_ir.Op.Int32Mul, helios_ir.Rep.Int32, 0, [x, two][..])
    // An Or made first, then the Xor the rule unions with it: equal cost and nodes, so the lower id, the Or.
    or_first := try eg.Make(helios_ir.Op.Int32Or, helios_ir.Rep.Int32, 0, [x, zero][..])
    xor := try eg.Make(helios_ir.Op.Int32Xor, helios_ir.Rep.Int32, 0, [x, zero][..])
    // A Xor alone in its class keeps itself.
    y := try eg.MakeLeaf(2, helios_ir.Op.LoadField, helios_ir.Rep.Int32)
    xor_y := try eg.Make(helios_ir.Op.Int32Xor, helios_ir.Rep.Int32, 0, [y, zero][..])
    var ext := try Extraction.New(&arena, eg, tuning.OpCostsX64)
    _ = try RunStepped(mut ext, mut g, 1 << 20)
    eg2 := ext.Graph()
    m := ext.Choice(mul)
    Assert(eg2.Op(m) == helios_ir.Op.Int32Add && eg2.Arg(m, 0) == x && eg2.Arg(m, 1) == x)
    Assert(ext.Cost(mul) == 1 && ext.Nodes(mul) == 1)
    Assert(ext.Choice(xor) == or_first && ext.Cost(xor) == 1 && ext.Nodes(xor) == 2)
    // The Or's own id never saw the union, so it keeps itself too.
    Assert(ext.Choice(or_first) == or_first)
    // xor_y's class now contains both xor_y and the Or made after it (via commutative match): equal cost/nodes, lower id wins.
    xy := ext.Choice(xor_y)
    Assert(eg2.Op(xy) == helios_ir.Op.Int32Xor && ext.Cost(xor_y) == 1 && ext.Nodes(xor_y) == 2 && xy < xor_y)
    // A leaf costs nothing and computes nothing.
    Assert(ext.Choice(x) == x && ext.Cost(x) == 0 && ext.Nodes(x) == 0)
}

test "L7-05 extraction: deterministic over repeated runs, and stepped one id at a time equals one step" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g1 := ParseGraph(&arena, EgTestLoop) else { Panic("the e-graph test graph does not parse") }
    var g2 := ParseGraph(&arena, EgTestLoop) else { Panic("the e-graph test graph does not parse") }
    var eg1 := try Egraph.New(&arena, &g1, EgTestMatch)
    _ = try RunStepped(mut eg1, mut g1, 1 << 20)
    var eg2 := try Egraph.New(&arena, &g2, EgTestMatch)
    _ = try RunStepped(mut eg2, mut g2, 1 << 20)
    var e1 := try Extraction.New(&arena, eg1, tuning.OpCostsX64)
    _ = try RunStepped(mut e1, mut g1, 1 << 20)
    var e2 := try Extraction.New(&arena, eg2, tuning.OpCostsX64)
    steps := try RunStepped(mut e2, mut g2, 1)
    Assert(steps > 20)
    n := e1.Graph().Count()
    Assert(n == e2.Graph().Count() && n > 20 && e1.Done() && e2.Done())
    for i in 0..n {
        c := Trunc[u32](i)
        Assert(e1.Choice(c) == e2.Choice(c) && e1.Cost(c) == e2.Cost(c) && e1.Nodes(c) == e2.Nodes(c))
    }
}

test "L7-05 extraction: costs and node counts saturate along a chain of shared operands" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    var eg := try ElabTestEgraph(&arena, mut g)
    var v := try eg.MakeLeaf(1, helios_ir.Op.LoadField, helios_ir.Rep.Int32)
    // v = v & v counts its operand twice, so the counted cost and node count double per level.
    for _ in 0..40 {
        v = try eg.Make(helios_ir.Op.Int32And, helios_ir.Rep.Int32, 0, [v, v][..])
    }
    var ext := try Extraction.New(&arena, eg, tuning.OpCostsX64)
    _ = try RunStepped(mut ext, mut g, 1 << 20)
    Assert(ext.Cost(v) == 0xFFFF_FFFF && ext.Nodes(v) == 0xFFFF_FFFF)
}

test "L7-05 extraction: the op classes take x86-64's table" (sys: &System) {
    _ = sys
    c := tuning.OpCostsX64
    Assert(ExtractOpCost(helios_ir.Op.ConstInt32, 0xFFFF_FFFF, &c) == 0)
    Assert(ExtractOpCost(helios_ir.Op.ConstWord64, 0xFFFF_FFFF_8000_0000, &c) == 0)
    Assert(ExtractOpCost(helios_ir.Op.ConstWord64, 0xFFFF_FFFF_7FFF_FFFF, &c) == 1)
    Assert(ExtractOpCost(helios_ir.Op.ConstWord64, 0x7FFF_FFFF, &c) == 0)
    Assert(ExtractOpCost(helios_ir.Op.ConstWord64, 0x8000_0000, &c) == 1)
    Assert(ExtractOpCost(helios_ir.Op.ConstTagged, 0x7FFF_0000_0000_0000, &c) == 1)
    Assert(ExtractOpCost(helios_ir.Op.ConstFloat64, 0, &c) == 1)
    Assert(ExtractOpCost(helios_ir.Op.Int32Add, 0, &c) == 1 && ExtractOpCost(helios_ir.Op.Word64Shl, 0, &c) == 1)
    Assert(ExtractOpCost(helios_ir.Op.Int32Xor, 0, &c) == 1 && ExtractOpCost(helios_ir.Op.Int32Mul, 0, &c) == 3)
    Assert(ExtractOpCost(helios_ir.Op.Word64Mul, 0, &c) == 3 && ExtractOpCost(helios_ir.Op.Int32Div, 0, &c) == 20)
    Assert(ExtractOpCost(helios_ir.Op.Int32Mod, 0, &c) == 20 && ExtractOpCost(helios_ir.Op.Float64Add, 0, &c) == 4)
    Assert(ExtractOpCost(helios_ir.Op.Float64Mul, 0, &c) == 4 && ExtractOpCost(helios_ir.Op.Float64Div, 0, &c) == 15)
    Assert(ExtractOpCost(helios_ir.Op.Float64Sqrt, 0, &c) == 20 && ExtractOpCost(helios_ir.Op.Float64Pow, 0, &c) == 20)
    Assert(ExtractOpCost(helios_ir.Op.VecAdd, 0, &c) == 4)
    Assert(ExtFitsImm32(0) && ExtFitsImm32(0x7FFF_FFFF) && ExtFitsImm32(0xFFFF_FFFF_8000_0000))
    Assert(!ExtFitsImm32(0x8000_0000) && !ExtFitsImm32(0xFFFF_FFFF_7FFF_FFFF))
}

test "L7-05 extraction: commutative constant on operand 0 still finds the cheaper add form" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    var eg := try ElabTestEgraph(&arena, mut g)
    x := try eg.MakeLeaf(1, helios_ir.Op.LoadField, helios_ir.Rep.Int32)
    two := try eg.Make(helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 2, EgraphNoArgs)
    // `2 * x` (constant on operand 0) matches through `EgTestOtherThanConst` and extracts as `x + x`.
    mul := try eg.Make(helios_ir.Op.Int32Mul, helios_ir.Rep.Int32, 0, [two, x][..])
    var ext := try Extraction.New(&arena, eg, tuning.OpCostsX64)
    _ = try RunStepped(mut ext, mut g, 1 << 20)
    m := ext.Choice(mul)
    Assert(ext.Graph().Op(m) == helios_ir.Op.Int32Add && ext.Cost(mul) == 1 && ext.Nodes(mul) == 1)
}

test "L7-05 extraction: failed or unfinished e-graphs fail New cleanly and arena exhaustion returns LimitError" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    var eg := try ElabTestEgraph(&arena, mut g)
    eg.failed = true
    var bad_failed := false
    _ = Extraction.New(&arena, eg, tuning.OpCostsX64) else { bad_failed = true }
    Assert(bad_failed)

    var g2 := helios_ir.Graph.New(&arena)
    var eg2 := try ElabTestEgraph(&arena, mut g2)
    eg2.depth = 1
    var bad_depth := false
    _ = Extraction.New(&arena, eg2, tuning.OpCostsX64) else { bad_depth = true }
    Assert(bad_depth)

    // Bounded arena OOM: `Arena.NewIn` succeeds in one 4 KiB chunk (4352 B buffer), then `Extraction.New` asks for more and returns `Limit`.
    var eg3 := try Egraph.WithLimit(&arena, 500, 2000, EgTestNoRules)
    for k in 0..450 {
        _ = try eg3.Make(helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, u64(Trunc[u32](k)), EgraphNoArgs)
    }
    var buf: [4352]u8 = [0; 4352]
    f := mem.Fixed.New(mut buf[..])
    var tiny := try Arena.NewIn(f.Alloc())
    defer tiny.Free()
    var oom := false
    _ = Extraction.New(&tiny, eg3, tuning.OpCostsX64) else err {
        Assert(err.kind == layout.CompileErrorKind.Limit)
        oom = true
    }
    Assert(oom)
}
