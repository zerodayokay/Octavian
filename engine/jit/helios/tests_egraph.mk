// Why: Core e-graph operations must hash-cons identical pure nodes, apply rewrite rules on insertion, preserve phis, and survive table growth.
// What: Three unit tests verifying value numbering (including commutative operands), test-rule rewrites, and table rehashing beyond twice the IR node count.
// How: Creates e-nodes under test matchers in an arena-backed Egraph and checks class equivalence and growth behavior.

import helios_ir
import layout

// A graph of `k` int32 params (unboxed from Tagged params) in one block; returns the unboxed values' ids.
EgTestParams(g: mut helios_ir.Graph, out: mut []helios_ir.NodeId): layout.CompileError!void {
    b := try g.AddBlock()
    for i in 0..out.Len() {
        p := try g.AddImm(b, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + u64(Cast[u32](i)), helios_ir.NoInputs)
        out[i] = try g.Add(b, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p][..])
    }
}

test "L7-03 e-graph: identical nodes are one node (value numbering), commutative operands in either order" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    var xs: [2]helios_ir.NodeId = [0; 2]
    try EgTestParams(mut g, mut xs[..])
    var eg := try Egraph.New(&arena, &g, EgTestNoRules)
    x := try eg.MakeLeaf(xs[0], helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32)
    y := try eg.MakeLeaf(xs[1], helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32)
    a := try eg.Make(helios_ir.Op.Int32Add, helios_ir.Rep.Int32, 0, [x, y][..])
    b := try eg.Make(helios_ir.Op.Int32Add, helios_ir.Rep.Int32, 0, [y, x][..])
    s1 := try eg.Make(helios_ir.Op.Int32Sub, helios_ir.Rep.Int32, 0, [x, y][..])
    s2 := try eg.Make(helios_ir.Op.Int32Sub, helios_ir.Rep.Int32, 0, [y, x][..])
    c1 := try eg.Make(helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 7, EgraphNoArgs)
    c2 := try eg.Make(helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 7, EgraphNoArgs)
    c3 := try eg.Make(helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 8, EgraphNoArgs)
    Assert(a == b && c1 == c2)
    // Not commutative, a different immediate, two leaves: different nodes.
    Assert(s1 != s2 && c1 != c3 && x != y)
    Assert(eg.Count() == 7)
}

test "L7-03 e-graph: the four test rules rewrite on creation" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    var xs: [1]helios_ir.NodeId = [0; 1]
    try EgTestParams(mut g, mut xs[..])
    var eg := try Egraph.WithLimit(&arena, g.NodeCount(), 64, EgTestMatch)
    x := try eg.MakeLeaf(xs[0], helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32)
    zero := try eg.Make(helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, EgraphNoArgs)
    one := try eg.Make(helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, EgraphNoArgs)
    add := try eg.Make(helios_ir.Op.Int32Add, helios_ir.Rep.Int32, 0, [zero, x][..])
    mul := try eg.Make(helios_ir.Op.Int32Mul, helios_ir.Rep.Int32, 0, [x, one][..])
    sub := try eg.Make(helios_ir.Op.Int32Sub, helios_ir.Rep.Int32, 0, [x, x][..])
    n1 := try eg.Make(helios_ir.Op.Int32Neg, helios_ir.Rep.Int32, 0, [x][..])
    n2 := try eg.Make(helios_ir.Op.Int32Neg, helios_ir.Rep.Int32, 0, [n1][..])
    Assert(eg.IsUnion(add) && eg.Same(add, x))
    Assert(eg.IsUnion(mul) && eg.Same(mul, x))
    Assert(eg.IsUnion(sub) && eg.Same(sub, zero))
    Assert(eg.IsUnion(n2) && eg.Same(n2, x))
    // x + 1 matches no rule.
    inc := try eg.Make(helios_ir.Op.Int32Add, helios_ir.Rep.Int32, 0, [x, one][..])
    Assert(eg.IsNode(inc) && !eg.Same(inc, x))
}

test "L7-03 e-graph: the table grows past twice the IR's node count and value numbering still holds" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    // An IR of 4 nodes: 16 slots, so the ninth e-node doubles the table, and later ones double it again.
    var eg := try Egraph.WithLimit(&arena, 4, 1024, EgTestNoRules)
    Assert(eg.table.Len() == 16)
    for k in 0..200 {
        _ = try eg.Make(helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, u64(Cast[u32](k)), EgraphNoArgs)
    }
    Assert(eg.table.Len() == 512 && eg.Count() == 200)
    // Every constant is found again, not made again.
    for k in 0..200 {
        c := try eg.Make(helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, u64(Cast[u32](k)), EgraphNoArgs)
        Assert(int(c) == k)
    }
    Assert(eg.Count() == 200)
}
