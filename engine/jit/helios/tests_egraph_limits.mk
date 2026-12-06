// Why: E-graph rewriting must enforce per-node rewrite caps, class size caps, nested right-hand rewrite depth caps, and per-compile node budgets.
// What: Four limit-enforcement tests (EgTestFlood, EgTestFloodLeaves, EgTestDeep, EgTestClassNodes, EgTestHas, EgTestMakeFails).
// How: Uses intentionally expansive test matchers to hit the 8-rewrite cap, class-size cap, depth-5 right-hand-side cap, and 4x IR-node CompileError cap.

import helios_ir
import layout

// Rewrites `Int32Xor` to twenty fresh constants, stopping when `Rewrite` says the node is full.
EgTestFlood(eg: mut Egraph, n: EgraphId): layout.CompileError!void {
    if eg.Op(n) != helios_ir.Op.Int32Xor {
        return
    }
    for j in 0..20 {
        c := try eg.Make(helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1000 + u64(Cast[u32](j)), EgraphNoArgs)
        if !try eg.Rewrite(n, c) {
            return
        }
    }
}

// Floods a node with synthetic leaves instead to isolate the per-node limit from the e-node cap.
EgTestFloodLeaves(eg: mut Egraph, n: EgraphId): layout.CompileError!void {
    if eg.Op(n) != helios_ir.Op.Int32Xor {
        return
    }
    for j in 0..20 {
        leaf := try eg.MakeLeaf(Trunc[u32](j), helios_ir.Op.Param, helios_ir.Rep.Int32)
        if !try eg.Rewrite(n, leaf) {
            return
        }
    }
}

// (Int32Sub x (ConstInt32 k)), k > 0 -> (Int32Add (Int32Sub x (ConstInt32 k-1)) (ConstInt32 -1)): each right side
// holds a node the rule matches again, so only the depth limit ends the chain.
EgTestDeep(eg: mut Egraph, n: EgraphId): layout.CompileError!void {
    if eg.Op(n) != helios_ir.Op.Int32Sub {
        return
    }
    k := eg.Arg(n, 1)
    if !eg.IsNode(k) || eg.Op(k) != helios_ir.Op.ConstInt32 || eg.Imm(k) == 0 {
        return
    }
    km1 := try eg.Make(helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, eg.Imm(k) - 1, EgraphNoArgs)
    inner := try eg.Make(helios_ir.Op.Int32Sub, helios_ir.Rep.Int32, 0, [eg.Arg(n, 0), km1][..])
    m1 := try eg.Make(helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0xFFFF_FFFF, EgraphNoArgs)
    rhs := try eg.Make(helios_ir.Op.Int32Add, helios_ir.Rep.Int32, 0, [inner, m1][..])
    _ = try eg.Rewrite(n, rhs)
}

// The number of pure e-nodes in `c`'s class.
EgTestClassNodes(eg: &Egraph, c: EgraphId): int {
    var k := 0
    var m := eg.FirstNode(c)
    for m != EgraphNone {
        k += 1
        m = eg.NextNode(c, m)
    }
    return k
}

// True when some e-node is `op` with immediate `imm` (a constant), or, for `Int32Sub`, has `ConstInt32 imm` as its
// second operand.
EgTestHas(eg: &Egraph, op: helios_ir.Op, imm: u64): bool {
    for i in 0..eg.Count() {
        n := Trunc[u32](i)
        if !eg.IsNode(n) || eg.Op(n) != op {
            continue
        }
        if op == helios_ir.Op.Int32Sub {
            k := eg.Arg(n, 1)
            if eg.IsNode(k) && eg.Imm(k) == imm {
                return true
            }
        } else if eg.Imm(n) == imm {
            return true
        }
    }
    return false
}

// True when making constant `k` fails.
EgTestMakeFails(eg: mut Egraph, k: u64): bool {
    _ = eg.Make(helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, k, EgraphNoArgs) else { return true }
    return false
}

test "L7-03 e-graph limit: at most 8 rewrites per node" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var eg := try Egraph.WithLimit(&arena, 0, 256, EgTestFloodLeaves)
    a := try eg.Make(helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, EgraphNoArgs)
    b := try eg.Make(helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 2, EgraphNoArgs)
    x := try eg.Make(helios_ir.Op.Int32Xor, helios_ir.Rep.Int32, 0, [a, b][..])
    // Two constants, the node and its eight pairs of leaf and union. Leaves are not e-nodes.
    Assert(eg.IsUnion(x) && EgTestClassNodes(&eg, x) == 1)
    Assert(eg.Count() == 3 + 2 * EgraphMaxRewrites)
}

test "L7-03 e-graph limit: a union cannot grow a class beyond the L-422 target" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var eg := try Egraph.WithLimit(&arena, 0, 256, EgTestFlood)
    k := try eg.Make(helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, EgraphNoArgs)
    x := try eg.Make(helios_ir.Op.Int32Xor, helios_ir.Rep.Int32, 0, [k, k][..])
    Assert(EgTestClassNodes(&eg, x) == EgraphMaxClassNodes)
    // The failed union did not change the new node's class or allow the loop to try the next rewrite.
    next := try eg.Make(helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1004, EgraphNoArgs)
    Assert(!eg.Same(x, next) && !EgTestHas(&eg, helios_ir.Op.ConstInt32, 1005))
}

test "L7-03 e-graph limit: right sides are rewritten to depth 5" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var eg := try Egraph.WithLimit(&arena, 0, 256, EgTestDeep)
    x := try eg.MakeLeaf(0, helios_ir.Op.Param, helios_ir.Rep.Int32)
    k := try eg.Make(helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 100, EgraphNoArgs)
    _ = try eg.Make(helios_ir.Op.Int32Sub, helios_ir.Rep.Int32, 0, [x, k][..])
    // Depth 0 made x - 100; depths 1 to 5 made x - 99 to x - 95; x - 95, made at depth 5, was not rewritten.
    for j in 95..101 {
        Assert(EgTestHas(&eg, helios_ir.Op.Int32Sub, u64(Cast[u32](j))))
    }
    Assert(!EgTestHas(&eg, helios_ir.Op.Int32Sub, 94))
    Assert(eg.depth == 0)
}

test "L7-03 e-graph limit: four ids per IR node, a CompileError past it" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    b := try g.AddBlock()
    p := try g.AddImm(b, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    _ = try g.SetReturn(b, p)
    var eg := try Egraph.New(&arena, &g, EgTestNoRules)
    Assert(eg.Limit() == EgraphGrowth * g.NodeCount())
    for k in 0..eg.Limit() {
        Assert(!EgTestMakeFails(mut eg, u64(Cast[u32](k))))
    }
    // An existing node is found, not made, so it still succeeds at the limit; a new one fails.
    Assert(!EgTestMakeFails(mut eg, 0) && EgTestMakeFails(mut eg, 1 << 20))
    Assert(eg.Count() == eg.Limit())
    // A rewrite past the limit fails too: the flood's constants run out of ids.
    var small := try Egraph.WithLimit(&arena, 0, 6, EgTestFlood)
    c := try small.Make(helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, EgraphNoArgs)
    _ = small.Make(helios_ir.Op.Int32Xor, helios_ir.Rep.Int32, 0, [c, c][..]) else e {
        Assert(e.kind == layout.CompileErrorKind.Limit && small.Count() == 6)
        return
    }
    Assert(false)
}
