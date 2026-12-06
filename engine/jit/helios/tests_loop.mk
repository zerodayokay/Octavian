// Why: Loop discovery and shaping must build accurate loop trees, create preheaders and dedicated exit blocks, maintain SSA for detached nodes, and leave irreducible regions untouched.
// What: `LoopNest`, `LoopBuildNest`, `LoopTestSlot`, `LoopTestTree`, `LoopTestSsa`, `LoopTestUses`, `LoopTestAvail`, and 5 `test` blocks covering nested loops, dedicated exits, stepped execution, irreducible regions, and merged preheaders.
// How: Constructs nested and multi-latch loop graphs, runs `LoopShape` stepped and unstepped, and verifies dominance/SSA availability across all blocks and detached uses.

import helios_ir
import layout

// The blocks and nodes of the nested two-loop test graph.
struct LoopNest {
    i: helios_ir.NodeId
    j: helios_ir.NodeId
    t: helios_ir.NodeId
    s: helios_ir.NodeId
    f: helios_ir.NodeId
    use_f: helios_ir.NodeId
}

// b0 entry -> b1 (outer header: i) -> b2 (inner header: j) -> b3 (j == 7 exits both loops to b7) -> b4 (inner latch)
// -> b2; b2's exit b5 is the outer latch -> b1; b1's exit b6 -> b8; b7 -> b8 (a join of the outer loop's two exits),
// where i is used again. A detached pure node f = i + 1 is used in b6 (O2's form after the skeleton split).
LoopBuildNest(g: mut helios_ir.Graph): layout.CompileError!LoopNest {
    var b := [helios_ir.NoBlock; 9]
    for k in 0..9 {
        b[k] = try g.AddBlock()
    }
    p := try g.AddImm(b[0], helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    n := try g.Add(b[0], helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p][..])
    c0 := try g.AddImm(b[0], helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    c1 := try g.AddImm(b[0], helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    c7 := try g.AddImm(b[0], helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 7, helios_ir.NoInputs)
    _ = try g.SetJump(b[0], b[1])
    // b1: the outer header.
    i := try g.AddPhi(b[1], helios_ir.Rep.Int32)
    lt1 := try g.Add(b[1], helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [i, n][..])
    _ = try g.SetBranch(b[1], lt1, b[2], b[6])
    // b2: the inner header.
    j := try g.AddPhi(b[2], helios_ir.Rep.Int32)
    lt2 := try g.Add(b[2], helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [j, n][..])
    _ = try g.SetBranch(b[2], lt2, b[3], b[5])
    // b3: the early exit out of both loops.
    eq := try g.Add(b[3], helios_ir.Op.Int32Eq, helios_ir.Rep.Bit, [j, c7][..])
    _ = try g.SetBranch(b[3], eq, b[7], b[4])
    // b4: the inner latch.
    j2 := try g.Add(b[4], helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [j, c1][..])
    _ = try g.SetJump(b[4], b[2])
    // b5: the outer latch.
    i2 := try g.Add(b[5], helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [i, c1][..])
    _ = try g.SetJump(b[5], b[1])
    // b6: the outer loop's normal exit, using the detached f.
    f := try g.Add(helios_ir.NoBlock, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [i, c1][..])
    use_f := try g.Add(b[6], helios_ir.Op.Int32Neg, helios_ir.Rep.Int32, [f][..])
    _ = try g.SetJump(b[6], b[8])
    // b7: the early exit, using i and j.
    s := try g.Add(b[7], helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [i, j][..])
    _ = try g.SetJump(b[7], b[8])
    // b8: the join of both exits, using i once more.
    m := try g.AddPhi(b[8], helios_ir.Rep.Int32)
    t := try g.Add(b[8], helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [m, i][..])
    r := try g.Add(b[8], helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [t][..])
    _ = try g.SetReturn(b[8], r)
    // Phi operands, in predecessor order.
    try g.SetInput(i, LoopTestSlot(&*g, b[1], b[0]), c0)
    try g.SetInput(i, LoopTestSlot(&*g, b[1], b[5]), i2)
    try g.SetInput(j, LoopTestSlot(&*g, b[2], b[1]), c0)
    try g.SetInput(j, LoopTestSlot(&*g, b[2], b[4]), j2)
    try g.SetInput(m, LoopTestSlot(&*g, b[8], b[6]), use_f)
    try g.SetInput(m, LoopTestSlot(&*g, b[8], b[7]), s)
    return LoopNest(i: i, j: j, t: t, s: s, f: f, use_f: use_f)
}

// The predecessor slot of edge p -> b.
LoopTestSlot(g: &helios_ir.Graph, b: helios_ir.BlockId, p: helios_ir.BlockId): int {
    return g.PredIndex(b, p) else { -1 }
}

// The loop tree of `g` as it stands.
LoopTestTree(g: &helios_ir.Graph, a: &Arena): layout.CompileError!LoopTree from a {
    rpo := try helios_ir.ComputeRpo(g, a)
    dom := try helios_ir.ComputeDominators(g, &rpo, a)
    return try LoopTree.Build(g, &rpo, &dom, a)
}

// A test-only SSA check (helios cannot import oct_jit.verify, which is listed after it): every placed node of a
// reachable block has live operands that dominate it (a phi's at the end of its predecessor, a detached operand's
// placed operands likewise), one phi operand per predecessor, and frame-state values that dominate it.
LoopTestSsa(g: &helios_ir.Graph, a: &Arena): layout.CompileError!bool {
    rpo := try helios_ir.ComputeRpo(g, a)
    dom := try helios_ir.ComputeDominators(g, &rpo, a)
    pos := try helios_ir.ComputePositions(g, a)
    for b in rpo.order {
        var n := g.FirstPhi(b)
        for n != helios_ir.NoNode {
            if g.InputCount(n) != g.Preds(b).Len() {
                return false
            }
            for k in 0..g.InputCount(n) {
                point := g.Terminator(g.Preds(b)[k])
                if !LoopTestAvail(g, &dom, pos, g.Input(n, k), point) {
                    return false
                }
            }
            n = g.Next(n)
        }
        n = g.First(b)
        for n != helios_ir.NoNode {
            if !LoopTestUses(g, &dom, pos, n) {
                return false
            }
            n = g.Next(n)
        }
        if !LoopTestUses(g, &dom, pos, g.Terminator(b)) {
            return false
        }
    }
    return true
}

// True when every operand and frame-state value of placed node `n` is available at it.
LoopTestUses(g: &helios_ir.Graph, dom: &helios_ir.DomTree, pos: []u32, n: helios_ir.NodeId): bool {
    for k in 0..g.InputCount(n) {
        if !LoopTestAvail(g, dom, pos, g.Input(n, k), n) {
            return false
        }
    }
    var fs := g.NodeAt(n).frame_state
    for fs != helios_ir.NoFrameState {
        for k in 0..int(g.FrameStateAt(fs).nvalues) {
            d := g.FrameStateValue(fs, k)
            if d != helios_ir.NoNode && !LoopTestAvail(g, dom, pos, d, n) {
                return false
            }
        }
        fs = g.FrameStateAt(fs).parent
    }
    return true
}

// True when `d` is a live node available at placed node `point`.
LoopTestAvail(g: &helios_ir.Graph, dom: &helios_ir.DomTree, pos: []u32, d: helios_ir.NodeId, point: helios_ir.NodeId): bool {
    if d == helios_ir.NoNode || g.IsDead(d) {
        return false
    }
    if g.IsFloating(d) {
        for k in 0..g.InputCount(d) {
            x := g.Input(d, k)
            if !g.IsFloating(x) && !helios_ir.NodeDominates(g, dom, pos, x, point) {
                return false
            }
        }
        return true
    }
    return helios_ir.NodeDominates(g, dom, pos, d, point)
}

test "L7-02 loop tree: nested loops, latches, bodies, exits, depths, preheaders" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    _ = try LoopBuildNest(mut g)
    tree := try LoopTestTree(&g, &arena)
    Assert(tree.Count() == 2)
    // Pre-order ids: the outer loop first.
    outer := tree.LoopAt(0)
    inner := tree.LoopAt(1)
    Assert(outer.header == 1 && inner.header == 2)
    Assert(outer.parent == NoLoop && inner.parent == 0)
    Assert(outer.depth == 1 && inner.depth == 2 && outer.size == 2 && inner.size == 1)
    Assert(tree.FirstChild(0) == 1 && tree.FirstChild(1) == NoLoop && tree.NextSibling(1) == NoLoop)
    Assert(tree.Latches(0).Len() == 1 && tree.Latches(0)[0] == 5)
    Assert(tree.Latches(1).Len() == 1 && tree.Latches(1)[0] == 4)
    Assert(tree.Body(0).Len() == 5 && tree.Body(1).Len() == 3)
    for b in 1..6 {
        Assert(tree.Contains(0, Trunc[u32](b)))
    }
    Assert(tree.Contains(1, 3) && !tree.Contains(1, 5) && !tree.Contains(0, 6) && !tree.Contains(0, 0))
    Assert(tree.InnermostOf(3) == 1 && tree.InnermostOf(5) == 0 && tree.InnermostOf(8) == NoLoop)
    Assert(tree.DepthOf(4) == 2 && tree.DepthOf(1) == 1 && tree.DepthOf(7) == 0)
    // Exits: the inner loop leaves to b5 and b7, the outer to b6 and b7.
    Assert(tree.Exits(1).Len() == 2 && tree.Exits(0).Len() == 2)
    var to_seven := 0
    for e in tree.Exits(0) {
        Assert(e.to == 6 || e.to == 7)
        Assert(g.Succs(e.from)[int(e.succ)] == e.to)
        if e.to == 7 {
            to_seven += 1
        }
    }
    Assert(to_seven == 1)
    // b0 is the outer loop's preheader; the inner loop's entry b1 branches, so it has none yet.
    Assert(outer.preheader == 0 && inner.preheader == helios_ir.NoBlock)
    Assert(!outer.irreducible && !inner.irreducible && !tree.IsIrreducible(2))
    // b6 and b7 have only loop predecessors; b5 is the inner loop's exit, dedicated too.
    Assert(tree.IsDedicatedExit(&g, 0, 6) && tree.IsDedicatedExit(&g, 0, 7) && tree.IsDedicatedExit(&g, 1, 5))
}

test "L7-02 loop shaping: preheaders, dedicated exits and exit phis keep SSA; a join of exits gets a phi" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    ns := try LoopBuildNest(mut g)
    Assert(try LoopTestSsa(&g, &arena))
    var pass := try LoopShape.New(&arena, &g)
    _ = try RunStepped(mut pass, mut g, 1 << 20)
    Assert(pass.Changed())
    Assert(try LoopTestSsa(&g, &arena))
    tree := try LoopTestTree(&g, &arena)
    Assert(tree.Count() == 2)
    for li in 0..tree.Count() {
        l := Trunc[u32](li)
        pre := tree.LoopAt(l).preheader
        Assert(pre != helios_ir.NoBlock)
        Assert(g.Succs(pre).Len() == 1 && g.Succs(pre)[0] == tree.LoopAt(l).header)
        for e in tree.Exits(l) {
            Assert(tree.IsDedicatedExit(&g, l, e.to))
        }
    }
    // Every use of i and j after the loops goes through an exit phi: t's operand 1 is a join phi in b8 whose
    // operands are i's exit phis in the outer loop's two exit blocks.
    ti := g.Input(ns.t, 1)
    Assert(g.Op(ti) == helios_ir.Op.Phi && g.NodeAt(ti).block == 8 && g.InputCount(ti) == 2)
    for k in 0..2 {
        x := g.Input(ti, k)
        Assert(g.Op(x) == helios_ir.Op.Phi && x != ns.i)
        Assert(!tree.Contains(0, g.NodeAt(x).block) && tree.IsDedicatedExit(&g, 0, g.NodeAt(x).block))
        for kk in 0..g.InputCount(x) {
            Assert(g.Input(x, kk) == ns.i)
        }
    }
    // s = i + j in the early exit: both operands are exit phis there.
    for k in 0..2 {
        x := g.Input(ns.s, k)
        Assert(g.Op(x) == helios_ir.Op.Phi && g.NodeAt(x).block == 7)
    }
    // The detached f = i + 1, used in b6, is reached through an exit phi of f; f itself stays detached and keeps
    // i as its operand.
    uf := g.Input(ns.use_f, 0)
    Assert(g.Op(uf) == helios_ir.Op.Phi && g.Input(uf, 0) == ns.f)
    Assert(g.IsFloating(ns.f) && g.Input(ns.f, 0) == ns.i)
}

test "L7-02 loop shaping stepped one loop at a time equals one unbounded step" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g1 := helios_ir.Graph.New(&arena)
    var g2 := helios_ir.Graph.New(&arena)
    _ = try LoopBuildNest(mut g1)
    _ = try LoopBuildNest(mut g2)
    var p1 := try LoopShape.New(&arena, &g1)
    steps1 := try RunStepped(mut p1, mut g1, 1)
    var p2 := try LoopShape.New(&arena, &g2)
    steps2 := try RunStepped(mut p2, mut g2, 1 << 20)
    Assert(steps1 == 2 && steps2 == 1)
    Assert(g1.NodeCount() == g2.NodeCount() && g1.BlockCount() == g2.BlockCount())
    for i in 0..g1.NodeCount() {
        n := Trunc[u32](i)
        Assert(g1.Op(n) == g2.Op(n) && g1.IsDead(n) == g2.IsDead(n) && g1.InputCount(n) == g2.InputCount(n))
        Assert(g1.NodeAt(n).block == g2.NodeAt(n).block)
        for k in 0..g1.InputCount(n) {
            Assert(g1.Input(n, k) == g2.Input(n, k))
        }
    }
    for bi in 0..g1.BlockCount() {
        b := Trunc[u32](bi)
        Assert(g1.Preds(b).Len() == g2.Preds(b).Len() && g1.Succs(b).Len() == g2.Succs(b).Len())
    }
}

test "L7-02 loop tree: an irreducible region is flagged and loop shaping leaves it untouched" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    // b0 branches into both b1 and b2, which jump to each other: a cycle with two entries. b2 also loops on itself
    // (a natural loop inside the region). b3 returns.
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    b3 := try g.AddBlock()
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    c := try g.Add(b0, helios_ir.Op.UnboxBit, helios_ir.Rep.Bit, [p][..])
    _ = try g.SetBranch(b0, c, b1, b2)
    _ = try g.SetJump(b1, b2)
    _ = try g.SetSwitch(b2, try g.Add(b2, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p][..]), [u32(0), u32(1)][..], [b1, b2][..], b3)
    _ = try g.SetReturn(b3, p)
    tree := try LoopTestTree(&g, &arena)
    Assert(tree.IsIrreducible(b1) && tree.IsIrreducible(b2) && !tree.IsIrreducible(b0) && !tree.IsIrreducible(b3))
    Assert(tree.Count() == 1 && tree.LoopAt(0).header == b2 && tree.LoopAt(0).irreducible)
    nb := g.BlockCount()
    nn := g.NodeCount()
    var pass := try LoopShape.New(&arena, &g)
    _ = try RunStepped(mut pass, mut g, 1 << 20)
    Assert(!pass.Changed() && g.BlockCount() == nb && g.NodeCount() == nn)
}

test "L7-02 loop tree: a loop with two latches and a multi-entry header gets one merged preheader" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    // b0 branches to b1 and b2, both jumping to the header b3 (two entry edges, different phi values); b3 branches to
    // b4 or b5, both latches back to b3; b3's exit is b6.
    var b := [helios_ir.NoBlock; 7]
    for k in 0..7 {
        b[k] = try g.AddBlock()
    }
    p := try g.AddImm(b[0], helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    c := try g.Add(b[0], helios_ir.Op.UnboxBit, helios_ir.Rep.Bit, [p][..])
    _ = try g.SetBranch(b[0], c, b[1], b[2])
    c1 := try g.AddImm(b[1], helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    _ = try g.SetJump(b[1], b[3])
    c2 := try g.AddImm(b[2], helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 2, helios_ir.NoInputs)
    _ = try g.SetJump(b[2], b[3])
    x := try g.AddPhi(b[3], helios_ir.Rep.Int32)
    _ = try g.SetBranch(b[3], c, b[4], b[6])
    y4 := try g.Add(b[4], helios_ir.Op.Int32Neg, helios_ir.Rep.Int32, [x][..])
    _ = try g.SetBranch(b[4], c, b[3], b[5])
    _ = try g.SetJump(b[5], b[3])
    r := try g.Add(b[6], helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [x][..])
    _ = try g.SetReturn(b[6], r)
    try g.SetInput(x, LoopTestSlot(&g, b[3], b[1]), c1)
    try g.SetInput(x, LoopTestSlot(&g, b[3], b[2]), c2)
    try g.SetInput(x, LoopTestSlot(&g, b[3], b[4]), y4)
    try g.SetInput(x, LoopTestSlot(&g, b[3], b[5]), x)
    before := try LoopTestTree(&g, &arena)
    Assert(before.Count() == 1 && before.Latches(0).Len() == 2 && before.LoopAt(0).preheader == helios_ir.NoBlock)
    var pass := try LoopShape.New(&arena, &g)
    _ = try RunStepped(mut pass, mut g, 1)
    Assert(try LoopTestSsa(&g, &arena))
    tree := try LoopTestTree(&g, &arena)
    pre := tree.LoopAt(0).preheader
    Assert(pre != helios_ir.NoBlock && pre >= 7)
    // The header now has the preheader and the two latches; its phi's entry operand is a phi of the preheader over
    // the two entry values.
    Assert(g.Preds(b[3]).Len() == 3)
    e := g.Input(x, LoopTestSlot(&g, b[3], pre))
    Assert(g.Op(e) == helios_ir.Op.Phi && g.NodeAt(e).block == pre)
    Assert(g.Input(e, LoopTestSlot(&g, pre, b[1])) == c1 && g.Input(e, LoopTestSlot(&g, pre, b[2])) == c2)
    // The exit b6 already had only the header as predecessor: dedicated, so r reads x through an exit phi in b6.
    Assert(g.BlockCount() == 8)
    rx := g.Input(r, 0)
    Assert(g.Op(rx) == helios_ir.Op.Phi && g.NodeAt(rx).block == b[6] && g.Input(rx, 0) == x)
}
