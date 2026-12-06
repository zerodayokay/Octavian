// Why: Loop cloning (`CloneLoop`) must peel single iterations and duplicate loop nests while maintaining SSA, copying detached nodes, updating exit phis, and refusing unshaped or irreducible loops.
// What: `LoopClonePeel`, `LoopBuildPeel`, `LoopTestShape`, `LoopCloneRefused`, and 3 `test` blocks covering peeling, multi-level exit cloning, and invalid-loop refusals.
// How: Builds shaped loop fixtures, runs `CloneLoop`, checks resulting SSA validity with `LoopTestSsa`, and verifies clean compile refusals on malformed loop shapes.

import helios_ir
import layout

// The nodes of the peel test's loop.
struct LoopClonePeel {
    header: helios_ir.BlockId
    i: helios_ir.NodeId
    f: helios_ir.NodeId
    i2: helios_ir.NodeId
    r: helios_ir.NodeId
}

// b0 -> b1 (header: i = phi(0, i2); i < n) -> b2 (f = i + 1 detached; i2 = f - 0) -> b1; b1's exit b3 returns i.
LoopBuildPeel(g: mut helios_ir.Graph): layout.CompileError!LoopClonePeel {
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    b3 := try g.AddBlock()
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    n := try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p][..])
    c0 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    c1 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    _ = try g.SetJump(b0, b1)
    i := try g.AddPhi(b1, helios_ir.Rep.Int32)
    lt := try g.Add(b1, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [i, n][..])
    _ = try g.SetBranch(b1, lt, b2, b3)
    f := try g.Add(helios_ir.NoBlock, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [i, c1][..])
    i2 := try g.Add(b2, helios_ir.Op.Int32Sub, helios_ir.Rep.Int32, [f, c0][..])
    _ = try g.SetJump(b2, b1)
    r := try g.Add(b3, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [i][..])
    _ = try g.SetReturn(b3, r)
    try g.SetInput(i, LoopTestSlot(&*g, b1, b0), c0)
    try g.SetInput(i, LoopTestSlot(&*g, b1, b2), i2)
    return LoopClonePeel(header: b1, i: i, f: f, i2: i2, r: r)
}

// Shapes every loop of `g`.
LoopTestShape(g: mut helios_ir.Graph, a: &Arena): layout.CompileError!void {
    var pass := try LoopShape.New(a, &*g)
    _ = try RunStepped(mut pass, g, 1 << 20)
}

test "L7-02 CloneLoop: peeling one iteration keeps SSA; the detached node is copied; exit phis get the copy's values" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    ps := try LoopBuildPeel(mut g)
    try LoopTestShape(mut g, &arena)
    tree := try LoopTestTree(&g, &arena)
    pre := tree.LoopAt(0).preheader
    Assert(tree.Count() == 1 && pre == 0)
    entry := g.Input(ps.i, LoopTestSlot(&g, ps.header, pre))
    clone := try CloneLoop(mut g, &tree, 0, ps.header, &arena)
    h2 := clone.Header()
    // Enter the copy from the preheader; its header phi takes the loop's entry value.
    _ = try g.SetJump(pre, h2)
    try g.SetInput(clone.Node(ps.i), LoopTestSlot(&g, h2, pre), entry)
    Assert(try LoopTestSsa(&g, &arena))
    // The copy's latch now enters the original header: i's operands are the original and the copied latch values.
    Assert(g.InputCount(ps.i) == 2)
    for k in 0..2 {
        x := g.Input(ps.i, k)
        Assert(x == ps.i2 || x == clone.Node(ps.i2))
    }
    // The detached f was copied, detached, over the copied i; the copied i2 reads it.
    f2 := clone.Node(ps.f)
    Assert(f2 != helios_ir.NoNode && g.IsFloating(f2) && g.Input(f2, 0) == clone.Node(ps.i))
    Assert(g.Input(clone.Node(ps.i2), 0) == f2)
    // The exit phi in b3 has one operand per exit edge: i from the original header, its copy from the copy's.
    e := g.Input(ps.r, 0)
    Assert(g.Op(e) == helios_ir.Op.Phi && g.InputCount(e) == 2)
    Assert(g.Input(e, 0) == ps.i && g.Input(e, 1) == clone.Node(ps.i))
    // The peeled copy is no loop; the original still is, with the copy's latch as its preheader.
    after := try LoopTestTree(&g, &arena)
    Assert(after.Count() == 1 && after.LoopAt(0).header == ps.header && after.LoopAt(0).preheader == clone.Block(2))
}

test "L7-02 CloneLoop: an independent copy of a nest with a multi-level exit keeps SSA and is a loop nest itself" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    ns := try LoopBuildNest(mut g)
    try LoopTestShape(mut g, &arena)
    tree := try LoopTestTree(&g, &arena)
    Assert(tree.Count() == 2)
    pre := tree.LoopAt(0).preheader
    header := tree.LoopAt(0).header
    entry := g.Input(ns.i, LoopTestSlot(&g, header, pre))
    clone := try CloneLoop(mut g, &tree, 0, helios_ir.NoBlock, &arena)
    // Version the loop: the preheader branches to the original or the copy.
    c := try g.AddImm(pre, helios_ir.Op.ConstBit, helios_ir.Rep.Bit, 1, helios_ir.NoInputs)
    _ = try g.SetBranch(pre, c, header, clone.Header())
    try g.SetInput(ns.i, LoopTestSlot(&g, header, pre), entry)
    try g.SetInput(clone.Node(ns.i), LoopTestSlot(&g, clone.Header(), pre), entry)
    Assert(try LoopTestSsa(&g, &arena))
    after := try LoopTestTree(&g, &arena)
    Assert(after.Count() == 4)
    var copies := 0
    for li in 0..after.Count() {
        h := after.LoopAt(Trunc[u32](li)).header
        if h == clone.Header() || h == clone.Block(tree.LoopAt(1).header) {
            copies += 1
        }
    }
    Assert(copies == 2)
    // The early exit's exit phi of j has an operand from the original inner loop and one from the copy.
    jx := g.Input(ns.s, 1)
    Assert(g.Op(jx) == helios_ir.Op.Phi && g.InputCount(jx) == 2 && g.Input(jx, 1) == clone.Node(ns.j))
}

// True when `CloneLoop` refuses loop `l` with back-edge target `back`.
LoopCloneRefused(g: mut helios_ir.Graph, tree: &LoopTree, l: LoopId, back: helios_ir.BlockId, a: &Arena): bool {
    _ = CloneLoop(g, tree, l, back, a) else { return true }
    return false
}

test "L7-02 CloneLoop refuses an unshaped or irreducible loop and a back-edge target other than the header" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    _ = try LoopBuildNest(mut g)
    tree := try LoopTestTree(&g, &arena)
    // The inner loop has no preheader before shaping.
    Assert(LoopCloneRefused(mut g, &tree, 1, helios_ir.NoBlock, &arena))
    var h := helios_ir.Graph.New(&arena)
    _ = try LoopBuildNest(mut h)
    try LoopTestShape(mut h, &arena)
    shaped := try LoopTestTree(&h, &arena)
    Assert(LoopCloneRefused(mut h, &shaped, 1, 0, &arena))
    Assert(!LoopCloneRefused(mut h, &shaped, 1, shaped.LoopAt(1).header, &arena))
}
