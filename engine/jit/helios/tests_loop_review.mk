// Why: Edge cases in loop peeling, terminator copying, and entry-headed loops must preserve SSA, terminator metadata, and preheader invariants.
// What: `LoopBuildAfterUser` and 3 `test` blocks covering post-loop detached uses during peeling, copied terminator flags/sites/locsets, and entry-headed loop refusal.
// How: Exercises targeted regression graphs through `LoopShape` and `CloneLoop`, asserting SSA preservation, metadata fidelity, and interpreter equivalence.

import helios_ir
import layout

// b0: n = argument 0 as an int32 -> b1 (header: i = phi(0, i2); i < n ? b2 : b3); b2: i2 = i + 1 -> b1; b3 (the
// exit): w = n + 1 placed, u = i + w detached (O2's form), the return of u boxed. u's anchor is b3, after the loop,
// and it reads the loop value i.
LoopBuildAfterUser(g: mut helios_ir.Graph): layout.CompileError!helios_ir.NodeId {
    var b := [helios_ir.NoBlock; 4]
    for k in 0..4 {
        b[k] = try g.AddBlock()
    }
    p := try g.AddImm(b[0], helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    n := try g.Add(b[0], helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p][..])
    c0 := try g.AddImm(b[0], helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    c1 := try g.AddImm(b[0], helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    _ = try g.SetJump(b[0], b[1])
    i := try g.AddPhi(b[1], helios_ir.Rep.Int32)
    lt := try g.Add(b[1], helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [i, n][..])
    _ = try g.SetBranch(b[1], lt, b[2], b[3])
    i2 := try g.Add(b[2], helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [i, c1][..])
    _ = try g.SetJump(b[2], b[1])
    w := try g.Add(b[3], helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [n, c1][..])
    u := try g.Add(helios_ir.NoBlock, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [i, w][..])
    r := try g.Add(b[3], helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [u][..])
    _ = try g.SetReturn(b[3], r)
    try g.SetInput(i, LoopTestSlot(&*g, b[1], b[0]), c0)
    try g.SetInput(i, LoopTestSlot(&*g, b[1], b[2]), i2)
    return u
}

test "review E1: a detached node after the loop reading a loop value is rewritten, so peeling keeps SSA and Outcome" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var orig := helios_ir.Graph.New(&arena)
    _ = try LoopBuildAfterUser(mut orig)
    var g := helios_ir.Graph.New(&arena)
    u := try LoopBuildAfterUser(mut g)
    Assert(try LoopTestShapedOk(mut g, &orig, &arena))
    // u now reads the exit phi of i in b3, not i.
    Assert(g.IsFloating(u) && g.Op(g.Input(u, 0)) == helios_ir.Op.Phi && g.NodeAt(g.Input(u, 0)).block == 3)
    try LoopTestPeel(mut g, 0, &arena)
    Assert(try LoopTestSsa(&g, &arena))
    Assert(try LoopSameOutcomes(&arena, &orig, &g))
}

test "review C1: a copied terminator keeps its flags, site and location set" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    _ = try LoopBuildAfterUser(mut g)
    // The header's branch carries a site and flags the copy must keep.
    t := g.Terminator(1)
    try g.SetFlags(t, 5)
    try g.SetSite(t, 9, 42)
    try g.SetLocs(t, helios_ir.LocSet.Globals())
    try LoopTestShape(mut g, &arena)
    tree := try LoopTestTree(&g, &arena)
    clone := try CloneLoop(mut g, &tree, 0, helios_ir.NoBlock, &arena)
    x := g.Terminator(clone.Header())
    Assert(g.NodeAt(x).flags == 5 && g.SiteOf(x).code == 9 && g.SiteOf(x).offset == 42)
    Assert(g.NodeAt(t).locs.IsUnknown() == false && !g.NodeAt(x).locs.IsUnknown())
}

test "review: a loop headed by the function entry gets no preheader, so CloneLoop refuses it" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    // b0 (entry and header): its branch loops through b1 or leaves to b2.
    var g := helios_ir.Graph.New(&arena)
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    c := try g.Add(b0, helios_ir.Op.UnboxBit, helios_ir.Rep.Bit, [p][..])
    _ = try g.SetBranch(b0, c, b1, b2)
    _ = try g.SetJump(b1, b0)
    _ = try g.SetReturn(b2, p)
    before := try LoopTestTree(&g, &arena)
    Assert(before.Count() == 1 && before.LoopAt(0).header == b0)
    try LoopTestShape(mut g, &arena)
    tree := try LoopTestTree(&g, &arena)
    Assert(tree.Count() == 1 && tree.LoopAt(0).preheader == helios_ir.NoBlock)
    Assert(LoopCloneRefused(mut g, &tree, 0, helios_ir.NoBlock, &arena))
    Assert(try LoopTestSsa(&g, &arena))
}
