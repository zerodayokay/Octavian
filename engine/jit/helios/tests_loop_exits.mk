// Why: Loop shaping must dedicate exit targets when an inner loop exits to an outer header or multiple exits share a non-preheader target, enabling subsequent peeling.
// What: `LoopBuildHeaderExit`, `LoopBuildSharedExit`, `LoopTestPeel`, `LoopTestShapedOk`, and 2 `test` blocks covering inner-to-outer-header exits and shared exit-block merging.
// How: Shapes each non-dedicated exit fixture, peels the resulting loops, and verifies both SSA validity and IR interpreter outcome equivalence.

import helios_ir
import layout

// `while (i < n) { i2 = i + 1; while (j < n) { j++ } }` with the inner loop's exit edge going straight to the outer
// header: b0 -> b1 (outer header i) -> b2 (inner header j, computes i2; its exit is the outer back-edge to b1) -> b3
// (inner latch) -> b2; b1's exit b4 returns i.
LoopBuildHeaderExit(g: mut helios_ir.Graph): layout.CompileError!void {
    var b := [helios_ir.NoBlock; 5]
    for k in 0..5 {
        b[k] = try g.AddBlock()
    }
    p := try g.AddImm(b[0], helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    n := try g.Add(b[0], helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p][..])
    c0 := try g.AddImm(b[0], helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    c1 := try g.AddImm(b[0], helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    _ = try g.SetJump(b[0], b[1])
    i := try g.AddPhi(b[1], helios_ir.Rep.Int32)
    lt1 := try g.Add(b[1], helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [i, n][..])
    _ = try g.SetBranch(b[1], lt1, b[2], b[4])
    j := try g.AddPhi(b[2], helios_ir.Rep.Int32)
    i2 := try g.Add(b[2], helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [i, c1][..])
    lt2 := try g.Add(b[2], helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [j, n][..])
    _ = try g.SetBranch(b[2], lt2, b[3], b[1])
    j2 := try g.Add(b[3], helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [j, c1][..])
    _ = try g.SetJump(b[3], b[2])
    r := try g.Add(b[4], helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [i][..])
    _ = try g.SetReturn(b[4], r)
    try g.SetInput(i, LoopTestSlot(&*g, b[1], b[0]), c0)
    try g.SetInput(i, LoopTestSlot(&*g, b[1], b[2]), i2)
    try g.SetInput(j, LoopTestSlot(&*g, b[2], b[1]), c0)
    try g.SetInput(j, LoopTestSlot(&*g, b[2], b[3]), j2)
}

// `if (0 < n) { do { ... } }` whose break target b4 is also the skip target: b0 branches to the header b1 or to b4;
// b1 exits to b4 when i >= n; the latch b2 exits to b4 when i2 == 7, else loops. b4's phi merges 1 (from b0), i (from
// b1) and i2 (from b2), and returns it.
LoopBuildSharedExit(g: mut helios_ir.Graph): layout.CompileError!void {
    var b := [helios_ir.NoBlock; 5]
    for k in 0..5 {
        b[k] = try g.AddBlock()
    }
    p := try g.AddImm(b[0], helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    n := try g.Add(b[0], helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p][..])
    c0 := try g.AddImm(b[0], helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    c1 := try g.AddImm(b[0], helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    c7 := try g.AddImm(b[0], helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 7, helios_ir.NoInputs)
    enter := try g.Add(b[0], helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [c0, n][..])
    _ = try g.SetBranch(b[0], enter, b[1], b[4])
    i := try g.AddPhi(b[1], helios_ir.Rep.Int32)
    lt := try g.Add(b[1], helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [i, n][..])
    _ = try g.SetBranch(b[1], lt, b[2], b[4])
    i2 := try g.Add(b[2], helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [i, c1][..])
    eq := try g.Add(b[2], helios_ir.Op.Int32Eq, helios_ir.Rep.Bit, [i2, c7][..])
    _ = try g.SetBranch(b[2], eq, b[4], b[1])
    m := try g.AddPhi(b[4], helios_ir.Rep.Int32)
    r := try g.Add(b[4], helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [m][..])
    _ = try g.SetReturn(b[4], r)
    try g.SetInput(i, LoopTestSlot(&*g, b[1], b[0]), c0)
    try g.SetInput(i, LoopTestSlot(&*g, b[1], b[2]), i2)
    try g.SetInput(m, LoopTestSlot(&*g, b[4], b[0]), c1)
    try g.SetInput(m, LoopTestSlot(&*g, b[4], b[1]), i)
    try g.SetInput(m, LoopTestSlot(&*g, b[4], b[2]), i2)
}

// Peels one iteration of shaped loop `l`: the copy is entered from the preheader with the header phis' entry values,
// and its back-edges go to the original header.
LoopTestPeel(g: mut helios_ir.Graph, l: LoopId, a: &Arena): layout.CompileError!void {
    tree := try LoopTestTree(&*g, a)
    pre := tree.LoopAt(l).preheader
    h := tree.LoopAt(l).header
    var entries := List[helios_ir.NodeId].New(a)
    var phi := g.FirstPhi(h)
    for phi != helios_ir.NoNode {
        entries.Push(g.Input(phi, LoopTestSlot(&*g, h, pre))) else { fail layout.CompileError.Internal() }
        phi = g.Next(phi)
    }
    clone := try CloneLoop(g, &tree, l, h, a)
    _ = try g.SetJump(pre, clone.Header())
    phi = g.FirstPhi(h)
    var k := 0
    for phi != helios_ir.NoNode {
        try g.SetInput(clone.Node(phi), LoopTestSlot(&*g, clone.Header(), pre), entries[k])
        phi = g.Next(phi)
        k += 1
    }
}

// Shapes `g`, checks SSA, dedicated exits and preheaders, and the Outcome against `orig`.
LoopTestShapedOk(g: mut helios_ir.Graph, orig: &helios_ir.Graph, a: &Arena): layout.CompileError!bool {
    try LoopTestShape(g, a)
    if !(try LoopTestSsa(&*g, a)) {
        return false
    }
    tree := try LoopTestTree(&*g, a)
    for li in 0..tree.Count() {
        l := Trunc[u32](li)
        if tree.LoopAt(l).preheader == helios_ir.NoBlock {
            return false
        }
        for e in tree.Exits(l) {
            if !tree.IsDedicatedExit(&*g, l, e.to) {
                return false
            }
        }
    }
    return try LoopSameOutcomes(a, orig, &*g)
}

test "L7-02 loop shaping: an inner exit on the outer header gets a dedicated block; peeling either loop keeps SSA and Outcome" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var orig := helios_ir.Graph.New(&arena)
    try LoopBuildHeaderExit(mut orig)
    before := try LoopTestTree(&orig, &arena)
    Assert(before.Count() == 2 && !before.IsDedicatedExit(&orig, 1, 1))
    for l in 0..2 {
        var g := helios_ir.Graph.New(&arena)
        try LoopBuildHeaderExit(mut g)
        nb := g.BlockCount()
        Assert(try LoopTestShapedOk(mut g, &orig, &arena))
        Assert(g.BlockCount() > nb)
        try LoopTestPeel(mut g, Trunc[u32](l), &arena)
        Assert(try LoopTestSsa(&g, &arena))
        Assert(try LoopSameOutcomes(&arena, &orig, &g))
    }
}

test "L7-02 loop shaping: two exit edges into a block reached from before the loop are merged; peeling keeps SSA and Outcome" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var orig := helios_ir.Graph.New(&arena)
    try LoopBuildSharedExit(mut orig)
    before := try LoopTestTree(&orig, &arena)
    Assert(before.Count() == 1 && !before.IsDedicatedExit(&orig, 0, 4))
    var g := helios_ir.Graph.New(&arena)
    try LoopBuildSharedExit(mut g)
    Assert(try LoopTestShapedOk(mut g, &orig, &arena))
    // b4 now has two predecessors: the skip edge from b0 and the merged exit block, whose phi joins i and i2.
    Assert(g.Preds(4).Len() == 2)
    try LoopTestPeel(mut g, 0, &arena)
    Assert(try LoopTestSsa(&g, &arena))
    Assert(try LoopSameOutcomes(&arena, &orig, &g))
    // The runs are real: n = 0 skips the loop (1), n = 3 leaves at i = 3, n = 20 at i2 = 7.
    Assert((try LoopRunOn(&arena, &g, HtW(0))).value == HtW(1))
    Assert((try LoopRunOn(&arena, &g, HtW(3))).value == HtW(3))
    Assert((try LoopRunOn(&arena, &g, HtW(20))).value == HtW(7))
}
