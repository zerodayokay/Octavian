// Why: Skeleton splitting must decompose checked operations into pure operations plus in-place guards, attach alias location sets, detach pure nodes, and remain identical when stepped.
// What: `SkelTest`, `SkelBuild`, and 2 `test` blocks covering skeleton splitting behavior and budget-1 stepping.
// How: Builds a graph with checked arithmetic, pure tests, and memory loads, runs `SkelSplit` unstepped and at budget 1, and asserts placed-effect vs detached-pure partitioning.

import helios_ir
import layout

// The nodes of the split test's graph.
struct SkelTest {
    check_tag: helios_ir.NodeId
    add: helios_ir.NodeId
    bounds: helios_ir.NodeId
    load: helios_ir.NodeId
    shape: helios_ir.NodeId
    boxed: helios_ir.NodeId
    fs: helios_ir.FrameStateId
}

// One block in O1's form: a tag check, a checked add, a bounds check, an elements load, a shape check, a return.
SkelBuild(g: mut helios_ir.Graph): layout.CompileError!SkelTest {
    b := try g.AddBlock()
    p := try g.AddImm(b, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    q := try g.AddImm(b, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    fs := try g.InternFrameState(0, 2, helios_ir.NoFrameState, helios_ir.NoReg, [p, p, p, p, q][..])
    ct := try g.AddImm(b, helios_ir.Op.CheckTag, helios_ir.Rep.None, u64(u8(helios_ir.TagKind.Int32)), [p][..])
    try g.SetCheckKind(ct, helios_ir.CheckKind.Int32)
    try g.SetFrameState(ct, fs)
    x := try g.Add(b, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p][..])
    y := try g.Add(b, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [q][..])
    s := try g.Add(b, helios_ir.Op.Int32AddChecked, helios_ir.Rep.Int32, [x, y][..])
    try g.SetCheckKind(s, helios_ir.CheckKind.NoOverflow)
    try g.SetFrameState(s, fs)
    len := try g.Add(b, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, [y][..])
    cb := try g.Add(b, helios_ir.Op.CheckBounds, helios_ir.Rep.None, [s, len][..])
    try g.SetCheckKind(cb, helios_ir.CheckKind.Bounds)
    try g.SetFrameState(cb, fs)
    try g.SetSite(cb, 0, 7)
    obj := try g.Add(b, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [q][..])
    le := try g.AddImm(b, helios_ir.Op.LoadElement, helios_ir.Rep.Tagged, 2, [obj, s][..])
    cs := try g.Add(b, helios_ir.Op.CheckShape, helios_ir.Rep.None, [obj][..])
    try g.SetCheckKind(cs, helios_ir.CheckKind.Shape)
    try g.SetFrameState(cs, fs)
    r := try g.Add(b, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [s][..])
    _ = try g.SetReturn(b, r)
    return SkelTest(check_tag: ct, add: s, bounds: cb, load: le, shape: cs, boxed: r, fs: fs)
}

test "L7-02 skeleton split: checks become guards in place, pure nodes detach, loads get their alias class" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    t := try SkelBuild(mut g)
    var pass := SkelSplit.New(&g)
    _ = try RunStepped(mut pass, mut g, 1 << 20)
    // The checked add and the pure-test checks are gone; the shape check stays.
    Assert(g.IsDead(t.check_tag) && g.IsDead(t.add) && g.IsDead(t.bounds) && !g.IsDead(t.shape))
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(&g, n) {
            Assert(helios_ir.Info(g.Op(n)).mode != helios_ir.Mode.O1)
            // Every placed node has an effect; every pure node is detached in the sea-of-nodes skeleton.
            if helios_ir.Info(g.Op(n)).pure {
                Assert(g.IsFloating(n))
            }
        }
    }
    // The skeleton, in order: the two parameters (pinned at the entry, never detached), three guards, the load, the
    // shape check.
    var order := [helios_ir.NoNode; 8]
    var k := 0
    var n := g.First(0)
    for n != helios_ir.NoNode && k < 8 {
        order[k] = n
        k += 1
        n = g.Next(n)
    }
    Assert(k == 7 && g.Op(order[0]) == helios_ir.Op.Param && g.Op(order[1]) == helios_ir.Op.Param)
    Assert(order[5] == t.load && order[6] == t.shape)
    kinds := [helios_ir.CheckKind.Int32, helios_ir.CheckKind.NoOverflow, helios_ir.CheckKind.Bounds]
    tests := [helios_ir.Op.TagTest, helios_ir.Op.Int32AddFits, helios_ir.Op.Uint32Lt]
    for j in 0..3 {
        guard := order[2 + j]
        Assert(g.Op(guard) == helios_ir.Op.Guard && g.NodeAt(guard).check == kinds[j] && g.NodeAt(guard).frame_state == t.fs)
        Assert(g.Op(g.Input(guard, 0)) == tests[j] && g.IsFloating(g.Input(guard, 0)))
    }
    // The bounds guard keeps its own site; the add's users read the pure add.
    Assert(g.SiteOf(order[4]).offset == 7 && g.SiteOf(order[2]).offset == 2)
    sum := g.Input(t.boxed, 0)
    Assert(g.Op(sum) == helios_ir.Op.Int32Add && g.IsFloating(sum) && g.Input(t.load, 1) == sum)
    // The elements load reads only elements of kind 2.
    Assert(g.NodeAt(t.load).locs.bits == helios_ir.LocSet.Elements(2).bits)
    Assert(try LoopTestSsa(&g, &arena))
}

test "L7-02 skeleton split stepped one node at a time equals one unbounded step" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g1 := helios_ir.Graph.New(&arena)
    var g2 := helios_ir.Graph.New(&arena)
    _ = try SkelBuild(mut g1)
    _ = try SkelBuild(mut g2)
    var p1 := SkelSplit.New(&g1)
    steps1 := try RunStepped(mut p1, mut g1, 1)
    var p2 := SkelSplit.New(&g2)
    steps2 := try RunStepped(mut p2, mut g2, 1 << 20)
    Assert(steps1 > 10 && steps2 == 1 && g1.NodeCount() == g2.NodeCount())
    for i in 0..g1.NodeCount() {
        n := Trunc[u32](i)
        Assert(g1.Op(n) == g2.Op(n) && g1.IsDead(n) == g2.IsDead(n) && g1.NodeAt(n).block == g2.NodeAt(n).block)
        Assert(g1.Next(n) == g2.Next(n) && g1.InputCount(n) == g2.InputCount(n))
        for k in 0..g1.InputCount(n) {
            Assert(g1.Input(n, k) == g2.Input(n, k))
        }
    }
}
