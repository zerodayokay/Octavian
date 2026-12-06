// Why: The type lattice pass must compute accurate fixpoints over loops, refine values along dominated check edges, track bounded shape sets, and match when stepped.
// What: `LatRunOver`, `LatLoop`, `LatBuildLoop`, `LatShapeCheck`, `LatNewObject`, and 7 `test` blocks covering loop phis, dominance bounds, transfer rules, shape sets, pinned `Refine`, and budget-1 stepping.
// How: Runs the lattice pass on constructed graphs and asserts refined types/shape sets on edges, loop fixpoints, and identity between stepped and unstepped runs.

import helios_ir
import layout
import oct_heap.word

// Runs the lattice pass over `g` in steps of `budget`.
LatRunOver(a: &Arena, g: mut helios_ir.Graph, budget: int): layout.CompileError!LatPass from a {
    var p := try LatPass.New(a, &*g)
    _ = try RunStepped(mut p, g, budget)
    return p
}

// The names of the loop graph's nodes.
struct LatLoop {
    p: helios_ir.NodeId
    phi: helios_ir.NodeId
    checked_phi: helios_ir.NodeId
    unchecked_phi: helios_ir.NodeId
    mixed_phi: helios_ir.NodeId
    sum: helios_ir.NodeId
}

// b0: p = Param; CheckTag(p, Int32) @fs; q = Param (unchecked); one = ConstTagged 1; Jump b1.
// b1 (loop header) <- b0, b2: phi(one, boxed), checked(p, boxed), unchecked(q, boxed), mixed(one, d);
//   Branch -> b2, b3.
// b2: i = UnboxInt32 phi; sum = i + 1 (checked); boxed = BoxInt32 sum; d = BoxFloat64(Int32ToFloat64 i); Jump b1.
// b3: Return phi.
LatBuildLoop(g: mut helios_ir.Graph): layout.CompileError!LatLoop {
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    b3 := try g.AddBlock()
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    q := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    fs := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p, p, p, p, p][..])
    chk := try g.AddImm(b0, helios_ir.Op.CheckTag, helios_ir.Rep.None, u64(u8(helios_ir.TagKind.Int32)), [p][..])
    try g.SetCheckKind(chk, helios_ir.CheckKind.Int32)
    try g.SetFrameState(chk, fs)
    one := try g.AddImm(b0, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.BoxInt32(1), helios_ir.NoInputs)
    _ = try g.SetJump(b0, b1)
    phi := try g.AddPhi(b1, helios_ir.Rep.Tagged)
    checked := try g.AddPhi(b1, helios_ir.Rep.Tagged)
    unchecked := try g.AddPhi(b1, helios_ir.Rep.Tagged)
    mixed := try g.AddPhi(b1, helios_ir.Rep.Tagged)
    c := try g.AddImm(b1, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Int32)), [q][..])
    _ = try g.SetBranch(b1, c, b2, b3)
    i := try g.Add(b2, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [phi][..])
    k := try g.AddImm(b2, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    sum := try g.Add(b2, helios_ir.Op.Int32AddChecked, helios_ir.Rep.Int32, [i, k][..])
    try g.SetCheckKind(sum, helios_ir.CheckKind.NoOverflow)
    try g.SetFrameState(sum, fs)
    boxed := try g.Add(b2, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [sum][..])
    f := try g.Add(b2, helios_ir.Op.Int32ToFloat64, helios_ir.Rep.Float64, [i][..])
    d := try g.Add(b2, helios_ir.Op.BoxFloat64, helios_ir.Rep.Tagged, [f][..])
    _ = try g.SetJump(b2, b1)
    // Edge 0 from b0, edge 1 from b2.
    try g.SetInputs(phi, [one, boxed][..])
    try g.SetInputs(checked, [p, boxed][..])
    try g.SetInputs(unchecked, [q, boxed][..])
    try g.SetInputs(mixed, [one, d][..])
    _ = try g.SetReturn(b3, phi)
    return LatLoop(p: p, phi: phi, checked_phi: checked, unchecked_phi: unchecked, mixed_phi: mixed, sum: sum)
}

test "L5-06 lattice: loop phis reach their fixpoint; a dominating check refines its edge" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    l := try LatBuildLoop(mut g)
    lat := try LatRunOver(&arena, mut g, 1 << 30)
    t := lat.Types()
    Assert(t.TypeOf(l.phi).IsInt32())
    Assert(t.TypeOf(l.sum).IsInt32())
    // p is Any, but CheckTag(p, Int32) dominates b0's end, so the checked phi's entry edge is Int32.
    Assert(t.TypeOf(l.p).kinds == LatAny)
    Assert(t.TypeOf(l.checked_phi).IsInt32())
    Assert(t.TypeOf(l.unchecked_phi).kinds == LatAny)
    // Int32 joined with Float64 is Number, not Int32.
    m := t.TypeOf(l.mixed_phi)
    Assert(m.IsNumber() && !m.IsInt32() && m.kinds == LatNumber)
}

test "L5-06 lattice: a check that does not dominate the edge refines nothing" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    // b0: p; Branch -> b1, b2. b1: CheckTag(p, Int32); Jump b3. b2: Jump b3. b3: phi(p, p); Return.
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    b3 := try g.AddBlock()
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    c := try g.AddImm(b0, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Int32)), [p][..])
    _ = try g.SetBranch(b0, c, b1, b2)
    fs := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p, p, p, p][..])
    chk := try g.AddImm(b1, helios_ir.Op.CheckTag, helios_ir.Rep.None, u64(u8(helios_ir.TagKind.Int32)), [p][..])
    try g.SetFrameState(chk, fs)
    _ = try g.SetJump(b1, b3)
    _ = try g.SetJump(b2, b3)
    phi := try g.AddPhi(b3, helios_ir.Rep.Tagged)
    try g.SetInputs(phi, [p, p][..])
    _ = try g.SetReturn(b3, phi)
    lat := try LatRunOver(&arena, mut g, 1 << 30)
    // Edge 0 (from b1) is Int32, edge 1 (from b2) is Any: the join is Any.
    Assert(lat.Types().TypeOf(phi).kinds == LatAny)
}

test "L5-06 lattice: each transfer rule (representations, constants, boxes, allocations, Select)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    b := try g.AddBlock()
    ci := try g.AddImm(b, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 7, helios_ir.NoInputs)
    cu := try g.AddImm(b, helios_ir.Op.ConstUint32, helios_ir.Rep.Uint32, 7, helios_ir.NoInputs)
    cf := try g.AddImm(b, helios_ir.Op.ConstFloat64, helios_ir.Rep.Float64, (1.5).Bits(), helios_ir.NoInputs)
    cb := try g.AddImm(b, helios_ir.Op.ConstBit, helios_ir.Rep.Bit, 1, helios_ir.NoInputs)
    cw := try g.AddImm(b, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 1, helios_ir.NoInputs)
    tu := try g.AddImm(b, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.Undefined, helios_ir.NoInputs)
    tn := try g.AddImm(b, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.Null, helios_ir.NoInputs)
    tt := try g.AddImm(b, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.True, helios_ir.NoInputs)
    td := try g.AddImm(b, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, (2.5).Bits(), helios_ir.NoInputs)
    bu := try g.Add(b, helios_ir.Op.BoxUint32, helios_ir.Rep.Tagged, [cu][..])
    bb := try g.Add(b, helios_ir.Op.BoxBit, helios_ir.Rep.Tagged, [cb][..])
    x := try g.Add(b, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [tu][..])
    bs := try g.AddImm(b, helios_ir.Op.BoxIndex, helios_ir.Rep.Tagged, u64(u8(helios_ir.TagKind.String)), [x][..])
    // Allocations are cage indexes (the op table's `Index32`); the box of one carries its shape.
    ao := try g.AddImm(b, helios_ir.Op.AllocObject, helios_ir.Rep.Index32, 42, helios_ir.NoInputs)
    bo := try g.AddImm(b, helios_ir.Op.BoxIndex, helios_ir.Rep.Tagged, u64(u8(helios_ir.TagKind.Object)), [ao][..])
    aa := try g.AddImm(b, helios_ir.Op.AllocArray, helios_ir.Rep.Index32, 0, [ci][..])
    ty := try g.Add(b, helios_ir.Op.TypeOf, helios_ir.Rep.Tagged, [tu][..])
    sel := try g.Add(b, helios_ir.Op.Select, helios_ir.Rep.Tagged, [cb, tn, tu][..])
    ld := try g.AddImm(b, helios_ir.Op.LoadField, helios_ir.Rep.Tagged, 8, [x][..])
    _ = try g.SetReturn(b, sel)
    lat := try LatRunOver(&arena, mut g, 1 << 30)
    t := lat.Types()
    Assert(t.TypeOf(ci).kinds == LatInt32 && t.TypeOf(cu).kinds == LatNumber && t.TypeOf(cf).kinds == LatFloat64)
    Assert(t.TypeOf(cb).kinds == LatBoolean && t.TypeOf(cw).kinds == LatAny)
    Assert(t.TypeOf(tu).kinds == LatUndefined && t.TypeOf(tn).kinds == LatNull && t.TypeOf(tt).kinds == LatBoolean)
    Assert(t.TypeOf(td).kinds == LatFloat64)
    Assert(t.TypeOf(bu).kinds == LatNumber && t.TypeOf(bb).kinds == LatBoolean && t.TypeOf(bs).kinds == LatString)
    // An unboxed index is some reference; boxed as a String, a string.
    Assert(t.TypeOf(x).kinds == LatObject | LatString | LatSymbol | LatBigInt && t.TypeOf(x).AnyShape())
    for o in [ao, bo] {
        ot := t.TypeOf(o)
        Assert(ot.kinds == LatObject && !ot.AnyShape() && t.ShapesOf(ot).Len() == 1 && t.ShapesOf(ot)[0] == 42)
    }
    Assert(t.TypeOf(aa).kinds == LatObject && t.TypeOf(aa).AnyShape())
    Assert(t.TypeOf(ty).kinds == LatString)
    Assert(t.TypeOf(sel).kinds == LatUndefined | LatNull)
    Assert(t.TypeOf(ld).kinds == LatAny)
    // A node made after the pass has no type yet: Any, never an out-of-range read.
    late := try g.AddImm(b, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    Assert(t.TypeOf(late).kinds == LatAny)
}

// Adds to `b` the builder's shape check of Tagged `v`: its Object check, its index and `CheckShape` of the
// shape ids `ids`, at frame state `fs`.
LatShapeCheck(g: mut helios_ir.Graph, b: helios_ir.BlockId, v: helios_ir.NodeId, ids: []u32, fs: helios_ir.FrameStateId): layout.CompileError!void {
    obj := u64(u8(helios_ir.TagKind.Object))
    tag := try g.AddImm(b, helios_ir.Op.CheckTag, helios_ir.Rep.None, obj, [v][..])
    try g.SetCheckKind(tag, helios_ir.CheckKind.Object)
    try g.SetFrameState(tag, fs)
    ix := try g.Add(b, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [v][..])
    run := try g.AddExtra(ids)
    chk := try g.AddImm(b, helios_ir.Op.CheckShape, helios_ir.Rep.None, run, [ix][..])
    try g.SetCheckKind(chk, helios_ir.CheckKind.Shape)
    try g.SetFrameState(chk, fs)
}

// A new object of shape `shape` in `b`, boxed: `BoxIndex(AllocObject)`.
LatNewObject(g: mut helios_ir.Graph, b: helios_ir.BlockId, shape: u64): layout.CompileError!helios_ir.NodeId {
    o := try g.AddImm(b, helios_ir.Op.AllocObject, helios_ir.Rep.Index32, shape, helios_ir.NoInputs)
    return try g.AddImm(b, helios_ir.Op.BoxIndex, helios_ir.Rep.Tagged, u64(u8(helios_ir.TagKind.Object)), [o][..])
}

test "L5-06 lattice: shape sets join up to four ids, then any shape; a CheckShape on an index refines its value" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    // b0 branches five ways through b1..b5, each allocating a shape; b6 joins the first two, b7 all five.
    b0 := try g.AddBlock()
    var arms: [5]helios_ir.BlockId = [0, 0, 0, 0, 0]
    var objs: [5]helios_ir.NodeId = [0, 0, 0, 0, 0]
    for i in 0..5 {
        arms[i] = try g.AddBlock()
    }
    two := try g.AddBlock()
    five := try g.AddBlock()
    key := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    _ = try g.SetSwitch(b0, key, [u32(0), 1, 2, 3][..], [arms[0], arms[1], arms[2], arms[3]][..], arms[4])
    for i in 0..5 {
        objs[i] = try LatNewObject(mut g, arms[i], Cast[u64](10 + i))
        target := if i < 2 { two } else { five }
        _ = try g.SetJump(arms[i], target)
    }
    // b6 (two) <- b1, b2: phi2, shape-checked against [11]; it jumps on to b7, which also takes b3, b4, b5.
    phi2 := try g.AddPhi(two, helios_ir.Rep.Tagged)
    try g.SetInputs(phi2, [objs[0], objs[1]][..])
    wide := try g.AddPhi(two, helios_ir.Rep.Tagged)
    try g.SetInputs(wide, [objs[0], objs[1]][..])
    fs := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [phi2, phi2, phi2, phi2][..])
    try LatShapeCheck(mut g, two, phi2, [u32(11)][..], fs)
    _ = try g.SetJump(two, five)
    phi5 := try g.AddPhi(five, helios_ir.Rep.Tagged)
    phi3 := try g.AddPhi(five, helios_ir.Rep.Tagged)
    any := try g.AddPhi(five, helios_ir.Rep.Tagged)
    // five's predecessors in edge order: b3, b4, b5, then b6.
    try g.SetInputs(phi5, [objs[2], objs[3], objs[4], phi2][..])
    try g.SetInputs(phi3, [objs[2], objs[2], objs[2], phi2][..])
    try g.SetInputs(any, [objs[2], objs[3], objs[4], wide][..])
    _ = try g.SetReturn(five, phi5)
    lat := try LatRunOver(&arena, mut g, 1 << 30)
    t := lat.Types()
    t2 := t.TypeOf(phi2)
    Assert(t2.kinds == LatObject && t.ShapesOf(t2).Len() == 2 && t.ShapesOf(t2)[0] == 10 && t.ShapesOf(t2)[1] == 11)
    // phi3's edge from b6 is refined by the CheckShape([11]) on phi2's index to {11}: {12} joined with {11}.
    t3 := t.TypeOf(phi3)
    Assert(t3.kinds == LatObject && t.ShapesOf(t3).Len() == 2 && t.ShapesOf(t3)[0] == 11 && t.ShapesOf(t3)[1] == 12)
    // phi5 sees 12, 13, 14 and {11}: four ids.
    Assert(t.ShapesOf(t.TypeOf(phi5)).Len() == 4)
    // `wide` is not checked, so it brings 10 and 11: five ids are any shape.
    ta := t.TypeOf(any)
    Assert(ta.kinds == LatObject && ta.AnyShape() && t.ShapesOf(ta).Len() == 0)
}

test "L5-06 lattice: a CheckShape naming none of the allocation's shapes (a transition between) keeps its edge" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    // b0: Branch -> b1, b2. b1: o = new {10}, which a store moved to shape 20, so CheckShape(o, [20]) passes.
    // b2: p = new {30}. b3: phi(o, p). Meeting {10} with [20] would drop b1's edge and leave {30}.
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    b3 := try g.AddBlock()
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    c := try g.AddImm(b0, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Int32)), [p][..])
    _ = try g.SetBranch(b0, c, b1, b2)
    fs := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p, p, p, p][..])
    o := try LatNewObject(mut g, b1, 10)
    try LatShapeCheck(mut g, b1, o, [u32(20)][..], fs)
    _ = try g.SetJump(b1, b3)
    q := try LatNewObject(mut g, b2, 30)
    _ = try g.SetJump(b2, b3)
    phi := try g.AddPhi(b3, helios_ir.Rep.Tagged)
    try g.SetInputs(phi, [o, q][..])
    _ = try g.SetReturn(b3, phi)
    lat := try LatRunOver(&arena, mut g, 1 << 30)
    t := lat.Types()
    tp := t.TypeOf(phi)
    Assert(tp.kinds == LatObject && t.ShapesOf(tp).Len() == 2 && t.ShapesOf(tp)[0] == 20 && t.ShapesOf(tp)[1] == 30)
}

test "L5-06 lattice: stepped with budget 1 gives the unstepped types" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g1 := helios_ir.Graph.New(&arena)
    var g2 := helios_ir.Graph.New(&arena)
    _ = try LatBuildLoop(mut g1)
    _ = try LatBuildLoop(mut g2)
    var p1 := try LatPass.New(&arena, &g1)
    steps1 := try RunStepped(mut p1, mut g1, 1)
    var p2 := try LatPass.New(&arena, &g2)
    steps2 := try RunStepped(mut p2, mut g2, 1 << 30)
    Assert(steps1 > 10 && steps2 == 1)
    for i in 0..g1.NodeCount() {
        n := Trunc[u32](i)
        x := p1.Types().TypeOf(n)
        y := p2.Types().TypeOf(n)
        Assert(x.kinds == y.kinds && x.nshapes == y.nshapes)
    }
}

test "HI1 lattice: a pinned Refine keeps the dominating tag fact on its own path" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    b := try g.AddBlock()
    x := try g.AddImm(b, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    y := try g.AddImm(b, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.BoxInt32(7), helios_ir.NoInputs)
    fs := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [x, x, x, x, x][..])
    chk := try g.AddImm(b, helios_ir.Op.CheckTag, helios_ir.Rep.None, u64(u8(helios_ir.TagKind.Int32)), [x][..])
    try g.SetFrameState(chk, fs)
    n := try g.AddImm(b, helios_ir.Op.Refine, helios_ir.Rep.Tagged, u64(u8(helios_ir.CmpCode.Lt)), [x, y][..])
    _ = try g.SetReturn(b, n)
    p := try LatRunOver(&arena, mut g, 1)
    Assert(p.Types().TypeOf(x).kinds == LatAny && p.Types().TypeOf(n).IsInt32())
    Assert(g.Op(n) == helios_ir.Op.Refine && g.Input(n, 0) == x && g.NodeAt(n).block == b)
}
