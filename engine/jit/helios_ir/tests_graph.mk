// Why: verifies core Helios IR invariants across op tables, representations, alias
// sets, graph builders, frame-state interning, RPO/dominators, use indices, and CFG edits.
// What: 14 unit tests covering Graph, OpTable, Rep, LocSet, FrameState, Rpo/DomTree,
// UseIndex, SplitEdge, RemoveBlock, ReplaceUses forwarding, and irreducible CFGs.
// How: exercises both normal and edge-case graph topologies in arena memory.

import layout

test "helios_ir Node is 56 bytes and the module's layer is one above layout's" {
    Assert(SizeOf[Node]() == 56)
    Assert(Layer() == 1 + layout.Layer())
}

test "helios_ir op table: one row per op, in tag order, names unique and found by name" {
    Assert(OpTable.Len() == OpCount)
    for i in 0..OpCount {
        row := OpTable[i]
        Assert(int(u16(row.op)) == i)
        found := OpFromName(row.name) else { Op.Copy }
        Assert(found == row.op)
        for j in 0..i {
            Assert(OpTable[j].name != row.name)
        }
    }
    Assert(OpFromName("NoSuchOp").IsNone())
}

test "helios_ir op table: J30 purity, terminators, modes and operand specs are consistent" {
    for i in 0..OpCount {
        row := OpTable[i]
        // Pure ops have no effect, are never terminators, and produce a value.
        if row.pure {
            Assert(row.effect == Effect.Pure)
            Assert(!row.terminator)
            Assert(row.out != RepSpec.None)
        }
        // Terminators define nothing; only Exit leaves the code.
        if row.terminator {
            Assert(row.out == RepSpec.None)
            Assert((row.effect == Effect.Check) == (row.op == Op.Exit))
        }
        // A commutative op has two fixed operands of one spec.
        if row.commutative {
            Assert(row.fixed >= 2)
            Assert(row.ins[0] == row.ins[1])
        }
        // Unused operand slots are None.
        for k in int(row.fixed)..4 {
            Assert(row.ins[k] == RepSpec.None)
        }
        // Checks and calls carry frame states; every check kind op is a Check.
        Assert(row.CanExit() == (row.effect == Effect.Check || row.effect == Effect.Call))
    }
    Assert(Info(Op.Int32AddChecked).mode == Mode.O1)
    Assert(Info(Op.Int32Add).mode == Mode.Both)
    Assert(Info(Op.VecAdd).mode == Mode.O2)
    r := Info(Op.Refine)
    p := Info(Op.Param)
    Assert(r.mode == Mode.O2 && !r.pure && r.effect == p.effect && r.commutative == p.commutative && r.terminator == p.terminator)
    Assert(!r.CanExit() && !r.MaySafepoint())
    Assert(Info(Op.Phi).Variadic() && !Info(Op.Phi).pure)
    Assert(Info(Op.CallJs).Variadic() && Info(Op.CallJs).fixed == 2)
    Assert(Info(Op.Int32Div).pure && Info(Op.Int32DivChecked).effect == Effect.Check)
}

test "helios_ir representations: register classes, references, names" {
    Assert(Rep.Float64.Class() == RegClass.Xmm)
    Assert(Rep.Vec.Class() == RegClass.Xmm)
    Assert(Rep.Addr.Class() == RegClass.General)
    Assert(Rep.None.Class() == RegClass.None)
    Assert(Rep.Tagged.IsReference() && Rep.Index32.IsReference())
    Assert(!Rep.Addr.IsReference() && !Rep.Word64.IsReference())
    for i in 0..RepCount {
        r := Cast[Rep](Trunc[u8](i))
        back := RepFromName(r.Name()) else { Rep.None }
        Assert(back == r)
    }
    Assert(RepSpec.Out.Accepts(Rep.Int32, Rep.Int32))
    Assert(!RepSpec.Out.Accepts(Rep.Float64, Rep.Int32))
    Assert(RepSpec.Any.Accepts(Rep.Addr, Rep.None) && !RepSpec.Any.Accepts(Rep.None, Rep.None))
}

test "helios_ir location sets: union, may-alias, empty and unknown" {
    f := LocSet.Field(3, 16)
    Assert(f.bits != 0 && (f.bits & 0xFFFF_FFFF) == f.bits)
    Assert(f.MayAlias(LocSet.Field(3, 16)))
    e := LocSet.Elements(0)
    t := LocSet.Elements(12)
    Assert(!e.MayAlias(t))
    Assert(t.MayAlias(LocSet.TypedArrays()))
    Assert(!e.MayAlias(LocSet.TypedArrays()))
    Assert(LocSet.Elements(31).MayAlias(e) && LocSet.Elements(31).MayAlias(t))
    u := e.Union(LocSet.Globals())
    Assert(u.MayAlias(LocSet.Globals()) && u.MayAlias(e) && !u.MayAlias(LocSet.Lengths()))
    Assert(!LocSet.Empty().MayAlias(LocSet.Unknown()))
    Assert(LocSet.Unknown().MayAlias(f) && LocSet.Unknown().IsUnknown() && LocSet.Empty().IsEmpty())
    Assert(!LocSet.Frame().MayAlias(LocSet.BufferState()))
}

// A diamond: b0 branches to b1 and b2, both jump to b3, whose phi joins a value from each; b4 is unreachable.
struct IrDiamond {
    p: NodeId
    one: NodeId
    two: NodeId
    phi: NodeId
}

IrBuildDiamond(g: mut Graph): layout.CompileError!IrDiamond {
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    b3 := try g.AddBlock()
    b4 := try g.AddBlock()
    p := try g.AddImm(b0, Op.Param, Rep.Tagged, ParamArg0, NoInputs)
    c := try g.Add(b0, Op.TagTest, Rep.Bit, [p][..])
    _ = try g.SetBranch(b0, c, b1, b2)
    one := try g.AddImm(b1, Op.ConstTagged, Rep.Tagged, 1, NoInputs)
    _ = try g.SetJump(b1, b3)
    two := try g.AddImm(b2, Op.ConstTagged, Rep.Tagged, 2, NoInputs)
    _ = try g.SetJump(b2, b3)
    phi := try g.AddPhi(b3, Rep.Tagged)
    try g.SetInput(phi, 0, one)
    try g.SetInput(phi, 1, two)
    _ = try g.SetReturn(b3, phi)
    _ = try g.SetJump(b4, b3)
    return IrDiamond(p: p, one: one, two: two, phi: phi)
}

test "helios_ir builders: blocks, phis per predecessor edge, terminators and their edges" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := Graph.New(&arena)
    d := try IrBuildDiamond(mut g)
    Assert(g.BlockCount() == 5)
    Assert(g.Preds(3).Len() == 3)
    Assert(g.Preds(3)[0] == 1 && g.Preds(3)[1] == 2 && g.Preds(3)[2] == 4)
    // The edge from b4 came after the phi, so it got a NoNode operand.
    Assert(g.InputCount(d.phi) == 3 && g.Input(d.phi, 2) == NoNode)
    Assert(g.Succs(0).Len() == 2 && g.Succs(0)[0] == 1 && g.Succs(0)[1] == 2)
    Assert(g.Op(g.Terminator(3)) == Op.Return && g.Input(g.Terminator(3), 0) == d.phi)
    Assert(g.PredIndex(3, 2).Must() == 1)
    // Replacing b4's terminator drops its edge into b3 and the phi's operand for it.
    _ = try g.SetReturn(4, d.one)
    Assert(g.Preds(3).Len() == 2 && g.InputCount(d.phi) == 2)
    Assert(g.Input(d.phi, 0) == d.one && g.Input(d.phi, 1) == d.two)
    // A Switch naming one block twice makes two edges and two phi operands.
    b5 := try g.AddBlock()
    b6 := try g.AddBlock()
    k := try g.AddImm(b5, Op.ConstInt32, Rep.Int32, 7, NoInputs)
    phi6 := try g.AddPhi(b6, Rep.Int32)
    sw := try g.SetSwitch(b5, k, [u32(1), 2][..], [b6, b6][..], b6)
    Assert(g.Preds(b6).Len() == 3 && g.InputCount(phi6) == 3)
    Assert(g.Succs(b5).Len() == 3)
    run := g.ExtraRun(g.NodeAt(sw).imm)
    Assert(run.Len() == 2 && run[0] == 1 && run[1] == 2)
    // Bad ids fail with CompileError, never a panic.
    failed := match g.SetInput(9999, 0, 0) {
        ok(_) { false }
        err(e) { e.kind == layout.CompileErrorKind.Internal }
    }
    Assert(failed)
    f1 := match g.SetJump(9999, 0) {
        ok(_) { false }
        err(_) { true }
    }
    Assert(f1)
    f2 := match g.SetJump(0, 9999) {
        ok(_) { false }
        err(_) { true }
    }
    Assert(f2)
    f3 := match g.SetInput(d.phi, 5, 0) {
        ok(_) { false }
        err(_) { true }
    }
    Assert(f3)
}

test "helios_ir builders: lists, InsertBefore, Unlink and Place, Remove, ReplaceUses forwarding" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := Graph.New(&arena)
    b := try g.AddBlock()
    x := try g.AddImm(b, Op.ConstInt32, Rep.Int32, 1, NoInputs)
    z := try g.Add(b, Op.Int32Add, Rep.Int32, [x, x][..])
    y := try g.InsertBefore(z, Op.Int32Neg, Rep.Int32, [x][..])
    Assert(g.First(b) == x && g.Next(x) == y && g.Next(y) == z && g.Last(b) == z && g.Prev(z) == y)
    // Detach y (O2's skeleton split) and place it again at the end.
    try g.Unlink(y)
    Assert(g.IsFloating(y) && g.Next(x) == z && g.Prev(z) == x)
    try g.Place(y, b)
    Assert(g.Last(b) == y && g.Next(z) == y)
    f4 := match g.Place(y, b) {
        ok(_) { false }
        err(_) { true }
    }
    Assert(f4)
    // A detached node made with NoBlock.
    f := try g.Add(NoBlock, Op.Int32Not, Rep.Int32, [x][..])
    Assert(g.IsFloating(f))
    // Forwarding: every use of x reads y; frame-state entries too.
    fs := try g.InternFrameState(0, 4, NoFrameState, NoReg, [x, NoNode, NoNode, NoNode, x][..])
    try g.ReplaceUses(x, y)
    Assert(g.Input(z, 0) == y && g.Input(z, 1) == y && g.Input(f, 0) == y)
    Assert(g.FrameStateValue(fs, 0) == y && g.FrameStateValue(fs, FsRegs) == y)
    f5 := match g.ReplaceUses(y, x) {
        ok(_) { false }
        err(_) { true }
    }
    Assert(f5)
    try g.Remove(x)
    Assert(g.IsDead(x) && g.First(b) == z)
    g.CompactForwarding()
    Assert(g.Input(z, 0) == y)
}

test "helios_ir frame states are interned per compile, with parents and pending registers" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := Graph.New(&arena)
    b := try g.AddBlock()
    v := try g.AddImm(b, Op.ConstTagged, Rep.Tagged, 5, NoInputs)
    outer := try g.InternFrameState(0, 10, NoFrameState, 3, [v, v, v, v, v, NoNode][..])
    again := try g.InternFrameState(0, 10, NoFrameState, 3, [v, v, v, v, v, NoNode][..])
    Assert(outer == again)
    other := try g.InternFrameState(0, 10, NoFrameState, NoReg, [v, v, v, v, v, NoNode][..])
    Assert(other != outer)
    inner := try g.InternFrameState(1, 0, outer, NoReg, [v, v, v, v][..])
    Assert(g.FrameStateAt(inner).parent == outer && g.FrameStateAt(outer).pending == 3)
    // Enough states to rehash the table several times; each stays found.
    var ids := List[FrameStateId].New(&arena)
    for i in 0..100 {
        id := try g.InternFrameState(0, Trunc[u32](100 + i), NoFrameState, NoReg, [v, v, v, v][..])
        try ids.Push(id)
    }
    for i in 0..100 {
        id := try g.InternFrameState(0, Trunc[u32](100 + i), NoFrameState, NoReg, [v, v, v, v][..])
        Assert(id == ids[i])
    }
    Assert(g.FrameStateCount() == 103)
    // Too few values for the header, or a bad parent, fail.
    f6 := match g.InternFrameState(0, 0, NoFrameState, NoReg, [v][..]) {
        ok(_) { false }
        err(_) { true }
    }
    Assert(f6)
    f7 := match g.InternFrameState(0, 0, 999, NoReg, [v, v, v, v][..]) {
        ok(_) { false }
        err(_) { true }
    }
    Assert(f7)
}

test "helios_ir reverse post-order and dominators over a diamond, a loop and an unreachable block" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := Graph.New(&arena)
    _ = try IrBuildDiamond(mut g)
    // b3 also loops to b5, which jumps back to b3.
    b5 := try g.AddBlock()
    c := try g.AddImm(3, Op.ConstBit, Rep.Bit, 1, NoInputs)
    _ = try g.SetBranch(3, c, b5, 4)
    _ = try g.SetJump(b5, 3)
    _ = try g.SetReturn(4, c)
    // b4 is now reachable through b3; add b6, unreachable.
    b6 := try g.AddBlock()
    _ = try g.SetJump(b6, 3)
    rpo := try ComputeRpo(&g, &arena)
    Assert(rpo.order[0] == EntryBlock)
    Assert(rpo.order.Len() == 6)
    Assert(!rpo.Reachable(b6) && rpo.Reachable(4))
    // Each block comes after its forward predecessors.
    Assert(rpo.index[3] > rpo.index[1] && rpo.index[3] > rpo.index[2] && rpo.index[5] > rpo.index[3])
    dom := try ComputeDominators(&g, &rpo, &arena)
    Assert(dom.Idom(0) == 0 && dom.Idom(1) == 0 && dom.Idom(2) == 0 && dom.Idom(3) == 0)
    Assert(dom.Idom(5) == 3 && dom.Idom(4) == 3 && dom.Idom(b6) == NoBlock)
    Assert(dom.Dominates(0, 5) && dom.Dominates(3, 5) && dom.Dominates(3, 4))
    Assert(!dom.Dominates(1, 3) && !dom.Dominates(5, 3) && !dom.Dominates(0, b6) && dom.Dominates(b6, b6))
    Assert(dom.Children(0).Len() == 3 && dom.Children(3).Len() == 2)
    pos := try ComputePositions(&g, &arena)
    phi := g.FirstPhi(3)
    Assert(pos[int(phi)] == 0 && pos[int(c)] == 1 && pos[int(g.Terminator(3))] == 2)
    Assert(NodeDominates(&g, &dom, pos, phi, c) && !NodeDominates(&g, &dom, pos, c, phi))
    Assert(NodeDominates(&g, &dom, pos, g.First(0), c))
}

test "helios_ir use index counts operands and frame-state entries of live nodes" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := Graph.New(&arena)
    b := try g.AddBlock()
    x := try g.AddImm(b, Op.ConstInt32, Rep.Int32, 1, NoInputs)
    y := try g.Add(b, Op.Int32Add, Rep.Int32, [x, x][..])
    t := try g.AddImm(b, Op.ConstTagged, Rep.Tagged, 0, NoInputs)
    fs := try g.InternFrameState(0, 0, NoFrameState, NoReg, [t, t, t, t, NoNode][..])
    chk := try g.Add(b, Op.Guard, Rep.None, [try g.Add(b, Op.Int32Eq, Rep.Bit, [y, x][..])][..])
    try g.SetFrameState(chk, fs)
    _ = try g.SetReturn(b, t)
    dead := try g.Add(b, Op.Int32Neg, Rep.Int32, [x][..])
    try g.Remove(dead)
    uses := try BuildUseIndex(&g, &arena)
    Assert(uses.Count(x) == 3)
    Assert(uses.Count(y) == 1)
    Assert(uses.Count(t) == 5)
    Assert(uses.Count(chk) == 0)
    for u in uses.Users(y) {
        Assert(g.Op(u) == Op.Int32Eq)
    }
}

test "helios_ir SplitEdge keeps the phi slot and RemoveBlock drops a block's edges and nodes" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := Graph.New(&arena)
    d := try IrBuildDiamond(mut g)
    // Split b0's edge to b2 (successor 1): b0 -> m -> b2.
    m := try g.SplitEdge(0, 1)
    Assert(g.Succs(0)[1] == m && g.Preds(2).Len() == 1 && g.Preds(2)[0] == m)
    Assert(g.Preds(m).Len() == 1 && g.Preds(m)[0] == 0 && g.Succs(m)[0] == 2)
    // Split b2's edge into the join: the phi keeps its operand order.
    m2 := try g.SplitEdge(2, 0)
    Assert(g.Preds(3)[1] == m2 && g.Input(d.phi, 1) == d.two)
    // Remove b4: its edge into b3 and the phi's third operand go.
    try g.RemoveBlock(4)
    Assert(g.BlockAt(4).dead && g.Preds(3).Len() == 2 && g.InputCount(d.phi) == 2)
    r := try ComputeRpo(&g, &arena)
    Assert(!r.Reachable(4) && r.Reachable(m) && r.Reachable(m2))
}

test "helios_ir terminators stay off the lists: InsertBefore a terminator appends, Unlink and Remove of one fail" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := Graph.New(&arena)
    b := try g.AddBlock()
    x := try g.AddImm(b, Op.ConstTagged, Rep.Tagged, 1, NoInputs)
    t := try g.SetReturn(b, x)
    y := try g.InsertBefore(t, Op.Copy, Rep.Tagged, [x][..])
    Assert(g.First(b) == x && g.Next(x) == y && g.Last(b) == y && g.Terminator(b) == t)
    u := try g.AddImm(NoBlock, Op.ConstTagged, Rep.Tagged, 2, NoInputs)
    try g.PlaceBefore(u, t)
    Assert(g.Last(b) == u && g.Prev(u) == y)
    unlinked := match g.Unlink(t) {
        ok(_) { false }
        err(_) { true }
    }
    removed := match g.Remove(t) {
        ok(_) { false }
        err(_) { true }
    }
    Assert(unlinked && removed && g.First(b) == x && g.Last(b) == u && g.Terminator(b) == t)
}

test "helios_ir dominators of an irreducible region, with an unreachable block entering it" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := Graph.New(&arena)
    // b0 enters the cycle b1 <-> b2 at both blocks (no one header dominates the other); b1 leaves to b3; b4, which
    // nothing reaches, also jumps into the cycle.
    for _ in 0..5 {
        _ = try g.AddBlock()
    }
    c := try g.AddImm(0, Op.ConstBit, Rep.Bit, 1, NoInputs)
    _ = try g.SetBranch(0, c, 1, 2)
    _ = try g.SetBranch(1, c, 2, 3)
    _ = try g.SetJump(2, 1)
    _ = try g.SetReturnSentinel(3, SentinelExc)
    _ = try g.SetJump(4, 2)
    rpo := try ComputeRpo(&g, &arena)
    Assert(rpo.order.Len() == 4 && !rpo.Reachable(4))
    dom := try ComputeDominators(&g, &rpo, &arena)
    Assert(dom.Idom(1) == 0 && dom.Idom(2) == 0 && dom.Idom(3) == 1 && dom.Idom(4) == NoBlock)
    Assert(!dom.Dominates(1, 2) && !dom.Dominates(2, 1) && dom.Dominates(1, 3) && dom.Dominates(0, 3))
    Assert(!dom.Dominates(4, 2) && !dom.Dominates(0, 4) && dom.Children(0).Len() == 2)
}

test "helios_ir a forwarded node left on its list stays live with no uses until removed" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := Graph.New(&arena)
    b := try g.AddBlock()
    p := try g.AddImm(b, Op.Param, Rep.Tagged, ParamArg0, NoInputs)
    old := try g.Add(b, Op.Copy, Rep.Tagged, [p][..])
    new := try g.Add(b, Op.Copy, Rep.Tagged, [p][..])
    _ = try g.SetReturn(b, old)
    try g.ReplaceUses(old, new)
    Assert(IsLiveNode(&g, old) && g.Input(g.Terminator(b), 0) == new)
    uses := try BuildUseIndex(&g, &arena)
    // old has no use, and its own operand is still a use of p.
    Assert(uses.Count(old) == 0 && uses.Count(new) == 1 && uses.Count(p) == 2)
}
