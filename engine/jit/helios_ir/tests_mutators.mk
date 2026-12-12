// Why: verifies panic-free mutator contracts on Graph: conservative defaults, foreign
// ID rejection, forwarding stability, phi growth, and memory alias precision.
// What: 7 unit tests covering fresh payloads, foreign-ID CompileError.Internal checks,
// ReplaceUses, SetOp, PlaceBefore/InsertBefore list separation, phi growth, and LocSet.
// How: constructs adversarial graph mutations and asserts structural and alias invariants.

import layout

test "helios_ir a fresh call is conservative: every call flag, so a safepoint; a fresh read every location" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := Graph.New(&arena)
    b := try g.AddBlock()
    p := try g.AddImm(b, Op.Param, Rep.Tagged, ParamArg0, NoInputs)
    call := try g.Add(b, Op.CallRuntime, Rep.Tagged, &[p])
    poll := try g.Add(b, Op.Poll, Rep.None, NoInputs)
    load := try g.Add(b, Op.LoadField, Rep.Tagged, [try g.Add(b, Op.UnboxIndex, Rep.Index32, &[p])][..])
    Assert(g.NodeAt(call).flags == CallAll && g.IsSafepoint(call) && g.IsSafepoint(poll))
    Assert(g.NodeAt(load).locs.IsUnknown() && g.NodeAt(load).flags == 0 && g.NodeAt(p).locs.IsEmpty())
    Assert(DefaultFlags(Op.CallJs) == CallAll && DefaultFlags(Op.StoreField) == 0)
    Assert(DefaultLocs(Op.StoreField).IsUnknown() && DefaultLocs(Op.CheckShape).IsEmpty())
    // A builder narrows them.
    try g.SetFlags(call, CallMayThrow)
    Assert(!g.IsSafepoint(call))
}

test "helios_ir mutators refuse an operand or frame-state id that is not this graph's (G1)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := Graph.New(&arena)
    b := try g.AddBlock()
    x := try g.AddImm(b, Op.ConstInt32, Rep.Int32, 1, NoInputs)
    bad: NodeId = 5000
    // Each refusal is Internal (a wrong id), never Limit; `Verify` stands for "it succeeded".
    no := layout.CompileErrorKind.Verify
    internal := layout.CompileErrorKind.Internal
    k1 := match g.Add(b, Op.Int32Neg, Rep.Int32, &[bad]) {
        ok(_) { no }
        err(e) { e.kind }
    }
    y := try g.Add(b, Op.Int32Neg, Rep.Int32, &[x])
    k2 := match g.SetInput(y, 0, bad) {
        ok(_) { no }
        err(e) { e.kind }
    }
    k3 := match g.SetInputs(y, &[x, bad]) {
        ok(_) { no }
        err(e) { e.kind }
    }
    k4 := match g.InternFrameState(0, 0, NoFrameState, NoReg, &[x, x, x, bad]) {
        ok(_) { no }
        err(e) { e.kind }
    }
    fs := try g.InternFrameState(0, 0, NoFrameState, NoReg, &[x, x, x, x])
    k5 := match g.SetFrameStateValue(fs, 0, bad) {
        ok(_) { no }
        err(e) { e.kind }
    }
    Assert(k1 == internal && k2 == internal && k3 == internal && k4 == internal && k5 == internal)
    // Nothing bad was stored: every accessor still reads ids of the graph.
    Assert(g.Input(y, 0) == x && g.FrameStateValue(fs, 0) == x)
    // NoNode is storable everywhere (an unfilled operand, a dead register).
    try g.SetInput(y, 0, NoNode)
    try g.SetFrameStateValue(fs, 0, NoNode)
}

test "helios_ir ReplaceUses on a node already forwarded leaves its target's uses where they are" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := Graph.New(&arena)
    b := try g.AddBlock()
    a := try g.AddImm(b, Op.ConstInt32, Rep.Int32, 1, NoInputs)
    t := try g.AddImm(b, Op.ConstInt32, Rep.Int32, 2, NoInputs)
    c := try g.AddImm(b, Op.ConstInt32, Rep.Int32, 3, NoInputs)
    user := try g.Add(b, Op.Int32Neg, Rep.Int32, &[a])
    try g.ReplaceUses(a, t)
    Assert(g.Input(user, 0) == t)
    // a has no uses left: moving "its" uses again must not take t's.
    try g.ReplaceUses(a, c)
    Assert(g.Input(user, 0) == t && g.Resolve(a) == t)
}

test "helios_ir SetOp gives the node a fresh payload of its new op" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := Graph.New(&arena)
    b := try g.AddBlock()
    p := try g.AddImm(b, Op.Param, Rep.Tagged, ParamArg0, NoInputs)
    x := try g.Add(b, Op.UnboxInt32, Rep.Int32, &[p])
    fs := try g.InternFrameState(0, 0, NoFrameState, NoReg, &[p, p, p, p])
    chk := try g.Add(b, Op.Int32AddChecked, Rep.Int32, &[x, x])
    try g.SetCheckKind(chk, CheckKind.NoOverflow)
    try g.SetFrameState(chk, fs)
    try g.SetSite(chk, 0, 7)
    // A removed overflow check: the wrapping add is pure, with no frame state, kind or site left.
    try g.SetOp(chk, Op.Int32Add)
    nd := g.NodeAt(chk)
    Assert(nd.effect == Effect.Pure && nd.frame_state == NoFrameState && nd.site == NoSite && nd.locs.IsEmpty())
    // A pure node made a read reads every location, not the empty (immutable) set; made a call, it has every flag.
    try g.SetOp(x, Op.LoadField)
    Assert(g.NodeAt(x).locs.IsUnknown() && g.NodeAt(x).effect == Effect.Read)
    try g.SetOp(x, Op.CallRuntime)
    Assert(g.NodeAt(x).flags == CallAll && g.NodeAt(x).locs.IsUnknown())
    // No node becomes or stops being a phi in place: a phi's run has phi capacity (an exact run of 1 or 3 operands
    // made a phi would grow over the next node's operands).
    one := try g.Add(b, Op.Int32Neg, Rep.Int32, &[x])
    next := try g.Add(b, Op.Int32Add, Rep.Int32, &[x, x])
    to_phi := match g.SetOp(one, Op.Phi) {
        ok(_) { false }
        err(_) { true }
    }
    ph := try g.AddPhi(b, Rep.Int32)
    from_phi := match g.SetOp(ph, Op.Copy) {
        ok(_) { false }
        err(_) { true }
    }
    Assert(to_phi && from_phi && g.Op(one) == Op.Int32Neg && g.Input(next, 0) == x && g.Input(next, 1) == x)
    // A check that stays a check keeps its frame state.
    g2 := try g.Add(b, Op.CheckTag, Rep.None, &[p])
    try g.SetFrameState(g2, fs)
    try g.SetOp(g2, Op.CheckNotHole)
    Assert(g.NodeAt(g2).frame_state == fs)
}

test "helios_ir PlaceBefore and InsertBefore keep phis and other nodes on their own lists" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := Graph.New(&arena)
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    _ = try g.SetJump(b0, b1)
    phi := try g.AddPhi(b1, Rep.Int32)
    k := try g.AddImm(b1, Op.ConstInt32, Rep.Int32, 1, NoInputs)
    f1 := match g.InsertBefore(phi, Op.Int32Neg, Rep.Int32, &[k]) {
        ok(_) { false }
        err(_) { true }
    }
    lone := try g.Make(Op.Phi, Rep.Int32, &[k])
    f2 := match g.PlaceBefore(lone, k) {
        ok(_) { false }
        err(_) { true }
    }
    Assert(f1 && f2 && g.FirstPhi(b1) == phi && g.Next(phi) == NoNode && g.First(b1) == k)
    // A phi before a phi, and a phi before the terminator (appended to the phi list), are fine.
    try g.PlaceBefore(lone, phi)
    Assert(g.FirstPhi(b1) == lone && g.Next(lone) == phi)
    _ = try g.SetReturnSentinel(b1, SentinelExc)
    q := try g.Make(Op.Phi, Rep.Int32, &[k])
    try g.PlaceBefore(q, g.Terminator(b1))
    Assert(g.BlockAt(b1).last_phi == q && g.First(b1) == k)
}

test "helios_ir phis grow in place as edges arrive: O(phis x edges) operand slots, neighbours untouched" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := Graph.New(&arena)
    join := try g.AddBlock()
    _ = try g.SetReturnSentinel(join, SentinelExc)
    phis := 8
    edges := 512
    for _ in 0..phis {
        _ = try g.AddPhi(join, Rep.Tagged)
    }
    start := g.inputs.Len()
    for _ in 0..edges {
        p := try g.AddBlock()
        _ = try g.SetJump(p, join)
    }
    // Each phi's run doubled at powers of two: at most 2 x 2 x edges slots each (a quadratic growth would copy
    // phis x edges^2 / 2 = 1,048,576).
    Assert(g.inputs.Len() - start <= 4 * phis * edges)
    var n := g.FirstPhi(join)
    for n != NoNode {
        Assert(g.InputCount(n) == edges)
        n = g.Next(n)
    }
    // A phi made at exact size by Make, or set by SetInputs, grows without writing over the node made after it.
    b := try g.AddBlock()
    _ = try g.SetReturnSentinel(b, SentinelExc)
    k := try g.AddImm(b, Op.ConstInt32, Rep.Int32, 7, NoInputs)
    ph := try g.Make(Op.Phi, Rep.Int32, NoInputs)
    try g.Place(ph, b)
    try g.SetInputs(ph, &[k, k, k])
    after := try g.Add(b, Op.Int32Add, Rep.Int32, &[k, k])
    for _ in 0..5 {
        p := try g.AddBlock()
        _ = try g.SetJump(p, b)
    }
    Assert(g.InputCount(ph) == 8 && g.Input(ph, 2) == k && g.Input(ph, 3) == NoNode)
    Assert(g.Input(after, 0) == k && g.Input(after, 1) == k)
}

test "helios_ir location classes: header words, shared element stores and typed views alias as the memory does" {
    // Packed and holey kinds of one cell type share a store; other cell types do not.
    Assert(LocSet.Elements(2).MayAlias(LocSet.Elements(3)) && LocSet.Elements(0).MayAlias(LocSet.Elements(1)))
    Assert(!LocSet.Elements(0).MayAlias(LocSet.Elements(2)) && !LocSet.Elements(6).MayAlias(LocSet.Elements(8)))
    // Two typed views of different kinds may share a buffer: an Int32Array and a Float64Array alias.
    Assert(LocSet.Elements(17).MayAlias(LocSet.Elements(21)) && LocSet.Elements(12).MayAlias(LocSet.TypedArrays()))
    Assert(!LocSet.Elements(17).MayAlias(LocSet.Elements(4)))
    // A header word is one class in every family's code.
    Assert(LocSet.Field(0, 0).MayAlias(LocSet.Field(0, 0)))
}

test "helios_ir GlobalSlotImm tags scope slots and refuses a slot colliding with GlobalScopeSlotBit (NB-9)" (sys: &System) {
    _ = sys
    max_ok := Trunc[u32](GlobalScopeSlotBit - 1)
    Assert(GlobalSlotImm(7, false).Must() == 7 && GlobalSlotImm(7, true).Must() == GlobalScopeSlotBit | 7)
    Assert(GlobalSlotImm(max_ok, true).Must() == GlobalScopeSlotBit | u64(max_ok))
    Assert(GlobalSlotImm(Trunc[u32](GlobalScopeSlotBit), false).IsNone())
    Assert(GlobalSlotImm(Trunc[u32](GlobalScopeSlotBit) | 3, true).IsNone())
}
