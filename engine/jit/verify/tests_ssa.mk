// Why: every SSA verifier row must accept a valid baseline graph and pinpoint each seeded IR violation.
//
// What: 15 unit tests covering VerifySsa and every individual Check* row in ssa.mk.
//
// How: constructs a multi-block baseline Graph passing VerifySsa, then seeds terminator, phi-arity,
// dominance, rep, effect, purity, Addr-safepoint, and exceptional-call-edge bugs one by one.

import helios_ir
import layout

// The named nodes of the base graph.
struct SsaBase {
    p: helios_ir.NodeId
    x: helios_ir.NodeId
    y: helios_ir.NodeId
    c: helios_ir.NodeId
    guard: helios_ir.NodeId
    z: helios_ir.NodeId
    w: helios_ir.NodeId
    phi: helios_ir.NodeId
    floating: helios_ir.NodeId
    boxed: helios_ir.NodeId
    addr: helios_ir.NodeId
    load: helios_ir.NodeId
    fs: helios_ir.FrameStateId
}

// b0: p = Param; x = UnboxInt32 p; y = x + x; c = x < y; Guard c @fs; o = UnboxIndex p; Branch c -> b1, b2.
// b1: z = -y; Jump b3. b2: w = ~y; Jump b3. b3: phi(z, w); f = y * x (detached); boxed = BoxInt32 f;
// addr = DecodeIndex o; load = LoadRaw addr; r = BoxInt32 phi; Return r.
SsaBuildBase(g: mut helios_ir.Graph): layout.CompileError!SsaBase {
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    b3 := try g.AddBlock()
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    x := try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p][..])
    y := try g.Add(b0, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [x, x][..])
    c := try g.Add(b0, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [x, y][..])
    fs := try g.InternFrameState(0, 2, helios_ir.NoFrameState, helios_ir.NoReg, [p, p, p, p, x][..])
    guard := try g.Add(b0, helios_ir.Op.Guard, helios_ir.Rep.None, [c][..])
    try g.SetCheckKind(guard, helios_ir.CheckKind.NoOverflow)
    try g.SetFrameState(guard, fs)
    o := try g.Add(b0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [p][..])
    _ = try g.SetBranch(b0, c, b1, b2)
    z := try g.Add(b1, helios_ir.Op.Int32Neg, helios_ir.Rep.Int32, [y][..])
    _ = try g.SetJump(b1, b3)
    w := try g.Add(b2, helios_ir.Op.Int32Not, helios_ir.Rep.Int32, [y][..])
    _ = try g.SetJump(b2, b3)
    phi := try g.AddPhi(b3, helios_ir.Rep.Int32)
    try g.SetInput(phi, 0, z)
    try g.SetInput(phi, 1, w)
    f := try g.Add(helios_ir.NoBlock, helios_ir.Op.Int32Mul, helios_ir.Rep.Int32, [y, x][..])
    boxed := try g.Add(b3, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [f][..])
    addr := try g.Add(b3, helios_ir.Op.DecodeIndex, helios_ir.Rep.Addr, [o][..])
    load := try g.AddImm(b3, helios_ir.Op.LoadRaw, helios_ir.Rep.Word64, 8, [addr][..])
    r := try g.Add(b3, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [phi][..])
    _ = try g.SetReturn(b3, r)
    return SsaBase(p: p, x: x, y: y, c: c, guard: guard, z: z, w: w, phi: phi, floating: f, boxed: boxed, addr: addr, load: load, fs: fs)
}

// True when `f` is a finding of `row` at node `n`.
SsaIs(f: ?Finding, row: SsaRow, n: helios_ir.NodeId): bool {
    x := f else { return false }
    return x.row == row && x.node == n
}

// True when every row passes over `g`.
SsaClean(g: &helios_ir.Graph, a: &Arena): layout.CompileError!bool {
    f := try FirstFinding(g, a)
    return f.IsNone()
}

test "L5-03 verify: the base graph passes every SSA row and VerifySsa" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    _ = try SsaBuildBase(mut g)
    Assert(try SsaClean(&g, &arena))
    try VerifySsa(&g, &arena)
}

test "L5-03 verify: one terminator per block (a block with none, a terminator op on a node list)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    b := try SsaBuildBase(mut g)
    // A live block with no terminator.
    lone := try g.AddBlock()
    f := CheckTerminators(&g) else { Panic("no finding") }
    Assert(f.row == SsaRow.Terminator && f.block == lone && f.node == helios_ir.NoNode)
    failed := match VerifySsa(&g, &arena) {
        ok(_) { false }
        err(e) { e.kind == layout.CompileErrorKind.Verify }
    }
    Assert(failed)
    _ = try g.SetReturn(lone, b.p)
    Assert(try SsaClean(&g, &arena))
    // A Return on block 1's node list, before its Jump.
    stray := try g.Add(1, helios_ir.Op.Return, helios_ir.Rep.None, [b.p][..])
    Assert(SsaIs(CheckTerminators(&g), SsaRow.Terminator, stray))
}

test "L5-03 verify: one phi input per predecessor (too few, unset)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    b := try SsaBuildBase(mut g)
    Assert(CheckPhiArity(&g).IsNone())
    try g.SetInputs(b.phi, [b.z][..])
    Assert(SsaIs(CheckPhiArity(&g), SsaRow.PhiArity, b.phi))
    try g.SetInputs(b.phi, [b.z, helios_ir.NoNode][..])
    Assert(SsaIs(CheckPhiArity(&g), SsaRow.PhiArity, b.phi))
    try g.SetInput(b.phi, 1, b.w)
    Assert(CheckPhiArity(&g).IsNone())
}

test "L5-03 verify: every use dominated by its definition (sibling operand, phi edge, frame state, removed, detached)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    b := try SsaBuildBase(mut g)
    Assert((try CheckDominance(&g, &arena)).IsNone())
    // z in b1 uses w from b2, which does not dominate b1.
    try g.SetInput(b.z, 0, b.w)
    Assert(SsaIs(try CheckDominance(&g, &arena), SsaRow.Dominance, b.z))
    try g.SetInput(b.z, 0, b.y)
    // The phi's operand for the edge from b1 is w, defined in b2.
    try g.SetInput(b.phi, 0, b.w)
    Assert(SsaIs(try CheckDominance(&g, &arena), SsaRow.Dominance, b.phi))
    try g.SetInput(b.phi, 0, b.z)
    // A node using itself.
    try g.SetInput(b.y, 0, b.y)
    Assert(SsaIs(try CheckDominance(&g, &arena), SsaRow.Dominance, b.y))
    try g.SetInput(b.y, 0, b.x)
    // The guard's frame state names the phi, defined later in b3.
    try g.SetFrameStateValue(b.fs, helios_ir.FsRegs, b.phi)
    Assert(SsaIs(try CheckDominance(&g, &arena), SsaRow.Dominance, b.guard))
    try g.SetFrameStateValue(b.fs, helios_ir.FsRegs, b.x)
    // A detached node whose operands lie in b1 and b2: no one block dominates both.
    try g.SetInputs(b.floating, [b.z, b.w][..])
    Assert(SsaIs(try CheckDominance(&g, &arena), SsaRow.Dominance, b.floating))
    try g.SetInputs(b.floating, [b.y, b.x][..])
    // A use of a removed node.
    try g.Remove(b.z)
    Assert(SsaIs(try CheckDominance(&g, &arena), SsaRow.Dominance, b.phi))
    Assert(SsaIs(try FirstFinding(&g, &arena), SsaRow.Dominance, b.phi))
}

test "L5-03 verify: operand representations agree with the op table" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    b := try SsaBuildBase(mut g)
    Assert(CheckReps(&g).IsNone())
    // Branch on an Int32 instead of a Bit.
    try g.SetInput(g.Terminator(0), 0, b.x)
    Assert(SsaIs(CheckReps(&g), SsaRow.Reps, g.Terminator(0)))
    try g.SetInput(g.Terminator(0), 0, b.c)
    // A phi whose operand has another representation than the phi.
    try g.SetInput(b.phi, 0, b.c)
    Assert(SsaIs(CheckReps(&g), SsaRow.Reps, b.phi))
    try g.SetInput(b.phi, 0, b.z)
    // A node whose own representation is not its op's result.
    try g.SetRep(b.y, helios_ir.Rep.Float64)
    Assert(SsaIs(CheckReps(&g), SsaRow.Reps, b.y))
    try g.SetRep(b.y, helios_ir.Rep.Int32)
    // A fixed-arity op with a missing operand.
    try g.SetInputs(b.c, [b.x][..])
    Assert(SsaIs(CheckReps(&g), SsaRow.Reps, b.c))
}

test "L5-03 verify: effect classes agree with the op table" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    b := try SsaBuildBase(mut g)
    Assert(CheckEffects(&g).IsNone())
    try g.SetEffect(b.load, helios_ir.Effect.Write)
    Assert(SsaIs(CheckEffects(&g), SsaRow.Effects, b.load))
    try g.SetEffect(b.load, helios_ir.Effect.Read)
    try g.SetEffect(b.guard, helios_ir.Effect.Pure)
    Assert(SsaIs(CheckEffects(&g), SsaRow.Effects, b.guard))
}

test "L5-03 verify: J30, a pure op with an effect flag is rejected" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    b := try SsaBuildBase(mut g)
    Assert(CheckPurity(&g).IsNone())
    // A location set on a pure add.
    try g.SetLocs(b.y, helios_ir.LocSet.Unknown())
    Assert(SsaIs(CheckPurity(&g), SsaRow.Purity, b.y))
    try g.SetLocs(b.y, helios_ir.LocSet.Empty())
    // A frame state on a pure node: it could exit.
    try g.SetFrameState(b.floating, b.fs)
    Assert(SsaIs(CheckPurity(&g), SsaRow.Purity, b.floating))
    try g.SetFrameState(b.floating, helios_ir.NoFrameState)
    // Call flags on a pure node.
    try g.SetFlags(b.z, helios_ir.CallMayCollect)
    Assert(SsaIs(CheckPurity(&g), SsaRow.Purity, b.z))
    try g.SetFlags(b.z, 0)
    // An effect class on a pure op.
    try g.SetEffect(b.w, helios_ir.Effect.Read)
    Assert(SsaIs(CheckPurity(&g), SsaRow.Purity, b.w))
}

test "L5-03 verify: J26, no Addr value live across a safepoint" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    b := try SsaBuildBase(mut g)
    Assert((try CheckAddrSafepoints(&g, &arena)).IsNone())
    // A call that cannot collect between the decode and the load is fine.
    call := try g.InsertBefore(b.load, helios_ir.Op.CallRuntime, helios_ir.Rep.Tagged, [b.p][..])
    try g.SetFlags(call, helios_ir.CallMayThrow)
    Assert((try CheckAddrSafepoints(&g, &arena)).IsNone())
    // One that may collect is a safepoint the Addr is live across.
    try g.SetFlags(call, helios_ir.CallMayCollect)
    Assert(SsaIs(try CheckAddrSafepoints(&g, &arena), SsaRow.AddrSafepoint, b.load))
    try g.SetFlags(call, 0)
    // An allocation is a safepoint too.
    alloc := try g.InsertBefore(b.load, helios_ir.Op.AllocObject, helios_ir.Rep.Index32, helios_ir.NoInputs)
    Assert(SsaIs(try CheckAddrSafepoints(&g, &arena), SsaRow.AddrSafepoint, b.load))
    try g.Remove(alloc)
    // An Addr used in another block.
    b4 := try g.AddBlock()
    far := try g.AddImm(b4, helios_ir.Op.LoadRaw, helios_ir.Rep.Word64, 0, [b.addr][..])
    _ = try g.SetReturn(b4, b.p)
    Assert(SsaIs(try CheckAddrSafepoints(&g, &arena), SsaRow.AddrSafepoint, far))
}

test "L5-03 verify: J30, a detached node of an effectful op and a Param outside the entry are rejected" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    b := try SsaBuildBase(mut g)
    // A detached load would float above the guard it needs; a detached store would never run.
    try g.Unlink(b.load)
    Assert(SsaIs(CheckPurity(&g), SsaRow.Purity, b.load))
    try g.Place(b.load, 3)
    Assert(CheckPurity(&g).IsNone())
    // A detached parameter, and one in another block: neither has its entry value there.
    try g.Unlink(b.p)
    Assert(SsaIs(CheckPurity(&g), SsaRow.Purity, b.p))
    try g.PlaceBefore(b.p, b.x)
    q := try g.AddImm(1, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    Assert(SsaIs(CheckPurity(&g), SsaRow.Purity, q))
    try g.Remove(q)
    // A detached recipe computes nothing and is fine; so is the base graph again.
    _ = try g.AddImm(helios_ir.NoBlock, helios_ir.Op.RematObject, helios_ir.Rep.Tagged, 3, [b.p][..])
    Assert(try SsaClean(&g, &arena))
}

test "HI1 SSA J30: a Refine stays placed and effect-free, and Param carries no payload" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    b := try SsaBuildBase(mut g)
    r := try g.InsertBefore(b.load, helios_ir.Op.Refine, helios_ir.Rep.Int32, [b.x, b.x][..])
    try g.SetImm(r, u64(u8(helios_ir.CmpCode.Le)))
    Assert(CheckPurity(&g).IsNone())
    try g.Unlink(r)
    Assert(SsaIs(CheckPurity(&g), SsaRow.Purity, r))
    try g.PlaceBefore(r, b.load)
    try g.SetLocs(r, helios_ir.LocSet.Unknown())
    Assert(SsaIs(CheckPurity(&g), SsaRow.Purity, r))
    try g.SetLocs(r, helios_ir.LocSet.Empty())
    try g.SetFlags(b.p, helios_ir.CallMayCollect)
    Assert(SsaIs(CheckPurity(&g), SsaRow.Purity, b.p))
}

test "L5-03 verify: a node that can leave the code carries its exit's frame state (CT9, CT4.7)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    b := try SsaBuildBase(mut g)
    // A guard with no frame state could not be encoded as an exit.
    try g.SetFrameState(b.guard, helios_ir.NoFrameState)
    Assert(SsaIs(CheckEffects(&g), SsaRow.Effects, b.guard))
    try g.SetFrameState(b.guard, b.fs)
    // A poll always has one (its back-edge exit, CT11.2); a call that only collects needs none; one that may throw does.
    poll := try g.InsertBefore(b.load, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
    Assert(SsaIs(CheckEffects(&g), SsaRow.Effects, poll))
    try g.Remove(poll)
    call := try g.InsertBefore(b.load, helios_ir.Op.CallRuntime, helios_ir.Rep.Tagged, [b.p][..])
    try g.SetFlags(call, helios_ir.CallMayCollect)
    Assert(CheckEffects(&g).IsNone())
    try g.SetFlags(call, helios_ir.CallMayCollect | helios_ir.CallMayRunScript)
    Assert(SsaIs(CheckEffects(&g), SsaRow.Effects, call))
    // Its lazy exit's frame state, the destination register pending (CT4.7): register 1, value `FsThis + 1`.
    lazy := try g.InternFrameState(0, 3, helios_ir.NoFrameState, 1, [b.p, b.p, b.p, b.p, helios_ir.NoNode][..])
    try g.SetFrameState(call, lazy)
    Assert(CheckEffects(&g).IsNone())
    // The lazy exit's frame state names no value for the pending register (the result goes there).
    stale := try g.InternFrameState(0, 3, helios_ir.NoFrameState, 1, [b.p, b.p, b.p, b.p, b.x][..])
    try g.SetFrameState(call, stale)
    Assert(SsaIs(CheckEffects(&g), SsaRow.Effects, call))
    // A pending register past the frame's registers, or `this` (a header cell), names no register a call writes.
    for bad in [u32(2), u32(9), u32(0)] {
        far := try g.InternFrameState(0, 3, helios_ir.NoFrameState, bad, [b.p, b.p, b.p, b.p, helios_ir.NoNode][..])
        try g.SetFrameState(call, far)
        Assert(SsaIs(CheckEffects(&g), SsaRow.Effects, call))
    }
    try g.SetFrameState(call, lazy)
    // Without a frame state a may-throw call, and an Exit, fail too.
    try g.SetFrameState(call, helios_ir.NoFrameState)
    try g.SetFlags(call, helios_ir.CallMayThrow)
    Assert(SsaIs(CheckEffects(&g), SsaRow.Effects, call))
    try g.Remove(call)
    b5 := try g.AddBlock()
    x := try g.SetExit(b5, helios_ir.CheckKind.Unreached, helios_ir.NoFrameState)
    Assert(SsaIs(CheckEffects(&g), SsaRow.Effects, x))
}

// The nodes of a call's exceptional edge as graph building makes it: b0's call and its sentinel test,
// b1's TERM test, b2 the call's continuation, b3 and b4 the sentinels' returns.
struct SsaCallEdge {
    p: helios_ir.NodeId
    call: helios_ir.NodeId
    sentinel: helios_ir.NodeId
    term: helios_ir.NodeId
}

SsaBuildCallEdge(g: mut helios_ir.Graph): layout.CompileError!SsaCallEdge {
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    b3 := try g.AddBlock()
    b4 := try g.AddBlock()
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    fs := try g.InternFrameState(0, 6, helios_ir.NoFrameState, 1, [p, p, p, p, helios_ir.NoNode][..])
    call := try g.AddImm(b0, helios_ir.Op.CallRuntime, helios_ir.Rep.Tagged, 3, [p][..])
    try g.SetFrameState(call, fs)
    s := try g.AddImm(b0, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Sentinel)), [call][..])
    _ = try g.SetBranch(b0, s, b1, b2)
    t := try g.AddImm(b1, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Term)), [call][..])
    _ = try g.SetBranch(b1, t, b3, b4)
    _ = try g.SetReturn(b2, call)
    _ = try g.SetReturnSentinel(b3, helios_ir.SentinelTerm)
    _ = try g.SetReturnSentinel(b4, helios_ir.SentinelExc)
    return SsaCallEdge(p: p, call: call, sentinel: s, term: t)
}

test "L5-03 verify: a may-throw call is tested for its sentinel before any effect, TERM first (5.3 step 5)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    e := try SsaBuildCallEdge(mut g)
    Assert(try SsaClean(&g, &arena))
    // A store between the call and its test would run on a sentinel result.
    obj := try g.InsertBefore(e.sentinel, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [e.p][..])
    st := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.StoreField, helios_ir.Rep.None, 8, [obj, e.call][..])
    try g.PlaceBefore(st, e.sentinel)
    Assert(SsaIs(CheckCallEdges(&g), SsaRow.CallEdge, st))
    try g.Remove(st)
    Assert(CheckCallEdges(&g).IsNone())
    // The block's branch tests TERM instead of the sentinel.
    try g.SetImm(e.sentinel, u64(u8(helios_ir.TagKind.Term)))
    Assert(SsaIs(CheckCallEdges(&g), SsaRow.CallEdge, e.call))
    try g.SetImm(e.sentinel, u64(u8(helios_ir.TagKind.Sentinel)))
    // The out-of-line block tests EXC (the sentinel) before TERM, or runs a store before its TERM test.
    try g.SetImm(e.term, u64(u8(helios_ir.TagKind.Sentinel)))
    Assert(SsaIs(CheckCallEdges(&g), SsaRow.CallEdge, e.call))
    try g.SetImm(e.term, u64(u8(helios_ir.TagKind.Term)))
    st2 := try g.InsertBefore(e.term, helios_ir.Op.StoreGlobal, helios_ir.Rep.None, [e.call][..])
    Assert(SsaIs(CheckCallEdges(&g), SsaRow.CallEdge, st2))
    try g.Remove(st2)
    // Without CallMayThrow no test is required.
    try g.SetFlags(e.call, helios_ir.CallMayCollect | helios_ir.CallMayRunScript)
    try g.SetImm(e.sentinel, u64(u8(helios_ir.TagKind.Int32)))
    Assert(CheckCallEdges(&g).IsNone())
}

test "L5-03 verify: the call-edge row sees through detached tests, jump-only blocks, exit phis and copies" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    e := try SsaBuildCallEdge(mut g)
    // O2's skeleton split detaches both tests (pure).
    try g.Unlink(e.sentinel)
    try g.Unlink(e.term)
    Assert(try SsaClean(&g, &arena))
    // A loop's dedicated exit block on the edge, with an exit phi of the call that the TERM test reads.
    m := try g.SplitEdge(0, 0)
    xphi := try g.AddPhi(m, helios_ir.Rep.Tagged)
    try g.SetInput(xphi, 0, e.call)
    try g.SetInput(e.term, 0, xphi)
    Assert(try SsaClean(&g, &arena))
    // A copy of the phi.
    cp := try g.Add(m, helios_ir.Op.Copy, helios_ir.Rep.Tagged, [xphi][..])
    try g.SetInput(e.term, 0, cp)
    Assert(try SsaClean(&g, &arena))
    // A value that is not the call's is no test of it.
    try g.SetInput(e.term, 0, e.p)
    Assert(SsaIs(CheckCallEdges(&g), SsaRow.CallEdge, e.call))
}

test "L5-03 verify: J26, an Addr passed to a call that may collect is live into the safepoint" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    b := try SsaBuildBase(mut g)
    call := try g.InsertBefore(b.load, helios_ir.Op.CallRuntime, helios_ir.Rep.Tagged, [b.addr][..])
    try g.SetFlags(call, helios_ir.CallMayThrow)
    // A shim call that cannot collect may take the address.
    Assert((try CheckAddrSafepoints(&g, &arena)).IsNone())
    // One that may collect cannot: the collection may move the object under it.
    try g.SetFlags(call, helios_ir.CallMayCollect)
    Assert(SsaIs(try CheckAddrSafepoints(&g, &arena), SsaRow.AddrSafepoint, call))
}

test "L5-03 verify: the entry block is live and has no predecessor" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    _ = try SsaBuildBase(mut g)
    // An edge into the entry (from a block nothing reaches): the entry's phis would have no entry value.
    back := try g.AddBlock()
    _ = try g.SetJump(back, helios_ir.EntryBlock)
    Assert(SsaIs(CheckTerminators(&g), SsaRow.Terminator, helios_ir.NoNode))
    Assert(CheckTerminators(&g).Must().block == helios_ir.EntryBlock)
    _ = try g.SetReturnSentinel(back, helios_ir.SentinelExc)
    Assert(CheckTerminators(&g).IsNone())
    // A removed entry.
    try g.RemoveBlock(helios_ir.EntryBlock)
    Assert(SsaIs(CheckTerminators(&g), SsaRow.Terminator, helios_ir.NoNode))
    Assert((try FirstFinding(&g, &arena)).IsSome())
}
