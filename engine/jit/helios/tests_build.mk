// Why: Bytecode-to-IR graph building must build loop phis, cold Unreached exits, try/catch exceptional edges, handler liveness, and error checks without panicking.
// What: Ten unit tests (with BldCells and BldProfiles fixtures) covering loops, cold branches, Loop-slot heuristics, try/catch/TERM edges, stepped equivalence, and malformed-bytecode refusal.
// How: Constructs bytecode and profile fixtures, drives BuildPass unstepped and with budget=1, and checks IR block counts, phis, handlers, and CompileError rejection.

import helios_ir
import layout
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem

// A fake of the validity cells: the realm cell `held` holds (`BuildNoCell` for none).
struct BldCells {
    held: u32
}

impl ValidityCells for BldCells {
    Holds(&self, cell: Assumption): bool {
        return !cell.cluster && cell.cell == self.held
    }
}

// `n` profiles, each having seen int32s (`ran`) or nothing.
BldProfiles(a: &Arena, n: int, ran: bool): layout.CompileError!mut []SiteProfile from a {
    var p := a.Slice[SiteProfile](n) else { fail layout.CompileError.Internal() }
    for i in 0..n {
        p[i] = BuildEmptyProfile()
        if ran {
            p[i].types = sem.FbInt32
        }
    }
    return p
}

// Builds `rec` as the outermost function with hook `hook`, profiles `profs` and the realm cell `held` holding
// (`BuildNoCell` for none), in steps of `budget`, into the empty `g`; returns the pass.
BldBuildBy[L: BuildLowering + Plain](a: &Arena, rec: &lumen.CodeRecord, profs: []SiteProfile, hook: L, held: u32, g: mut helios_ir.Graph, budget: int): layout.CompileError!BuildPass[L, BldCells] from a, rec, profs, hook {
    var b := Builder.New(a, CompileInput(rec: rec, profiles: profs), BuildFrame.Outer())
    try b.EnterDefault(g)
    var p := BuildPass.New(a, b, hook, BldCells(held: held), 0)
    _ = try RunStepped(mut p, g, budget)
    return p
}

// `BldBuildBy` with the stub hook and no held cell.
BldBuild(a: &Arena, rec: &lumen.CodeRecord, profs: []SiteProfile, g: mut helios_ir.Graph, budget: int): layout.CompileError!BuildPass[BuildGeneric, BldCells] from a, rec, profs {
    return try BldBuildBy(a, rec, profs, BuildGeneric(unused: 0), BuildNoCell, g, budget)
}

// The live `CallGeneric` node of Spectrum op `op`, or `NoNode` (the first; tests make one each).
BldCallOf(g: &helios_ir.Graph, op: ops.Op): helios_ir.NodeId {
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(g, n) && g.Op(n) == helios_ir.Op.CallGeneric && g.NodeAt(n).imm == u64(ops.OpCode(op)) {
            return n
        }
    }
    return helios_ir.NoNode
}

// The number of live nodes of op `op`.
BldCount(g: &helios_ir.Graph, op: helios_ir.Op): int {
    var c := 0
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(g, n) && g.Op(n) == op {
            c += 1
        }
    }
    return c
}

// The first live node of op `op`, or `NoNode`.
BldFirst(g: &helios_ir.Graph, op: helios_ir.Op): helios_ir.NodeId {
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(g, n) && g.Op(n) == op {
            return n
        }
    }
    return helios_ir.NoNode
}

/// A counting loop, A = 1, registers r2 to r4 (`i` in r2):
/// `LdInt r2, 0; L: Lt r3, r2, r1; JmpFalse r3, X; AddImm r2, r2, 1; Loop L; X: Return r2`.
/// Returns the header's and the exit's bytecode offsets.
BldEmitLoop(cb: mut lumen.CodeBuilder): lumen.LumenError![2]u32 {
    cb.SetRegisters(3, 3)
    s0 := try cb.AllocSlot(sem.SlotKind.Compare)
    s1 := try cb.AllocSlot(sem.SlotKind.Arith)
    s2 := try cb.AllocSlot(sem.SlotKind.Loop)
    head := try cb.NewLabel()
    out := try cb.NewLabel()
    _ = try cb.Emit(ops.Op.LdInt, [lumen.OpReg(2), lumen.OpImm(0)][..])
    try cb.BindLabel(head)
    _ = try cb.Emit(ops.Op.Lt, [lumen.OpReg(3), lumen.OpReg(2), lumen.OpReg(1), lumen.OpSlot(s0)][..])
    _ = try cb.EmitCondJump(ops.Op.JmpFalse, 3, out)
    _ = try cb.Emit(ops.Op.AddImm, [lumen.OpReg(2), lumen.OpReg(2), lumen.OpImm(1), lumen.OpSlot(s1)][..])
    _ = try cb.EmitLoop(head, s2)
    try cb.BindLabel(out)
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
    // Every instruction is narrow: LdInt 3 bytes, Lt 5, JmpFalse 3, AddImm 5, Loop 3.
    return [3, 19]
}

test "L5-04 graph building: a loop header's phi is filled from its back-edge, trivial phis go, the poll has the header's state" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    pcs := try BldEmitLoop(mut cb)
    rec := try cb.Build()
    profs := try BldProfiles(&arena, 3, true)
    var g := helios_ir.Graph.New(&arena)
    p := try BldBuild(&arena, &rec, profs[..], mut g, DefaultStepBudget)
    b := p.Builder()
    // r1 (the argument) is the same on both edges: its header phi was trivial and is gone; r2's stays.
    Assert(BldCount(&g, helios_ir.Op.Phi) == 1)
    phi := BldFirst(&g, helios_ir.Op.Phi)
    header := b.bc_ir[int(b.Cfg().BlockOf(pcs[0]))]
    Assert(g.NodeAt(phi).block == header && g.InputCount(phi) == 2)
    ld := BldCallOf(&g, ops.Op.LdInt)
    add := BldCallOf(&g, ops.Op.AddImm)
    Assert(ld != helios_ir.NoNode && add != helios_ir.NoNode)
    Assert(g.Input(phi, 0) == ld && g.Input(phi, 1) == add)
    // The add reads the phi; the return returns it.
    Assert(g.Input(add, 0) == phi)
    ret := BldFirst(&g, helios_ir.Op.Return)
    Assert(g.Input(ret, 0) == phi)
    // The back-edge poll resumes at the header with the loop's values: i from the add, the argument as it came.
    poll := BldFirst(&g, helios_ir.Op.Poll)
    fs := g.NodeAt(poll).frame_state
    st := g.FrameStateAt(fs)
    Assert(st.offset == pcs[0] && st.pending == helios_ir.NoReg)
    Assert(g.NodeAt(poll).locs.bits == helios_ir.LocSet.Unknown().bits)
    Assert(g.FrameStateValue(fs, BuildFsSlot(2)) == add)
    Assert(g.Op(g.FrameStateValue(fs, BuildFsSlot(1))) == helios_ir.Op.Param)
    // r3 is dead at the header: the state names no node for it.
    Assert(g.FrameStateValue(fs, BuildFsSlot(3)) == helios_ir.NoNode)
    // The add's lazy state resumes at the Loop with its result pending for r2.
    ast := g.FrameStateAt(g.NodeAt(add).frame_state)
    Assert(ast.pending == 2 && ast.offset == 16)
}

/// A function whose taken branch's block never ran, A = 1, registers r2, r3:
/// `Lt r2, r1, r1; JmpTrue r2, L; AddImm r3, r1, 1; Jmp M; L: Return r1; M: Return r3`. Returns the offsets of the
/// AddImm and of M.
BldEmitCold(cb: mut lumen.CodeBuilder): lumen.LumenError![2]u32 {
    cb.SetRegisters(2, 2)
    s0 := try cb.AllocSlot(sem.SlotKind.Compare)
    s1 := try cb.AllocSlot(sem.SlotKind.Arith)
    l := try cb.NewLabel()
    m := try cb.NewLabel()
    _ = try cb.Emit(ops.Op.Lt, [lumen.OpReg(2), lumen.OpReg(1), lumen.OpReg(1), lumen.OpSlot(s0)][..])
    _ = try cb.EmitCondJump(ops.Op.JmpTrue, 2, l)
    _ = try cb.Emit(ops.Op.AddImm, [lumen.OpReg(3), lumen.OpReg(1), lumen.OpImm(1), lumen.OpSlot(s1)][..])
    _ = try cb.EmitJump(m)
    try cb.BindLabel(l)
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(1)][..])
    try cb.BindLabel(m)
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(3)][..])
    // Lt 5 bytes, JmpTrue 3, AddImm 5, Jmp 2, Return 2.
    return [8, 17]
}

test "L5-04 graph building: a block whose sites never ran is an Unreached exit, unless the ledger holds Unreached" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    pcs := try BldEmitCold(mut cb)
    rec := try cb.Build()
    // Slot 0 ran; slot 1 (the add) never did.
    var profs := try BldProfiles(&arena, 2, true)
    profs[1] = BuildEmptyProfile()
    var g := helios_ir.Graph.New(&arena)
    p := try BldBuild(&arena, &rec, profs[..], mut g, DefaultStepBudget)
    b := p.Builder()
    x := BldFirst(&g, helios_ir.Op.Exit)
    Assert(x != helios_ir.NoNode && g.NodeAt(x).check == helios_ir.CheckKind.Unreached)
    site := g.SiteOf(x)
    Assert(site.code == 0 && site.offset == pcs[0])
    Assert(g.FrameStateAt(g.NodeAt(x).frame_state).offset == pcs[0])
    // The add was not lowered, and M, which only the cold block reaches, has no graph block.
    Assert(BldCallOf(&g, ops.Op.AddImm) == helios_ir.NoNode)
    Assert(b.bc_ir[int(b.Cfg().BlockOf(pcs[1]))] == helios_ir.NoBlock)
    Assert(BldCount(&g, helios_ir.Op.Return) == 1)
    // With Unreached in the add's ledger the block is compiled generically.
    profs[1].ledger = BuildLedgerBit(helios_ir.CheckKind.Unreached)
    var g2 := helios_ir.Graph.New(&arena)
    _ = try BldBuild(&arena, &rec, profs[..], mut g2, DefaultStepBudget)
    Assert(BldFirst(&g2, helios_ir.Op.Exit) == helios_ir.NoNode)
    Assert(BldCallOf(&g2, ops.Op.AddImm) != helios_ir.NoNode)
    Assert(BldCount(&g2, helios_ir.Op.Return) == 2)
}

/// A loop whose latch block is its `Loop` alone, so the latch's one site is the `Loop` slot, A = 1, registers r2, r3:
/// `LdInt r2, 0; H: Lt r3, r2, r1; JmpTrue r3, T; Return r2; T: Loop H`. Returns T's offset.
BldEmitLatch(cb: mut lumen.CodeBuilder): lumen.LumenError!u32 {
    cb.SetRegisters(2, 2)
    s0 := try cb.AllocSlot(sem.SlotKind.Compare)
    s1 := try cb.AllocSlot(sem.SlotKind.Loop)
    head := try cb.NewLabel()
    latch := try cb.NewLabel()
    _ = try cb.Emit(ops.Op.LdInt, [lumen.OpReg(2), lumen.OpImm(0)][..])
    try cb.BindLabel(head)
    _ = try cb.Emit(ops.Op.Lt, [lumen.OpReg(3), lumen.OpReg(2), lumen.OpReg(1), lumen.OpSlot(s0)][..])
    _ = try cb.EmitCondJump(ops.Op.JmpTrue, 3, latch)
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
    try cb.BindLabel(latch)
    _ = try cb.EmitLoop(head, s1)
    // LdInt 3 bytes, Lt 5, JmpTrue 3, Return 2.
    return 13
}

test "L5-04 graph building: a Loop slot is no evidence a block never ran, so a hot latch is built, not an Unreached exit" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    latch := try BldEmitLatch(mut cb)
    rec := try cb.Build()
    // The compare ran; the Loop slot alone shows nothing.
    var profs := try BldProfiles(&arena, 2, true)
    profs[1] = BuildEmptyProfile()
    var g := helios_ir.Graph.New(&arena)
    p := try BldBuild(&arena, &rec, profs[..], mut g, DefaultStepBudget)
    Assert(BldFirst(&g, helios_ir.Op.Exit) == helios_ir.NoNode && BldCount(&g, helios_ir.Op.Poll) == 1)
    // Its ledger word is still read and recorded (J23).
    led := p.Builder().Ledger()
    Assert(led.Len() == 2 && led[1].offset == latch)
}

/// A `try` around a constant and two calls whose handler reads r2, A = 1, registers r2, r3:
/// `[try: LdInt r2, 1; AddImm r2, r2, 5; AddImm r2, r2, 7] Return r2; H: Return r2`. Returns the handler's offset.
BldEmitTry(cb: mut lumen.CodeBuilder): lumen.LumenError!u32 {
    cb.SetRegisters(2, 2)
    s0 := try cb.AllocSlot(sem.SlotKind.Arith)
    s1 := try cb.AllocSlot(sem.SlotKind.Arith)
    t0 := try cb.NewLabel()
    t1 := try cb.NewLabel()
    h := try cb.NewLabel()
    try cb.AddHandler(t0, t1, h, lumen.HandlerKind.Catch)
    try cb.BindLabel(t0)
    _ = try cb.Emit(ops.Op.LdInt, [lumen.OpReg(2), lumen.OpImm(1)][..])
    _ = try cb.Emit(ops.Op.AddImm, [lumen.OpReg(2), lumen.OpReg(2), lumen.OpImm(5), lumen.OpSlot(s0)][..])
    _ = try cb.Emit(ops.Op.AddImm, [lumen.OpReg(2), lumen.OpReg(2), lumen.OpImm(7), lumen.OpSlot(s1)][..])
    try cb.BindLabel(t1)
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
    try cb.BindLabel(h)
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
    // LdInt 3 bytes, AddImm 5, AddImm 5, Return 2.
    return 15
}

test "L5-04 graph building: a may-throw call in a try gets its exceptional edge, TERM tested first and sent to ReturnSentinel" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    hpc := try BldEmitTry(mut cb)
    rec := try cb.Build()
    profs := try BldProfiles(&arena, 2, true)
    var g := helios_ir.Graph.New(&arena)
    p := try BldBuild(&arena, &rec, profs[..], mut g, DefaultStepBudget)
    b := p.Builder()
    hb := b.bc_ir[int(b.Cfg().BlockOf(hpc))]
    Assert(b.HandlerBlocks().Len() == 1 && b.HandlerBlocks()[0] == hb)
    // One exceptional edge per call that can throw (the constant cannot), each from an out-of-line block that tests
    // TERM first.
    preds := g.Preds(hb)
    Assert(preds.Len() == 2)
    for pb in preds {
        t := g.Terminator(pb)
        Assert(g.Op(t) == helios_ir.Op.Branch && g.Succs(pb)[1] == hb)
        c := g.Input(t, 0)
        Assert(g.Op(c) == helios_ir.Op.TagTest && g.NodeAt(c).imm == u64(u8(helios_ir.TagKind.Term)))
        term := g.Succs(pb)[0]
        tt := g.Terminator(term)
        Assert(g.Op(tt) == helios_ir.Op.ReturnSentinel && g.NodeAt(tt).imm == helios_ir.SentinelTerm)
    }
    ld := BldCallOf(&g, ops.Op.LdInt)
    Assert((g.NodeAt(ld).flags & helios_ir.CallMayThrow) == 0)
    // The handler's r2 is the constant on the first add's edge and the first add's result on the second's.
    Assert(BldCount(&g, helios_ir.Op.Phi) == 1)
    phi := g.FirstPhi(hb)
    Assert(phi != helios_ir.NoNode && g.Input(phi, 0) == ld && g.Input(phi, 1) == BldCallOf(&g, ops.Op.AddImm))
    Assert(g.Input(g.Terminator(hb), 0) == phi)
}

// True when register `r` is live before the instruction at `pc` of `p`'s record.
BldLiveAt(p: &BuildPass[BuildGeneric, BldCells], rec: &lumen.CodeRecord, pc: u32, r: int): layout.CompileError!bool {
    var out: [1]u64 = [0]
    try p.Builder().Cfg().LiveBefore(rec, pc, mut out[..])
    return (out[0] >> Trunc[u64](r)) & 1 != 0
}

test "L5-04 graph building: a handler's registers are live at its try's throwing instructions only" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    // `[try: AddImm r2, r1, 1; LdInt r3, 4; AddImm r2, r2, 1] Return r2; H: Return r3`, A = 1, registers r2, r3.
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    cb.SetRegisters(2, 2)
    s0 := try cb.AllocSlot(sem.SlotKind.Arith)
    s1 := try cb.AllocSlot(sem.SlotKind.Arith)
    t0 := try cb.NewLabel()
    t1 := try cb.NewLabel()
    h := try cb.NewLabel()
    try cb.AddHandler(t0, t1, h, lumen.HandlerKind.Catch)
    try cb.BindLabel(t0)
    _ = try cb.Emit(ops.Op.AddImm, [lumen.OpReg(2), lumen.OpReg(1), lumen.OpImm(1), lumen.OpSlot(s0)][..])
    _ = try cb.Emit(ops.Op.LdInt, [lumen.OpReg(3), lumen.OpImm(4)][..])
    _ = try cb.Emit(ops.Op.AddImm, [lumen.OpReg(2), lumen.OpReg(2), lumen.OpImm(1), lumen.OpSlot(s1)][..])
    try cb.BindLabel(t1)
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
    try cb.BindLabel(h)
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(3)][..])
    rec := try cb.Build()
    profs := try BldProfiles(&arena, 2, true)
    var g := helios_ir.Graph.New(&arena)
    p := try BldBuild(&arena, &rec, profs[..], mut g, DefaultStepBudget)
    // r3 is live where the try may throw with its old value (the first add, at 0) and its new one (the second add,
    // at 8), and not before the constant that overwrites it (at 5), which cannot throw.
    Assert(try BldLiveAt(&p, &rec, 0, 3))
    Assert(!try BldLiveAt(&p, &rec, 5, 3))
    Assert(try BldLiveAt(&p, &rec, 8, 3))
    // `[try: LdInt r3, 4; AddImm r2, r3, 1] Return r2; H: Return r3`: the first throwing instruction comes after the
    // write of r3, so r3 is live before the add but not into the try's block, in the sweeps' live-in as in the table.
    var cb3 := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    cb3.SetRegisters(2, 2)
    v0 := try cb3.NewLabel()
    v1 := try cb3.NewLabel()
    vh := try cb3.NewLabel()
    sv := try cb3.AllocSlot(sem.SlotKind.Arith)
    try cb3.AddHandler(v0, v1, vh, lumen.HandlerKind.Catch)
    try cb3.BindLabel(v0)
    _ = try cb3.Emit(ops.Op.LdInt, [lumen.OpReg(3), lumen.OpImm(4)][..])
    _ = try cb3.Emit(ops.Op.AddImm, [lumen.OpReg(2), lumen.OpReg(3), lumen.OpImm(1), lumen.OpSlot(sv)][..])
    try cb3.BindLabel(v1)
    _ = try cb3.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
    try cb3.BindLabel(vh)
    _ = try cb3.Emit(ops.Op.Return, [lumen.OpReg(3)][..])
    late := try cb3.Build()
    var g3 := helios_ir.Graph.New(&arena)
    p3 := try BldBuild(&arena, &late, profs[..], mut g3, DefaultStepBudget)
    Assert(try BldLiveAt(&p3, &late, 3, 3))
    Assert(!try BldLiveAt(&p3, &late, 0, 3) && (p3.Builder().Cfg().LiveIn(0)[0] >> 3) & 1 == 0)
    Assert(BldLiveAgrees(p3.Builder().Cfg()) && p3.Builder().HandlerBlocks().Len() == 1)
    // `[try: LdInt r2, 1] Return r2; H: Return r3`: nothing in the try throws, so its handler keeps r3 alive nowhere
    // and gets no edge.
    var cb2 := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    cb2.SetRegisters(2, 2)
    u0 := try cb2.NewLabel()
    u1 := try cb2.NewLabel()
    uh := try cb2.NewLabel()
    try cb2.AddHandler(u0, u1, uh, lumen.HandlerKind.Catch)
    try cb2.BindLabel(u0)
    _ = try cb2.Emit(ops.Op.LdInt, [lumen.OpReg(2), lumen.OpImm(1)][..])
    try cb2.BindLabel(u1)
    _ = try cb2.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
    try cb2.BindLabel(uh)
    _ = try cb2.Emit(ops.Op.Return, [lumen.OpReg(3)][..])
    quiet := try cb2.Build()
    var g2 := helios_ir.Graph.New(&arena)
    p2 := try BldBuild(&arena, &quiet, profs[0..0], mut g2, DefaultStepBudget)
    Assert(!try BldLiveAt(&p2, &quiet, 0, 3) && (p2.Builder().Cfg().LiveIn(0)[0] >> 3) & 1 == 0)
    Assert(p2.Builder().HandlerBlocks().Len() == 0)
}

test "L5-04 graph building: stepped with budget 1 equals unstepped" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    _ = try BldEmitLoop(mut cb)
    rec := try cb.Build()
    profs := try BldProfiles(&arena, 3, true)
    var g1 := helios_ir.Graph.New(&arena)
    var g2 := helios_ir.Graph.New(&arena)
    var b1 := Builder.New(&arena, CompileInput(rec: &rec, profiles: profs[..]), BuildFrame.Outer())
    try b1.EnterDefault(mut g1)
    var p1 := BuildPass.New(&arena, b1, BuildGeneric(unused: 0), BldCells(held: BuildNoCell), 0)
    steps1 := try RunStepped(mut p1, mut g1, 1)
    var b2 := Builder.New(&arena, CompileInput(rec: &rec, profiles: profs[..]), BuildFrame.Outer())
    try b2.EnterDefault(mut g2)
    var p2 := BuildPass.New(&arena, b2, BuildGeneric(unused: 0), BldCells(held: BuildNoCell), 0)
    steps2 := try RunStepped(mut p2, mut g2, 1 << 30)
    Assert(steps1 > 20 && steps2 == 1)
    Assert(g1.NodeCount() == g2.NodeCount() && g1.BlockCount() == g2.BlockCount())
    for i in 0..g1.NodeCount() {
        n := Trunc[u32](i)
        x := g1.NodeAt(n)
        y := g2.NodeAt(n)
        Assert(x.op == y.op && x.imm == y.imm && x.block == y.block && x.frame_state == y.frame_state)
        Assert(g1.InputCount(n) == g2.InputCount(n))
        for k in 0..g1.InputCount(n) {
            Assert(g1.Input(n, k) == g2.Input(n, k))
        }
    }
    for i in 0..g1.BlockCount() {
        bk := Trunc[u32](i)
        Assert(g1.BlockAt(bk).dead == g2.BlockAt(bk).dead && g1.Succs(bk).Len() == g2.Succs(bk).Len())
    }
}

// True when building `rec` with the stub hook fails (and does not panic, G1).
BldRefused(a: &Arena, rec: &lumen.CodeRecord, profs: []SiteProfile): bool {
    return BldRefusedKind(a, rec, profs).IsSome()
}

// The kind building `rec` with the stub hook fails with, or none when it builds.
BldRefusedKind(a: &Arena, rec: &lumen.CodeRecord, profs: []SiteProfile): ?layout.CompileErrorKind {
    var g := helios_ir.Graph.New(a)
    _ = BldBuild(a, rec, profs, mut g, DefaultStepBudget) else e { return some(e.kind) }
    return none
}

// True when building `rec` fails with `kind`.
BldRefusedAs(a: &Arena, rec: &lumen.CodeRecord, profs: []SiteProfile, kind: layout.CompileErrorKind): bool {
    k := BldRefusedKind(a, rec, profs) else { return false }
    return k == kind
}

test "L5-04 graph building: malformed bytecode is refused with an error, never a panic (G1)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    _ = try BldEmitLoop(mut cb)
    var rec := try cb.Build()
    profs := try BldProfiles(&arena, 3, true)
    Assert(!BldRefused(&arena, &rec, profs[..]))
    // The JmpFalse at 8 jumps into the middle of the AddImm at 11: malformed input is `Internal`.
    rel := rec.code[10]
    rec.code[10] = 4
    Assert(BldRefusedAs(&arena, &rec, profs[..], layout.CompileErrorKind.Internal))
    // A jump past the code.
    rec.code[10] = 120
    Assert(BldRefused(&arena, &rec, profs[..]))
    rec.code[10] = rel
    // A register past the frame.
    rec.code[5] = 9
    Assert(BldRefused(&arena, &rec, profs[..]))
    rec.code[5] = 2
    // Code cut in the middle of its last instruction.
    _ = rec.code.Pop()
    Assert(BldRefusedAs(&arena, &rec, profs[..], layout.CompileErrorKind.Internal))
}

test "HI1 graph building: a call writing this is refused Unsupported, by design, until ruled (Q-HI1-1)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    // `AddImm r0, r1, 1; Return r1`: the stub's generic call would write `this`, a header cell of its lazy state.
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    cb.SetRegisters(1, 1)
    s0 := try cb.AllocSlot(sem.SlotKind.Arith)
    _ = try cb.Emit(ops.Op.AddImm, [lumen.OpReg(0), lumen.OpReg(1), lumen.OpImm(1), lumen.OpSlot(s0)][..])
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(1)][..])
    rec := try cb.Build()
    profs := try BldProfiles(&arena, 1, true)
    Assert(BldRefusedAs(&arena, &rec, profs[..], layout.CompileErrorKind.Unsupported))
    var g := helios_ir.Graph.New(&arena)
    var b := Builder.New(&arena, CompileInput(rec: &rec, profiles: profs[..]), BuildFrame.Outer())
    try b.EnterDefault(mut g)
    // The entry point for explicitly built states (not through Call) must enforce the same rule.
    live: [0]u64 = []
    match b.StateAt(mut g, 0, live[..], 0) {
        ok(_) { Assert(false) }
        err(e) { Assert(e.kind == layout.CompileErrorKind.Unsupported) }
    }
}

/// A conditional jump back to its own block, which only `Loop` may do (LV13), A = 1, register r2:
/// `L: AddImm r2, r2, 1; JmpTrue r2, L; Return r2`.
BldEmitBackJump(cb: mut lumen.CodeBuilder): lumen.LumenError!void {
    cb.SetRegisters(1, 1)
    s0 := try cb.AllocSlot(sem.SlotKind.Arith)
    l := try cb.NewLabel()
    try cb.BindLabel(l)
    _ = try cb.Emit(ops.Op.AddImm, [lumen.OpReg(2), lumen.OpReg(2), lumen.OpImm(1), lumen.OpSlot(s0)][..])
    _ = try cb.EmitCondJump(ops.Op.JmpTrue, 2, l)
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
}

/// A jump into a handler ahead of the rest of its `try`, so the reverse post-order builds the handler before a block
/// that throws to it (a retreating exceptional edge), A = 1, registers r2, r3:
/// `[try: Jmp H; L: AddImm r2, r2, 1; Jmp X] H: AddImm r3, r2, 2; Loop L; X: Return r2`.
BldEmitEarlyHandler(cb: mut lumen.CodeBuilder): lumen.LumenError!void {
    cb.SetRegisters(2, 2)
    s0 := try cb.AllocSlot(sem.SlotKind.Arith)
    s1 := try cb.AllocSlot(sem.SlotKind.Arith)
    s2 := try cb.AllocSlot(sem.SlotKind.Loop)
    t0 := try cb.NewLabel()
    t1 := try cb.NewLabel()
    h := try cb.NewLabel()
    l := try cb.NewLabel()
    x := try cb.NewLabel()
    try cb.AddHandler(t0, t1, h, lumen.HandlerKind.Catch)
    try cb.BindLabel(t0)
    _ = try cb.EmitJump(h)
    try cb.BindLabel(l)
    _ = try cb.Emit(ops.Op.AddImm, [lumen.OpReg(2), lumen.OpReg(2), lumen.OpImm(1), lumen.OpSlot(s0)][..])
    _ = try cb.EmitJump(x)
    try cb.BindLabel(t1)
    try cb.BindLabel(h)
    _ = try cb.Emit(ops.Op.AddImm, [lumen.OpReg(3), lumen.OpReg(2), lumen.OpImm(2), lumen.OpSlot(s1)][..])
    _ = try cb.EmitLoop(l, s2)
    try cb.BindLabel(x)
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
}

test "L5-04 graph building: an edge into a block already built is refused, not a phi its code never reads (G1)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    profs := try BldProfiles(&arena, 3, true)
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    try BldEmitBackJump(mut cb)
    back := try cb.Build()
    Assert(BldRefused(&arena, &back, profs[..]))
    var cb2 := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    try BldEmitEarlyHandler(mut cb2)
    early := try cb2.Build()
    Assert(BldRefused(&arena, &early, profs[..]))
}

test "O01 graph building: SwitchCompletion ends its block and is refused Unsupported via OpSpecs.is_switch" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    cb.SetRegisters(2, 2)
    target := try cb.NewLabel()
    cases: [1]lumen.PendingSwitchCase = [lumen.PendingSwitchCase(is_str: false, int_key: 1, str_atom: 0, target_label: target)]
    k := try cb.EmitSwitchTable(target, cases[..])
    _ = try cb.Emit(ops.Op.LdInt, [lumen.OpReg(2), lumen.OpImm(0)][..])
    _ = try cb.Emit(ops.Op.SwitchCompletion, [lumen.OpReg(2), lumen.OpReg(1), lumen.OpConst(k)][..])
    try cb.BindLabel(target)
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(1)][..])
    rec := try cb.Build()
    var empty: [0]SiteProfile = []
    Assert(BldRefusedAs(&arena, &rec, empty[..], layout.CompileErrorKind.Unsupported))
}
