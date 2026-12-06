// Why: graph-building verifier rows must accept valid bytecode graphs and catch each seeded violation.
//
// What: 7 unit tests covering CT4.1 frame states, CT11.3 TERM paths, J23 ledger checks, and J24 eager checks.
//
// How: builds Helios IR from hand-crafted bytecode, runs SSA and building rows, and mutates frame states,
// handler edges, ledger bits, and intervening effects to verify each finding fires.

import helios
import helios_ir
import layout
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem

// Validity cells that hold none.
struct BldNoCells {
    unused: u8
}

impl helios.ValidityCells for BldNoCells {
    Holds(&self, cell: helios.Assumption): bool {
        return false
    }
}

// A test hook over the stub: an `AddImm` first speculates its operand is an int32; with `call_first` it makes a
// may-throw call before that, in the same bytecode (J24's violation).
struct BldGuardHook {
    call_first: bool
}

impl helios.BuildLowering for BldGuardHook {
    Lower[V: helios.ValidityCells](mut self, b: mut helios.Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr): layout.CompileError!helios_ir.NodeId {
        if ins.op == ops.Op.AddImm {
            v := try b.Reg(int(ins.operands[1].val))
            if self.call_first {
                _ = try b.Call(g, helios_ir.Op.CallGeneric, 0, [v][..], helios_ir.CallAll, helios_ir.NoReg)
            }
            s := helios.SpecGuard(helios_ir.CheckKind.Int32, helios_ir.Op.CheckTag, v, u64(u8(helios_ir.TagKind.Int32)))
            _ = try b.Speculate(g, cells, &s)
        }
        var stub := helios.BuildGeneric(unused: 0)
        return try stub.Lower(b, g, cells, ins)
    }
}

// `n` profiles that saw int32s.
BldRan(a: &Arena, n: int): layout.CompileError!mut []helios.SiteProfile from a {
    var p := a.Slice[helios.SiteProfile](n) else { fail layout.CompileError.Internal() }
    for i in 0..n {
        p[i] = helios.BuildEmptyProfile()
        p[i].types = sem.FbInt32
    }
    return p
}

// Builds `rec` with hook `hook` into `g`.
BldBuildWith(a: &Arena, rec: &lumen.CodeRecord, profs: []helios.SiteProfile, hook: BldGuardHook, g: mut helios_ir.Graph): layout.CompileError!helios.BuildPass[BldGuardHook, BldNoCells] from a, rec, profs {
    var b := helios.Builder.New(a, helios.CompileInput(rec: rec, profiles: profs), helios.BuildFrame.Outer())
    try b.EnterDefault(g)
    var p := helios.BuildPass.New(a, b, hook, BldNoCells(unused: 0), 0)
    _ = try helios.RunStepped(mut p, g, helios.DefaultStepBudget)
    return p
}

/// A loop in a `try` with a guarded add: A = 1, registers r2, r3.
/// `[try: LdInt r2, 0; L: Lt r3, r2, r1; JmpFalse r3, X; AddImm r2, r2, 1; Loop L] X: Return r2; H: Return r2`.
BldEmitLoopTry(cb: mut lumen.CodeBuilder): lumen.LumenError!void {
    cb.SetRegisters(2, 2)
    s0 := try cb.AllocSlot(sem.SlotKind.Compare)
    s1 := try cb.AllocSlot(sem.SlotKind.Arith)
    s2 := try cb.AllocSlot(sem.SlotKind.Loop)
    t0 := try cb.NewLabel()
    t1 := try cb.NewLabel()
    h := try cb.NewLabel()
    head := try cb.NewLabel()
    try cb.AddHandler(t0, t1, h, lumen.HandlerKind.Catch)
    try cb.BindLabel(t0)
    _ = try cb.Emit(ops.Op.LdInt, [lumen.OpReg(2), lumen.OpImm(0)][..])
    try cb.BindLabel(head)
    _ = try cb.Emit(ops.Op.Lt, [lumen.OpReg(3), lumen.OpReg(2), lumen.OpReg(1), lumen.OpSlot(s0)][..])
    _ = try cb.EmitCondJump(ops.Op.JmpFalse, 3, t1)
    _ = try cb.Emit(ops.Op.AddImm, [lumen.OpReg(2), lumen.OpReg(2), lumen.OpImm(1), lumen.OpSlot(s1)][..])
    _ = try cb.EmitLoop(head, s2)
    try cb.BindLabel(t1)
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
    try cb.BindLabel(h)
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
}

// The first live node of op `op`, or `NoNode`.
BldFirstOp(g: &helios_ir.Graph, op: helios_ir.Op): helios_ir.NodeId {
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(g, n) && g.Op(n) == op {
            return n
        }
    }
    return helios_ir.NoNode
}

// True when `f` is a finding of `row`.
BldIs(f: ?BuildFinding, row: BuildRow): bool {
    x := f else { return false }
    return x.row == row
}

test "L5-04/L5-05 rows: a built graph passes the SSA rows and CT4.1, CT11.3, J23, J24" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    try BldEmitLoopTry(mut cb)
    rec := try cb.Build()
    profs := try BldRan(&arena, 3)
    var g := helios_ir.Graph.New(&arena)
    p := try BldBuildWith(&arena, &rec, profs[..], BldGuardHook(call_first: false), mut g)
    b := p.Builder()
    Assert((try FirstFinding(&g, &arena)).IsNone())
    Assert((try CheckBuildFrameStates(&g, b, &arena)).IsNone())
    Assert((try CheckBuildTerm(&g, b.HandlerBlocks(), &arena)).IsNone())
    Assert(CheckBuildLedger(&g, b.Ledger()).IsNone())
    Assert((try CheckBuildEager(&g, b.Marks(), &arena)).IsNone())
    Assert(b.HandlerBlocks().Len() == 1 && BldFirstOp(&g, helios_ir.Op.CheckTag) != helios_ir.NoNode)
}

test "L5-04 CT4.1 row: a frame state missing a live register's node is found" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    try BldEmitLoopTry(mut cb)
    rec := try cb.Build()
    profs := try BldRan(&arena, 3)
    var g := helios_ir.Graph.New(&arena)
    p := try BldBuildWith(&arena, &rec, profs[..], BldGuardHook(call_first: false), mut g)
    // Seed: the back-edge poll's state loses i (r2), live at the loop header.
    poll := BldFirstOp(&g, helios_ir.Op.Poll)
    fs := g.NodeAt(poll).frame_state
    Assert(g.FrameStateValue(fs, helios.BuildFsSlot(2)) != helios_ir.NoNode)
    try g.SetFrameStateValue(fs, helios.BuildFsSlot(2), helios_ir.NoNode)
    f := try CheckBuildFrameStates(&g, p.Builder(), &arena)
    Assert(BldIs(f, BuildRow.FrameStates))
    // Put i back, then seed a value in dead r3. An exit must not reify a stale register.
    value := g.FrameStateValue(fs, helios_ir.FsThis)
    try g.SetFrameStateValue(fs, helios.BuildFsSlot(2), value)
    Assert((try CheckBuildFrameStates(&g, p.Builder(), &arena)).IsNone())
    Assert(g.FrameStateValue(fs, helios.BuildFsSlot(3)) == helios_ir.NoNode)
    try g.SetFrameStateValue(fs, helios.BuildFsSlot(3), value)
    Assert(BldIs(try CheckBuildFrameStates(&g, p.Builder(), &arena), BuildRow.FrameStates))
    // A missing header cell is found too.
    var g2 := helios_ir.Graph.New(&arena)
    p2 := try BldBuildWith(&arena, &rec, profs[..], BldGuardHook(call_first: false), mut g2)
    poll2 := BldFirstOp(&g2, helios_ir.Op.Poll)
    try g2.SetFrameStateValue(g2.NodeAt(poll2).frame_state, helios_ir.FsArgc, helios_ir.NoNode)
    Assert(BldIs(try CheckBuildFrameStates(&g2, p2.Builder(), &arena), BuildRow.FrameStates))
}

// True when a built `Throw` (the stub's generic throw call) passes the SSA rows and CT4.1's, and its call, which has
// no next instruction in its flow, resumes at the throw (`throw_pc`).
BldThrowClean(a: &Arena, rec: &lumen.CodeRecord, throw_pc: u32): layout.CompileError!bool {
    profs := try BldRan(a, 0)
    var g := helios_ir.Graph.New(a)
    p := try BldBuildWith(a, rec, profs[..], BldGuardHook(call_first: false), mut g)
    if !(try FirstFinding(&g, a)).IsNone() || !(try CheckBuildFrameStates(&g, p.Builder(), a)).IsNone() {
        return false
    }
    st := g.FrameStateAt(g.NodeAt(BldFirstOp(&g, helios_ir.Op.CallGeneric)).frame_state)
    return st.offset == throw_pc && st.pending == helios_ir.NoReg
}

test "L5-04 CT4.1 row: a throw's call resumes at the throw, so the row holds before another block and at the code's end" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    // `JmpTrue r1, L; Throw r1; L: Return r2`: after the throw comes L, whose r2 the throw's block does not hold.
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    cb.SetRegisters(1, 1)
    l := try cb.NewLabel()
    _ = try cb.EmitCondJump(ops.Op.JmpTrue, 1, l)
    _ = try cb.Emit(ops.Op.Throw, [lumen.OpReg(1)][..])
    try cb.BindLabel(l)
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
    mid := try cb.Build()
    // JmpTrue is 3 bytes.
    Assert(try BldThrowClean(&arena, &mid, 3))
    // `Throw r1` alone: after it is the code's end.
    var cb2 := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    cb2.SetRegisters(0, 0)
    _ = try cb2.Emit(ops.Op.Throw, [lumen.OpReg(1)][..])
    last := try cb2.Build()
    Assert(try BldThrowClean(&arena, &last, 0))
}

test "L5-04 CT11.3 row: a TERM path that reaches a handler is found" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    try BldEmitLoopTry(mut cb)
    rec := try cb.Build()
    profs := try BldRan(&arena, 3)
    var g := helios_ir.Graph.New(&arena)
    p := try BldBuildWith(&arena, &rec, profs[..], BldGuardHook(call_first: false), mut g)
    b := p.Builder()
    // Seed: swap one out-of-line block's successors, so TERM goes to the handler and EXC to ReturnSentinel.
    hb := b.HandlerBlocks()[0]
    pb := g.Preds(hb)[0]
    t := g.Terminator(pb)
    cond := g.Input(t, 0)
    term := g.Succs(pb)[0]
    _ = try g.SetBranch(pb, cond, hb, term)
    f := try CheckBuildTerm(&g, b.HandlerBlocks(), &arena)
    Assert(BldIs(f, BuildRow.Term))
    x := f else { return }
    // The path starts at the call's sentinel test, in the out-of-line block's predecessor.
    sentinel := g.Preds(pb)[0]
    Assert(x.block == sentinel)
    // With no sentinel test before it (its block now jumps to the out-of-line block), the TERM test is the finding.
    _ = try g.SetJump(sentinel, pb)
    f2 := try CheckBuildTerm(&g, b.HandlerBlocks(), &arena)
    x2 := f2 else {
        Assert(false)
        return
    }
    Assert(x2.row == BuildRow.Term && x2.block == pb)
}

test "L5-04 CT11.3 row: a sentinel test whose taken edge reaches a handler with no TERM test on the way is found" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    try BldEmitLoopTry(mut cb)
    rec := try cb.Build()
    profs := try BldRan(&arena, 3)
    var g := helios_ir.Graph.New(&arena)
    p := try BldBuildWith(&arena, &rec, profs[..], BldGuardHook(call_first: false), mut g)
    b := p.Builder()
    // Seed: one out-of-line block jumps to the handler, so EXC and TERM both reach it and no TERM test is left.
    hb := b.HandlerBlocks()[0]
    out := g.Preds(hb)[0]
    sentinel := g.Preds(out)[0]
    _ = try g.SetJump(out, hb)
    f := try CheckBuildTerm(&g, b.HandlerBlocks(), &arena)
    Assert(BldIs(f, BuildRow.Term))
    x := f else { return }
    Assert(x.block == sentinel)
}

test "L5-05 J23 row: a check whose (site, kind) the ledger held is found" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    try BldEmitLoopTry(mut cb)
    rec := try cb.Build()
    profs := try BldRan(&arena, 3)
    var g := helios_ir.Graph.New(&arena)
    p := try BldBuildWith(&arena, &rec, profs[..], BldGuardHook(call_first: false), mut g)
    // Seed: the recorded ledger says Int32 failed at the add's site, where the build made an Int32 check.
    led := p.Builder().Ledger()
    var seeded := arena.Slice[helios.BuildSiteLedger](led.Len()) else { fail layout.CompileError.Internal() }
    for i, e in led {
        seeded[i] = e
        seeded[i].bits = e.bits | helios.BuildLedgerBit(helios_ir.CheckKind.Int32)
    }
    f := CheckBuildLedger(&g, seeded[..])
    Assert(BldIs(f, BuildRow.Ledger))
    x := f else { return }
    Assert(g.Op(x.node) == helios_ir.Op.CheckTag)
    // Another kind's bit is no finding.
    for i in 0..led.Len() {
        seeded[i].bits = helios.BuildLedgerBit(helios_ir.CheckKind.Shape)
    }
    Assert(CheckBuildLedger(&g, seeded[..]).IsNone())
}

test "L5-05 J24 row: an effect before an eager check in its bytecode is found, in its block or a block before" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    try BldEmitLoopTry(mut cb)
    rec := try cb.Build()
    profs := try BldRan(&arena, 3)
    // Seed 1: a store put just before the check.
    var g := helios_ir.Graph.New(&arena)
    p := try BldBuildWith(&arena, &rec, profs[..], BldGuardHook(call_first: false), mut g)
    chk := BldFirstOp(&g, helios_ir.Op.CheckTag)
    v := g.Input(chk, 0)
    _ = try g.InsertBefore(chk, helios_ir.Op.StoreGlobal, helios_ir.Rep.None, [v][..])
    Assert(BldIs(try CheckBuildEager(&g, p.Builder().Marks(), &arena), BuildRow.Eager))
    // Seed 2: the bytecode's call comes first, so the check sits in the call's continuation block.
    var g2 := helios_ir.Graph.New(&arena)
    p2 := try BldBuildWith(&arena, &rec, profs[..], BldGuardHook(call_first: true), mut g2)
    f := try CheckBuildEager(&g2, p2.Builder().Marks(), &arena)
    Assert(BldIs(f, BuildRow.Eager))
    x := f else { return }
    Assert(g2.Op(x.node) == helios_ir.Op.CheckTag)
}
