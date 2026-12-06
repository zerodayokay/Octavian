// Why: inlined frame guard verification must accept valid inlining and catch missing or undominated guards.
//
// What: 5 unit tests for CheckInlineGuards and CT4.1 frame-state liveness across monomorphic and
// polymorphic inlined calls and loop back-edge polls.
//
// How: builds inlined IR via Helios Builder, checks clean graphs pass all rows, and removes or swaps
// SameRealm/Function guards, unlists frames, or hoists inlined nodes above entry to confirm detection.

import helios
import helios_ir
import layout
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem

// A code table whose functions 7 and 8 are both `rec`.
struct InlTable {
    rec: &lumen.CodeRecord
    profiles: []helios.SiteProfile
}

impl helios.InlineCallees for InlTable {
    Callee(&self, fn_index: u32): ?helios.InlineCallee from self {
        if fn_index != 7 && fn_index != 8 {
            return none
        }
        return some(helios.InlineCallee(input: helios.CompileInput(rec: self.rec, profiles: self.profiles), has_feedback: true, rest: false, no_debug: helios.BuildNoCell, closure_shape: helios.NoFunctionShape))
    }
}

/// The caller, A = 2 (r1 the closure, r2 the argument), R = 1, its call in a `try`:
/// `[try: CallUndefThis r3, r1, (r2), f0] Return r3; H: Return r2`.
InlEmitTryCaller(cb: mut lumen.CodeBuilder): lumen.LumenError!void {
    cb.SetRegisters(1, 1)
    s := try cb.AllocSlot(sem.SlotKind.Call)
    t0 := try cb.NewLabel()
    t1 := try cb.NewLabel()
    h := try cb.NewLabel()
    try cb.AddHandler(t0, t1, h, lumen.HandlerKind.Catch)
    try cb.BindLabel(t0)
    _ = try cb.Emit(ops.Op.CallUndefThis, [lumen.OpReg(3), lumen.OpReg(1), lumen.OpRegRun(2, 1), lumen.OpSlot(s)][..])
    try cb.BindLabel(t1)
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(3)][..])
    try cb.BindLabel(h)
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
}

/// The callee, A = 1, R = 1: `AddImm r2, r1, 1, f0; Return r2` (a guard and a may-throw call under the hook).
InlEmitCallee(cb: mut lumen.CodeBuilder): lumen.LumenError!void {
    cb.SetRegisters(1, 1)
    s := try cb.AllocSlot(sem.SlotKind.Arith)
    _ = try cb.Emit(ops.Op.AddImm, [lumen.OpReg(2), lumen.OpReg(1), lumen.OpImm(1), lumen.OpSlot(s)][..])
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
}

// Builds the caller with its call site's targets inlined into `g`, under `limits`.
InlBuildTry(a: &Arena, caller: &lumen.CodeRecord, cprofs: []helios.SiteProfile, table: &InlTable, limits: helios.InlineLimits, g: mut helios_ir.Graph): layout.CompileError!helios.InlinePass[BldGuardHook, InlTable, BldNoCells] from a, caller, cprofs, table {
    var b := helios.Builder.New(a, helios.CompileInput(rec: caller, profiles: cprofs), helios.BuildFrame.Outer())
    try b.EnterDefault(g)
    var p := helios.InlinePass.New(a, b, BldGuardHook(call_first: false), table, BldNoCells(unused: 0), limits, 1, 0)
    _ = try helios.RunStepped(mut p, g, helios.DefaultStepBudget)
    return p
}

// No inlined frames.
const InlNoFrames: []helios.InlineFrame = []

// The first live node of op `op`, or `NoNode`.
InlFirst(g: &helios_ir.Graph, op: helios_ir.Op): helios_ir.NodeId {
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(g, n) && g.Op(n) == op {
            return n
        }
    }
    return helios_ir.NoNode
}

test "L5-08 J25 row: an inlined graph passes it and the other rows; each seeded violation is found" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var ccb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 2)
    try InlEmitTryCaller(mut ccb)
    caller := try ccb.Build()
    var gcb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    try InlEmitCallee(mut gcb)
    callee := try gcb.Build()
    cprofs := try BldRan(&arena, 1)
    cprofs[0].ntargets = 1
    cprofs[0].targets[0] = 7
    gprofs := try BldRan(&arena, 1)
    table := InlTable(rec: &callee, profiles: gprofs[..])
    var g := helios_ir.Graph.New(&arena)
    p := try InlBuildTry(&arena, &caller, cprofs[..], &table, helios.InlineLimitsO1(), mut g)
    frames := p.Frames()
    Assert(frames.Len() == 1 && frames[0].fn_index == 7)
    // The built graph: every row silent, over the facts of every frame.
    try VerifySsa(&g, &arena)
    Assert((try CheckInlineGuards(&g, frames, &arena)).IsNone())
    Assert((try CheckBuildFrameStates(&g, &p, &arena)).IsNone())
    Assert((try CheckBuildTerm(&g, p.HandlerBlocks(), &arena)).IsNone())
    Assert(CheckBuildLedger(&g, p.Ledger()).IsNone())
    Assert((try CheckBuildEager(&g, p.Marks(), &arena)).IsNone())
    // The callee's generic call may throw: its EXC reaches the caller's handler through the inliner's edge.
    Assert(p.HandlerBlocks().Len() == 1 && g.Preds(p.HandlerBlocks()[0]).Len() == 1)
    // Seeded: no SameRealm guard before the frame.
    try g.Remove(InlFirst(&g, helios_ir.Op.CheckSameRealm))
    f1 := try CheckInlineGuards(&g, frames, &arena)
    Assert(f1.IsSome())
    if f := f1 {
        Assert(f.block == frames[0].entry && f.node == helios_ir.NoNode)
    }
    // Seeded: the Function guard tests another function index.
    var g2 := helios_ir.Graph.New(&arena)
    p2 := try InlBuildTry(&arena, &caller, cprofs[..], &table, helios.InlineLimitsO1(), mut g2)
    try g2.SetImm(InlFirst(&g2, helios_ir.Op.CheckFunction), 8)
    Assert((try CheckInlineGuards(&g2, p2.Frames(), &arena)).IsSome())
    // Seeded: the facts omit the frame, whose nodes still name its code index.
    var g3 := helios_ir.Graph.New(&arena)
    _ = try InlBuildTry(&arena, &caller, cprofs[..], &table, helios.InlineLimitsO1(), mut g3)
    f3 := try CheckInlineGuards(&g3, InlNoFrames, &arena)
    Assert(f3.IsSome())
    if f := f3 {
        Assert(f.node != helios_ir.NoNode)
    }
}

test "L5-08 J25 row: a node of an inlined frame its entry does not dominate, and a guard on another value, are found" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var ccb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 2)
    try InlEmitTryCaller(mut ccb)
    caller := try ccb.Build()
    var gcb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    try InlEmitCallee(mut gcb)
    callee := try gcb.Build()
    cprofs := try BldRan(&arena, 1)
    cprofs[0].ntargets = 1
    cprofs[0].targets[0] = 7
    gprofs := try BldRan(&arena, 1)
    table := InlTable(rec: &callee, profiles: gprofs[..])
    // Seeded: a check of the callee's frame, put in the caller's block before the guards (a hoist past them).
    var g := helios_ir.Graph.New(&arena)
    p := try InlBuildTry(&arena, &caller, cprofs[..], &table, helios.InlineLimitsO1(), mut g)
    chk := InlFirst(&g, helios_ir.Op.CheckTag)
    Assert(g.FrameStateAt(g.NodeAt(chk).frame_state).code == 1)
    x := try g.InsertBefore(InlFirst(&g, helios_ir.Op.CheckFunction), helios_ir.Op.CheckTag, helios_ir.Rep.None, [g.Input(chk, 0)][..])
    try g.SetImm(x, g.NodeAt(chk).imm)
    try g.SetFrameState(x, g.NodeAt(chk).frame_state)
    f1 := try CheckInlineGuards(&g, p.Frames(), &arena)
    Assert(f1.IsSome())
    if f := f1 {
        Assert(f.node == x)
    }
    // Seeded: `SameRealm` tests the argument, not the closure the call called.
    var g2 := helios_ir.Graph.New(&arena)
    p2 := try InlBuildTry(&arena, &caller, cprofs[..], &table, helios.InlineLimitsO1(), mut g2)
    try g2.SetInput(InlFirst(&g2, helios_ir.Op.CheckSameRealm), 0, g2.Input(InlFirst(&g2, helios_ir.Op.CheckTag), 0))
    f2 := try CheckInlineGuards(&g2, p2.Frames(), &arena)
    Assert(f2.IsSome())
    if f := f2 {
        Assert(f.node == helios_ir.NoNode && f.block == p2.Frames()[0].entry)
    }
}

test "L5-08 CT4.1 row over an inlining build: the pass knows every frame's liveness, and a callee state's missing register is found" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var ccb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 2)
    try InlEmitTryCaller(mut ccb)
    caller := try ccb.Build()
    var gcb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    try InlEmitCallee(mut gcb)
    callee := try gcb.Build()
    cprofs := try BldRan(&arena, 1)
    cprofs[0].ntargets = 1
    cprofs[0].targets[0] = 7
    gprofs := try BldRan(&arena, 1)
    table := InlTable(rec: &callee, profiles: gprofs[..])
    var g := helios_ir.Graph.New(&arena)
    p := try InlBuildTry(&arena, &caller, cprofs[..], &table, helios.InlineLimitsO1(), mut g)
    // The compiled function's builder answers for code 0 alone; the pass for the callee's code 1 too.
    Assert(p.Builder().LiveWords(1) == 0 && p.LiveWords(1) == 1 && p.LiveWords(0) == 1)
    // Seeded: the callee's guard state loses its argument (r1), live at the add.
    chk := InlFirst(&g, helios_ir.Op.CheckTag)
    fs := g.NodeAt(chk).frame_state
    Assert(g.FrameStateAt(fs).code == 1 && g.FrameStateValue(fs, helios.BuildFsSlot(1)) != helios_ir.NoNode)
    try g.SetFrameStateValue(fs, helios.BuildFsSlot(1), helios_ir.NoNode)
    f := try CheckBuildFrameStates(&g, &p, &arena)
    Assert(BldIs(f, BuildRow.FrameStates))
}

test "HI1 J25 row: a generic call with polymorphic feedback passes the frame and effect rows" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var ccb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 2)
    try InlEmitTryCaller(mut ccb)
    caller := try ccb.Build()
    var gcb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    try InlEmitCallee(mut gcb)
    callee := try gcb.Build()
    cprofs := try BldRan(&arena, 1)
    cprofs[0].ntargets = 2
    cprofs[0].targets[0] = 7
    cprofs[0].targets[1] = 8
    gprofs := try BldRan(&arena, 1)
    table := InlTable(rec: &callee, profiles: gprofs[..])
    var g := helios_ir.Graph.New(&arena)
    p := try InlBuildTry(&arena, &caller, cprofs[..], &table, helios.InlineLimitsO2(), mut g)
    Assert(p.Frames().Len() == 0)
    try VerifySsa(&g, &arena)
    Assert((try CheckInlineGuards(&g, p.Frames(), &arena)).IsNone())
    Assert((try CheckBuildFrameStates(&g, &p, &arena)).IsNone())
    Assert((try CheckBuildTerm(&g, p.HandlerBlocks(), &arena)).IsNone())
    Assert(CheckBuildLedger(&g, p.Ledger()).IsNone())
    Assert((try CheckBuildEager(&g, p.Marks(), &arena)).IsNone())
}

test "HI1 inlining: a back-edge poll retains unknown locations and both lazy frames" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var ccb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 2)
    try InlEmitTryCaller(mut ccb)
    caller := try ccb.Build()
    var gcb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    try BldEmitLoopTry(mut gcb)
    callee := try gcb.Build()
    cprofs := try BldRan(&arena, 1)
    cprofs[0].ntargets = 1
    cprofs[0].targets[0] = 7
    gprofs := try BldRan(&arena, 3)
    table := InlTable(rec: &callee, profiles: gprofs[..])
    var g := helios_ir.Graph.New(&arena)
    p := try InlBuildTry(&arena, &caller, cprofs[..], &table, helios.InlineLimitsO1(), mut g)
    poll := InlFirst(&g, helios_ir.Op.Poll)
    Assert(poll != helios_ir.NoNode && g.NodeAt(poll).locs.bits == helios_ir.LocSet.Unknown().bits)
    fs := g.NodeAt(poll).frame_state
    st := g.FrameStateAt(fs)
    Assert(st.code == 1 && st.offset == 3 && st.pending == helios_ir.NoReg)
    Assert(st.parent != helios_ir.NoFrameState && g.FrameStateAt(st.parent).code == 0 && g.FrameStateAt(st.parent).pending == 3)
    Assert(g.FrameStateValue(fs, helios.BuildFsSlot(1)) != helios_ir.NoNode)
    Assert(g.FrameStateValue(fs, helios.BuildFsSlot(2)) != helios_ir.NoNode)
    Assert(g.FrameStateValue(fs, helios.BuildFsSlot(3)) == helios_ir.NoNode)
    try VerifySsa(&g, &arena)
    Assert((try CheckBuildFrameStates(&g, &p, &arena)).IsNone())
}
