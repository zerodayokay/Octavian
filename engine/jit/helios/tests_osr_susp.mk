// Why: Generator and async suspension/resume OSR compilation must serialize live cells with write barriers, dispatch resume arms by suspend index, guard cold/invalid entries, and reject illegal suspend forms.
// What: `OsrSuspEmitGen`, `OsrSuspGen`, `OsrSuspResume`, `OsrSuspModel`, `OsrSuspBarriers`, `OsrSuspRun`, `OsrSuspRefused`, `OsrSuspBodyRefused`, `OsrSuspEmitOne`, and 7 `test` blocks.
// How: Compiles a two-suspend generator fixture and negative cases (`Await`, generator `GenStart` in body, un-saved generator, mismatched table rows, back-edge SSA values, forged resume targets) and verifies layout and interpreter runs.

import helios_ir
import layout
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.stack
import oct_heap.word
import oct_object.protector

/// A generator, A = 1 (the generator object in r1), registers r2 to r4:
/// `LdInt r4, 7; Yield r3, r4, 0; GenResumeMode r2, r3; AddImm r4, r4, 1; Yield r3, r4, 1; GenResumeMode r2, r3;
/// Return r3`. Point 0 saves r4; point 1 saves no local.
OsrSuspEmitGen(cb: mut lumen.CodeBuilder): lumen.LumenError!void {
    cb.SetRegisters(3, 3)
    s := try cb.AllocSlot(sem.SlotKind.Arith)
    _ = try cb.Emit(ops.Op.LdInt, [lumen.OpReg(4), lumen.OpImm(7)][..])
    y0 := try cb.Emit(ops.Op.Yield, [lumen.OpReg(3), lumen.OpReg(4), lumen.OpIndex(0)][..])
    _ = try cb.Emit(ops.Op.GenResumeMode, [lumen.OpReg(2), lumen.OpReg(3)][..])
    _ = try cb.Emit(ops.Op.AddImm, [lumen.OpReg(4), lumen.OpReg(4), lumen.OpImm(1), lumen.OpSlot(s)][..])
    y1 := try cb.Emit(ops.Op.Yield, [lumen.OpReg(3), lumen.OpReg(4), lumen.OpIndex(1)][..])
    _ = try cb.Emit(ops.Op.GenResumeMode, [lumen.OpReg(2), lumen.OpReg(3)][..])
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(3)][..])
    live0: [1]u16 = [2]
    no_locals: [0]u16 = []
    _ = try cb.AddSuspend(y0, live0[..])
    _ = try cb.AddSuspend(y1, no_locals[..])
}

// The generator object the tests pass.
const OsrSuspGen: u32 = 77

// The resume entry of `rec` with `OsrHook`, profiles `profs`, in steps of `budget`, into `g`.
OsrSuspResume(a: &Arena, rec: &lumen.CodeRecord, profs: []SiteProfile, g: mut helios_ir.Graph, budget: int): layout.CompileError!SuspResumeBuild[OsrHook, BldCells] from a, rec, profs {
    var p := try SuspResumeBuild.New(a, g, CompileInput(rec: rec, profiles: profs), OsrHook(unused: 0), BldCells(held: BuildNoCell), 1)
    _ = try RunStepped(mut p, g, budget)
    return p
}

// A model whose dependency byte is `dep` and whose fresh Lumen frame holds a resumed generator's cells: the
// generator object in r1, r4 = 8, the sent value 42 in r3.
OsrSuspModel(a: &Arena, dep: u8): layout.CompileError!Model from a {
    var m := try Model.New(a, 7, 20000)
    f := helios_ir.LocSet.Frame()
    try m.Write(ModelClass.Global, OsrDepCell, 0, helios_ir.LocSet.Globals(), u64(dep))
    try m.Write(ModelClass.Frame, stack.CellArgc, 0, f, 1)
    try m.Write(ModelClass.Frame, stack.CellCallee, 0, f, HtObj(1))
    try m.Write(ModelClass.Frame, stack.CellNewTarget, 0, f, word.Undefined)
    try m.Write(ModelClass.Frame, stack.CellThis, 0, f, word.Undefined)
    try m.Write(ModelClass.Frame, stack.CellThis + 1, 0, f, HtObj(OsrSuspGen))
    try m.Write(ModelClass.Frame, stack.CellThis + 3, 0, f, HtW(42))
    try m.Write(ModelClass.Frame, stack.CellThis + 4, 0, f, HtW(8))
    return m
}

// The number of live `StoreField`s of `g` that carry the write barrier.
OsrSuspBarriers(g: &helios_ir.Graph): int {
    var c := 0
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(g, n) && g.Op(n) == helios_ir.Op.StoreField && (g.NodeAt(n).flags & helios_ir.StoreBarrier) != 0 {
            c += 1
        }
    }
    return c
}

// Runs resume graph `g` at point `index` over `m`.
OsrSuspRun(a: &Arena, g: &helios_ir.Graph, m: mut Model, index: u64): layout.CompileError!Outcome from a {
    inputs: [2]u64 = [OsrFp, index]
    return try Run(a, g, inputs[..], m)
}

test "L5-16 suspension: the saved cells go to the generator object in Lumen layout and the yielded value returns" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Generator, 1)
    try OsrSuspEmitGen(mut cb)
    rec := try cb.Build()
    profs := try BldProfiles(&arena, 1, true)
    var g := helios_ir.Graph.New(&arena)
    var b := Builder.New(&arena, CompileInput(rec: &rec, profiles: profs[..]), BuildFrame.Outer())
    try b.EnterDefault(mut g)
    var p := BuildPass.New(&arena, b, SuspLowering.Body(OsrHook(unused: 0), 1), BldCells(held: BuildNoCell), 0)
    _ = try RunStepped(mut p, mut g, DefaultStepBudget)
    // The split: one suspension's stores (callee, new_target, this, r1, r4, then state, index, count) and its return;
    // the code after it, reached only by the resume entry, was not kept.
    Assert(BldCount(&g, helios_ir.Op.StoreField) == 8 && BldCount(&g, helios_ir.Op.Return) == 1)
    Assert(BldCount(&g, helios_ir.Op.Int32Add) == 0)
    // The five value words carry the write barrier; the int32 state, index and count do not.
    Assert(OsrSuspBarriers(&g) == 5)
    // Run: the activation returns 7, and the heap object holds the frame.
    var m := try Model.New(&arena, 7, 20000)
    // The `Param` slots: closure, new_target, argc, this, the argument (the generator object), one past A.
    ins: [6]u64 = [HtObj(5), word.Null, 1, HtW(3), HtObj(OsrSuspGen), word.Undefined]
    o := try Run(&arena, &g, ins[..], mut m)
    Assert(o.kind == OutcomeKind.Returned && o.value == HtW(7))
    e := helios_ir.LocSet.Empty()
    // Frame order: callee, new_target, this, the argument, the saved local.
    Assert(m.Read(ModelClass.Field, u64(OsrSuspGen), SuspWordsOff, e) == HtObj(5))
    Assert(m.Read(ModelClass.Field, u64(OsrSuspGen), SuspWordsOff + 8, e) == word.Null)
    Assert(m.Read(ModelClass.Field, u64(OsrSuspGen), SuspWordsOff + 8 * 2, e) == HtW(3))
    Assert(m.Read(ModelClass.Field, u64(OsrSuspGen), SuspWordsOff + 8 * 3, e) == HtObj(OsrSuspGen))
    Assert(m.Read(ModelClass.Field, u64(OsrSuspGen), SuspWordsOff + 8 * 4, e) == HtW(7))
    Assert(m.Read(ModelClass.Field, u64(OsrSuspGen), SuspIndexOff, e) == HtW(0))
    Assert(m.Read(ModelClass.Field, u64(OsrSuspGen), SuspCountOff, e) == HtW(5))
    Assert(m.Read(ModelClass.Field, u64(OsrSuspGen), SuspStateOff, e) == HtW(SuspStateSuspended))
    // With the stub lowering for the rest, the body builds too (`GenResumeMode` is the suspension lowering's).
    var g2 := helios_ir.Graph.New(&arena)
    var b2 := Builder.New(&arena, CompileInput(rec: &rec, profiles: profs[..]), BuildFrame.Outer())
    try b2.EnterDefault(mut g2)
    var p2 := BuildPass.New(&arena, b2, SuspLowering.Body(BuildGeneric(unused: 0), 1), BldCells(held: BuildNoCell), 0)
    _ = try RunStepped(mut p2, mut g2, DefaultStepBudget)
    Assert(BldCount(&g2, helios_ir.Op.Return) == 1)
}

test "L5-16 resume entry: one arm per suspension, each loading its cells and going on after its point" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Generator, 1)
    try OsrSuspEmitGen(mut cb)
    rec := try cb.Build()
    profs := try BldProfiles(&arena, 1, true)
    var g := helios_ir.Graph.New(&arena)
    p := try OsrSuspResume(&arena, &rec, profs[..], mut g, DefaultStepBudget)
    r := p.Entry()
    Assert(r.arms.Len() == 2 && r.exits.Len() == 2 && OsrIsDepTest(&g, r.dep_load))
    Assert(g.NodeAt(r.dep_load).block == helios_ir.EntryBlock)
    // Each arm loads its restored and mode/sent cells once, in Lumen order (the header precedes the switch).
    var imms := List[u64].New(&arena)
    try OsrImmsOf(&g, r.arms[0], helios_ir.Op.OsrValue, mut imms)
    Assert(imms.Len() == 5)
    for i in 0..imms.Len() {
        Assert(imms[i] == stack.CellThis + Trunc[u64](i))
    }
    try OsrImmsOf(&g, r.arms[1], helios_ir.Op.OsrValue, mut imms)
    Assert(imms.Len() == 4)
    for i in 0..imms.Len() {
        Assert(imms[i] == stack.CellThis + Trunc[u64](i))
    }
    // The code before the first suspension was not kept; the code after each point was built once.
    Assert(BldCount(&g, helios_ir.Op.Int32Add) == 1 && BldCount(&g, helios_ir.Op.Return) == 2)
    // From point 0 (r4 = 8): r4 + 1 = 9 is yielded at point 1, which saves the frame with index 1.
    var m0 := try OsrSuspModel(&arena, protector.DepValid)
    o0 := try OsrSuspRun(&arena, &g, mut m0, 0)
    Assert(o0.kind == OutcomeKind.Returned && o0.value == HtW(9))
    e := helios_ir.LocSet.Empty()
    Assert(m0.Read(ModelClass.Field, u64(OsrSuspGen), SuspIndexOff, e) == HtW(1))
    Assert(m0.Read(ModelClass.Field, u64(OsrSuspGen), SuspCountOff, e) == HtW(4))
    // From point 1: the sent value (42) is returned.
    var m1 := try OsrSuspModel(&arena, protector.DepValid)
    o1 := try OsrSuspRun(&arena, &g, mut m1, 1)
    Assert(o1.kind == OutcomeKind.Returned && o1.value == HtW(42))
    // INVALID: in place at the point's resume offset, every cell kept, no validation made.
    for i in 0..2 {
        var mi := try OsrSuspModel(&arena, protector.DepInvalid)
        oi := try OsrSuspRun(&arena, &g, mut mi, u64(Trunc[u32](i)))
        Assert(oi.kind == OutcomeKind.Exited && oi.node == r.exits[i] && OsrIsInPlace(&g, g.NodeAt(r.exits[i]).frame_state))
        Assert(oi.frames[0].offset == rec.suspends.Items()[i].resume_pc && mi.calls == 0)
    }
    // UNVALIDATED: the validation call, a safepoint with no frame state (no one resume offset is right for every
    // index), runs first; an INVALID byte after it takes point i's own exit.
    c := BldFirst(&g, helios_ir.Op.CallRuntime)
    Assert(c != helios_ir.NoNode && g.NodeAt(c).imm == OsrRtValidate && g.IsSafepoint(c))
    Assert(g.NodeAt(c).frame_state == helios_ir.NoFrameState)
    // Stepped with budget 1 equals unstepped.
    var g1 := helios_ir.Graph.New(&arena)
    _ = try OsrSuspResume(&arena, &rec, profs[..], mut g1, 1)
    Assert((try PrintGraph(&arena, &g1)) == (try PrintGraph(&arena, &g)))
    try OsrModelValidation(mut g, c, protector.DepInvalid)
    for i in 0..2 {
        var mu := try OsrSuspModel(&arena, protector.DepUnvalidated)
        ou := try OsrSuspRun(&arena, &g, mut mu, u64(Trunc[u32](i)))
        Assert(mu.calls == 1 && ou.kind == OutcomeKind.Exited && ou.node == r.exits[i])
    }
    var mt := try OsrSuspModel(&arena, protector.DepUnvalidated)
    try mt.ForceCall(1, word.Term)
    ot := try OsrSuspRun(&arena, &g, mut mt, 1)
    Assert(mt.calls == 1 && ot.kind == OutcomeKind.Sentinel && ot.value == helios_ir.SentinelTerm)
}

test "L5-16 resume entry: an arm whose point never ran resumes the baseline after it; no suspend point is refused" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Generator, 1)
    try OsrSuspEmitGen(mut cb)
    rec := try cb.Build()
    // The body's one block has a site that never ran: it becomes an `Unreached` exit, and no arm is continued.
    cold := try BldProfiles(&arena, 1, false)
    var g := helios_ir.Graph.New(&arena)
    p := try OsrSuspResume(&arena, &rec, cold[..], mut g, DefaultStepBudget)
    r := p.Entry()
    for i in 0..2 {
        var m := try OsrSuspModel(&arena, protector.DepValid)
        o := try OsrSuspRun(&arena, &g, mut m, u64(Trunc[u32](i)))
        Assert(o.kind == OutcomeKind.Exited && o.check == helios_ir.CheckKind.TierUp && g.Terminator(r.arms[i]) == o.node)
        // In place at the point's resume offset, the frame as received: the arm loads nothing.
        Assert(o.frames[0].offset == rec.suspends.Items()[i].resume_pc && OsrIsInPlace(&g, g.NodeAt(o.node).frame_state))
        Assert(g.First(r.arms[i]) == helios_ir.NoNode)
    }
    // A record with no suspend point has no resume entry.
    var cb2 := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    _ = try BldEmitLoop(mut cb2)
    rec2 := try cb2.Build()
    profs := try BldProfiles(&arena, 3, true)
    Assert(OsrSuspRefused(&arena, &rec2, profs[..], 1, layout.CompileErrorKind.Unsupported))
}

// True when the resume build of `rec` with the generator object in `gen_reg` fails with `kind`.
OsrSuspRefused(a: &Arena, rec: &lumen.CodeRecord, profs: []SiteProfile, gen_reg: u32, kind: layout.CompileErrorKind): bool {
    var g := helios_ir.Graph.New(a)
    var p := SuspResumeBuild.New(a, mut g, CompileInput(rec: rec, profiles: profs), OsrHook(unused: 0), BldCells(held: BuildNoCell), gen_reg) else e { return e.kind == kind }
    _ = RunStepped(mut p, mut g, DefaultStepBudget) else e { return e.kind == kind }
    return false
}

// True when the body build (the default entry's) of `rec` with the generator object in `gen_reg` fails with `kind`.
OsrSuspBodyRefused(a: &Arena, rec: &lumen.CodeRecord, profs: []SiteProfile, gen_reg: u32, kind: layout.CompileErrorKind): bool {
    var g := helios_ir.Graph.New(a)
    var b := Builder.New(a, CompileInput(rec: rec, profiles: profs), BuildFrame.Outer())
    b.EnterDefault(mut g) else e { return e.kind == kind }
    var p := BuildPass.New(a, b, SuspLowering.Body(OsrHook(unused: 0), gen_reg), BldCells(held: BuildNoCell), 0)
    _ = RunStepped(mut p, mut g, DefaultStepBudget) else e { return e.kind == kind }
    return false
}

/// A function of kind `kind`, A = 1, registers r2 to r4, that starts with `GenStart r3` when `start`, then
/// `LdInt r4, 7; <op> r3, r4, 0; GenResumeMode r2, r3; Return r3`, its one point saving r4 (`op` a `Yield` or an
/// `Await`), saving r3 and r4.
OsrSuspEmitOne(cb: mut lumen.CodeBuilder, start: bool, op: ops.Op): lumen.LumenError!void {
    cb.SetRegisters(3, 3)
    if start {
        _ = try cb.Emit(ops.Op.GenStart, [lumen.OpReg(3)][..])
    }
    _ = try cb.Emit(ops.Op.LdInt, [lumen.OpReg(4), lumen.OpImm(7)][..])
    y := try cb.Emit(op, [lumen.OpReg(3), lumen.OpReg(4), lumen.OpIndex(0)][..])
    _ = try cb.Emit(ops.Op.GenResumeMode, [lumen.OpReg(2), lumen.OpReg(3)][..])
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(3)][..])
    live: [2]u16 = [1, 2]
    _ = try cb.AddSuspend(y, live[..])
}

test "L5-16 suspension: an Await, a generator's GenStart in its body and a lost generator object are refused" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    profs := try BldProfiles(&arena, 1, true)
    unsupported := layout.CompileErrorKind.Unsupported
    // An `Await`: its return is the function's promise, not `s`; refused in the body and in a resume entry.
    var ca := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Async, 1)
    try OsrSuspEmitOne(mut ca, false, ops.Op.Await)
    reca := try ca.Build()
    Assert(OsrSuspBodyRefused(&arena, &reca, profs[..], 1, unsupported) && OsrSuspRefused(&arena, &reca, profs[..], 1, unsupported))
    // A generator's `GenStart` suspends at the start: its body is refused ...
    var cg := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Generator, 1)
    try OsrSuspEmitOne(mut cg, true, ops.Op.Yield)
    recg := try cg.Build()
    Assert(OsrSuspBodyRefused(&arena, &recg, profs[..], 1, unsupported))
    // ... while its resume entry builds: the start's code is gone and the arm returns the sent value.
    var g := helios_ir.Graph.New(&arena)
    _ = try OsrSuspResume(&arena, &recg, profs[..], mut g, DefaultStepBudget)
    Assert(BldCallOf(&g, ops.Op.GenStart) == helios_ir.NoNode && BldCount(&g, helios_ir.Op.Return) == 1)
    var m := try OsrSuspModel(&arena, protector.DepValid)
    o := try OsrSuspRun(&arena, &g, mut m, 0)
    Assert(o.kind == OutcomeKind.Returned && o.value == HtW(42))
    // An async function's `GenStart` continues directly into its body.
    var cs := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Async, 1)
    cs.SetRegisters(1, 1)
    _ = try cs.Emit(ops.Op.GenStart, [lumen.OpReg(2)][..])
    _ = try cs.Emit(ops.Op.Return, [lumen.OpReg(1)][..])
    recs := try cs.Build()
    Assert(!OsrSuspBodyRefused(&arena, &recs, profs[..], 1, unsupported))
    // The generator object in a local a point does not save: after a resume it is `undefined`, so the
    // suspension that would store through it is refused. Point 1 of the two-point generator saves no local.
    var c2 := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Generator, 1)
    try OsrSuspEmitGen(mut c2)
    rec2 := try c2.Build()
    Assert(OsrSuspRefused(&arena, &rec2, profs[..], 4, unsupported) && OsrSuspBodyRefused(&arena, &rec2, profs[..], 2, unsupported))
    Assert(OsrSuspBodyRefused(&arena, &rec2, profs[..], 5, unsupported))
    // A live generator register still cannot be the sent-value destination.
    var cy := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Generator, 1)
    try OsrSuspEmitOne(mut cy, false, ops.Op.Yield)
    recy := try cy.Build()
    Assert(OsrSuspBodyRefused(&arena, &recy, profs[..], 3, unsupported))
    // Refuse a generator register clobbered by the mode write, even when the point saves it.
    var cm := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Generator, 2)
    try OsrSuspEmitOne(mut cm, false, ops.Op.Yield)
    recm := try cm.Build()
    Assert(OsrSuspBodyRefused(&arena, &recm, profs[..], 2, unsupported))
    var cw := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Generator, 1)
    _ = try cw.Emit(ops.Op.LdInt, [lumen.OpReg(1), lumen.OpImm(0)][..])
    try OsrSuspEmitOne(mut cw, false, ops.Op.Yield)
    recw := try cw.Build()
    Assert(OsrSuspBodyRefused(&arena, &recw, profs[..], 1, unsupported))
}

test "L5-16 suspension: a suspend-table row that names another instruction is refused" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    // `Yield ..., 1` at the first point and `Yield ..., 0` at the second: each operand names the other's row.
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Generator, 1)
    cb.SetRegisters(3, 3)
    y0 := try cb.Emit(ops.Op.Yield, [lumen.OpReg(3), lumen.OpReg(4), lumen.OpIndex(1)][..])
    _ = try cb.Emit(ops.Op.GenResumeMode, [lumen.OpReg(2), lumen.OpReg(3)][..])
    y1 := try cb.Emit(ops.Op.Yield, [lumen.OpReg(3), lumen.OpReg(4), lumen.OpIndex(0)][..])
    _ = try cb.Emit(ops.Op.GenResumeMode, [lumen.OpReg(2), lumen.OpReg(3)][..])
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(3)][..])
    live: [1]u16 = [2]
    _ = try cb.AddSuspend(y0, live[..])
    _ = try cb.AddSuspend(y1, live[..])
    rec := try cb.Build()
    profs := try BldProfiles(&arena, 1, true)
    internal := layout.CompileErrorKind.Internal
    Assert(OsrSuspBodyRefused(&arena, &rec, profs[..], 1, internal) && OsrSuspRefused(&arena, &rec, profs[..], 1, internal))
}

test "L5-16 resume entry: a backedge reaches the yield with current SSA values, not the old Lumen cells" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Generator, 1)
    cb.SetRegisters(3, 3)
    arith := try cb.AllocSlot(sem.SlotKind.Arith)
    loop_slot := try cb.AllocSlot(sem.SlotKind.Loop)
    head := try cb.NewLabel()
    _ = try cb.Emit(ops.Op.LdInt, [lumen.OpReg(4), lumen.OpImm(7)][..])
    try cb.BindLabel(head)
    y := try cb.Emit(ops.Op.Yield, [lumen.OpReg(3), lumen.OpReg(4), lumen.OpIndex(0)][..])
    _ = try cb.Emit(ops.Op.GenResumeMode, [lumen.OpReg(2), lumen.OpReg(3)][..])
    _ = try cb.Emit(ops.Op.AddImm, [lumen.OpReg(4), lumen.OpReg(4), lumen.OpImm(1), lumen.OpSlot(arith)][..])
    _ = try cb.EmitLoop(head, loop_slot)
    _ = try cb.AddSuspend(y, [u16(2)][..])
    rec := try cb.Build()
    profs := try BldProfiles(&arena, 2, true)
    var g := helios_ir.Graph.New(&arena)
    _ = try OsrSuspResume(&arena, &rec, profs[..], mut g, 1)
    var m := try OsrSuspModel(&arena, protector.DepValid)
    o := try OsrSuspRun(&arena, &g, mut m, 0)
    Assert(o.kind == OutcomeKind.Returned && o.value == HtW(9))
    Assert(m.Read(ModelClass.Field, u64(OsrSuspGen), SuspWordsOff + 8 * 4, helios_ir.LocSet.Empty()) == HtW(9))
}

test "L5-16 resume entry: an ordinary edge cannot read resume mode and a cold row cannot forge its target" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Generator, 1)
    cb.SetRegisters(3, 3)
    mode := try cb.NewLabel()
    _ = try cb.EmitJump(mode)
    y := try cb.Emit(ops.Op.Yield, [lumen.OpReg(3), lumen.OpReg(4), lumen.OpIndex(0)][..])
    try cb.BindLabel(mode)
    _ = try cb.Emit(ops.Op.GenResumeMode, [lumen.OpReg(2), lumen.OpReg(3)][..])
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(3)][..])
    _ = try cb.AddSuspend(y, [u16(2)][..])
    var rec := try cb.Build()
    profs: [0]SiteProfile = []
    Assert(OsrSuspRefused(&arena, &rec, profs[..], 1, layout.CompileErrorKind.Unsupported))
    rec.suspends.ItemsMut()[0].resume_pc = 0
    Assert(OsrSuspRefused(&arena, &rec, profs[..], 1, layout.CompileErrorKind.Internal))
}
