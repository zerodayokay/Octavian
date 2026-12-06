// Why: Multi-level inlining, single-level self-recursion, `arguments` materialization, and callee-cell reads must preserve frame chains and reject disallowed call shapes.
// What: `InlEmitCallArg`, `InlModel2`, `InlEmitArgs`, `InlBuildOne`, `InlRefused`, `InlNoFns`, and 5 `test` blocks covering nested inlining, recursion capping, `CreateArgs`, flag refusals, and inlined frame-header cell loads.
// How: Builds synthetic caller/callee bytecode functions with nested calls and `CreateArgs` flags, validating frame-state parent chains, model execution outcomes, and compile refusals.

import helios_ir
import layout
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.word

/// `CallUndefThis rd, r1, (r2..r(1 + argc)), f0` then `AddImm rd, rd, k, f1` (when `k` is not 0) and `Return rd`,
/// A = `a`, R = 1 (rd = a + 1): a function that calls its first argument with the rest.
InlEmitCallArg(cb: mut lumen.CodeBuilder, a: u32, k: i32): lumen.LumenError!void {
    cb.SetRegisters(1, 1)
    d := a + 1
    s0 := try cb.AllocSlot(sem.SlotKind.Call)
    _ = try cb.Emit(ops.Op.CallUndefThis, [lumen.OpReg(d), lumen.OpReg(1), lumen.OpRegRun(2, a - 1), lumen.OpSlot(s0)][..])
    if k != 0 {
        s1 := try cb.AllocSlot(sem.SlotKind.Arith)
        _ = try cb.Emit(ops.Op.AddImm, [lumen.OpReg(d), lumen.OpReg(d), lumen.OpImm(k), lumen.OpSlot(s1)][..])
    }
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(d)][..])
}

// A model with closures 5 (function `f`) and 6 (function `h`) in the model's realm.
InlModel2(a: &Arena, f: u64, h: u64): layout.CompileError!Model from a {
    var m := try InlModel(a, f, f)
    try m.Write(ModelClass.Header, 6, HeaderFunction, helios_ir.LocSet.Empty(), h)
    try m.Write(ModelClass.Header, 6, HeaderRealm, helios_ir.LocSet.Empty(), ModelRealm)
    return m
}

test "L5-08 inlining: a callee inlined in an inlined callee chains both frames and returns through both" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    // The compiled function calls f (7) with (h, x); f calls h (8) with (x) and adds 1; h adds 100.
    var ccb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 3)
    try InlEmitCallArg(mut ccb, 3, 0)
    caller := try ccb.Build()
    var fcb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 2)
    try InlEmitCallArg(mut fcb, 2, 1)
    f := try fcb.Build()
    var hcb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    try InlEmitAddK(mut hcb, 100)
    h := try hcb.Build()
    cprofs := try InlTestProfiles(&arena, 1)
    cprofs[0] = InlTestCallProfile([u32(7)][..])
    fprofs := try InlTestProfiles(&arena, 2)
    fprofs[0] = InlTestCallProfile([u32(8)][..])
    hprofs := try InlTestProfiles(&arena, 1)
    fns := [
        InlTestFn(index: 7, rec: &f, profiles: fprofs[..], has_feedback: true, rest: false, no_debug: BuildNoCell),
        InlTestFn(index: 8, rec: &h, profiles: hprofs[..], has_feedback: true, rest: false, no_debug: BuildNoCell),
    ]
    table := InlTestTable(fns: fns[..])
    var g := helios_ir.Graph.New(&arena)
    p := try InlBuild(&arena, &caller, cprofs[..], &table, InlineLimitsO1(), BuildNoCell, BuildNoCell, mut g, DefaultStepBudget)
    frames := p.Frames()
    Assert(frames.Len() == 2 && frames[0].code == 1 && frames[0].fn_index == 7 && frames[1].code == 2 && frames[1].fn_index == 8)
    Assert(BldCount(&g, helios_ir.Op.CallGeneric) == 0)
    hw := word.EncodeObjectUnchecked(6)
    inputs := [word.EncodeObjectUnchecked(9), word.Undefined, 3, word.Undefined, InlClosure(), hw, word.BoxInt32(41)]
    var m := try InlModel2(&arena, 7, 8)
    o := try Run(&arena, &g, inputs[..], mut m)
    Assert(o.kind == OutcomeKind.Returned && o.value == word.BoxInt32(142))
    // An exit in h: three frames, innermost first, each caller resumed after its call with its result pending.
    var m2 := try InlModel2(&arena, 7, 8)
    var bad := inputs
    bad[6] = word.Box(0.5)
    x := try Run(&arena, &g, bad[..], mut m2)
    Assert(x.kind == OutcomeKind.Exited && x.check == helios_ir.CheckKind.Int32 && x.frames.Len() == 3)
    Assert(x.frames[0].code == 2 && x.frames[0].pending == helios_ir.NoReg && x.frames[0].values[BuildFsSlot(1)] == word.Box(0.5))
    Assert(x.frames[1].code == 1 && x.frames[1].pending == 3 && x.frames[2].code == 0 && x.frames[2].pending == 4)
    // h's closure header is f's argument r1; f's is the compiled function's r1.
    Assert(x.frames[0].values[helios_ir.FsCallee] == hw && x.frames[1].values[helios_ir.FsCallee] == InlClosure())
}

test "L5-08 inlining: a function inlines itself once, and its copy keeps the recursive call" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    // f (7) calls its first argument with (r2), so f(f, x) recurses.
    var fcb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 2)
    try InlEmitCallArg(mut fcb, 2, 0)
    f := try fcb.Build()
    fprofs := try InlTestProfiles(&arena, 1)
    fprofs[0] = InlTestCallProfile([u32(7)][..])
    fns := [InlTestFn(index: 7, rec: &f, profiles: fprofs[..], has_feedback: true, rest: false, no_debug: BuildNoCell)]
    table := InlTestTable(fns: fns[..])
    var g := helios_ir.Graph.New(&arena)
    var b := Builder.New(&arena, CompileInput(rec: &f, profiles: fprofs[..]), BuildFrame.Outer())
    try b.EnterDefault(mut g)
    var p := InlinePass.New(&arena, b, InlTestLowering(cell: BuildNoCell), &table, InlTestCells(held: BuildNoCell), InlineLimitsO1(), 7, 0)
    _ = try RunStepped(mut p, mut g, DefaultStepBudget)
    // One copy (code 1); its own call to f stays a call, in frame 1.
    Assert(p.Frames().Len() == 1 && p.Frames()[0].fn_index == 7)
    Assert(BldCount(&g, helios_ir.Op.CallGeneric) == 1)
    c := BldFirst(&g, helios_ir.Op.CallGeneric)
    Assert(g.FrameStateAt(g.NodeAt(c).frame_state).code == 1)
}

/// A callee reading `arguments`, A = 1, R = 1, with an empty cell run (unmapped).
InlEmitArgs(cb: mut lumen.CodeBuilder): lumen.LumenError!void {
    cb.SetRegisters(1, 1)
    cb.SetFlags(lumen.FlagArgsUnmapped)
    _ = try cb.Emit(ops.Op.CreateArgs, [lumen.OpReg(2), lumen.OpImm(lumen.ArgsUnmapped), lumen.OpRegRun(2, 0)][..])
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
}

test "L5-08 inlining: a callee reading arguments gets an arguments object node of the arguments passed" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var ccb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 3)
    try InlEmitCaller(mut ccb, 1)
    caller := try ccb.Build()
    var gcb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    try InlEmitArgs(mut gcb)
    callee := try gcb.Build()
    cprofs := try InlTestProfiles(&arena, 1)
    cprofs[0] = InlTestCallProfile([u32(7)][..])
    gprofs := try InlTestProfiles(&arena, 0)
    fns := [InlTestFn(index: 7, rec: &callee, profiles: gprofs[..], has_feedback: true, rest: false, no_debug: BuildNoCell)]
    table := InlTestTable(fns: fns[..])
    var g := helios_ir.Graph.New(&arena)
    p := try InlBuild(&arena, &caller, cprofs[..], &table, InlineLimitsO1(), BuildNoCell, BuildNoCell, mut g, DefaultStepBudget)
    Assert(p.Frames().Len() == 1 && BldCount(&g, helios_ir.Op.CallGeneric) == 0)
    // One object of the one argument passed (the caller's r2), boxed as an object; the run returns it.
    n := BldFirst(&g, helios_ir.Op.AllocArguments)
    Assert(n != helios_ir.NoNode && g.InputCount(n) == 1 && g.Op(g.Input(n, 0)) == helios_ir.Op.Param)
    ret := BldFirst(&g, helios_ir.Op.Return)
    Assert(g.Op(g.Input(ret, 0)) == helios_ir.Op.BoxIndex && g.Input(g.Input(ret, 0), 0) == n)
    var m := try InlModel(&arena, 7, 7)
    o := try Run(&arena, &g, [word.EncodeObjectUnchecked(9), word.Undefined, 3, word.Undefined, InlClosure(), word.BoxInt32(1)][..], mut m)
    Assert(o.kind == OutcomeKind.Returned && word.IsObject(o.value))
}

/// A callee that requests an arguments object without declaring it, with space for a cell run.
InlEmitArgsUnflagged(cb: mut lumen.CodeBuilder, mode: i32): lumen.LumenError!void {
    cb.SetRegisters(1, 2)
    cells := lumen.OpRegRun(3, if mode == lumen.ArgsMapped { 1 } else { 0 })
    _ = try cb.Emit(ops.Op.CreateArgs, [lumen.OpReg(2), lumen.OpImm(mode), cells][..])
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
}

/// A sloppy callee reading `this`, A = 1, R = 1: `CoerceThis; LdUndef r2; Return r2` (CoerceThis's fallback
/// rewrites its own frame's `this` cell).
InlEmitCoerceThis(cb: mut lumen.CodeBuilder): lumen.LumenError!void {
    cb.SetRegisters(1, 1)
    cb.SetFlags(lumen.FlagUsesThis)
    var no_ops: [0]lumen.Operand = []
    _ = try cb.Emit(ops.Op.CoerceThis, no_ops[..])
    _ = try cb.Emit(ops.Op.LdUndef, [lumen.OpReg(2)][..])
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
}

/// A callee returning its own closure, A = 1, R = 1: `LdCallee r2; Return r2`.
InlEmitLdCallee(cb: mut lumen.CodeBuilder): lumen.LumenError!void {
    cb.SetRegisters(1, 1)
    _ = try cb.Emit(ops.Op.LdCallee, [lumen.OpReg(2)][..])
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
}

// Builds `caller` with its call site's target, function 7, `callee` (no feedback slots), inlined under O1's limits
// into `g`; fails as the build does.
InlBuildOne(a: &Arena, caller: &lumen.CodeRecord, callee: &lumen.CodeRecord, g: mut helios_ir.Graph): layout.CompileError!int {
    cprofs := try InlTestProfiles(a, 1)
    cprofs[0] = InlTestCallProfile([u32(7)][..])
    gprofs := try InlTestProfiles(a, 0)
    fns := [InlTestFn(index: 7, rec: callee, profiles: gprofs[..], has_feedback: true, rest: false, no_debug: BuildNoCell)]
    table := InlTestTable(fns: fns[..])
    p := try InlBuild(a, caller, cprofs[..], &table, InlineLimitsO1(), BuildNoCell, BuildNoCell, g, DefaultStepBudget)
    return p.Frames().Len()
}

// True when building `caller` with its call to `callee` inlined fails, by design (`Unsupported`).
InlRefused(a: &Arena, caller: &lumen.CodeRecord, callee: &lumen.CodeRecord): bool {
    var g := helios_ir.Graph.New(a)
    _ = InlBuildOne(a, caller, callee, mut g) else e { return e.kind == layout.CompileErrorKind.Unsupported }
    return false
}

test "L5-08 inlining: a CreateArgs its record's flags do not admit fails the build, never makes another object than Ray's" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var c1 := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 3)
    try InlEmitCaller(mut c1, 1)
    one := try c1.Build()
    var c2 := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 3)
    try InlEmitCaller(mut c2, 2)
    two := try c2.Build()
    var cu := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    try InlEmitArgsUnflagged(mut cu, lumen.ArgsUnmapped)
    unmapped := try cu.Build()
    var cm := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    try InlEmitArgsUnflagged(mut cm, lumen.ArgsMapped)
    mapped := try cm.Build()
    Assert(InlRefused(&arena, &one, &unmapped))
    Assert(InlRefused(&arena, &one, &mapped))
    var valid := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    try InlEmitArgs(mut valid)
    flagged := try valid.Build()
    // Policy keeps the call generic when an inlined frame could not rebuild an overflow argument.
    var g := helios_ir.Graph.New(&arena)
    Assert((try InlBuildOne(&arena, &two, &flagged, mut g)) == 0)
    Assert(BldCount(&g, helios_ir.Op.CallGeneric) == 1 && BldCount(&g, helios_ir.Op.AllocArguments) == 0)
}

test "L5-08 inlining: an op reading its own frame's cells is lowered from the inlined frame's header, or the build fails" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cc := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 3)
    try InlEmitCaller(mut cc, 1)
    caller := try cc.Build()
    // LdCallee, which the test lowering reads from the builder's header (as production `LoadCallee` does): inlined, it
    // gives the closure the call called.
    var cl := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    try InlEmitLdCallee(mut cl)
    ld := try cl.Build()
    var g := helios_ir.Graph.New(&arena)
    Assert((try InlBuildOne(&arena, &caller, &ld, mut g)) == 1)
    var m := try InlModel(&arena, 7, 7)
    o := try Run(&arena, &g, [word.EncodeObjectUnchecked(9), word.Undefined, 3, word.Undefined, InlClosure(), word.BoxInt32(1)][..], mut m)
    Assert(o.kind == OutcomeKind.Returned && o.value == InlClosure())
    // CoerceThis, which the test lowering leaves to the generic call: its fallback would rewrite the outermost
    // frame's `this`, so the build fails.
    var ct := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    try InlEmitCoerceThis(mut ct)
    coerce := try ct.Build()
    Assert(InlRefused(&arena, &caller, &coerce))
    // The implicit write to register 0 is refused for the outer frame too.
    var g2 := helios_ir.Graph.New(&arena)
    var b := Builder.New(&arena, CompileInput(rec: &coerce, profiles: InlNoProfiles), BuildFrame.Outer())
    try b.EnterDefault(mut g2)
    table := InlTestTable(fns: InlNoFns)
    var p := InlinePass.New(&arena, b, InlTestLowering(cell: BuildNoCell), &table, InlTestCells(held: BuildNoCell), InlineLimitsO1(), 7, 0)
    match RunStepped(mut p, mut g2, DefaultStepBudget) {
        ok(_) { Assert(false) }
        err(e) { Assert(e.kind == layout.CompileErrorKind.Unsupported) }
    }
}

// No callees.
const InlNoFns: []InlTestFn = []
