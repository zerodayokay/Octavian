// Why: Polymorphic call feedback must fall back to a generic call rather than emitting an unguarded raw closure field load.
// What: `InlEmitAddK` and 1 `test` block verifying polymorphic call feedback produces `CallGeneric` with no `Switch` or `LoadField`.
// How: Builds a caller with two feedback targets and asserts `InlBuild` emits a single `CallGeneric` without speculative field loads.

import helios_ir
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem

/// A callee `AddImm r2, r1, k, f0; Return r2`, A = 1, R = 1.
InlEmitAddK(cb: mut lumen.CodeBuilder, k: i32): lumen.LumenError!void {
    cb.SetRegisters(1, 1)
    s := try cb.AllocSlot(sem.SlotKind.Arith)
    _ = try cb.Emit(ops.Op.AddImm, [lumen.OpReg(2), lumen.OpReg(1), lumen.OpImm(k), lumen.OpSlot(s)][..])
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
}

test "HI1 inlining: polymorphic feedback cannot emit a raw closure field load" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var ccb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 3)
    try InlEmitCaller(mut ccb, 1)
    caller := try ccb.Build()
    var c1 := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    try InlEmitAddK(mut c1, 1)
    f7 := try c1.Build()
    var c2 := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    try InlEmitAddK(mut c2, 100)
    f8 := try c2.Build()
    profs := try InlTestProfiles(&arena, 1)
    fns := [
        InlTestFn(index: 7, rec: &f7, profiles: profs[..], has_feedback: true, rest: false, no_debug: BuildNoCell),
        InlTestFn(index: 8, rec: &f8, profiles: profs[..], has_feedback: true, rest: false, no_debug: BuildNoCell),
    ]
    table := InlTestTable(fns: fns[..])
    cprofs := try InlTestProfiles(&arena, 1)
    cprofs[0] = InlTestCallProfile([u32(7), u32(8)][..])
    var g := helios_ir.Graph.New(&arena)
    p := try InlBuild(&arena, &caller, cprofs[..], &table, InlineLimitsO2(), BuildNoCell, BuildNoCell, mut g, DefaultStepBudget)
    Assert(p.Frames().Len() == 0 && BldCount(&g, helios_ir.Op.CallGeneric) == 1)
    Assert(BldCount(&g, helios_ir.Op.Switch) == 0 && BldCount(&g, helios_ir.Op.LoadField) == 0)
}
