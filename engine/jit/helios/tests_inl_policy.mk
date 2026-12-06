// Why: The inlining policy must enforce exact bytecode size, depth, total budget, feedback, recursion, and function-kind bounds for both Helios O1 and O2.
// What: `InlRecord`, `InlCalleeOf`, `InlNoProfiles`, `InlCaller`, `InlCheck`, and 4 `test` blocks testing policy acceptance at bounds and refusal one unit past them.
// How: Exercises `InlineLimits` directly at boundary values (size, depth, total nodes, missing records, `eval`/`with` flags, and profile feedback) and confirms refused sites remain `CallGeneric`.

import helios_ir
import layout
import oct_front.lumen
import oct_front.spectrum.ops

// A record from `cb` whose bytecode is `n` bytes (the policy reads only the length and the flags).
InlRecord(cb: mut lumen.CodeBuilder, n: int, flags: u16): layout.CompileError!lumen.CodeRecord from cb {
    cb.SetFlags(flags)
    _ = cb.Emit(ops.Op.Return, [lumen.OpReg(0)][..]) else { fail layout.CompileError.Internal() }
    var rec := cb.Build() else { fail layout.CompileError.Internal() }
    rec.code.Resize(n, 0) else { fail layout.CompileError.Internal() }
    return rec
}

// A callee with record `rec`, feedback, no rest parameter.
InlCalleeOf(rec: &lumen.CodeRecord): InlineCallee from rec {
    return InlineCallee(input: CompileInput(rec: rec, profiles: InlNoProfiles), has_feedback: true, rest: false, no_debug: BuildNoCell, closure_shape: NoFunctionShape)
}

const InlNoProfiles: []SiteProfile = []

// A caller at `depth`, function 1, not recursive, whose compiled function has `root` bytes and `total` inlined.
InlCaller(depth: u8, root: u32, total: u32): InlineCaller {
    return InlineCaller(depth: depth, fn_index: 1, self_level: 0, root_bytes: root, total: total)
}

// The callee check of `rec` as function 7 with 2 arguments from `caller` under `limits`.
InlCheck(limits: &InlineLimits, caller: &InlineCaller, rec: &lumen.CodeRecord): InlineRefusal {
    c := InlCalleeOf(rec)
    return InlineCalleeCheck(limits, caller, 7, &c, 2, 0)
}

test "L5-08 inlining policy: the site conditions admit at their bounds and refuse past them" (sys: &System) {
    o1 := InlineLimitsO1()
    o2 := InlineLimitsO2()
    var p := BuildEmptyProfile()
    // No target, one, two: O1 inlines one only; O2 up to four; a megamorphic site never.
    Assert(InlineSiteCheck(&o1, &p, 0) == InlineRefusal.Targets)
    p.ntargets = 1
    Assert(InlineSiteCheck(&o1, &p, 0) == InlineRefusal.Inlined)
    p.ntargets = 2
    Assert(InlineSiteCheck(&o1, &p, 0) == InlineRefusal.Targets)
    Assert(InlineSiteCheck(&o2, &p, 0) == InlineRefusal.Inlined)
    p.ntargets = 4
    Assert(InlineSiteCheck(&o2, &p, 0) == InlineRefusal.Inlined)
    p.ntargets = BuildMegamorphic
    Assert(InlineSiteCheck(&o2, &p, 0) == InlineRefusal.Targets)
    // The ledger: Function or SameRealm refuse any site; IcMiss only a polymorphic one; another kind none.
    p.ntargets = 1
    Assert(InlineSiteCheck(&o1, &p, BuildLedgerBit(helios_ir.CheckKind.Function)) == InlineRefusal.Ledger)
    Assert(InlineSiteCheck(&o1, &p, BuildLedgerBit(helios_ir.CheckKind.SameRealm)) == InlineRefusal.Ledger)
    Assert(InlineSiteCheck(&o1, &p, BuildLedgerBit(helios_ir.CheckKind.IcMiss)) == InlineRefusal.Inlined)
    Assert(InlineSiteCheck(&o1, &p, BuildLedgerBit(helios_ir.CheckKind.Int32)) == InlineRefusal.Inlined)
    p.ntargets = 2
    Assert(InlineSiteCheck(&o2, &p, BuildLedgerBit(helios_ir.CheckKind.IcMiss)) == InlineRefusal.Ledger)
}

test "L5-08 inlining policy: callee size, depth and totals admit at their bounds and refuse past them" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    o1 := InlineLimitsO1()
    o2 := InlineLimitsO2()
    var cb_r96 := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 2)
    r96 := try InlRecord(mut cb_r96, 96, 0)
    var cb_r97 := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 2)
    r97 := try InlRecord(mut cb_r97, 97, 0)
    var cb_r512 := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 2)
    r512 := try InlRecord(mut cb_r512, 512, 0)
    var cb_r513 := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 2)
    r513 := try InlRecord(mut cb_r513, 513, 0)
    big := InlCaller(0, 100_000, 0)
    // The callee's bytecode: 96 bytes in O1, 512 in O2.
    Assert(InlCheck(&o1, &big, &r96) == InlineRefusal.Inlined)
    Assert(InlCheck(&o1, &big, &r97) == InlineRefusal.CalleeSize)
    Assert(InlCheck(&o2, &big, &r512) == InlineRefusal.Inlined)
    Assert(InlCheck(&o2, &big, &r513) == InlineRefusal.CalleeSize)
    // Depth: a callee at depth 3 (O1) or 6 (O2), not one deeper.
    Assert(InlCheck(&o1, &InlCaller(2, 100_000, 0), &r96) == InlineRefusal.Inlined)
    Assert(InlCheck(&o1, &InlCaller(3, 100_000, 0), &r96) == InlineRefusal.Depth)
    Assert(InlCheck(&o2, &InlCaller(5, 100_000, 0), &r96) == InlineRefusal.Inlined)
    Assert(InlCheck(&o2, &InlCaller(6, 100_000, 0), &r96) == InlineRefusal.Depth)
    // The ratio: four (O1) or eight (O2) times a 30-byte compiled function.
    Assert(InlCheck(&o1, &InlCaller(0, 30, 24), &r96) == InlineRefusal.Inlined)
    Assert(InlCheck(&o1, &InlCaller(0, 30, 25), &r96) == InlineRefusal.TotalRatio)
    Assert(InlCheck(&o2, &InlCaller(0, 30, 144), &r96) == InlineRefusal.Inlined)
    Assert(InlCheck(&o2, &InlCaller(0, 30, 145), &r96) == InlineRefusal.TotalRatio)
    // The byte limit: 2,000 (O1) and 10,000 (O2) inlined bytes.
    Assert(InlCheck(&o1, &InlCaller(0, 100_000, 1904), &r96) == InlineRefusal.Inlined)
    Assert(InlCheck(&o1, &InlCaller(0, 100_000, 1905), &r96) == InlineRefusal.TotalBytes)
    Assert(InlCheck(&o2, &InlCaller(0, 100_000, 9488), &r512) == InlineRefusal.Inlined)
    Assert(InlCheck(&o2, &InlCaller(0, 100_000, 9489), &r512) == InlineRefusal.TotalBytes)
    // A polymorphic site's earlier arms count toward the totals.
    c := InlCalleeOf(&r96)
    Assert(InlineCalleeCheck(&o1, &InlCaller(0, 100_000, 1800), 7, &c, 2, 104) == InlineRefusal.Inlined)
    Assert(InlineCalleeCheck(&o1, &InlCaller(0, 100_000, 1800), 7, &c, 2, 105) == InlineRefusal.TotalBytes)
}

test "L5-08 inlining policy: recursion, feedback, kinds, eval, with and the frames an inline cannot give" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    o1 := InlineLimitsO1()
    big := InlCaller(0, 100_000, 0)
    var cb_r := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 2)
    r := try InlRecord(mut cb_r, 20, 0)
    // One level of self-recursion: function 1 inlines itself once, and that copy does not.
    var self0 := big
    var c := InlCalleeOf(&r)
    Assert(InlineCalleeCheck(&o1, &self0, 1, &c, 2, 0) == InlineRefusal.Inlined)
    self0.self_level = 1
    Assert(InlineCalleeCheck(&o1, &self0, 1, &c, 2, 0) == InlineRefusal.Recursion)
    Assert(InlineCalleeCheck(&o1, &self0, 7, &c, 2, 0) == InlineRefusal.Inlined)
    // A callee whose feedback table does not exist.
    c.has_feedback = false
    Assert(InlineCalleeCheck(&o1, &big, 7, &c, 2, 0) == InlineRefusal.NoFeedback)
    // Kinds whose call does more than run their bytecode: generators, async functions, class constructors.
    var cb_gen := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Generator, 2)
    rgen := try InlRecord(mut cb_gen, 20, 0)
    var cb_ctor := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.BaseCtor, 2)
    rctor := try InlRecord(mut cb_ctor, 20, 0)
    var cb_arrow := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Arrow, 2)
    rarrow := try InlRecord(mut cb_arrow, 20, 0)
    Assert(InlCheck(&o1, &big, &rgen) == InlineRefusal.Kind && InlCheck(&o1, &big, &rctor) == InlineRefusal.Kind)
    Assert(InlCheck(&o1, &big, &rarrow) == InlineRefusal.Inlined)
    // Direct eval and with.
    var cb_re := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 2)
    re := try InlRecord(mut cb_re, 20, lumen.FlagHasDirectEval | lumen.FlagUsesDynEnv)
    var cb_rw := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 2)
    rw := try InlRecord(mut cb_rw, 20, lumen.FlagUsesDynEnv)
    Assert(InlCheck(&o1, &big, &re) == InlineRefusal.DirectEval)
    Assert(InlCheck(&o1, &big, &rw) == InlineRefusal.With)
    // `arguments`: unmapped with no more arguments than parameters is inlined; mapped, more arguments, or a rest
    // parameter are not.
    var cb_ru := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 2)
    ru := try InlRecord(mut cb_ru, 20, lumen.FlagArgsUnmapped)
    var cb_rm := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 2)
    rm := try InlRecord(mut cb_rm, 20, lumen.FlagArgsMapped)
    cu := InlCalleeOf(&ru)
    Assert(InlineCalleeCheck(&o1, &big, 7, &cu, 2, 0) == InlineRefusal.Inlined)
    Assert(InlineCalleeCheck(&o1, &big, 7, &cu, 3, 0) == InlineRefusal.Unsupported)
    Assert(InlCheck(&o1, &big, &rm) == InlineRefusal.Unsupported)
    var cr := InlCalleeOf(&r)
    cr.rest = true
    Assert(InlineCalleeCheck(&o1, &big, 7, &cr, 2, 0) == InlineRefusal.Unsupported)
}

test "L5-08 inlining policy: a target with no code record is refused, and a refused site stays a call" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var ccb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 3)
    try InlEmitCaller(mut ccb, 2)
    caller := try ccb.Build()
    var gcb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 2)
    try InlEmitAdd(mut gcb)
    callee := try gcb.Build()
    gprofs := try InlTestProfiles(&arena, 2)
    fns := [InlTestFn(index: 7, rec: &callee, profiles: gprofs[..], has_feedback: true, rest: false, no_debug: BuildNoCell)]
    table := InlTestTable(fns: fns[..])
    o1 := InlineLimitsO1()
    big := InlCaller(0, 100_000, 0)
    p8 := InlTestCallProfile([u32(8)][..])
    Assert(InlineDecide(&o1, &big, &table, &p8, 0, 2) == InlineRefusal.NoCallee)
    p7 := InlTestCallProfile([u32(7)][..])
    Assert(InlineDecide(&o1, &big, &table, &p7, 0, 2) == InlineRefusal.Inlined)
    // With `Function` in the call's ledger the build keeps the generic call and inlines nothing.
    cprofs := try InlTestProfiles(&arena, 1)
    cprofs[0] = p7
    cprofs[0].ledger = BuildLedgerBit(helios_ir.CheckKind.Function)
    var g := helios_ir.Graph.New(&arena)
    p := try InlBuild(&arena, &caller, cprofs[..], &table, o1, BuildNoCell, BuildNoCell, mut g, DefaultStepBudget)
    Assert(p.Frames().Len() == 0 && BldCount(&g, helios_ir.Op.CallGeneric) == 1 && BldCount(&g, helios_ir.Op.CheckFunction) == 0)
}
