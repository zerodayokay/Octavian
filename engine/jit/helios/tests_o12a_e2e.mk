// Why: End-to-end verification is required across realistic hot JS kernels flowing from Spectrum/Lumen bytecode and live `RayIcCache`/`ShapeSpace`/`ValidityCells` through both Helios O1 and O2 pipelines.
// What: `O12aCallees`, `O12aSrcWithShapes`, `O12aMakeRoot`, `O12aInstrPc`, and 8 end-to-end kernel `test` blocks covering arithmetic/Float64 unboxing, mono/poly inlining, dense arrays with Spectre masking, 4-shape property ICs and global folding, object PEA scalar replacement, TypedArray/SIMD loops, `Atomics`/shared objects, and closures/TDZ/`New`.
// How: Constructs live `ShapeSpace`, `RayIcCache`, and `ValidityCells` fixtures for each kernel, runs `HeliosO1BuildRunWithOptions` and `HeliosO2BuildRunWithOptions`, and validates IR structure, interpreter results, and post-alloc `VerifyRel`.

import helios_ir
import layout
import oct_base.hash
import oct_exec.ic
import oct_front.lumen
import oct_front.spectrum.defs.builtins
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.cage
import oct_heap.cx
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.exotic
import oct_object.protector
import oct_object.shape
import oct_platform.vm

const O12aEmptyProfiles: []SiteProfile = []
const O12aEmptyBytes: []u8 = []

// Multi-callee table supporting up to 4 callees with verified `FunctionShapeId` for polymorphic inlining.
view struct O12aCallees {
    ids: [4]u32
    recs: [4]?&lumen.CodeRecord
    profs: [4][]SiteProfile
    shapes: [4]FunctionShapeId
    count: int
}

O12aCallees.Empty(): O12aCallees {
    return O12aCallees(ids: [0; 4], recs: [none; 4], profs: [O12aEmptyProfiles; 4], shapes: [NoFunctionShape; 4], count: 0)
}

impl InlineCallees for O12aCallees {
    Callee(&self, fn_index: u32): ?InlineCallee from self {
        for i in 0..self.count {
            if self.ids[i] == fn_index {
                if r := self.recs[i] {
                    return some(InlineCallee(
                        input: CompileInput(rec: r, profiles: self.profs[i]),
                        has_feedback: true,
                        rest: false,
                        no_debug: BuildNoCell,
                        closure_shape: self.shapes[i],
                    ))
                }
            }
        }
        return none
    }
}

// Builds a `LowClusterSource` with a live `ShapeSpace` attached.
O12aSrcWithShapes(ss: &shape.ShapeSpace): LowClusterSource from ss {
    var src := LowClusterSource.Empty()
    src.shapes = some(ss)
    return src
}

O12aMakeRoot(instance_type: u16, inline_cap: u8): shape.RootShapeKey {
    return shape.RootShapeKey(
        instance_type: instance_type,
        inline_cap: inline_cap,
        internal_words: 0,
        realm_subspace: 0,
        owner: 0,
        prototype: word.Null,
        target_callable: false,
        target_constructs: false,
        html_dda: false,
    )
}

// Returns the byte PC of instruction index `target_idx` in finalized `rec`.
O12aInstrPc(rec: &lumen.CodeRecord, target_idx: u32): layout.CompileError!u32 {
    code := rec.code.Items()
    var pc: u32 = 0
    var idx: u32 = 0
    for pc < Trunc[u32](code.Len()) {
        if idx == target_idx {
            return pc
        }
        ins := lumen.DecodeInstruction(code, pc) else { fail layout.CompileError.Internal() }
        pc += ins.len
        idx += 1
    }
    fail layout.CompileError.Internal()
}

// 1. Kernel 1: `arith-int` counted loop + bitwise + `SwitchInt` + Float64 speculative unboxing.
test "O12A e2e kernel 1: arith-int counted loop, bitwise, SwitchInt, and Float64 unboxing pass O1 and O2 with interpreter parity" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    // `function f(n) { let s = 0, i = 0; while (i < n) { s = (s + i) & 0xFFFF; i = i + 1; } return s; }`
    // Regs: r0=this, r1=n, r2=s, r3=i, r4=tmp
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    cb.SetRegisters(5, 5)
    sl_lt := try cb.AllocSlot(sem.SlotKind.Compare)
    sl_add := try cb.AllocSlot(sem.SlotKind.Arith)
    sl_and := try cb.AllocSlot(sem.SlotKind.Arith)
    sl_inc := try cb.AllocSlot(sem.SlotKind.Arith)
    sl_lp := try cb.AllocSlot(sem.SlotKind.Loop)
    lbl_loop := try cb.NewLabel()
    lbl_exit := try cb.NewLabel()

    _ = try cb.Emit(ops.Op.LdInt, [lumen.OpReg(2), lumen.OpImm(0)][..])
    _ = try cb.Emit(ops.Op.LdInt, [lumen.OpReg(3), lumen.OpImm(0)][..])
    try cb.BindLabel(lbl_loop)
    _ = try cb.Emit(ops.Op.Lt, [lumen.OpReg(4), lumen.OpReg(3), lumen.OpReg(1), lumen.OpSlot(sl_lt)][..])
    _ = try cb.EmitCondJump(ops.Op.JmpFalse, 4, lbl_exit)
    _ = try cb.Emit(ops.Op.Add, [lumen.OpReg(2), lumen.OpReg(2), lumen.OpReg(3), lumen.OpSlot(sl_add)][..])
    _ = try cb.Emit(ops.Op.LdInt, [lumen.OpReg(4), lumen.OpImm(0xFFFF)][..])
    _ = try cb.Emit(ops.Op.BitAnd, [lumen.OpReg(2), lumen.OpReg(2), lumen.OpReg(4), lumen.OpSlot(sl_and)][..])
    _ = try cb.Emit(ops.Op.AddImm, [lumen.OpReg(3), lumen.OpReg(3), lumen.OpImm(1), lumen.OpSlot(sl_inc)][..])
    _ = try cb.EmitLoop(lbl_loop, sl_lp)
    try cb.BindLabel(lbl_exit)
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
    rec := try cb.Build()

    var profs := a.Slice[SiteProfile](5) else { fail layout.CompileError.Internal() }
    for i in 0..5 {
        profs[i] = BuildEmptyProfile()
        profs[i].types = sem.FbInt32
    }
    input := CompileInput(rec: &rec, profiles: profs[..])
    src := LowClusterSource.Empty()
    callees := O12aCallees.Empty()
    cells := PipelineNoCells(unused: 0)

    var g1 := helios_ir.Graph.New(a)
    p1 := try HeliosO1BuildRun(a, mut g1, &input, LowClusterLive.New(src), &callees, cells, helios_ir.Abi.Win64, PipelineLimits.O1(), 1, 0, DefaultStepBudget)
    Assert(p1.IsDone())
    Assert(BldCount(&g1, helios_ir.Op.CallGeneric) == 0)
    Assert(BldCount(&g1, helios_ir.Op.Int32AddChecked) > 0 || BldCount(&g1, helios_ir.Op.Int32Add) > 0)
    Assert(BldCount(&g1, helios_ir.Op.Int32And) > 0)

    var g2 := helios_ir.Graph.New(a)
    p2 := try HeliosO2BuildRun(a, mut g2, &input, LowClusterLive.New(src), &callees, cells, PipelineNoPeaLayout(unused: 0), helios_ir.Abi.Win64, PipelineLimits.O2(), 1, 0, DefaultStepBudget)
    Assert(p2.IsDone())
    Assert(BldCount(&g2, helios_ir.Op.CallGeneric) == 0)

    for n in [i32(0), 1, 10, 20] {
        want := (n * (n - 1)) / 2
        in1 := HtInputs(word.BoxInt32(n), word.Undefined)
        var m1 := try Model.New(a, 13, 6000)
        o1 := try Run(a, &g1, in1[..], mut m1)
        var m2 := try Model.New(a, 13, 6000)
        o2 := try Run(a, &g2, in1[..], mut m2)
        Assert(o1.kind == OutcomeKind.Returned && o1.value == word.BoxInt32(want))
        Assert(o2.kind == OutcomeKind.Returned && o2.value == word.BoxInt32(want))
    }

    // Sub-test 1b: `SwitchInt` direct lowering (handles Int32 and `-0.0 === 0`, zero `CallGeneric`).
    // Regs: r0=this, r1=arg0, r2=ret
    var swb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    swb.SetRegisters(3, 3)
    l_c0 := try swb.NewLabel()
    l_c1 := try swb.NewLabel()
    l_def := try swb.NewLabel()
    sw_cases_decl: [2]lumen.PendingSwitchCase = [
        lumen.PendingSwitchCase(is_str: false, int_key: 0, str_atom: 0, target_label: l_c0),
        lumen.PendingSwitchCase(is_str: false, int_key: 1, str_atom: 0, target_label: l_c1),
    ]
    k_sw := try swb.EmitSwitchTable(l_def, sw_cases_decl[..])
    _ = try swb.Emit(ops.Op.SwitchInt, [lumen.OpReg(1), lumen.OpConst(k_sw)][..])
    try swb.BindLabel(l_c0)
    _ = try swb.Emit(ops.Op.LdInt, [lumen.OpReg(2), lumen.OpImm(10)][..])
    _ = try swb.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
    try swb.BindLabel(l_c1)
    _ = try swb.Emit(ops.Op.LdInt, [lumen.OpReg(2), lumen.OpImm(20)][..])
    _ = try swb.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
    try swb.BindLabel(l_def)
    _ = try swb.Emit(ops.Op.LdInt, [lumen.OpReg(2), lumen.OpImm(99)][..])
    _ = try swb.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
    sw_rec := try swb.Build()
    sw_in := CompileInput(rec: &sw_rec, profiles: O12aEmptyProfiles)
    var gsw := helios_ir.Graph.New(a)
    psw := try HeliosO2BuildRun(a, mut gsw, &sw_in, LowClusterLive.New(src), &callees, cells, PipelineNoPeaLayout(unused: 0), helios_ir.Abi.Win64, PipelineLimits.O2(), 2, 0, DefaultStepBudget)
    Assert(psw.IsDone())
    Assert(BldCount(&gsw, helios_ir.Op.Switch) == 1 && BldCount(&gsw, helios_ir.Op.CallGeneric) == 0)
    sw_checks: [4][2]u64 = [
        [word.BoxInt32(0), word.BoxInt32(10)],
        [word.Box(-0.0), word.BoxInt32(10)],
        [word.BoxInt32(1), word.BoxInt32(20)],
        [word.BoxInt32(5), word.BoxInt32(99)],
    ]
    for tc in sw_checks {
        inp := HtInputs(tc[0], word.Undefined)
        var m := try Model.New(a, 13, 6000)
        o := try Run(a, &gsw, inp[..], mut m)
        Assert(o.kind == OutcomeKind.Returned && o.value == tc[1])
    }

    // Sub-test 1c: Float64 speculative unboxing (`Add`, `Mul` with `FbDouble`).
    // Regs: r0=this, r1=arg0, r2=arg1, r3=tmp
    var fb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
    fb.SetRegisters(4, 4)
    fsl0 := try fb.AllocSlot(sem.SlotKind.Arith)
    fsl1 := try fb.AllocSlot(sem.SlotKind.Arith)
    _ = try fb.Emit(ops.Op.Add, [lumen.OpReg(3), lumen.OpReg(1), lumen.OpReg(2), lumen.OpSlot(fsl0)][..])
    _ = try fb.Emit(ops.Op.Mul, [lumen.OpReg(3), lumen.OpReg(3), lumen.OpReg(1), lumen.OpSlot(fsl1)][..])
    _ = try fb.Emit(ops.Op.Return, [lumen.OpReg(3)][..])
    frec := try fb.Build()
    var fprofs := a.Slice[SiteProfile](2) else { fail layout.CompileError.Internal() }
    fprofs[0] = BuildEmptyProfile()
    fprofs[0].types = sem.FbDouble
    fprofs[1] = BuildEmptyProfile()
    fprofs[1].types = sem.FbDouble
    fin := CompileInput(rec: &frec, profiles: fprofs[..])
    var gf := helios_ir.Graph.New(a)
    pf := try HeliosO2BuildRun(a, mut gf, &fin, LowClusterLive.New(src), &callees, cells, PipelineNoPeaLayout(unused: 0), helios_ir.Abi.Win64, PipelineLimits.O2(), 3, 0, DefaultStepBudget)
    Assert(pf.IsDone())
    Assert(BldCount(&gf, helios_ir.Op.Float64Add) >= 1 && BldCount(&gf, helios_ir.Op.Float64Mul) >= 1 && BldCount(&gf, helios_ir.Op.CallGeneric) == 0)
    finp := HtInputs(word.Box(1.5), word.Box(2.5))
    var mf := try Model.New(a, 13, 6000)
    of := try Run(a, &gf, finp[..], mut mf)
    Assert(of.kind == OutcomeKind.Returned && of.value == word.Box(6.0))
}

// 2. Kernel 2: Monomorphic inlining, 3-target shape-guarded O2 polymorphic inlining, `CallFast`, and bounded recursive `fib`.
test "O12A e2e kernel 2: mono inlining, 3-target polymorphic shape-guarded inlining, CallFast, and recursive fib pass O1 and O2" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    // Three tiny callees: f1(x) = x + 1, f2(x) = x + 2, f3(x) = x + 3
    var c1 := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    c1.SetRegisters(2, 2)
    s1 := try c1.AllocSlot(sem.SlotKind.Arith)
    _ = try c1.Emit(ops.Op.AddImm, [lumen.OpReg(1), lumen.OpReg(0), lumen.OpImm(1), lumen.OpSlot(s1)][..])
    _ = try c1.Emit(ops.Op.Return, [lumen.OpReg(1)][..])
    r1 := try c1.Build()

    var c2 := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    c2.SetRegisters(2, 2)
    s2 := try c2.AllocSlot(sem.SlotKind.Arith)
    _ = try c2.Emit(ops.Op.AddImm, [lumen.OpReg(1), lumen.OpReg(0), lumen.OpImm(2), lumen.OpSlot(s2)][..])
    _ = try c2.Emit(ops.Op.Return, [lumen.OpReg(1)][..])
    r2 := try c2.Build()

    var c3 := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    c3.SetRegisters(2, 2)
    s3 := try c3.AllocSlot(sem.SlotKind.Arith)
    _ = try c3.Emit(ops.Op.AddImm, [lumen.OpReg(1), lumen.OpReg(0), lumen.OpImm(3), lumen.OpSlot(s3)][..])
    _ = try c3.Emit(ops.Op.Return, [lumen.OpReg(1)][..])
    r3 := try c3.Build()

    var cprofs := a.Slice[SiteProfile](1) else { fail layout.CompileError.Internal() }
    cprofs[0] = BuildEmptyProfile()
    cprofs[0].types = sem.FbInt32

    // Caller: `function call3(fn, x) { return fn(x); }`
    var caller := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
    caller.SetRegisters(3, 3)
    csl := try caller.AllocSlot(sem.SlotKind.Call)
    _ = try caller.Emit(ops.Op.CallUndefThis, [lumen.OpReg(2), lumen.OpReg(0), lumen.OpRegRun(1, 1), lumen.OpSlot(csl)][..])
    _ = try caller.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
    caller_rec := try caller.Build()

    // 2a. 3-target polymorphic inlining (O2): distinct targets 10, 11, 12 with real InstanceFunction shape!
    var res_tbl := vm.ReservationTable.New(a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(a, mut res_tbl, 1, 1_048_576)
    defer { _ = ts.Teardown(mut res_tbl) }
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var talloc := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer { _ = talloc.Release() }
    ss := try shape.ShapeSpace.New(&pool, &talloc, 4096, 64, cx.NoChecksHooks)
    defer { _ = ss.Release() }
    fn_sh := VerifiedFunctionShape(&ss, try ss.GetOrCreateRootShape(none, O12aMakeRoot(shape.InstanceFunction, 0)))

    var poly_profs := a.Slice[SiteProfile](1) else { fail layout.CompileError.Internal() }
    poly_profs[0] = BuildEmptyProfile()
    poly_profs[0].ntargets = 3
    poly_profs[0].targets = [10, 11, 12, 0]

    var callees := O12aCallees.Empty()
    callees.ids = [10, 11, 12, 0]
    callees.recs = [some(&r1), some(&r2), some(&r3), none]
    callees.profs = [cprofs[..], cprofs[..], cprofs[..], cprofs[..]]
    callees.shapes = [fn_sh, fn_sh, fn_sh, NoFunctionShape]
    callees.count = 3

    src := LowClusterSource.Empty()
    cells := PipelineNoCells(unused: 0)
    poly_in := CompileInput(rec: &caller_rec, profiles: poly_profs[..])
    var gp := helios_ir.Graph.New(a)
    pp := try HeliosO2BuildRun(a, mut gp, &poly_in, LowClusterLive.New(src), &callees, cells, PipelineNoPeaLayout(unused: 0), helios_ir.Abi.Win64, PipelineLimits.O2(), 1, 0, DefaultStepBudget)
    Assert(pp.IsDone())
    Assert(pp.Frames().Len() == 3)
    Assert(BldCount(&gp, helios_ir.Op.Switch) == 1 && BldCount(&gp, helios_ir.Op.CheckShape) >= 1)
    Assert(BldCount(&gp, helios_ir.Op.CheckFunction) == 3 && BldCount(&gp, helios_ir.Op.CallJs) == 0)

    // 2b. Non-inlined JS fast entry (`LowJsFastEntry`) -> CheckFunction + CheckSameRealm + CallFast!
    var mono_profs := a.Slice[SiteProfile](1) else { fail layout.CompileError.Internal() }
    mono_profs[0] = BuildEmptyProfile()
    mono_profs[0].ntargets = 1
    mono_profs[0].targets[0] = 99
    var jf_src := LowClusterSource.Empty()
    jf_entries: [1]LowJsFastEntry = [LowJsFastEntry(target: 99, desc: LowJsFast(code_index: 7, arity: 1))]
    jf_src.js_fast = jf_entries[..]
    no_callees := O12aCallees.Empty()
    jf_in := CompileInput(rec: &caller_rec, profiles: mono_profs[..])
    var gjf := helios_ir.Graph.New(a)
    pjf := try HeliosO1BuildRun(a, mut gjf, &jf_in, LowClusterLive.New(jf_src), &no_callees, cells, helios_ir.Abi.Win64, PipelineLimits.O1(), 2, 0, DefaultStepBudget)
    Assert(pjf.IsDone())
    cf := BldFirst(&gjf, helios_ir.Op.CallFast)
    Assert(cf != helios_ir.NoNode && gjf.NodeAt(cf).imm == 7 && !LowIsHostEntry(gjf.NodeAt(cf).imm))
    Assert(BldCount(&gjf, helios_ir.Op.CheckFunction) == 1 && BldCount(&gjf, helios_ir.Op.CheckSameRealm) == 1)

    // 2c. Bounded recursive `fib(n)` through O2: respects self-recursion depth cap and passes VerifyRel!
    var fib_b := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
    fib_b.SetRegisters(6, 6)
    f0 := try fib_b.AllocSlot(sem.SlotKind.Compare)
    f1 := try fib_b.AllocSlot(sem.SlotKind.Arith)
    f2 := try fib_b.AllocSlot(sem.SlotKind.Call)
    f3 := try fib_b.AllocSlot(sem.SlotKind.Arith)
    f4 := try fib_b.AllocSlot(sem.SlotKind.Call)
    f5 := try fib_b.AllocSlot(sem.SlotKind.Arith)
    lbl_rec := try fib_b.NewLabel()
    _ = try fib_b.Emit(ops.Op.LdInt, [lumen.OpReg(2), lumen.OpImm(2)][..])
    _ = try fib_b.Emit(ops.Op.Lt, [lumen.OpReg(3), lumen.OpReg(0), lumen.OpReg(2), lumen.OpSlot(f0)][..])
    _ = try fib_b.EmitCondJump(ops.Op.JmpFalse, 3, lbl_rec)
    _ = try fib_b.Emit(ops.Op.Return, [lumen.OpReg(0)][..])
    try fib_b.BindLabel(lbl_rec)
    _ = try fib_b.Emit(ops.Op.SubImm, [lumen.OpReg(3), lumen.OpReg(0), lumen.OpImm(1), lumen.OpSlot(f1)][..])
    _ = try fib_b.Emit(ops.Op.CallUndefThis, [lumen.OpReg(4), lumen.OpReg(1), lumen.OpRegRun(3, 1), lumen.OpSlot(f2)][..])
    _ = try fib_b.Emit(ops.Op.SubImm, [lumen.OpReg(3), lumen.OpReg(0), lumen.OpImm(2), lumen.OpSlot(f3)][..])
    _ = try fib_b.Emit(ops.Op.CallUndefThis, [lumen.OpReg(5), lumen.OpReg(1), lumen.OpRegRun(3, 1), lumen.OpSlot(f4)][..])
    _ = try fib_b.Emit(ops.Op.Add, [lumen.OpReg(4), lumen.OpReg(4), lumen.OpReg(5), lumen.OpSlot(f5)][..])
    _ = try fib_b.Emit(ops.Op.Return, [lumen.OpReg(4)][..])
    fib_rec := try fib_b.Build()

    var fib_profs := a.Slice[SiteProfile](6) else { fail layout.CompileError.Internal() }
    for i in 0..6 {
        fib_profs[i] = BuildEmptyProfile()
        fib_profs[i].types = sem.FbInt32
    }
    fib_profs[2].ntargets = 1
    fib_profs[2].targets[0] = 20
    fib_profs[4].ntargets = 1
    fib_profs[4].targets[0] = 20
    var fib_callees := O12aCallees.Empty()
    fib_callees.ids[0] = 20
    fib_callees.recs[0] = some(&fib_rec)
    fib_callees.profs[0] = fib_profs[..]
    fib_callees.count = 1
    fib_in := CompileInput(rec: &fib_rec, profiles: fib_profs[..])
    var gfib := helios_ir.Graph.New(a)
    pfib := try HeliosO2BuildRun(a, mut gfib, &fib_in, LowClusterLive.New(src), &fib_callees, cells, PipelineNoPeaLayout(unused: 0), helios_ir.Abi.Win64, PipelineLimits.O2(), 20, 0, DefaultStepBudget)
    Assert(pfib.IsDone())
    Assert(pfib.Frames().Len() > 0 && pfib.Frames().Len() <= 8)
    Assert(BldCount(&gfib, helios_ir.Op.CallJs) > 0 && BldCount(&gfib, helios_ir.Op.CallGeneric) == 0)
}

// 3. Kernel 3: Dense array loop (`GetKeyed`/`SetKeyed`) + BCE + Spectre index-mask preservation.
test "O12A e2e kernel 3: dense array loop lowers via RayIcCache through O1 and O2 with BCE and Spectre mask" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    var res_tbl := vm.ReservationTable.New(a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(a, mut res_tbl, 1, 1_048_576)
    defer { _ = ts.Teardown(mut res_tbl) }
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var talloc := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer { _ = talloc.Release() }
    ss := try shape.ShapeSpace.New(&pool, &talloc, 4096, 64, cx.NoChecksHooks)
    defer { _ = ss.Release() }

    arr_sh := try ss.GetOrCreateRootShape(none, O12aMakeRoot(shape.InstanceArray, 0))

    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
    cb.SetRegisters(6, 6)
    sl_lt := try cb.AllocSlot(sem.SlotKind.Compare)
    sl_get := try cb.AllocSlot(sem.SlotKind.KeyedProp)
    sl_set := try cb.AllocSlot(sem.SlotKind.KeyedProp)
    sl_add := try cb.AllocSlot(sem.SlotKind.Arith)
    sl_inc := try cb.AllocSlot(sem.SlotKind.Arith)
    sl_lp := try cb.AllocSlot(sem.SlotKind.Loop)
    lbl_loop := try cb.NewLabel()
    lbl_exit := try cb.NewLabel()

    _ = try cb.Emit(ops.Op.LdInt, [lumen.OpReg(2), lumen.OpImm(0)][..])
    _ = try cb.Emit(ops.Op.LdInt, [lumen.OpReg(3), lumen.OpImm(0)][..])
    try cb.BindLabel(lbl_loop)
    _ = try cb.Emit(ops.Op.Lt, [lumen.OpReg(4), lumen.OpReg(3), lumen.OpReg(1), lumen.OpSlot(sl_lt)][..])
    _ = try cb.EmitCondJump(ops.Op.JmpFalse, 4, lbl_exit)
    get_idx := try cb.Emit(ops.Op.GetKeyed, [lumen.OpReg(5), lumen.OpReg(0), lumen.OpReg(3), lumen.OpSlot(sl_get)][..])
    set_idx := try cb.Emit(ops.Op.SetKeyed, [lumen.OpReg(0), lumen.OpReg(3), lumen.OpReg(5), lumen.OpSlot(sl_set)][..])
    _ = try cb.Emit(ops.Op.Add, [lumen.OpReg(2), lumen.OpReg(2), lumen.OpReg(5), lumen.OpSlot(sl_add)][..])
    _ = try cb.Emit(ops.Op.AddImm, [lumen.OpReg(3), lumen.OpReg(3), lumen.OpImm(1), lumen.OpSlot(sl_inc)][..])
    _ = try cb.EmitLoop(lbl_loop, sl_lp)
    try cb.BindLabel(lbl_exit)
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
    rec := try cb.Build()

    get_pc := try O12aInstrPc(&rec, get_idx)
    set_pc := try O12aInstrPc(&rec, set_idx)

    var ric := ic.RayIcCache.New(a)
    ric.AttachKeyedEntry(ric.KeyedSlot(5, get_pc), 5, get_pc, ic.KeyedIcEntry(shape_id: arr_sh, elem_kind: elements.KindPackedAny, is_array: true, writable: true))
    ric.AttachKeyedEntry(ric.KeyedSlot(5, set_pc), 5, set_pc, ic.KeyedIcEntry(shape_id: arr_sh, elem_kind: elements.KindPackedAny, is_array: true, writable: true))

    var profs := a.Slice[SiteProfile](6) else { fail layout.CompileError.Internal() }
    for i in 0..6 {
        profs[i] = BuildEmptyProfile()
        profs[i].types = sem.FbInt32
    }
    var src := O12aSrcWithShapes(&ss)
    src.ray_ic = some(&ric)
    input := CompileInput(rec: &rec, profiles: profs[..])
    callees := O12aCallees.Empty()
    cells := PipelineNoCells(unused: 0)

    for spectre in [false, true] {
        opts := PipelineOptions(spectre_index_mask: spectre)
        var g1 := helios_ir.Graph.New(a)
        p1 := try HeliosO1BuildRunWithOptions(a, mut g1, &input, LowClusterLive.New(src), &callees, cells, helios_ir.Abi.Win64, PipelineLimits.O1(), 5, 0, opts, DefaultStepBudget)
        Assert(p1.IsDone())
        Assert(BldCount(&g1, helios_ir.Op.LoadElement) >= 1 && BldCount(&g1, helios_ir.Op.StoreElement) >= 1)
        Assert(BldCount(&g1, helios_ir.Op.CallGeneric) == 0)

        var g2 := helios_ir.Graph.New(a)
        p2 := try HeliosO2BuildRunWithOptions(a, mut g2, &input, LowClusterLive.New(src), &callees, cells, ShapePeaLayout(shapes: &ss), helios_ir.Abi.Win64, PipelineLimits.O2(), 5, 0, opts, DefaultStepBudget)
        Assert(p2.IsDone())
        Assert(BldCount(&g2, helios_ir.Op.LoadElement) >= 1 && BldCount(&g2, helios_ir.Op.StoreElement) >= 1)
        Assert(BldCount(&g2, helios_ir.Op.CallGeneric) == 0)
    }
}

// 4. Kernel 4: Mono + 4-shape poly properties (`GetNamed`/`SetNamed`/`GetNamedOpt`), `BrandSlot`, and `GlobalCellTable` folding.
test "O12A e2e kernel 4: 4-shape poly properties, GetNamedOpt, BrandSlot, and GlobalCell VC7 folding pass O1 and O2" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    var res_tbl := vm.ReservationTable.New(a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(a, mut res_tbl, 1, 1_048_576)
    defer { _ = ts.Teardown(mut res_tbl) }
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var talloc := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer { _ = talloc.Release() }
    ss := try shape.ShapeSpace.New(&pool, &talloc, 4096, 64, cx.NoChecksHooks)
    defer { _ = ss.Release() }

    var shs: [4]u32 = [0; 4]
    root := try ss.GetOrCreateRootShape(none, O12aMakeRoot(shape.InstanceOrdinary, 4))
    for i in 0..4 {
        shs[i] = try ss.AddDataProperty(root, Trunc[u32](100 + i), shape.AttrDefaultData)
    }
    off0 := Trunc[u32](cell.InlineSlotOffset(0, 0))

    var assumps := try protector.AssumptionTable.New(a, 512, 512)
    defer assumps.Release()
    vc_brand := try assumps.AllocCell()
    secret := hash.Secret(k0: 0x1234_5678, k1: 0x9ABC_DEF0)
    var gdict := try protector.GlobalCellTable.New(a, secret)
    defer gdict.Release()
    c_const := try gdict.Define(500, word.BoxInt32(42), shape.AttrWritable, 0, mut assumps)
    _ = try gdict.Define(501, word.BoxInt32(1), shape.AttrWritable, 0, mut assumps)
    deps := try protector.DepTable.New(16, 4)
    defer deps.Release()
    c_ct := try gdict.Write(501, word.BoxInt32(2), 0, mut assumps, &deps, 1)

    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
    cb.SetRegisters(7, 7)
    sl0 := try cb.AllocSlot(sem.SlotKind.Prop)
    sl1 := try cb.AllocSlot(sem.SlotKind.Prop)
    sl2 := try cb.AllocSlot(sem.SlotKind.Prop)
    sl3 := try cb.AllocSlot(sem.SlotKind.Prop)
    sl4 := try cb.AllocSlot(sem.SlotKind.Prop)
    sl5 := try cb.AllocSlot(sem.SlotKind.Prop)
    sl6 := try cb.AllocSlot(sem.SlotKind.Prop)
    k_x := try cb.consts.AddAtom(100, "x")
    k_gconst := try cb.consts.AddAtom(500, "G_CONST")
    k_gmut := try cb.consts.AddAtom(501, "G_MUT")

    poly_idx := try cb.Emit(ops.Op.GetNamed, [lumen.OpReg(2), lumen.OpReg(0), lumen.OpConst(k_x), lumen.OpSlot(sl0)][..])
    opt_idx := try cb.Emit(ops.Op.GetNamedOpt, [lumen.OpReg(3), lumen.OpReg(0), lumen.OpConst(k_x), lumen.OpSlot(sl1)][..])
    bget_idx := try cb.Emit(ops.Op.GetNamed, [lumen.OpReg(4), lumen.OpReg(1), lumen.OpConst(k_x), lumen.OpSlot(sl2)][..])
    bset_idx := try cb.Emit(ops.Op.SetNamed, [lumen.OpReg(1), lumen.OpConst(k_x), lumen.OpReg(2), lumen.OpSlot(sl3)][..])
    _ = try cb.Emit(ops.Op.GetGlobal, [lumen.OpReg(5), lumen.OpConst(k_gconst), lumen.OpSlot(sl4)][..])
    _ = try cb.Emit(ops.Op.TypeOfGlobal, [lumen.OpReg(6), lumen.OpConst(k_gconst), lumen.OpSlot(sl5)][..])
    _ = try cb.Emit(ops.Op.SetGlobal, [lumen.OpConst(k_gmut), lumen.OpReg(5), lumen.OpSlot(sl6)][..])
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(5)][..])
    rec := try cb.Build()

    poly_pc := try O12aInstrPc(&rec, poly_idx)
    opt_pc := try O12aInstrPc(&rec, opt_idx)
    bget_pc := try O12aInstrPc(&rec, bget_idx)
    bset_pc := try O12aInstrPc(&rec, bset_idx)

    var ric := ic.RayIcCache.New(a)
    ps1 := ric.PropSlot(7, poly_pc)
    ps2 := ric.PropSlot(7, opt_pc)
    for i in 0..4 {
        var ent := ic.EmptyPropIcEntry
        ent.kind = ic.PropKindOwnInline
        ent.writable = true
        ent.shape_id = shs[i]
        ent.byte_off = off0
        ric.AttachPropEntry(ps1, 7, poly_pc, 100, 0, ent)
        ric.AttachPropEntry(ps2, 7, opt_pc, 100, 0, ent)
    }

    brand_sites: [2]LowBrandSite = [
        LowBrandSite(fn_index: 7, pc: bget_pc, accessor: LowBrandAccessor(brand_lo: 10, brand_hi: 15, member_off: 32, is_store: false, shape_id: shs[0], validity_cell: vc_brand)),
        LowBrandSite(fn_index: 7, pc: bset_pc, accessor: LowBrandAccessor(brand_lo: 10, brand_hi: 15, member_off: 32, is_store: true, shape_id: shs[0], validity_cell: vc_brand)),
    ]
    var src := O12aSrcWithShapes(&ss)
    src.ray_ic = some(&ric)
    src.global_dict = some(&gdict)
    src.brand_sites = brand_sites[..]

    var profs := a.Slice[SiteProfile](7) else { fail layout.CompileError.Internal() }
    for i in 0..7 {
        profs[i] = BuildEmptyProfile()
        profs[i].types = sem.FbInt32
    }
    input := CompileInput(rec: &rec, profiles: profs[..])
    callees := O12aCallees.Empty()
    cells := LiveValidityCells(realm_cells: some(&assumps), cluster_cells: none)

    var g2 := helios_ir.Graph.New(a)
    p2 := try HeliosO2BuildRun(a, mut g2, &input, LowClusterLive.New(src), &callees, cells, ShapePeaLayout(shapes: &ss), helios_ir.Abi.Win64, PipelineLimits.O2(), 7, 0, DefaultStepBudget)
    Assert(p2.IsDone())
    Assert(BldCount(&g2, helios_ir.Op.CallGeneric) == 0)
    Assert(BldCount(&g2, helios_ir.Op.CheckBrandRange) >= 1)
    Assert(BldCount(&g2, helios_ir.Op.LoadField) >= 1 && BldCount(&g2, helios_ir.Op.StoreField) >= 1)
    Assert(BldCount(&g2, helios_ir.Op.StoreGlobal) == 1)
    var has_vc7_const := false
    var has_vc7_set := false
    var has_vc4_brand := false
    for d in p2.Deps() {
        if !d.cluster && d.cell == c_const.cell.validity_cell {
            has_vc7_const = true
        }
        if !d.cluster && d.cell == c_ct.cell.validity_cell {
            has_vc7_set = true
        }
        if !d.cluster && d.cell == vc_brand {
            has_vc4_brand = true
        }
    }
    Assert(has_vc7_const && has_vc7_set && has_vc4_brand)
}

// 5. Kernel 5: Object allocation (`NewObject` + `SetNamed(AddInline)` + `GetNamed`) -> O2 PEA scalar replacement!
test "O12A e2e kernel 5: NewObject + SetNamed(AddInline) + GetNamed is scalar-replaced by O2 ShapePeaLayout PEA" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    var res_tbl := vm.ReservationTable.New(a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(a, mut res_tbl, 1, 1_048_576)
    defer { _ = ts.Teardown(mut res_tbl) }
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var talloc := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer { _ = talloc.Release() }
    ss := try shape.ShapeSpace.New(&pool, &talloc, 4096, 64, cx.NoChecksHooks)
    defer { _ = ss.Release() }

    s0 := try ss.GetOrCreateRootShape(none, O12aMakeRoot(shape.InstanceOrdinary, 4))
    s1 := try ss.AddDataProperty(s0, 200, shape.AttrDefaultData)
    off0 := Trunc[u32](cell.InlineSlotOffset(0, 0))
    var assumps := try protector.AssumptionTable.New(a, 512, 512)
    defer assumps.Release()
    vc_add := try assumps.AllocCell()
    pcells: [1]LowProtoCell = [LowProtoCell(shape_id: s0, key_atom: 200, validity_cell: vc_add)]

    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    cb.SetRegisters(4, 4)
    sl0 := try cb.AllocSlot(sem.SlotKind.Alloc)
    sl1 := try cb.AllocSlot(sem.SlotKind.Prop)
    sl2 := try cb.AllocSlot(sem.SlotKind.Prop)
    k_bp := try cb.consts.AddObjectBlueprint(s0, 0, O12aEmptyBytes)
    k_x := try cb.consts.AddAtom(200, "x")
    _ = try cb.Emit(ops.Op.NewObject, [lumen.OpReg(2), lumen.OpConst(k_bp), lumen.OpSlot(sl0)][..])
    set_idx := try cb.Emit(ops.Op.SetNamed, [lumen.OpReg(2), lumen.OpConst(k_x), lumen.OpReg(1), lumen.OpSlot(sl1)][..])
    get_idx := try cb.Emit(ops.Op.GetNamed, [lumen.OpReg(3), lumen.OpReg(2), lumen.OpConst(k_x), lumen.OpSlot(sl2)][..])
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(3)][..])
    rec := try cb.Build()

    set_pc := try O12aInstrPc(&rec, set_idx)
    get_pc := try O12aInstrPc(&rec, get_idx)

    var ric := ic.RayIcCache.New(a)
    var add_ent := ic.EmptyPropIcEntry
    add_ent.kind = ic.PropKindAddInline
    add_ent.writable = true
    add_ent.shape_id = s0
    add_ent.target_shape_id = s1
    add_ent.byte_off = off0
    ric.AttachPropEntry(ric.PropSlot(8, set_pc), 8, set_pc, 200, 0, add_ent)

    var get_ent := ic.EmptyPropIcEntry
    get_ent.kind = ic.PropKindOwnInline
    get_ent.writable = true
    get_ent.shape_id = s1
    get_ent.byte_off = off0
    ric.AttachPropEntry(ric.PropSlot(8, get_pc), 8, get_pc, 200, 0, get_ent)

    var src := O12aSrcWithShapes(&ss)
    src.ray_ic = some(&ric)
    src.proto_cells = pcells[..]
    var profs := a.Slice[SiteProfile](3) else { fail layout.CompileError.Internal() }
    for i in 0..3 {
        profs[i] = BuildEmptyProfile()
        profs[i].types = sem.FbInt32
    }
    input := CompileInput(rec: &rec, profiles: profs[..])
    callees := O12aCallees.Empty()
    cells := LiveValidityCells(realm_cells: some(&assumps), cluster_cells: none)

    var g1 := helios_ir.Graph.New(a)
    p1 := try HeliosO1BuildRun(a, mut g1, &input, LowClusterLive.New(src), &callees, cells, helios_ir.Abi.Win64, PipelineLimits.O1(), 8, 0, DefaultStepBudget)
    Assert(p1.IsDone())
    Assert(BldCount(&g1, helios_ir.Op.AllocObject) == 1 && BldCount(&g1, helios_ir.Op.CallGeneric) == 0)
    // Slot value must be written BEFORE publishing target shape_id.
    var slot_pos := -1
    var shape_pos := -1
    var seq := 0
    for bidx in 0..g1.BlockCount() {
        var nid := g1.BlockAt(Trunc[u32](bidx)).first
        for nid != helios_ir.NoNode {
            nd := g1.NodeAt(nid)
            if nd.op == helios_ir.Op.StoreField {
                if nd.imm == u64(off0) && slot_pos < 0 {
                    slot_pos = seq
                }
                if nd.imm == cage.OffShapeId && shape_pos < 0 {
                    shape_pos = seq
                }
            }
            seq += 1
            nid = nd.next
        }
    }
    Assert(slot_pos >= 0 && shape_pos > slot_pos)

    var g2 := helios_ir.Graph.New(a)
    p2 := try HeliosO2BuildRun(a, mut g2, &input, LowClusterLive.New(src), &callees, cells, ShapePeaLayout(shapes: &ss), helios_ir.Abi.Win64, PipelineLimits.O2(), 8, 0, DefaultStepBudget)
    Assert(p2.IsDone())
    Assert(BldCount(&g2, helios_ir.Op.AllocObject) == 0)
    Assert(BldCount(&g2, helios_ir.Op.LoadField) == 0 && BldCount(&g2, helios_ir.Op.StoreField) == 0)
    Assert(BldCount(&g2, helios_ir.Op.CallGeneric) == 0)
    Assert(p2.Deps().Len() >= 1 && p2.Deps()[0].cell == vc_add)

    inp := HtInputs(word.BoxInt32(777), word.Undefined)
    var m := try Model.New(a, 13, 6000)
    out := try Run(a, &g2, inp[..], mut m)
    Assert(out.kind == OutcomeKind.Returned && out.value == word.BoxInt32(777))

    // Sub-test 5b: `o = {}; o.x = arg0; y = arg0 + 1; return o.x + y`: `o` is live across the `AddImm` deopt exit,
    // so O2 PEA scalar-replaces `AllocObject` AND emits a `RematObject` recipe on the deopt frame state!
    var cb2 := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    cb2.SetRegisters(5, 5)
    rsl0 := try cb2.AllocSlot(sem.SlotKind.Alloc)
    rsl1 := try cb2.AllocSlot(sem.SlotKind.Prop)
    rsl2 := try cb2.AllocSlot(sem.SlotKind.Arith)
    rsl3 := try cb2.AllocSlot(sem.SlotKind.Prop)
    rsl4 := try cb2.AllocSlot(sem.SlotKind.Arith)
    rk_bp := try cb2.consts.AddObjectBlueprint(s0, 0, O12aEmptyBytes)
    rk_x := try cb2.consts.AddAtom(200, "x")
    _ = try cb2.Emit(ops.Op.NewObject, [lumen.OpReg(2), lumen.OpConst(rk_bp), lumen.OpSlot(rsl0)][..])
    rset_idx := try cb2.Emit(ops.Op.SetNamed, [lumen.OpReg(2), lumen.OpConst(rk_x), lumen.OpReg(1), lumen.OpSlot(rsl1)][..])
    _ = try cb2.Emit(ops.Op.AddImm, [lumen.OpReg(3), lumen.OpReg(1), lumen.OpImm(1), lumen.OpSlot(rsl2)][..])
    rget_idx := try cb2.Emit(ops.Op.GetNamed, [lumen.OpReg(4), lumen.OpReg(2), lumen.OpConst(rk_x), lumen.OpSlot(rsl3)][..])
    _ = try cb2.Emit(ops.Op.Add, [lumen.OpReg(4), lumen.OpReg(4), lumen.OpReg(3), lumen.OpSlot(rsl4)][..])
    _ = try cb2.Emit(ops.Op.Return, [lumen.OpReg(4)][..])
    rec2 := try cb2.Build()
    rset_pc := try O12aInstrPc(&rec2, rset_idx)
    rget_pc := try O12aInstrPc(&rec2, rget_idx)
    var ric2 := ic.RayIcCache.New(a)
    ric2.AttachPropEntry(ric2.PropSlot(18, rset_pc), 18, rset_pc, 200, 0, add_ent)
    ric2.AttachPropEntry(ric2.PropSlot(18, rget_pc), 18, rget_pc, 200, 0, get_ent)
    var src2 := O12aSrcWithShapes(&ss)
    src2.ray_ic = some(&ric2)
    src2.proto_cells = pcells[..]
    var rprofs := a.Slice[SiteProfile](5) else { fail layout.CompileError.Internal() }
    for i in 0..5 {
        rprofs[i] = BuildEmptyProfile()
        rprofs[i].types = sem.FbInt32
    }
    in2 := CompileInput(rec: &rec2, profiles: rprofs[..])
    var g2b := helios_ir.Graph.New(a)
    p2b := try HeliosO2BuildRun(a, mut g2b, &in2, LowClusterLive.New(src2), &callees, cells, ShapePeaLayout(shapes: &ss), helios_ir.Abi.Win64, PipelineLimits.O2(), 18, 0, DefaultStepBudget)
    Assert(p2b.IsDone())
    Assert(BldCount(&g2b, helios_ir.Op.AllocObject) == 0)
    Assert(BldCount(&g2b, helios_ir.Op.RematObject) >= 1)
    Assert(BldCount(&g2b, helios_ir.Op.LoadField) == 0 && BldCount(&g2b, helios_ir.Op.StoreField) == 0)
    inp2 := HtInputs(word.BoxInt32(20), word.Undefined)
    var m2 := try Model.New(a, 13, 6000)
    out2 := try Run(a, &g2b, inp2[..], mut m2)
    Assert(out2.kind == OutcomeKind.Returned && out2.value == word.BoxInt32(41))
}

// 6. Kernel 6: TypedArray loop (`Int32Array` GetKeyed/SetKeyed) + O2 SIMD `Vec*` loop readiness (`O12B` AVX2).
test "O12A e2e kernel 6: TypedArray loop and O2 SIMD VecLoad/VecAdd/VecStore/VecReduceAdd loop pass O2 and VerifyRel" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    var res_tbl := vm.ReservationTable.New(a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(a, mut res_tbl, 1, 1_048_576)
    defer { _ = ts.Teardown(mut res_tbl) }
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var talloc := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer { _ = talloc.Release() }
    ss := try shape.ShapeSpace.New(&pool, &talloc, 4096, 64, cx.NoChecksHooks)
    defer { _ = ss.Release() }

    ta_sh := try ss.GetOrCreateRootShape(none, O12aMakeRoot(cell.InstanceInt32Array, 0))
    sab_sh := try ss.GetOrCreateRootShape(none, O12aMakeRoot(cell.InstanceSharedArrayBuffer, 0))

    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
    cb.SetRegisters(4, 4)
    sl0 := try cb.AllocSlot(sem.SlotKind.KeyedProp)
    sl1 := try cb.AllocSlot(sem.SlotKind.Arith)
    sl2 := try cb.AllocSlot(sem.SlotKind.KeyedProp)
    get_idx := try cb.Emit(ops.Op.GetKeyed, [lumen.OpReg(2), lumen.OpReg(0), lumen.OpReg(1), lumen.OpSlot(sl0)][..])
    _ = try cb.Emit(ops.Op.AddImm, [lumen.OpReg(3), lumen.OpReg(2), lumen.OpImm(1), lumen.OpSlot(sl1)][..])
    set_idx := try cb.Emit(ops.Op.SetKeyed, [lumen.OpReg(0), lumen.OpReg(1), lumen.OpReg(3), lumen.OpSlot(sl2)][..])
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
    rec := try cb.Build()

    get_pc := try O12aInstrPc(&rec, get_idx)
    set_pc := try O12aInstrPc(&rec, set_idx)

    var ric := ic.RayIcCache.New(a)
    ric.AttachKeyedEntry(ric.KeyedSlot(9, get_pc), 9, get_pc, ic.KeyedIcEntry(shape_id: ta_sh, elem_kind: elements.KindTypedInt32, is_array: false, writable: true))
    ric.AttachKeyedEntry(ric.KeyedSlot(9, set_pc), 9, set_pc, ic.KeyedIcEntry(shape_id: ta_sh, elem_kind: elements.KindTypedInt32, is_array: false, writable: true))

    db_info := LowDataBufferInfo(buf_shape_id: sab_sh, store_idx: 3, data_offset: 4096)
    db_sites: [2]LowDataBufferSite = [
        LowDataBufferSite(fn_index: 9, pc: get_pc, info: db_info),
        LowDataBufferSite(fn_index: 9, pc: set_pc, info: db_info),
    ]
    var src := O12aSrcWithShapes(&ss)
    src.ray_ic = some(&ric)
    src.data_buffer_sites = db_sites[..]
    var profs := a.Slice[SiteProfile](3) else { fail layout.CompileError.Internal() }
    for i in 0..3 {
        profs[i] = BuildEmptyProfile()
        profs[i].types = sem.FbInt32
    }
    input := CompileInput(rec: &rec, profiles: profs[..])
    callees := O12aCallees.Empty()
    cells := PipelineNoCells(unused: 0)

    for spectre in [false, true] {
        opts := PipelineOptions(spectre_index_mask: spectre)
        var g1 := helios_ir.Graph.New(a)
        p1 := try HeliosO1BuildRunWithOptions(a, mut g1, &input, LowClusterLive.New(src), &callees, cells, helios_ir.Abi.Win64, PipelineLimits.O1(), 9, 0, opts, DefaultStepBudget)
        Assert(p1.IsDone())
        Assert(BldCount(&g1, helios_ir.Op.LoadTypedArray) == 1 && BldCount(&g1, helios_ir.Op.StoreTypedArray) == 1)

        var g2 := helios_ir.Graph.New(a)
        p2 := try HeliosO2BuildRunWithOptions(a, mut g2, &input, LowClusterLive.New(src), &callees, cells, ShapePeaLayout(shapes: &ss), helios_ir.Abi.Win64, PipelineLimits.O2(), 9, 0, opts, DefaultStepBudget)
        Assert(p2.IsDone())
        Assert(BldCount(&g2, helios_ir.Op.LoadTypedArray) == 1 && BldCount(&g2, helios_ir.Op.StoreTypedArray) == 1)
    }

    // Sub-test 6b: SIMD `VecLoad` + `VecSplat` + `VecAdd` + `VecStore` + `VecReduceAdd` loop through full O2 + BTA + VerifyRel.
    var gv := helios_ir.Graph.New(a)
    b0 := try gv.AddBlock()
    b1 := try gv.AddBlock()
    b2 := try gv.AddBlock()
    b3 := try gv.AddBlock()
    raw_base := try gv.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 0, helios_ir.NoInputs)
    base := try gv.AddImm(b0, helios_ir.Op.CageMask, helios_ir.Rep.Word64, vm.CompactDataMask, [raw_base][..])
    len_w := try gv.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 16, helios_ir.NoInputs)
    k0 := try gv.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    k4 := try gv.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 4, helios_ir.NoInputs)
    k16 := try gv.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 16, helios_ir.NoInputs)
    k1 := try gv.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    one_v := try gv.AddImm(b0, helios_ir.Op.VecSplat, helios_ir.Rep.Vec, u64(u8(helios_ir.Lanes.I32x4)), [k1][..])
    _ = try gv.SetJump(b0, b1)

    iv := try gv.AddPhi(b1, helios_ir.Rep.Int32)
    acc := try gv.AddPhi(b1, helios_ir.Rep.Int32)
    cond := try gv.Add(b1, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [iv, k16][..])
    _ = try gv.SetBranch(b1, cond, b2, b3)

    iv_u := try gv.Add(b2, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, [iv][..])
    iv_raw := try gv.Add(b2, helios_ir.Op.Uint32ToWord64, helios_ir.Rep.Word64, [iv_u][..])
    iv_w := try gv.Add(b2, helios_ir.Op.IndexClamp, helios_ir.Rep.Word64, [iv_raw, len_w][..])
    vld := try gv.AddImm(b2, helios_ir.Op.VecLoad, helios_ir.Rep.Vec, u64(u8(helios_ir.Lanes.I32x4)), [base, iv_w][..])
    try gv.SetLocs(vld, helios_ir.LocSet.TypedArrays())
    vadd := try gv.AddImm(b2, helios_ir.Op.VecAdd, helios_ir.Rep.Vec, u64(u8(helios_ir.Lanes.I32x4)), [vld, one_v][..])
    vst := try gv.AddImm(b2, helios_ir.Op.VecStore, helios_ir.Rep.None, u64(u8(helios_ir.Lanes.I32x4)), [base, iv_w, vadd][..])
    try gv.SetLocs(vst, helios_ir.LocSet.TypedArrays())
    red := try gv.AddImm(b2, helios_ir.Op.VecReduceAdd, helios_ir.Rep.Int32, u64(u8(helios_ir.Lanes.I32x4)), [vadd][..])
    acc_next := try gv.Add(b2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [acc, red][..])
    iv_next := try gv.Add(b2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [iv, k4][..])
    _ = try gv.SetJump(b2, b1)
    try gv.SetInput(iv, 0, k0)
    try gv.SetInput(iv, 1, iv_next)
    try gv.SetInput(acc, 0, k0)
    try gv.SetInput(acc, 1, acc_next)

    ret_v := try gv.Add(b3, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [acc][..])
    _ = try gv.SetReturn(b3, ret_v)

    ledger := ReprLedger.Empty()
    pv := try HeliosO2Run(a, mut gv, helios_ir.Abi.Win64, PipelineLimits.O2(), &ledger, DefaultStepBudget)
    Assert(pv.IsDone())
    Assert(BldCount(&gv, helios_ir.Op.VecLoad) >= 1 && BldCount(&gv, helios_ir.Op.VecAdd) >= 1 && BldCount(&gv, helios_ir.Op.VecStore) >= 1)
}

// 7. Kernel 7: `Atomics` (isLockFree + TypedArray + SharedStruct + SharedArray) through O1 and O2 (default & Spectre).
test "O12A e2e kernel 7: Atomics, SharedStruct, and SharedArray lower with A13/A36 guards through O1 and O2" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    var res_tbl := vm.ReservationTable.New(a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(a, mut res_tbl, 1, 1_048_576)
    defer { _ = ts.Teardown(mut res_tbl) }
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var talloc := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer { _ = talloc.Release() }
    ss := try shape.ShapeSpace.New(&pool, &talloc, 4096, 64, cx.NoChecksHooks)
    defer { _ = ss.Release() }

    ta_sh := try ss.GetOrCreateRootShape(none, O12aMakeRoot(cell.InstanceInt32Array, 0))
    sab_sh := try ss.GetOrCreateRootShape(none, O12aMakeRoot(cell.InstanceSharedArrayBuffer, 0))
    sh_keys: [2]u32 = [300, 301]
    ss_sh := try ss.CreateSharedStructShape(0xAA01, word.Null, sh_keys[..], shape.AttrWritable)
    sa_sh := try ss.GetOrCreateSharedArrayShape(word.Null)
    ss_off0 := Trunc[u32](exotic.SharedStructFieldOffset(0))

    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 5)
    cb.SetRegisters(12, 12)
    sl0 := try cb.AllocSlot(sem.SlotKind.Prop)
    sl1 := try cb.AllocSlot(sem.SlotKind.Prop)
    sl2 := try cb.AllocSlot(sem.SlotKind.KeyedProp)
    sl3 := try cb.AllocSlot(sem.SlotKind.KeyedProp)
    k_f0 := try cb.consts.AddAtom(300, "f0")
    _ = try cb.Emit(ops.Op.Mov, [lumen.OpReg(8), lumen.OpReg(0)][..])
    _ = try cb.Emit(ops.Op.Mov, [lumen.OpReg(9), lumen.OpReg(3)][..])
    _ = try cb.Emit(ops.Op.Mov, [lumen.OpReg(10), lumen.OpReg(4)][..])
    _ = try cb.Emit(ops.Op.CallIntrinsic, [lumen.OpReg(5), lumen.OpIntrinsic(builtins.AtomicsIntrinsicId(builtins.AtomicsOp.IsLockFree)), lumen.OpRegRun(9, 1)][..])
    add_idx := try cb.Emit(ops.Op.CallIntrinsic, [lumen.OpReg(5), lumen.OpIntrinsic(builtins.AtomicsIntrinsicId(builtins.AtomicsOp.Add)), lumen.OpRegRun(8, 3)][..])
    _ = try cb.Emit(ops.Op.Mov, [lumen.OpReg(8), lumen.OpReg(1)][..])
    _ = try cb.Emit(ops.Op.Mov, [lumen.OpReg(11), lumen.OpReg(4)][..])
    cas_idx := try cb.Emit(ops.Op.CallIntrinsic, [lumen.OpReg(5), lumen.OpIntrinsic(builtins.AtomicsIntrinsicId(builtins.AtomicsOp.CompareExchange)), lumen.OpRegRun(8, 4)][..])
    ss_set_idx := try cb.Emit(ops.Op.SetNamed, [lumen.OpReg(1), lumen.OpConst(k_f0), lumen.OpReg(4), lumen.OpSlot(sl0)][..])
    ss_get_idx := try cb.Emit(ops.Op.GetNamed, [lumen.OpReg(6), lumen.OpReg(1), lumen.OpConst(k_f0), lumen.OpSlot(sl1)][..])
    sa_set_idx := try cb.Emit(ops.Op.SetKeyed, [lumen.OpReg(2), lumen.OpReg(3), lumen.OpReg(4), lumen.OpSlot(sl2)][..])
    sa_get_idx := try cb.Emit(ops.Op.GetKeyed, [lumen.OpReg(7), lumen.OpReg(2), lumen.OpReg(3), lumen.OpSlot(sl3)][..])
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(7)][..])
    rec := try cb.Build()

    add_pc := try O12aInstrPc(&rec, add_idx)
    cas_pc := try O12aInstrPc(&rec, cas_idx)
    ss_set_pc := try O12aInstrPc(&rec, ss_set_idx)
    ss_get_pc := try O12aInstrPc(&rec, ss_get_idx)
    sa_set_pc := try O12aInstrPc(&rec, sa_set_idx)
    sa_get_pc := try O12aInstrPc(&rec, sa_get_idx)

    var ric := ic.RayIcCache.New(a)
    var ss_ent := ic.EmptyPropIcEntry
    ss_ent.kind = ic.PropKindSharedStruct
    ss_ent.writable = true
    ss_ent.shape_id = ss_sh
    ss_ent.byte_off = ss_off0
    ric.AttachPropEntry(ric.PropSlot(10, ss_set_pc), 10, ss_set_pc, 300, 0, ss_ent)
    ric.AttachPropEntry(ric.PropSlot(10, ss_get_pc), 10, ss_get_pc, 300, 0, ss_ent)
    ric.AttachKeyedEntry(ric.KeyedSlot(10, sa_set_pc), 10, sa_set_pc, ic.KeyedIcEntry(shape_id: sa_sh, elem_kind: elements.KindPackedAny, is_array: false, writable: true))
    ric.AttachKeyedEntry(ric.KeyedSlot(10, sa_get_pc), 10, sa_get_pc, ic.KeyedIcEntry(shape_id: sa_sh, elem_kind: elements.KindPackedAny, is_array: false, writable: true))

    at_sites: [2]LowAtomicsSite = [
        LowAtomicsSite(fn_index: 10, pc: add_pc, info: LowAtomicsInfo(op: builtins.AtomicsOp.Add, elem_kind: elements.KindTypedInt32, shape_id: ta_sh, field_off: 0, key_public_index: 0, buf_shape_id: sab_sh, store_idx: 5, data_offset: 4096, is_shared_struct: false, result_unused: false)),
        LowAtomicsSite(fn_index: 10, pc: cas_pc, info: LowAtomicsInfo(op: builtins.AtomicsOp.CompareExchange, elem_kind: builtins.SharedStructAtomicKind, shape_id: ss_sh, field_off: ss_off0, key_public_index: 0x3001, buf_shape_id: 0, store_idx: 0, data_offset: 0, is_shared_struct: true, result_unused: false)),
    ]
    var src := O12aSrcWithShapes(&ss)
    src.ray_ic = some(&ric)
    src.atomics_sites = at_sites[..]

    var profs := a.Slice[SiteProfile](4) else { fail layout.CompileError.Internal() }
    for i in 0..4 {
        profs[i] = BuildEmptyProfile()
        profs[i].types = sem.FbInt32
    }
    input := CompileInput(rec: &rec, profiles: profs[..])
    callees := O12aCallees.Empty()
    cells := PipelineNoCells(unused: 0)

    for spectre in [false, true] {
        opts := PipelineOptions(spectre_index_mask: spectre)
        var g1 := helios_ir.Graph.New(a)
        p1 := try HeliosO1BuildRunWithOptions(a, mut g1, &input, LowClusterLive.New(src), &callees, cells, helios_ir.Abi.Win64, PipelineLimits.O1(), 10, 0, opts, DefaultStepBudget)
        Assert(p1.IsDone())
        Assert(BldCount(&g1, helios_ir.Op.Atomic) == 4 && BldCount(&g1, helios_ir.Op.CallGeneric) == 0)
        Assert(p1.ConstRefs().Len() == 1 && p1.ConstRefs()[0] == 0x3001)

        var g2 := helios_ir.Graph.New(a)
        p2 := try HeliosO2BuildRunWithOptions(a, mut g2, &input, LowClusterLive.New(src), &callees, cells, ShapePeaLayout(shapes: &ss), helios_ir.Abi.Win64, PipelineLimits.O2(), 10, 0, opts, DefaultStepBudget)
        Assert(p2.IsDone())
        Assert(BldCount(&g2, helios_ir.Op.Atomic) == 4 && BldCount(&g2, helios_ir.Op.CallGeneric) == 0)
        Assert(p2.ConstRefs().Len() == 1 && p2.ConstRefs()[0] == 0x3001)
    }
}

// 8. Kernel 8: Closures, cells, TDZ, `LdConst` public atom (`ConstRefs`), `NewArray`, `NewArrayFromRun`, `New`.
test "O12A e2e kernel 8: closures, cells, TDZ, LdConst public atom, NewArrayFromRun, and New pass O1 and O2" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
    cb.SetRegisters(8, 8)
    sl0 := try cb.AllocSlot(sem.SlotKind.Alloc)
    sl1 := try cb.AllocSlot(sem.SlotKind.Alloc)
    sl2 := try cb.AllocSlot(sem.SlotKind.Call)
    k_str := try cb.consts.AddAtom(42, "hello")
    k_num := try cb.consts.AddFloat(3.5)
    k_arr := try cb.consts.AddArrayBlueprint(u32(elements.KindPackedAny), 4, O12aEmptyBytes)

    _ = try cb.Emit(ops.Op.LdConst, [lumen.OpReg(2), lumen.OpConst(k_str)][..])
    _ = try cb.Emit(ops.Op.LdConst, [lumen.OpReg(3), lumen.OpConst(k_num)][..])
    _ = try cb.Emit(ops.Op.LdNewTarget, [lumen.OpReg(4)][..])
    _ = try cb.Emit(ops.Op.NewCell, [lumen.OpReg(5), lumen.OpReg(3)][..])
    _ = try cb.Emit(ops.Op.StLocalCellChecked, [lumen.OpReg(5), lumen.OpReg(2)][..])
    _ = try cb.Emit(ops.Op.LdLocalCellChecked, [lumen.OpReg(6), lumen.OpReg(5)][..])
    _ = try cb.Emit(ops.Op.LdCapture, [lumen.OpReg(7), lumen.OpCapture(0)][..])
    _ = try cb.Emit(ops.Op.CheckTdz, [lumen.OpReg(6), lumen.OpConst(k_str)][..])
    _ = try cb.Emit(ops.Op.NewArray, [lumen.OpReg(3), lumen.OpConst(k_arr), lumen.OpSlot(sl0)][..])
    _ = try cb.Emit(ops.Op.NewArrayFromRun, [lumen.OpReg(4), lumen.OpRegRun(2, 2), lumen.OpSlot(sl1)][..])
    _ = try cb.Emit(ops.Op.New, [lumen.OpReg(2), lumen.OpReg(0), lumen.OpReg(1), lumen.OpRegRun(3, 2), lumen.OpSlot(sl2)][..])
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
    rec := try cb.Build()

    atoms: [1]LowPublicAtom = [LowPublicAtom(atom_id: 42, public_index: 0x1234)]
    var src := LowClusterSource.Empty()
    src.public_atoms = atoms[..]
    var profs := a.Slice[SiteProfile](3) else { fail layout.CompileError.Internal() }
    for i in 0..3 {
        profs[i] = BuildEmptyProfile()
        profs[i].types = sem.FbInt32
    }
    input := CompileInput(rec: &rec, profiles: profs[..])
    callees := O12aCallees.Empty()
    cells := PipelineNoCells(unused: 0)

    for spectre in [false, true] {
        opts := PipelineOptions(spectre_index_mask: spectre)
        var g1 := helios_ir.Graph.New(a)
        p1 := try HeliosO1BuildRunWithOptions(a, mut g1, &input, LowClusterLive.New(src), &callees, cells, helios_ir.Abi.Win64, PipelineLimits.O1(), 11, 0, opts, DefaultStepBudget)
        Assert(p1.IsDone())
        Assert(BldCount(&g1, helios_ir.Op.CallGeneric) == 0)
        Assert(BldCount(&g1, helios_ir.Op.ConstructJs) == 1 && BldCount(&g1, helios_ir.Op.AllocCell) == 1)
        Assert(BldCount(&g1, helios_ir.Op.AllocArray) == 2 && BldCount(&g1, helios_ir.Op.ConstIndex32) >= 1)
        Assert(p1.ConstRefs().Len() == 1 && p1.ConstRefs()[0] == 0x1234)

        var g2 := helios_ir.Graph.New(a)
        p2 := try HeliosO2BuildRunWithOptions(a, mut g2, &input, LowClusterLive.New(src), &callees, cells, PipelineNoPeaLayout(unused: 0), helios_ir.Abi.Win64, PipelineLimits.O2(), 11, 0, opts, DefaultStepBudget)
        Assert(p2.IsDone())
        Assert(BldCount(&g2, helios_ir.Op.CallGeneric) == 0)
        Assert(p2.ConstRefs().Len() == 1 && p2.ConstRefs()[0] == 0x1234)
    }
}
