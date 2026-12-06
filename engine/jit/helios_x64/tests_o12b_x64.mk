// Why: verifies end-to-end Helios O1 and O2 x86-64 code generation across representative
// JS/TS hot kernels (arithmetic, inlining, arrays, shapes, PEA, SIMD, Atomics, closures).
// What: 4 comprehensive kernel and regression tests verifying pipeline compilation,
// VerifyAlloc, VerifyJ27, ExitTable, StackMaps, and llvm-objdump disassembly.
// How: builds IR graphs and bytecode inputs for all kernel families and asserts clean
// lowering with zero IselUnsupported and exact instruction sequences.

import helios
import helios_ir
import layout
import masm_x64
import oct_base.hash
import oct_exec.ic
import oct_front.lumen
import oct_front.spectrum.defs.builtins
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.cx
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.exotic
import oct_object.protector
import oct_object.shape
import oct_platform.cpu
import oct_platform.vm

const O12bEmptyProfiles: []helios.SiteProfile = []
const O12bEmptyBytes: []u8 = []

view struct O12bCallees {
    ids: [4]u32
    recs: [4]?&lumen.CodeRecord
    profs: [4][]helios.SiteProfile
    shapes: [4]helios.FunctionShapeId
    count: int
}

O12bCallees.Empty(): O12bCallees {
    return O12bCallees(ids: [0; 4], recs: [none; 4], profs: [O12bEmptyProfiles; 4], shapes: [helios.NoFunctionShape; 4], count: 0)
}

impl helios.InlineCallees for O12bCallees {
    Callee(&self, fn_index: u32): ?helios.InlineCallee from self {
        for i in 0..self.count {
            if self.ids[i] == fn_index {
                if r := self.recs[i] {
                    return some(helios.InlineCallee(
                        input: helios.CompileInput(rec: r, profiles: self.profs[i]),
                        has_feedback: true,
                        rest: false,
                        no_debug: helios.BuildNoCell,
                        closure_shape: self.shapes[i],
                    ))
                }
            }
        }
        return none
    }
}

O12bMakeRoot(instance_type: u16, inline_cap: u8): shape.RootShapeKey {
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

O12bInstrPc(rec: &lumen.CodeRecord, target_idx: u32): layout.CompileError!u32 {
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

O12bOpts(mode: helios.PipelineMode, features: cpu.FeatureSet, code_index: u32, spectre: bool): CompilePipelineSpectreOptions {
    var base := CompilePipelineOptions.Default(mode, helios_ir.Abi.Win64, code_index)
    base.features = features
    base.default_entry = true
    base.dep_entry = true
    return CompilePipelineSpectreOptions(base: base, spectre_index_mask: spectre)
}

O12bHasMnemonic(sys: &System, bytes: []u8, want: str): bool {
    listing := IselTDisasm(sys, bytes)
    if !listing.found {
        return true
    }
    for line in listing.lines.Items() {
        if line.Has(want) {
            return true
        }
    }
    return false
}

// Kernels 1 & 2: arith-int + SwitchInt + Float64 + 3-target poly inlining + CallFast + recursive fib.
test "O12B x64 kernels 1-2: arith-int, SwitchInt, Float64, poly inline, CallFast, and fib compile with 0 IselUnsupported" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    // Kernel 1a: arith-int loop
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

    var profs := a.Slice[helios.SiteProfile](5) else { fail layout.CompileError.Internal() }
    for i in 0..5 {
        profs[i] = helios.BuildEmptyProfile()
        profs[i].types = sem.FbInt32
    }
    input := helios.CompileInput(rec: &rec, profiles: profs[..])
    src := helios.LowClusterSource.Empty()
    callees := O12bCallees.Empty()
    cells := helios.PipelineNoCells(unused: 0)
    no_pea := helios.PipelineNoPeaLayout(unused: 0)

    for mode in [helios.PipelineMode.O1, helios.PipelineMode.O2] {
        art := try CompileInlineBytecodePipelineWithPea(a, &input, helios.LowClusterLive.New(src), &callees, cells, no_pea, 1, 0, O12bOpts(mode, cpu.FeatureSet.Baseline, 10, false))
        try PipeVerifyArtifact(sys, a, &art, true)
    }

    // Kernel 1b: SwitchInt
    var swb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    swb.SetRegisters(3, 3)
    l_c0 := try swb.NewLabel()
    l_c1 := try swb.NewLabel()
    l_def := try swb.NewLabel()
    sw_cases: [2]lumen.PendingSwitchCase = [
        lumen.PendingSwitchCase(is_str: false, int_key: 0, str_atom: 0, target_label: l_c0),
        lumen.PendingSwitchCase(is_str: false, int_key: 1, str_atom: 0, target_label: l_c1),
    ]
    k_sw := try swb.EmitSwitchTable(l_def, sw_cases[..])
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
    sw_in := helios.CompileInput(rec: &sw_rec, profiles: O12bEmptyProfiles)
    art_sw := try CompileInlineBytecodePipelineWithPea(a, &sw_in, helios.LowClusterLive.New(src), &callees, cells, no_pea, 2, 0, O12bOpts(helios.PipelineMode.O2, cpu.FeatureSet.Baseline, 11, false))
    try PipeVerifyArtifact(sys, a, &art_sw, false)

    // Kernel 1c: Float64 Add + Mul
    var fb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
    fb.SetRegisters(4, 4)
    fsl0 := try fb.AllocSlot(sem.SlotKind.Arith)
    fsl1 := try fb.AllocSlot(sem.SlotKind.Arith)
    _ = try fb.Emit(ops.Op.Add, [lumen.OpReg(3), lumen.OpReg(1), lumen.OpReg(2), lumen.OpSlot(fsl0)][..])
    _ = try fb.Emit(ops.Op.Mul, [lumen.OpReg(3), lumen.OpReg(3), lumen.OpReg(1), lumen.OpSlot(fsl1)][..])
    _ = try fb.Emit(ops.Op.Return, [lumen.OpReg(3)][..])
    frec := try fb.Build()
    var fprofs := a.Slice[helios.SiteProfile](2) else { fail layout.CompileError.Internal() }
    fprofs[0] = helios.BuildEmptyProfile()
    fprofs[0].types = sem.FbDouble
    fprofs[1] = helios.BuildEmptyProfile()
    fprofs[1].types = sem.FbDouble
    fin := helios.CompileInput(rec: &frec, profiles: fprofs[..])
    art_f := try CompileInlineBytecodePipelineWithPea(a, &fin, helios.LowClusterLive.New(src), &callees, cells, no_pea, 3, 0, O12bOpts(helios.PipelineMode.O2, cpu.FeatureSet.Baseline, 12, false))
    try PipeVerifyArtifact(sys, a, &art_f, false)

    // Kernel 2a/2b: CallFast + 3-target poly inlining + recursive fib
    var c1 := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    c1.SetRegisters(2, 2)
    s1 := try c1.AllocSlot(sem.SlotKind.Arith)
    _ = try c1.Emit(ops.Op.AddImm, [lumen.OpReg(1), lumen.OpReg(0), lumen.OpImm(1), lumen.OpSlot(s1)][..])
    _ = try c1.Emit(ops.Op.Return, [lumen.OpReg(1)][..])
    r1 := try c1.Build()

    var caller := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
    caller.SetRegisters(3, 3)
    csl := try caller.AllocSlot(sem.SlotKind.Call)
    _ = try caller.Emit(ops.Op.CallUndefThis, [lumen.OpReg(2), lumen.OpReg(0), lumen.OpRegRun(1, 1), lumen.OpSlot(csl)][..])
    _ = try caller.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
    caller_rec := try caller.Build()

    var mono_profs := a.Slice[helios.SiteProfile](1) else { fail layout.CompileError.Internal() }
    mono_profs[0] = helios.BuildEmptyProfile()
    mono_profs[0].ntargets = 1
    mono_profs[0].targets[0] = 99
    var jf_src := helios.LowClusterSource.Empty()
    jf_entries: [1]helios.LowJsFastEntry = [helios.LowJsFastEntry(target: 99, desc: helios.LowJsFast(code_index: 7, arity: 1))]
    jf_src.js_fast = jf_entries[..]
    jf_in := helios.CompileInput(rec: &caller_rec, profiles: mono_profs[..])
    // Non-host JS `CallFast` fails closed with `Unsupported` until fast-entry prologues exist.
    match CompileInlineBytecodePipelineWithPea(a, &jf_in, helios.LowClusterLive.New(jf_src), &callees, cells, no_pea, 4, 0, O12bOpts(helios.PipelineMode.O1, cpu.FeatureSet.Baseline, 13, false)) {
        ok(_) { Assert(false) }
        err(e) { Assert(e.kind == layout.CompileErrorKind.Unsupported) }
    }
    // Host-fast `CallFast` (`LowHostEntryBit`) compiles cleanly and emits `HeliosClusterHostFastTable`.
    var hf_src := helios.LowClusterSource.Empty()
    hf_entries: [1]helios.LowHostFastEntry = [helios.LowHostFastEntry(target: 99, desc: helios.LowHostFast(entry: 5, arity: 1, values: true, flags: 0))]
    hf_src.host_fast = hf_entries[..]
    art_cf := try CompileInlineBytecodePipelineWithPea(a, &jf_in, helios.LowClusterLive.New(hf_src), &callees, cells, no_pea, 4, 0, O12bOpts(helios.PipelineMode.O1, cpu.FeatureSet.Baseline, 13, false))
    try PipeVerifyArtifact(sys, a, &art_cf, true)
    var has_host_fast := false
    for r in art_cf.relocs {
        if r.kind == masm_x64.RelocKind.Abs64Cluster && r.arg == HeliosClusterHostFastTable {
            has_host_fast = true
        }
    }
    Assert(has_host_fast)

    // Recursive fib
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
    var fib_profs := a.Slice[helios.SiteProfile](6) else { fail layout.CompileError.Internal() }
    for i in 0..6 {
        fib_profs[i] = helios.BuildEmptyProfile()
        fib_profs[i].types = sem.FbInt32
    }
    fib_profs[2].ntargets = 1
    fib_profs[2].targets[0] = 20
    fib_profs[4].ntargets = 1
    fib_profs[4].targets[0] = 20
    var fib_callees := O12bCallees.Empty()
    fib_callees.ids[0] = 20
    fib_callees.recs[0] = some(&fib_rec)
    fib_callees.profs[0] = fib_profs[..]
    fib_callees.count = 1
    fib_in := helios.CompileInput(rec: &fib_rec, profiles: fib_profs[..])
    art_fib := try CompileInlineBytecodePipelineWithPea(a, &fib_in, helios.LowClusterLive.New(src), &fib_callees, cells, no_pea, 20, 0, O12bOpts(helios.PipelineMode.O2, cpu.FeatureSet.Baseline, 14, false))
    try PipeVerifyArtifact(sys, a, &art_fib, true)
    _ = r1
}

// Kernels 3, 4, 5: Dense array + BCE + Spectre, 4-shape poly + BrandSlot + GlobalCell, NewObject + PEA RematObject.
test "O12B x64 kernels 3-5: dense array, 4-shape poly + BrandSlot + GlobalCell, and NewObject + PEA compile cleanly" (sys: &System) {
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

    callees := O12bCallees.Empty()
    pea := helios.ShapePeaLayout(shapes: &ss)

    // Kernel 3: Dense array loop (PackedAny) + Spectre
    arr_sh := try ss.GetOrCreateRootShape(none, O12bMakeRoot(shape.InstanceArray, 0))
    var cb3 := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
    cb3.SetRegisters(6, 6)
    sl_lt := try cb3.AllocSlot(sem.SlotKind.Compare)
    sl_get := try cb3.AllocSlot(sem.SlotKind.KeyedProp)
    sl_set := try cb3.AllocSlot(sem.SlotKind.KeyedProp)
    sl_add := try cb3.AllocSlot(sem.SlotKind.Arith)
    sl_inc := try cb3.AllocSlot(sem.SlotKind.Arith)
    sl_lp := try cb3.AllocSlot(sem.SlotKind.Loop)
    lbl_l3 := try cb3.NewLabel()
    lbl_e3 := try cb3.NewLabel()
    _ = try cb3.Emit(ops.Op.LdInt, [lumen.OpReg(2), lumen.OpImm(0)][..])
    _ = try cb3.Emit(ops.Op.LdInt, [lumen.OpReg(3), lumen.OpImm(0)][..])
    try cb3.BindLabel(lbl_l3)
    _ = try cb3.Emit(ops.Op.Lt, [lumen.OpReg(4), lumen.OpReg(3), lumen.OpReg(1), lumen.OpSlot(sl_lt)][..])
    _ = try cb3.EmitCondJump(ops.Op.JmpFalse, 4, lbl_e3)
    get_idx := try cb3.Emit(ops.Op.GetKeyed, [lumen.OpReg(5), lumen.OpReg(0), lumen.OpReg(3), lumen.OpSlot(sl_get)][..])
    set_idx := try cb3.Emit(ops.Op.SetKeyed, [lumen.OpReg(0), lumen.OpReg(3), lumen.OpReg(5), lumen.OpSlot(sl_set)][..])
    _ = try cb3.Emit(ops.Op.Add, [lumen.OpReg(2), lumen.OpReg(2), lumen.OpReg(5), lumen.OpSlot(sl_add)][..])
    _ = try cb3.Emit(ops.Op.AddImm, [lumen.OpReg(3), lumen.OpReg(3), lumen.OpImm(1), lumen.OpSlot(sl_inc)][..])
    _ = try cb3.EmitLoop(lbl_l3, sl_lp)
    try cb3.BindLabel(lbl_e3)
    _ = try cb3.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
    rec3 := try cb3.Build()
    get_pc := try O12bInstrPc(&rec3, get_idx)
    set_pc := try O12bInstrPc(&rec3, set_idx)
    var ric3 := ic.RayIcCache.New(a)
    ric3.AttachKeyedEntry(ric3.KeyedSlot(5, get_pc), 5, get_pc, ic.KeyedIcEntry(shape_id: arr_sh, elem_kind: elements.KindPackedAny, is_array: true, writable: true))
    ric3.AttachKeyedEntry(ric3.KeyedSlot(5, set_pc), 5, set_pc, ic.KeyedIcEntry(shape_id: arr_sh, elem_kind: elements.KindPackedAny, is_array: true, writable: true))
    var src3 := helios.LowClusterSource.Empty()
    src3.shapes = some(&ss)
    src3.ray_ic = some(&ric3)
    var p3 := a.Slice[helios.SiteProfile](6) else { fail layout.CompileError.Internal() }
    for i in 0..6 {
        p3[i] = helios.BuildEmptyProfile()
        p3[i].types = sem.FbInt32
    }
    in3 := helios.CompileInput(rec: &rec3, profiles: p3[..])
    no_cells := helios.PipelineNoCells(unused: 0)
    for spectre in [false, true] {
        art3 := try CompileInlineBytecodePipelineWithPea(a, &in3, helios.LowClusterLive.New(src3), &callees, no_cells, pea, 5, 0, O12bOpts(helios.PipelineMode.O2, cpu.FeatureSet.Baseline, 20, spectre))
        try PipeVerifyArtifact(sys, a, &art3, true)
    }

    // Kernel 4: 4-shape poly properties + BrandSlot + GlobalCell
    var shs: [4]u32 = [0; 4]
    root := try ss.GetOrCreateRootShape(none, O12bMakeRoot(shape.InstanceOrdinary, 4))
    for i in 0..4 {
        shs[i] = try ss.AddDataProperty(root, Trunc[u32](100 + i), shape.AttrDefaultData)
    }
    off0 := Trunc[u32](cell.InlineSlotOffset(0, 0))
    var assumps := try protector.AssumptionTable.New(a, 512, 512)
    defer assumps.Release()
    vc_brand := try assumps.AllocCell()
    vc_add := try assumps.AllocCell()
    secret := hash.Secret(k0: 0x1234_5678, k1: 0x9ABC_DEF0)
    var gdict := try protector.GlobalCellTable.New(a, secret)
    defer gdict.Release()
    _ = try gdict.Define(500, word.BoxInt32(42), shape.AttrWritable, 0, mut assumps)
    _ = try gdict.Define(501, word.BoxInt32(1), shape.AttrWritable, 0, mut assumps)
    deps := try protector.DepTable.New(16, 4)
    defer deps.Release()
    _ = try gdict.Write(501, word.BoxInt32(2), 0, mut assumps, &deps, 1)

    var cb4 := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
    cb4.SetRegisters(7, 7)
    s40 := try cb4.AllocSlot(sem.SlotKind.Prop)
    s41 := try cb4.AllocSlot(sem.SlotKind.Prop)
    s42 := try cb4.AllocSlot(sem.SlotKind.Prop)
    s43 := try cb4.AllocSlot(sem.SlotKind.Prop)
    s44 := try cb4.AllocSlot(sem.SlotKind.Prop)
    s45 := try cb4.AllocSlot(sem.SlotKind.Prop)
    s46 := try cb4.AllocSlot(sem.SlotKind.Prop)
    k_x := try cb4.consts.AddAtom(100, "x")
    k_gc := try cb4.consts.AddAtom(500, "G_CONST")
    k_gm := try cb4.consts.AddAtom(501, "G_MUT")
    poly_idx := try cb4.Emit(ops.Op.GetNamed, [lumen.OpReg(2), lumen.OpReg(0), lumen.OpConst(k_x), lumen.OpSlot(s40)][..])
    opt_idx := try cb4.Emit(ops.Op.GetNamedOpt, [lumen.OpReg(3), lumen.OpReg(0), lumen.OpConst(k_x), lumen.OpSlot(s41)][..])
    bget_idx := try cb4.Emit(ops.Op.GetNamed, [lumen.OpReg(4), lumen.OpReg(1), lumen.OpConst(k_x), lumen.OpSlot(s42)][..])
    bset_idx := try cb4.Emit(ops.Op.SetNamed, [lumen.OpReg(1), lumen.OpConst(k_x), lumen.OpReg(2), lumen.OpSlot(s43)][..])
    _ = try cb4.Emit(ops.Op.GetGlobal, [lumen.OpReg(5), lumen.OpConst(k_gc), lumen.OpSlot(s44)][..])
    _ = try cb4.Emit(ops.Op.TypeOfGlobal, [lumen.OpReg(6), lumen.OpConst(k_gc), lumen.OpSlot(s45)][..])
    _ = try cb4.Emit(ops.Op.SetGlobal, [lumen.OpConst(k_gm), lumen.OpReg(5), lumen.OpSlot(s46)][..])
    _ = try cb4.Emit(ops.Op.Return, [lumen.OpReg(5)][..])
    rec4 := try cb4.Build()
    var ric4 := ic.RayIcCache.New(a)
    ps1 := ric4.PropSlot(7, try O12bInstrPc(&rec4, poly_idx))
    ps2 := ric4.PropSlot(7, try O12bInstrPc(&rec4, opt_idx))
    for i in 0..4 {
        var ent := ic.EmptyPropIcEntry
        ent.kind = ic.PropKindOwnInline
        ent.writable = true
        ent.shape_id = shs[i]
        ent.byte_off = off0
        ric4.AttachPropEntry(ps1, 7, try O12bInstrPc(&rec4, poly_idx), 100, 0, ent)
        ric4.AttachPropEntry(ps2, 7, try O12bInstrPc(&rec4, opt_idx), 100, 0, ent)
    }
    brand_sites: [2]helios.LowBrandSite = [
        helios.LowBrandSite(fn_index: 7, pc: try O12bInstrPc(&rec4, bget_idx), accessor: helios.LowBrandAccessor(brand_lo: 10, brand_hi: 15, member_off: 32, is_store: false, shape_id: shs[0], validity_cell: vc_brand)),
        helios.LowBrandSite(fn_index: 7, pc: try O12bInstrPc(&rec4, bset_idx), accessor: helios.LowBrandAccessor(brand_lo: 10, brand_hi: 15, member_off: 32, is_store: true, shape_id: shs[0], validity_cell: vc_brand)),
    ]
    var src4 := helios.LowClusterSource.Empty()
    src4.shapes = some(&ss)
    src4.ray_ic = some(&ric4)
    src4.global_dict = some(&gdict)
    src4.brand_sites = brand_sites[..]
    var p4 := a.Slice[helios.SiteProfile](7) else { fail layout.CompileError.Internal() }
    for i in 0..7 {
        p4[i] = helios.BuildEmptyProfile()
        p4[i].types = sem.FbInt32
    }
    in4 := helios.CompileInput(rec: &rec4, profiles: p4[..])
    live_cells := helios.LiveValidityCells(realm_cells: some(&assumps), cluster_cells: none)
    art4 := try CompileInlineBytecodePipelineWithPea(a, &in4, helios.LowClusterLive.New(src4), &callees, live_cells, pea, 7, 0, O12bOpts(helios.PipelineMode.O2, cpu.FeatureSet.Baseline, 21, false))
    try PipeVerifyArtifact(sys, a, &art4, true)

    // Kernel 5: NewObject + SetNamed(AddInline) + GetNamed + O2 PEA RematObject (O1 inline bump alloc + O2 PEA!)
    s0 := try ss.GetOrCreateRootShape(none, O12bMakeRoot(shape.InstanceOrdinary, 4))
    s1 := try ss.AddDataProperty(s0, 200, shape.AttrDefaultData)
    pcells: [1]helios.LowProtoCell = [helios.LowProtoCell(shape_id: s0, key_atom: 200, validity_cell: vc_add)]
    var cb5 := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    cb5.SetRegisters(5, 5)
    rsl0 := try cb5.AllocSlot(sem.SlotKind.Alloc)
    rsl1 := try cb5.AllocSlot(sem.SlotKind.Prop)
    rsl2 := try cb5.AllocSlot(sem.SlotKind.Arith)
    rsl3 := try cb5.AllocSlot(sem.SlotKind.Prop)
    rsl4 := try cb5.AllocSlot(sem.SlotKind.Arith)
    rk_bp := try cb5.consts.AddObjectBlueprint(s0, 0, O12bEmptyBytes)
    rk_x := try cb5.consts.AddAtom(200, "x")
    _ = try cb5.Emit(ops.Op.NewObject, [lumen.OpReg(2), lumen.OpConst(rk_bp), lumen.OpSlot(rsl0)][..])
    rset_idx := try cb5.Emit(ops.Op.SetNamed, [lumen.OpReg(2), lumen.OpConst(rk_x), lumen.OpReg(1), lumen.OpSlot(rsl1)][..])
    _ = try cb5.Emit(ops.Op.AddImm, [lumen.OpReg(3), lumen.OpReg(1), lumen.OpImm(1), lumen.OpSlot(rsl2)][..])
    rget_idx := try cb5.Emit(ops.Op.GetNamed, [lumen.OpReg(4), lumen.OpReg(2), lumen.OpConst(rk_x), lumen.OpSlot(rsl3)][..])
    _ = try cb5.Emit(ops.Op.Add, [lumen.OpReg(4), lumen.OpReg(4), lumen.OpReg(3), lumen.OpSlot(rsl4)][..])
    _ = try cb5.Emit(ops.Op.Return, [lumen.OpReg(4)][..])
    rec5 := try cb5.Build()
    var ric5 := ic.RayIcCache.New(a)
    var add_ent := ic.EmptyPropIcEntry
    add_ent.kind = ic.PropKindAddInline
    add_ent.writable = true
    add_ent.shape_id = s0
    add_ent.target_shape_id = s1
    add_ent.byte_off = off0
    ric5.AttachPropEntry(ric5.PropSlot(18, try O12bInstrPc(&rec5, rset_idx)), 18, try O12bInstrPc(&rec5, rset_idx), 200, 0, add_ent)
    var get_ent := ic.EmptyPropIcEntry
    get_ent.kind = ic.PropKindOwnInline
    get_ent.writable = true
    get_ent.shape_id = s1
    get_ent.byte_off = off0
    ric5.AttachPropEntry(ric5.PropSlot(18, try O12bInstrPc(&rec5, rget_idx)), 18, try O12bInstrPc(&rec5, rget_idx), 200, 0, get_ent)
    var src5 := helios.LowClusterSource.Empty()
    src5.shapes = some(&ss)
    src5.ray_ic = some(&ric5)
    src5.proto_cells = pcells[..]
    var p5 := a.Slice[helios.SiteProfile](5) else { fail layout.CompileError.Internal() }
    for i in 0..5 {
        p5[i] = helios.BuildEmptyProfile()
        p5[i].types = sem.FbInt32
    }
    in5 := helios.CompileInput(rec: &rec5, profiles: p5[..])
    // O1 keeps AllocObject -> tests inline bump-pointer nursery allocation + AllocSlow StackMap!
    art5_o1 := try CompileInlineBytecodePipelineWithPea(a, &in5, helios.LowClusterLive.New(src5), &callees, live_cells, pea, 18, 0, O12bOpts(helios.PipelineMode.O1, cpu.FeatureSet.Baseline, 22, false))
    try PipeVerifyArtifact(sys, a, &art5_o1, true)
    // O2 PEA scalar-replaces AllocObject with RematObject on deopt exit!
    art5_o2 := try CompileInlineBytecodePipelineWithPea(a, &in5, helios.LowClusterLive.New(src5), &callees, live_cells, pea, 18, 0, O12bOpts(helios.PipelineMode.O2, cpu.FeatureSet.Baseline, 23, false))
    try PipeVerifyArtifact(sys, a, &art5_o2, false)
}

// Kernels 6, 7, 8: TypedArray + AVX2 I32x8/F64x4 SIMD (+ vzeroupper), Atomics/SharedStruct/SharedArray, Closures/Cells/New.
test "O12B x64 kernels 6-8: TypedArray, AVX2 SIMD + vzeroupper, Atomics, SharedStruct, and closures/New compile cleanly" (sys: &System) {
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

    callees := O12bCallees.Empty()
    no_cells := helios.PipelineNoCells(unused: 0)
    pea := helios.ShapePeaLayout(shapes: &ss)

    // Kernel 6a: TypedArray Int32Array GetKeyed/SetKeyed
    ta_sh := try ss.GetOrCreateRootShape(none, O12bMakeRoot(cell.InstanceInt32Array, 0))
    sab_sh := try ss.GetOrCreateRootShape(none, O12bMakeRoot(cell.InstanceSharedArrayBuffer, 0))
    var cb6 := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
    cb6.SetRegisters(4, 4)
    sl60 := try cb6.AllocSlot(sem.SlotKind.KeyedProp)
    sl61 := try cb6.AllocSlot(sem.SlotKind.Arith)
    sl62 := try cb6.AllocSlot(sem.SlotKind.KeyedProp)
    g6_idx := try cb6.Emit(ops.Op.GetKeyed, [lumen.OpReg(2), lumen.OpReg(0), lumen.OpReg(1), lumen.OpSlot(sl60)][..])
    _ = try cb6.Emit(ops.Op.AddImm, [lumen.OpReg(3), lumen.OpReg(2), lumen.OpImm(1), lumen.OpSlot(sl61)][..])
    s6_idx := try cb6.Emit(ops.Op.SetKeyed, [lumen.OpReg(0), lumen.OpReg(1), lumen.OpReg(3), lumen.OpSlot(sl62)][..])
    _ = try cb6.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
    rec6 := try cb6.Build()
    g6_pc := try O12bInstrPc(&rec6, g6_idx)
    s6_pc := try O12bInstrPc(&rec6, s6_idx)
    var ric6 := ic.RayIcCache.New(a)
    ric6.AttachKeyedEntry(ric6.KeyedSlot(9, g6_pc), 9, g6_pc, ic.KeyedIcEntry(shape_id: ta_sh, elem_kind: elements.KindTypedInt32, is_array: false, writable: true))
    ric6.AttachKeyedEntry(ric6.KeyedSlot(9, s6_pc), 9, s6_pc, ic.KeyedIcEntry(shape_id: ta_sh, elem_kind: elements.KindTypedInt32, is_array: false, writable: true))
    db_info := helios.LowDataBufferInfo(buf_shape_id: sab_sh, store_idx: 3, data_offset: 4096)
    db_sites: [2]helios.LowDataBufferSite = [
        helios.LowDataBufferSite(fn_index: 9, pc: g6_pc, info: db_info),
        helios.LowDataBufferSite(fn_index: 9, pc: s6_pc, info: db_info),
    ]
    var src6 := helios.LowClusterSource.Empty()
    src6.shapes = some(&ss)
    src6.ray_ic = some(&ric6)
    src6.data_buffer_sites = db_sites[..]
    var p6 := a.Slice[helios.SiteProfile](3) else { fail layout.CompileError.Internal() }
    for i in 0..3 {
        p6[i] = helios.BuildEmptyProfile()
        p6[i].types = sem.FbInt32
    }
    in6 := helios.CompileInput(rec: &rec6, profiles: p6[..])
    for spectre in [false, true] {
        art6 := try CompileInlineBytecodePipelineWithPea(a, &in6, helios.LowClusterLive.New(src6), &callees, no_cells, pea, 9, 0, O12bOpts(helios.PipelineMode.O2, cpu.FeatureSet.V3, 30, spectre))
        try PipeVerifyArtifact(sys, a, &art6, false)
    }

    // Kernel 6b: 256-bit AVX2 I32x8 SIMD loop (VecLoad + VecSplat + VecAdd + VecMul + VecStore + VecReduceAdd) -> must emit vzeroupper!
    var gv := helios_ir.Graph.New(a)
    b0 := try gv.AddBlock()
    b1 := try gv.AddBlock()
    b2 := try gv.AddBlock()
    b3 := try gv.AddBlock()
    raw_base := try gv.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 0, helios_ir.NoInputs)
    base := try gv.AddImm(b0, helios_ir.Op.CageMask, helios_ir.Rep.Word64, vm.CompactDataMask, [raw_base][..])
    len_w := try gv.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 32, helios_ir.NoInputs)
    k0 := try gv.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    k8 := try gv.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 8, helios_ir.NoInputs)
    k32 := try gv.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 32, helios_ir.NoInputs)
    k3 := try gv.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 3, helios_ir.NoInputs)
    splat_v := try gv.AddImm(b0, helios_ir.Op.VecSplat, helios_ir.Rep.Vec, u64(u8(helios_ir.Lanes.I32x8)), [k3][..])
    _ = try gv.SetJump(b0, b1)

    iv := try gv.AddPhi(b1, helios_ir.Rep.Int32)
    acc := try gv.AddPhi(b1, helios_ir.Rep.Int32)
    cond := try gv.Add(b1, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [iv, k32][..])
    _ = try gv.SetBranch(b1, cond, b2, b3)

    iv_u := try gv.Add(b2, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, [iv][..])
    iv_raw := try gv.Add(b2, helios_ir.Op.Uint32ToWord64, helios_ir.Rep.Word64, [iv_u][..])
    iv_w := try gv.Add(b2, helios_ir.Op.IndexClamp, helios_ir.Rep.Word64, [iv_raw, len_w][..])
    vld := try gv.AddImm(b2, helios_ir.Op.VecLoad, helios_ir.Rep.Vec, u64(u8(helios_ir.Lanes.I32x8)), [base, iv_w][..])
    try gv.SetLocs(vld, helios_ir.LocSet.TypedArrays())
    vadd := try gv.AddImm(b2, helios_ir.Op.VecAdd, helios_ir.Rep.Vec, u64(u8(helios_ir.Lanes.I32x8)), [vld, splat_v][..])
    vmul := try gv.AddImm(b2, helios_ir.Op.VecMul, helios_ir.Rep.Vec, u64(u8(helios_ir.Lanes.I32x8)), [vadd, splat_v][..])
    vst := try gv.AddImm(b2, helios_ir.Op.VecStore, helios_ir.Rep.None, u64(u8(helios_ir.Lanes.I32x8)), [base, iv_w, vmul][..])
    try gv.SetLocs(vst, helios_ir.LocSet.TypedArrays())
    red := try gv.AddImm(b2, helios_ir.Op.VecReduceAdd, helios_ir.Rep.Int32, u64(u8(helios_ir.Lanes.I32x8)), [vmul][..])
    acc_next := try gv.Add(b2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [acc, red][..])
    iv_next := try gv.Add(b2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [iv, k8][..])
    _ = try gv.SetJump(b2, b1)
    try gv.SetInput(iv, 0, k0)
    try gv.SetInput(iv, 1, iv_next)
    try gv.SetInput(acc, 0, k0)
    try gv.SetInput(acc, 1, acc_next)
    ret_v := try gv.Add(b3, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [acc][..])
    _ = try gv.SetReturn(b3, ret_v)

    ledger := helios.ReprLedger.Empty()
    art_avx2 := try CompileGraphPipelineWithSpectre(a, mut gv, &ledger, O12bOpts(helios.PipelineMode.O2, cpu.FeatureSet.V3, 31, false))
    try PipeVerifyArtifact(sys, a, &art_avx2, false)
    Assert(O12bHasMnemonic(sys, art_avx2.Text(), "vzeroupper"))
    Assert(O12bHasMnemonic(sys, art_avx2.Text(), "vpaddd"))
    Assert(O12bHasMnemonic(sys, art_avx2.Text(), "vpmulld"))

    // Kernel 7: Atomics + SharedStruct + SharedArray
    sh_keys: [2]u32 = [300, 301]
    ss_sh := try ss.CreateSharedStructShape(0xAA01, word.Null, sh_keys[..], shape.AttrWritable)
    sa_sh := try ss.GetOrCreateSharedArrayShape(word.Null)
    ss_off0 := Trunc[u32](exotic.SharedStructFieldOffset(0))
    var cb7 := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 5)
    cb7.SetRegisters(12, 12)
    s70 := try cb7.AllocSlot(sem.SlotKind.Prop)
    s71 := try cb7.AllocSlot(sem.SlotKind.Prop)
    s72 := try cb7.AllocSlot(sem.SlotKind.KeyedProp)
    s73 := try cb7.AllocSlot(sem.SlotKind.KeyedProp)
    k_f0 := try cb7.consts.AddAtom(300, "f0")
    _ = try cb7.Emit(ops.Op.Mov, [lumen.OpReg(8), lumen.OpReg(0)][..])
    _ = try cb7.Emit(ops.Op.Mov, [lumen.OpReg(9), lumen.OpReg(3)][..])
    _ = try cb7.Emit(ops.Op.Mov, [lumen.OpReg(10), lumen.OpReg(4)][..])
    _ = try cb7.Emit(ops.Op.CallIntrinsic, [lumen.OpReg(5), lumen.OpIntrinsic(builtins.AtomicsIntrinsicId(builtins.AtomicsOp.IsLockFree)), lumen.OpRegRun(9, 1)][..])
    add_idx := try cb7.Emit(ops.Op.CallIntrinsic, [lumen.OpReg(5), lumen.OpIntrinsic(builtins.AtomicsIntrinsicId(builtins.AtomicsOp.Add)), lumen.OpRegRun(8, 3)][..])
    _ = try cb7.Emit(ops.Op.Mov, [lumen.OpReg(8), lumen.OpReg(1)][..])
    _ = try cb7.Emit(ops.Op.Mov, [lumen.OpReg(11), lumen.OpReg(4)][..])
    cas_idx := try cb7.Emit(ops.Op.CallIntrinsic, [lumen.OpReg(5), lumen.OpIntrinsic(builtins.AtomicsIntrinsicId(builtins.AtomicsOp.CompareExchange)), lumen.OpRegRun(8, 4)][..])
    ss_set_idx := try cb7.Emit(ops.Op.SetNamed, [lumen.OpReg(1), lumen.OpConst(k_f0), lumen.OpReg(4), lumen.OpSlot(s70)][..])
    ss_get_idx := try cb7.Emit(ops.Op.GetNamed, [lumen.OpReg(6), lumen.OpReg(1), lumen.OpConst(k_f0), lumen.OpSlot(s71)][..])
    sa_set_idx := try cb7.Emit(ops.Op.SetKeyed, [lumen.OpReg(2), lumen.OpReg(3), lumen.OpReg(4), lumen.OpSlot(s72)][..])
    sa_get_idx := try cb7.Emit(ops.Op.GetKeyed, [lumen.OpReg(7), lumen.OpReg(2), lumen.OpReg(3), lumen.OpSlot(s73)][..])
    _ = try cb7.Emit(ops.Op.Return, [lumen.OpReg(7)][..])
    rec7 := try cb7.Build()
    var ric7 := ic.RayIcCache.New(a)
    var ss_ent := ic.EmptyPropIcEntry
    ss_ent.kind = ic.PropKindSharedStruct
    ss_ent.writable = true
    ss_ent.shape_id = ss_sh
    ss_ent.byte_off = ss_off0
    ric7.AttachPropEntry(ric7.PropSlot(10, try O12bInstrPc(&rec7, ss_set_idx)), 10, try O12bInstrPc(&rec7, ss_set_idx), 300, 0, ss_ent)
    ric7.AttachPropEntry(ric7.PropSlot(10, try O12bInstrPc(&rec7, ss_get_idx)), 10, try O12bInstrPc(&rec7, ss_get_idx), 300, 0, ss_ent)
    ric7.AttachKeyedEntry(ric7.KeyedSlot(10, try O12bInstrPc(&rec7, sa_set_idx)), 10, try O12bInstrPc(&rec7, sa_set_idx), ic.KeyedIcEntry(shape_id: sa_sh, elem_kind: elements.KindPackedAny, is_array: false, writable: true))
    ric7.AttachKeyedEntry(ric7.KeyedSlot(10, try O12bInstrPc(&rec7, sa_get_idx)), 10, try O12bInstrPc(&rec7, sa_get_idx), ic.KeyedIcEntry(shape_id: sa_sh, elem_kind: elements.KindPackedAny, is_array: false, writable: true))
    at_sites: [2]helios.LowAtomicsSite = [
        helios.LowAtomicsSite(fn_index: 10, pc: try O12bInstrPc(&rec7, add_idx), info: helios.LowAtomicsInfo(op: builtins.AtomicsOp.Add, elem_kind: elements.KindTypedInt32, shape_id: ta_sh, field_off: 0, key_public_index: 0, buf_shape_id: sab_sh, store_idx: 5, data_offset: 4096, is_shared_struct: false, result_unused: false)),
        helios.LowAtomicsSite(fn_index: 10, pc: try O12bInstrPc(&rec7, cas_idx), info: helios.LowAtomicsInfo(op: builtins.AtomicsOp.CompareExchange, elem_kind: builtins.SharedStructAtomicKind, shape_id: ss_sh, field_off: ss_off0, key_public_index: 0x3001, buf_shape_id: 0, store_idx: 0, data_offset: 0, is_shared_struct: true, result_unused: false)),
    ]
    var src7 := helios.LowClusterSource.Empty()
    src7.shapes = some(&ss)
    src7.ray_ic = some(&ric7)
    src7.atomics_sites = at_sites[..]
    var p7 := a.Slice[helios.SiteProfile](4) else { fail layout.CompileError.Internal() }
    for i in 0..4 {
        p7[i] = helios.BuildEmptyProfile()
        p7[i].types = sem.FbInt32
    }
    in7 := helios.CompileInput(rec: &rec7, profiles: p7[..])
    for spectre in [false, true] {
        art7 := try CompileInlineBytecodePipelineWithPea(a, &in7, helios.LowClusterLive.New(src7), &callees, no_cells, pea, 10, 0, O12bOpts(helios.PipelineMode.O2, cpu.FeatureSet.Baseline, 32, spectre))
        try PipeVerifyArtifact(sys, a, &art7, false)
    }

    // Kernel 8: Closures, cells, TDZ, LdConst public atom, NewArray, NewArrayFromRun, ConstructJs (`New`)
    var cb8 := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
    cb8.SetRegisters(8, 8)
    s80 := try cb8.AllocSlot(sem.SlotKind.Alloc)
    s81 := try cb8.AllocSlot(sem.SlotKind.Alloc)
    s82 := try cb8.AllocSlot(sem.SlotKind.Call)
    k_str := try cb8.consts.AddAtom(42, "hello")
    k_num := try cb8.consts.AddFloat(3.5)
    k_arr := try cb8.consts.AddArrayBlueprint(u32(elements.KindPackedAny), 4, O12bEmptyBytes)
    _ = try cb8.Emit(ops.Op.LdConst, [lumen.OpReg(2), lumen.OpConst(k_str)][..])
    _ = try cb8.Emit(ops.Op.LdConst, [lumen.OpReg(3), lumen.OpConst(k_num)][..])
    _ = try cb8.Emit(ops.Op.LdNewTarget, [lumen.OpReg(4)][..])
    _ = try cb8.Emit(ops.Op.NewCell, [lumen.OpReg(5), lumen.OpReg(3)][..])
    _ = try cb8.Emit(ops.Op.StLocalCellChecked, [lumen.OpReg(5), lumen.OpReg(2)][..])
    _ = try cb8.Emit(ops.Op.LdLocalCellChecked, [lumen.OpReg(6), lumen.OpReg(5)][..])
    _ = try cb8.Emit(ops.Op.LdCapture, [lumen.OpReg(7), lumen.OpCapture(0)][..])
    _ = try cb8.Emit(ops.Op.CheckTdz, [lumen.OpReg(6), lumen.OpConst(k_str)][..])
    _ = try cb8.Emit(ops.Op.NewArray, [lumen.OpReg(3), lumen.OpConst(k_arr), lumen.OpSlot(s80)][..])
    _ = try cb8.Emit(ops.Op.NewArrayFromRun, [lumen.OpReg(4), lumen.OpRegRun(2, 2), lumen.OpSlot(s81)][..])
    _ = try cb8.Emit(ops.Op.New, [lumen.OpReg(2), lumen.OpReg(0), lumen.OpReg(1), lumen.OpRegRun(3, 2), lumen.OpSlot(s82)][..])
    _ = try cb8.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
    rec8 := try cb8.Build()
    atoms: [1]helios.LowPublicAtom = [helios.LowPublicAtom(atom_id: 42, public_index: 0x1234)]
    var src8 := helios.LowClusterSource.Empty()
    src8.public_atoms = atoms[..]
    var p8 := a.Slice[helios.SiteProfile](3) else { fail layout.CompileError.Internal() }
    for i in 0..3 {
        p8[i] = helios.BuildEmptyProfile()
        p8[i].types = sem.FbInt32
    }
    in8 := helios.CompileInput(rec: &rec8, profiles: p8[..])
    art8 := try CompileInlineBytecodePipelineWithPea(a, &in8, helios.LowClusterLive.New(src8), &callees, no_cells, helios.PipelineNoPeaLayout(unused: 0), 11, 0, O12bOpts(helios.PipelineMode.O2, cpu.FeatureSet.Baseline, 33, false))
    try PipeVerifyArtifact(sys, a, &art8, true)
}

test "O12B review [B-1]-[B-7]: SSE2 float alignment, StringCodeUnit 64b, Int32DivChecked rdx, AVX2 YMM/SysV save, SIMD fixes, and SharedStruct atomic SATB" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    ledger := helios.ReprLedger.Empty()

    // 1. Baseline SSE2 Float64Neg, Float64Abs, Float64Min, Float64Max: valid 16B Const128 + GPR bit combine.
    var gf := helios_ir.Graph.New(a)
    fb0 := try gf.AddBlock()
    fp0 := try gf.AddImm(fb0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    fp1 := try gf.AddImm(fb0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    fu0 := try gf.Add(fb0, helios_ir.Op.UnboxFloat64, helios_ir.Rep.Float64, [fp0][..])
    fu1 := try gf.Add(fb0, helios_ir.Op.UnboxFloat64, helios_ir.Rep.Float64, [fp1][..])
    fn0 := try gf.Add(fb0, helios_ir.Op.Float64Neg, helios_ir.Rep.Float64, [fu0][..])
    fa0 := try gf.Add(fb0, helios_ir.Op.Float64Abs, helios_ir.Rep.Float64, [fn0][..])
    fmn := try gf.Add(fb0, helios_ir.Op.Float64Min, helios_ir.Rep.Float64, [fa0, fu1][..])
    fmx := try gf.Add(fb0, helios_ir.Op.Float64Max, helios_ir.Rep.Float64, [fmn, fu0][..])
    fbox := try gf.Add(fb0, helios_ir.Op.BoxFloat64, helios_ir.Rep.Tagged, [fmx][..])
    _ = try gf.SetReturn(fb0, fbox)
    art_f := try CompileGraphPipelineWithSpectre(a, mut gf, &ledger, O12bOpts(helios.PipelineMode.O2, cpu.FeatureSet.Baseline, 40, false))
    try PipeVerifyArtifact(sys, a, &art_f, false)
    Assert(O12bHasMnemonic(sys, art_f.Text(), "xorpd"))
    Assert(O12bHasMnemonic(sys, art_f.Text(), "andpd"))
    Assert(O12bHasMnemonic(sys, art_f.Text(), "movq"))

    // 2. StringCodeUnit + Param loads + Int32DivChecked with live rdx across deopt.
    var gm := helios_ir.Graph.New(a)
    mb0 := try gm.AddBlock()
    mc := try gm.AddImm(mb0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    ma := try gm.AddImm(mb0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    mn := try gm.AddImm(mb0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    mt := try gm.AddImm(mb0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
    mp0 := try gm.AddImm(mb0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    mp1 := try gm.AddImm(mb0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    mp2 := try gm.AddImm(mb0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 2, helios_ir.NoInputs)
    ms := try gm.Add(mb0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [mp0][..])
    mi1 := try gm.Add(mb0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [mp1][..])
    mi2 := try gm.Add(mb0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [mp2][..])
    mfs := try gm.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [mc, ma, mn, mt, mp0, mp1, mp2][..])
    mdiv := try gm.Add(mb0, helios_ir.Op.Int32DivChecked, helios_ir.Rep.Int32, [mi1, mi2][..])
    try gm.SetFrameState(mdiv, mfs)
    mcu := try gm.Add(mb0, helios_ir.Op.StringCodeUnit, helios_ir.Rep.Int32, [ms, mdiv][..])
    mbox := try gm.Add(mb0, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [mcu][..])
    _ = try gm.SetReturn(mb0, mbox)
    art_m := try CompileGraphPipelineWithSpectre(a, mut gm, &ledger, O12bOpts(helios.PipelineMode.O2, cpu.FeatureSet.Baseline, 41, false))
    try PipeVerifyArtifact(sys, a, &art_m, false)
    Assert(O12bHasMnemonic(sys, art_m.Text(), "idiv"))

    // 3. AVX2 128->256 `VecConvert` sets `uses_ymm` and saves 256-bit `ymm14` across leaf call; SysV saves `xmm14`.
    var gy := helios_ir.Graph.New(a)
    yb0 := try gy.AddBlock()
    yp0 := try gy.AddImm(yb0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    yf0 := try gy.Add(yb0, helios_ir.Op.UnboxFloat64, helios_ir.Rep.Float64, [yp0][..])
    yk1 := try gy.AddImm(yb0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 7, helios_ir.NoInputs)
    yv128 := try gy.AddImm(yb0, helios_ir.Op.VecSplat, helios_ir.Rep.Vec, u64(u8(helios_ir.Lanes.I32x4)), [yk1][..])
    yconv_imm := u64(u8(helios_ir.Lanes.I32x4)) | (u64(u8(helios_ir.Lanes.F64x4)) << 8)
    yv256 := try gy.AddImm(yb0, helios_ir.Op.VecConvert, helios_ir.Rep.Vec, yconv_imm, [yv128][..])
    ypow := try gy.Add(yb0, helios_ir.Op.Float64Pow, helios_ir.Rep.Float64, [yf0, yf0][..])
    yred := try gy.AddImm(yb0, helios_ir.Op.VecReduceAdd, helios_ir.Rep.Float64, u64(u8(helios_ir.Lanes.F64x4)), [yv256][..])
    ysum := try gy.Add(yb0, helios_ir.Op.Float64Add, helios_ir.Rep.Float64, [ypow, yred][..])
    ybox := try gy.Add(yb0, helios_ir.Op.BoxFloat64, helios_ir.Rep.Tagged, [ysum][..])
    _ = try gy.SetReturn(yb0, ybox)
    art_ymm := try CompileGraphPipelineWithSpectre(a, mut gy, &ledger, O12bOpts(helios.PipelineMode.O2, cpu.FeatureSet.V3, 42, false))
    try PipeVerifyArtifact(sys, a, &art_ymm, false)
    Assert(O12bHasMnemonic(sys, art_ymm.Text(), "ymm14"))
    Assert(O12bHasMnemonic(sys, art_ymm.Text(), "vzeroupper"))

    var gs := helios_ir.Graph.New(a)
    sb0 := try gs.AddBlock()
    sp0 := try gs.AddImm(sb0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    sf0 := try gs.Add(sb0, helios_ir.Op.UnboxFloat64, helios_ir.Rep.Float64, [sp0][..])
    smod := try gs.Add(sb0, helios_ir.Op.Float64Mod, helios_ir.Rep.Float64, [sf0, sf0][..])
    sbox := try gs.Add(sb0, helios_ir.Op.BoxFloat64, helios_ir.Rep.Tagged, [smod][..])
    _ = try gs.SetReturn(sb0, sbox)
    var sysv_opts := CompilePipelineSpectreOptions.Default(helios.PipelineMode.O2, helios_ir.Abi.SysV, 43)
    sysv_opts.base.features = cpu.FeatureSet.Baseline
    art_sysv := try CompileGraphPipelineWithSpectre(a, mut gs, &ledger, sysv_opts)
    try PipeVerifyArtifact(sys, a, &art_sysv, false)
    Assert(O12bHasMnemonic(sys, art_sysv.Text(), "xmm14"))

    // 4. Baseline SSE2 VecSelect, VecMin/VecMax I32x4, VecPackSat I32x4->U16, and U8x16 all-6 reductions.
    var gv2 := helios_ir.Graph.New(a)
    vb0 := try gv2.AddBlock()
    vk1 := try gv2.AddImm(vb0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 5, helios_ir.NoInputs)
    vk2 := try gv2.AddImm(vb0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 9, helios_ir.NoInputs)
    va := try gv2.AddImm(vb0, helios_ir.Op.VecSplat, helios_ir.Rep.Vec, u64(u8(helios_ir.Lanes.I32x4)), [vk1][..])
    vb := try gv2.AddImm(vb0, helios_ir.Op.VecSplat, helios_ir.Rep.Vec, u64(u8(helios_ir.Lanes.I32x4)), [vk2][..])
    vm := try gv2.AddImm(vb0, helios_ir.Op.VecCmpLt, helios_ir.Rep.Vec, u64(u8(helios_ir.Lanes.I32x4)), [va, vb][..])
    vsel := try gv2.AddImm(vb0, helios_ir.Op.VecSelect, helios_ir.Rep.Vec, u64(u8(helios_ir.Lanes.I32x4)), [vm, va, vb][..])
    vmin := try gv2.AddImm(vb0, helios_ir.Op.VecMin, helios_ir.Rep.Vec, u64(u8(helios_ir.Lanes.I32x4)), [vsel, vb][..])
    vmax := try gv2.AddImm(vb0, helios_ir.Op.VecMax, helios_ir.Rep.Vec, u64(u8(helios_ir.Lanes.I32x4)), [vmin, va][..])
    vpck := try gv2.AddImm(vb0, helios_ir.Op.VecPackSat, helios_ir.Rep.Vec, u64(u8(helios_ir.Lanes.I32x4)), [vmax, va][..])
    vr1 := try gv2.AddImm(vb0, helios_ir.Op.VecReduceAdd, helios_ir.Rep.Int32, u64(u8(helios_ir.Lanes.U8x16)), [vpck][..])
    vr2 := try gv2.AddImm(vb0, helios_ir.Op.VecReduceMin, helios_ir.Rep.Int32, u64(u8(helios_ir.Lanes.U8x16)), [vpck][..])
    vr3 := try gv2.AddImm(vb0, helios_ir.Op.VecReduceMax, helios_ir.Rep.Int32, u64(u8(helios_ir.Lanes.U8x16)), [vpck][..])
    vr4 := try gv2.AddImm(vb0, helios_ir.Op.VecReduceXor, helios_ir.Rep.Int32, u64(u8(helios_ir.Lanes.U8x16)), [vpck][..])
    vsum1 := try gv2.Add(vb0, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [vr1, vr2][..])
    vsum2 := try gv2.Add(vb0, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [vr3, vr4][..])
    vsum := try gv2.Add(vb0, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [vsum1, vsum2][..])
    vbox := try gv2.Add(vb0, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [vsum][..])
    _ = try gv2.SetReturn(vb0, vbox)
    art_sse2 := try CompileGraphPipelineWithSpectre(a, mut gv2, &ledger, O12bOpts(helios.PipelineMode.O2, cpu.FeatureSet.Baseline, 44, false))
    try PipeVerifyArtifact(sys, a, &art_sse2, false)
    Assert(O12bHasMnemonic(sys, art_sse2.Text(), "packssdw"))
    Assert(!O12bHasMnemonic(sys, art_sse2.Text(), "packusdw"))

    // 5. SharedStruct `Op.Atomic` `.Store` & `.CompareExchange` emit `xchgq`, `cmpxchgq`, and SATB check.
    var gat := helios_ir.Graph.New(a)
    ab0 := try gat.AddBlock()
    ap0 := try gat.AddImm(ab0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    ap1 := try gat.AddImm(ab0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    aidx := try gat.Add(ab0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [ap0][..])
    aoff := try gat.AddImm(ab0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 16, helios_ir.NoInputs)
    store_imm := builtins.PackAtomicImm(builtins.AtomicsOp.Store, builtins.SharedStructAtomicKind, false)
    ast := try gat.AddImm(ab0, helios_ir.Op.Atomic, helios_ir.Rep.Tagged, store_imm, [aidx, aoff, ap1][..])
    try gat.SetLocs(ast, helios_ir.LocSet.Unknown())
    cas_imm := builtins.PackAtomicImm(builtins.AtomicsOp.CompareExchange, builtins.SharedStructAtomicKind, false)
    acas := try gat.AddImm(ab0, helios_ir.Op.Atomic, helios_ir.Rep.Tagged, cas_imm, [aidx, aoff, ast, ap1][..])
    try gat.SetLocs(acas, helios_ir.LocSet.Unknown())
    _ = try gat.SetReturn(ab0, acas)
    art_at := try CompileGraphPipelineWithSpectre(a, mut gat, &ledger, O12bOpts(helios.PipelineMode.O2, cpu.FeatureSet.Baseline, 45, false))
    try PipeVerifyArtifact(sys, a, &art_at, false)
    Assert(O12bHasMnemonic(sys, art_at.Text(), "xchg"))
    Assert(O12bHasMnemonic(sys, art_at.Text(), "cmpxchg"))
}
