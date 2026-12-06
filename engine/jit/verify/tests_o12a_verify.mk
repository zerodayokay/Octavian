// Why: realistic hot JS kernels must pass both release and full checking verifiers across O1, O2, and SIMD.
//
// What: 4 end-to-end verification tests for Atomics/SharedStruct/TypedArray, dense arrays/BrandSlot/VC7,
// polymorphic inlining/public atoms, and O2 escape-analysis RematObject and SIMD vector loops.
//
// How: lowers kernels through LowClusterLive, runs HeliosO1/O2BuildRunWithOptions, and runs every
// IR, barrier, mask, recipe, inline, post-call, and post-allocation verifier row.

import helios
import helios_ir
import layout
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
import oct_platform.vm
import verify_rel

const V12aEmptyProfs: []helios.SiteProfile = []
const V12aEmptyBytes: []u8 = []

view struct V12aCallees {
    ids: [4]u32
    recs: [4]?&lumen.CodeRecord
    profs: [4][]helios.SiteProfile
    shapes: [4]helios.FunctionShapeId
    count: int
}

V12aCallees.Empty(): V12aCallees {
    return V12aCallees(ids: [0; 4], recs: [none; 4], profs: [V12aEmptyProfs; 4], shapes: [helios.NoFunctionShape; 4], count: 0)
}

impl helios.InlineCallees for V12aCallees {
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

struct V12aPublicCells {
    pub_idx: u32
}

impl LowPublicCells for V12aPublicCells {
    IsPublic(&self, index: u32): bool {
        return index == self.pub_idx
    }
}

V12aInstrPc(rec: &lumen.CodeRecord, target_idx: u32): layout.CompileError!u32 {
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

V12aMakeRoot(instance_type: u16, inline_cap: u8): shape.RootShapeKey {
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

// Runs the shared core checking & release verifiers on a compiled O1/O2 graph + lifted MachFunc + MachAlloc.
// Note: `BarrierVerify` and `MmaskVerify` run on `helios_x64`-selected `MachFunc`s (`O12B`); here we verify the
// complete IR + lifted machine-level invariants (`VerifySsa`, `VerifySharedMemPostAlloc`, `VerifyJ35`,
// `VerifySpectreMaskWithProofs`, `CheckAssume`, `CheckPostCall`, `verify_rel.VerifyAlloc`, `verify_rel.VerifyJ27`).
V12aVerifyCore(
    a: &Arena,
    g: &helios_ir.Graph,
    f: &helios_ir.MachFunc,
    alloc: &helios_ir.MachAlloc,
    has_deps: bool,
    spectre: bool,
    bce_proofs: []helios.BceProof,
): layout.CompileError!void {
    try VerifySsa(g, a)
    try VerifySharedMemPostAlloc(g, f, alloc, a)
    try verify_rel.VerifyAlloc(f, alloc, a)
    try verify_rel.VerifyJ27(f, alloc)
    if CheckAssume(g, has_deps).IsSome() || CheckPostCall(g, has_deps).IsSome() {
        fail layout.CompileError.Verify()
    }
    if spectre {
        // J34 `BceRecheck` already ran immediately after `BcePass` inside O2 before `DcePost` swept dead guard
        // compares; at pipeline finish verify zero Spectre masking/dominance findings with the recorded proofs.
        if (try CheckSpectreMaskWithProofs(g, bce_proofs, a)).Len() != 0 {
            fail layout.CompileError.Verify()
        }
    } else {
        try VerifyJ35(g)
    }
}

const V12aNoProofs: []helios.BceProof = []

// 1. Full checking verify over Atomics + SharedStruct + SharedArray + Int32Array (O1 & O2, default & Spectre).
test "O12A verify 1: Atomics, SharedStruct, SharedArray, and TypedArray pass full checking verify (SSA, A13/A36, J35, Spectre, Alloc/J27)" (sys: &System) {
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

    ta_sh := try ss.GetOrCreateRootShape(none, V12aMakeRoot(cell.InstanceInt32Array, 0))
    sab_sh := try ss.GetOrCreateRootShape(none, V12aMakeRoot(cell.InstanceSharedArrayBuffer, 0))
    sh_keys: [2]u32 = [300, 301]
    ss_sh := try ss.CreateSharedStructShape(0xBB01, word.Null, sh_keys[..], shape.AttrWritable)
    sa_sh := try ss.GetOrCreateSharedArrayShape(word.Null)
    ss_off0 := Trunc[u32](exotic.SharedStructFieldOffset(0))

    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 5)
    cb.SetRegisters(12, 12)
    sl0 := try cb.AllocSlot(sem.SlotKind.KeyedProp)
    sl1 := try cb.AllocSlot(sem.SlotKind.KeyedProp)
    sl2 := try cb.AllocSlot(sem.SlotKind.Prop)
    sl3 := try cb.AllocSlot(sem.SlotKind.Prop)
    sl4 := try cb.AllocSlot(sem.SlotKind.KeyedProp)
    sl5 := try cb.AllocSlot(sem.SlotKind.KeyedProp)
    k_f0 := try cb.consts.AddAtom(300, "f0")

    ta_get := try cb.Emit(ops.Op.GetKeyed, [lumen.OpReg(6), lumen.OpReg(1), lumen.OpReg(4), lumen.OpSlot(sl0)][..])
    ta_set := try cb.Emit(ops.Op.SetKeyed, [lumen.OpReg(1), lumen.OpReg(4), lumen.OpReg(6), lumen.OpSlot(sl1)][..])
    _ = try cb.Emit(ops.Op.Mov, [lumen.OpReg(8), lumen.OpReg(1)][..])
    _ = try cb.Emit(ops.Op.Mov, [lumen.OpReg(9), lumen.OpReg(4)][..])
    _ = try cb.Emit(ops.Op.Mov, [lumen.OpReg(10), lumen.OpReg(5)][..])
    at_add := try cb.Emit(ops.Op.CallIntrinsic, [lumen.OpReg(7), lumen.OpIntrinsic(builtins.AtomicsIntrinsicId(builtins.AtomicsOp.Add)), lumen.OpRegRun(8, 3)][..])
    _ = try cb.Emit(ops.Op.Mov, [lumen.OpReg(8), lumen.OpReg(2)][..])
    _ = try cb.Emit(ops.Op.Mov, [lumen.OpReg(11), lumen.OpReg(5)][..])
    at_cas := try cb.Emit(ops.Op.CallIntrinsic, [lumen.OpReg(7), lumen.OpIntrinsic(builtins.AtomicsIntrinsicId(builtins.AtomicsOp.CompareExchange)), lumen.OpRegRun(8, 4)][..])
    ss_set := try cb.Emit(ops.Op.SetNamed, [lumen.OpReg(2), lumen.OpConst(k_f0), lumen.OpReg(5), lumen.OpSlot(sl2)][..])
    ss_get := try cb.Emit(ops.Op.GetNamed, [lumen.OpReg(7), lumen.OpReg(2), lumen.OpConst(k_f0), lumen.OpSlot(sl3)][..])
    sa_set := try cb.Emit(ops.Op.SetKeyed, [lumen.OpReg(3), lumen.OpReg(4), lumen.OpReg(5), lumen.OpSlot(sl4)][..])
    sa_get := try cb.Emit(ops.Op.GetKeyed, [lumen.OpReg(7), lumen.OpReg(3), lumen.OpReg(4), lumen.OpSlot(sl5)][..])
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(7)][..])
    rec := try cb.Build()

    var ric := ic.RayIcCache.New(a)
    ta_get_pc := try V12aInstrPc(&rec, ta_get)
    ta_set_pc := try V12aInstrPc(&rec, ta_set)
    at_add_pc := try V12aInstrPc(&rec, at_add)
    at_cas_pc := try V12aInstrPc(&rec, at_cas)
    ss_set_pc := try V12aInstrPc(&rec, ss_set)
    ss_get_pc := try V12aInstrPc(&rec, ss_get)
    sa_set_pc := try V12aInstrPc(&rec, sa_set)
    sa_get_pc := try V12aInstrPc(&rec, sa_get)

    ric.AttachKeyedEntry(ric.KeyedSlot(30, ta_get_pc), 30, ta_get_pc, ic.KeyedIcEntry(shape_id: ta_sh, elem_kind: elements.KindTypedInt32, is_array: false, writable: true))
    ric.AttachKeyedEntry(ric.KeyedSlot(30, ta_set_pc), 30, ta_set_pc, ic.KeyedIcEntry(shape_id: ta_sh, elem_kind: elements.KindTypedInt32, is_array: false, writable: true))
    var ss_ent := ic.EmptyPropIcEntry
    ss_ent.kind = ic.PropKindSharedStruct
    ss_ent.writable = true
    ss_ent.shape_id = ss_sh
    ss_ent.byte_off = ss_off0
    ric.AttachPropEntry(ric.PropSlot(30, ss_set_pc), 30, ss_set_pc, 300, 0, ss_ent)
    ric.AttachPropEntry(ric.PropSlot(30, ss_get_pc), 30, ss_get_pc, 300, 0, ss_ent)
    ric.AttachKeyedEntry(ric.KeyedSlot(30, sa_set_pc), 30, sa_set_pc, ic.KeyedIcEntry(shape_id: sa_sh, elem_kind: elements.KindPackedAny, is_array: false, writable: true))
    ric.AttachKeyedEntry(ric.KeyedSlot(30, sa_get_pc), 30, sa_get_pc, ic.KeyedIcEntry(shape_id: sa_sh, elem_kind: elements.KindPackedAny, is_array: false, writable: true))

    db_info := helios.LowDataBufferInfo(buf_shape_id: sab_sh, store_idx: 7, data_offset: 4096)
    db_sites: [2]helios.LowDataBufferSite = [
        helios.LowDataBufferSite(fn_index: 30, pc: ta_get_pc, info: db_info),
        helios.LowDataBufferSite(fn_index: 30, pc: ta_set_pc, info: db_info),
    ]
    at_sites: [2]helios.LowAtomicsSite = [
        helios.LowAtomicsSite(fn_index: 30, pc: at_add_pc, info: helios.LowAtomicsInfo(op: builtins.AtomicsOp.Add, elem_kind: elements.KindTypedInt32, shape_id: ta_sh, field_off: 0, key_public_index: 0, buf_shape_id: sab_sh, store_idx: 7, data_offset: 4096, is_shared_struct: false, result_unused: false)),
        helios.LowAtomicsSite(fn_index: 30, pc: at_cas_pc, info: helios.LowAtomicsInfo(op: builtins.AtomicsOp.CompareExchange, elem_kind: builtins.SharedStructAtomicKind, shape_id: ss_sh, field_off: ss_off0, key_public_index: 0x3001, buf_shape_id: 0, store_idx: 0, data_offset: 0, is_shared_struct: true, result_unused: false)),
    ]
    var src := helios.LowClusterSource.Empty()
    src.shapes = some(&ss)
    src.ray_ic = some(&ric)
    src.atomics_sites = at_sites[..]
    src.data_buffer_sites = db_sites[..]

    var profs := a.Slice[helios.SiteProfile](6) else { fail layout.CompileError.Internal() }
    for i in 0..6 {
        profs[i] = helios.BuildEmptyProfile()
        profs[i].types = sem.FbInt32
    }
    input := helios.CompileInput(rec: &rec, profiles: profs[..])
    callees := V12aCallees.Empty()
    cells := helios.PipelineNoCells(unused: 0)

    for spectre in [false, true] {
        opts := helios.PipelineOptions(spectre_index_mask: spectre)
        var g1 := helios_ir.Graph.New(a)
        p1 := try helios.HeliosO1BuildRunWithOptions(a, mut g1, &input, helios.LowClusterLive.New(src), &callees, cells, helios_ir.Abi.Win64, helios.PipelineLimits.O1(), 30, 0, opts, helios.DefaultStepBudget)
        try V12aVerifyCore(a, &g1, try p1.Func(), try p1.Alloc(), p1.Deps().Len() > 0, spectre, V12aNoProofs)
        Assert(CheckLowConsts(&g1, p1.ConstRefs(), &V12aPublicCells(pub_idx: 0x3001)).IsNone())

        var g2 := helios_ir.Graph.New(a)
        p2 := try helios.HeliosO2BuildRunWithOptions(a, mut g2, &input, helios.LowClusterLive.New(src), &callees, cells, helios.ShapePeaLayout(shapes: &ss), helios_ir.Abi.Win64, helios.PipelineLimits.O2(), 30, 0, opts, helios.DefaultStepBudget)
        try V12aVerifyCore(a, &g2, try p2.Func(), try p2.Alloc(), p2.Deps().Len() > 0, spectre, p2.BceProofs())
        Assert(CheckLowConsts(&g2, p2.ConstRefs(), &V12aPublicCells(pub_idx: 0x3001)).IsNone())
    }
}

// 2. Full checking verify over dense-array loop (BCE + Spectre), BrandSlot, and GlobalCell VC7 folding.
test "O12A verify 2: dense array loop, BrandSlot, and GlobalCell VC7 pass full checking verify (SSA, J35, Spectre, Assume/PostCall)" (sys: &System) {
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

    arr_sh := try ss.GetOrCreateRootShape(none, V12aMakeRoot(shape.InstanceArray, 0))
    brand_sh := try ss.GetOrCreateRootShape(none, V12aMakeRoot(shape.InstanceOrdinary, 0))
    var assumps := try protector.AssumptionTable.New(a, 512, 512)
    defer assumps.Release()
    vc_brand := try assumps.AllocCell()
    var gdict := try protector.GlobalCellTable.New(a, hash.Secret(k0: 0x1111, k1: 0x2222))
    defer gdict.Release()
    _ = try gdict.Define(600, word.BoxInt32(9), shape.AttrWritable, 0, mut assumps)

    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 3)
    cb.SetRegisters(8, 8)
    sl_lt := try cb.AllocSlot(sem.SlotKind.Compare)
    sl_get := try cb.AllocSlot(sem.SlotKind.KeyedProp)
    sl_set := try cb.AllocSlot(sem.SlotKind.KeyedProp)
    sl_add := try cb.AllocSlot(sem.SlotKind.Arith)
    sl_inc := try cb.AllocSlot(sem.SlotKind.Arith)
    sl_lp := try cb.AllocSlot(sem.SlotKind.Loop)
    sl_br := try cb.AllocSlot(sem.SlotKind.Prop)
    sl_gl := try cb.AllocSlot(sem.SlotKind.Prop)
    k_br := try cb.consts.AddAtom(10, "val")
    k_gl := try cb.consts.AddAtom(600, "K")
    lbl_loop := try cb.NewLabel()
    lbl_exit := try cb.NewLabel()

    _ = try cb.Emit(ops.Op.GetGlobal, [lumen.OpReg(4), lumen.OpConst(k_gl), lumen.OpSlot(sl_gl)][..])
    _ = try cb.Emit(ops.Op.LdInt, [lumen.OpReg(5), lumen.OpImm(0)][..])
    br_idx := try cb.Emit(ops.Op.SetNamed, [lumen.OpReg(3), lumen.OpConst(k_br), lumen.OpReg(4), lumen.OpSlot(sl_br)][..])
    try cb.BindLabel(lbl_loop)
    _ = try cb.Emit(ops.Op.Lt, [lumen.OpReg(6), lumen.OpReg(5), lumen.OpReg(2), lumen.OpSlot(sl_lt)][..])
    _ = try cb.EmitCondJump(ops.Op.JmpFalse, 6, lbl_exit)
    get_idx := try cb.Emit(ops.Op.GetKeyed, [lumen.OpReg(7), lumen.OpReg(1), lumen.OpReg(5), lumen.OpSlot(sl_get)][..])
    set_idx := try cb.Emit(ops.Op.SetKeyed, [lumen.OpReg(1), lumen.OpReg(5), lumen.OpReg(7), lumen.OpSlot(sl_set)][..])
    _ = try cb.Emit(ops.Op.Add, [lumen.OpReg(4), lumen.OpReg(4), lumen.OpReg(7), lumen.OpSlot(sl_add)][..])
    _ = try cb.Emit(ops.Op.AddImm, [lumen.OpReg(5), lumen.OpReg(5), lumen.OpImm(1), lumen.OpSlot(sl_inc)][..])
    _ = try cb.EmitLoop(lbl_loop, sl_lp)
    try cb.BindLabel(lbl_exit)
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(4)][..])
    rec := try cb.Build()

    var ric := ic.RayIcCache.New(a)
    get_pc := try V12aInstrPc(&rec, get_idx)
    set_pc := try V12aInstrPc(&rec, set_idx)
    br_pc := try V12aInstrPc(&rec, br_idx)
    ric.AttachKeyedEntry(ric.KeyedSlot(31, get_pc), 31, get_pc, ic.KeyedIcEntry(shape_id: arr_sh, elem_kind: elements.KindPackedAny, is_array: true, writable: true))
    ric.AttachKeyedEntry(ric.KeyedSlot(31, set_pc), 31, set_pc, ic.KeyedIcEntry(shape_id: arr_sh, elem_kind: elements.KindPackedAny, is_array: true, writable: true))
    brands: [1]helios.LowBrandSite = [
        helios.LowBrandSite(fn_index: 31, pc: br_pc, accessor: helios.LowBrandAccessor(brand_lo: 1, brand_hi: 4, member_off: 32, is_store: true, shape_id: brand_sh, validity_cell: vc_brand)),
    ]
    var src := helios.LowClusterSource.Empty()
    src.shapes = some(&ss)
    src.ray_ic = some(&ric)
    src.global_dict = some(&gdict)
    src.brand_sites = brands[..]

    var profs := a.Slice[helios.SiteProfile](8) else { fail layout.CompileError.Internal() }
    for i in 0..8 {
        profs[i] = helios.BuildEmptyProfile()
        profs[i].types = sem.FbInt32
    }
    input := helios.CompileInput(rec: &rec, profiles: profs[..])
    callees := V12aCallees.Empty()
    cells := helios.LiveValidityCells(realm_cells: some(&assumps), cluster_cells: none)

    for spectre in [false, true] {
        opts := helios.PipelineOptions(spectre_index_mask: spectre)
        var g2 := helios_ir.Graph.New(a)
        p2 := try helios.HeliosO2BuildRunWithOptions(a, mut g2, &input, helios.LowClusterLive.New(src), &callees, cells, helios.ShapePeaLayout(shapes: &ss), helios_ir.Abi.Win64, helios.PipelineLimits.O2(), 31, 0, opts, helios.DefaultStepBudget)
        try V12aVerifyCore(a, &g2, try p2.Func(), try p2.Alloc(), p2.Deps().Len() > 0, spectre, p2.BceProofs())
    }
}

// 3. Full checking verify over 3-target polymorphic shape-guarded inlining (`J25`) + `LdConst` public atom (`J5`).
test "O12A verify 3: 3-target polymorphic inlining and LdConst public atom pass J25, J5, SSA, and Alloc/J27" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    var cb_c0 := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    cb_c0.SetRegisters(3, 3)
    s0 := try cb_c0.AllocSlot(sem.SlotKind.Arith)
    _ = try cb_c0.Emit(ops.Op.AddImm, [lumen.OpReg(2), lumen.OpReg(1), lumen.OpImm(1), lumen.OpSlot(s0)][..])
    _ = try cb_c0.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
    rec_c0 := try cb_c0.Build()

    var cb_c1 := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    cb_c1.SetRegisters(3, 3)
    s1 := try cb_c1.AllocSlot(sem.SlotKind.Arith)
    _ = try cb_c1.Emit(ops.Op.AddImm, [lumen.OpReg(2), lumen.OpReg(1), lumen.OpImm(2), lumen.OpSlot(s1)][..])
    _ = try cb_c1.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
    rec_c1 := try cb_c1.Build()

    var cb_c2 := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    cb_c2.SetRegisters(3, 3)
    s2 := try cb_c2.AllocSlot(sem.SlotKind.Arith)
    _ = try cb_c2.Emit(ops.Op.AddImm, [lumen.OpReg(2), lumen.OpReg(1), lumen.OpImm(3), lumen.OpSlot(s2)][..])
    _ = try cb_c2.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
    rec_c2 := try cb_c2.Build()

    var cprof := a.Slice[helios.SiteProfile](1) else { fail layout.CompileError.Internal() }
    cprof[0] = helios.BuildEmptyProfile()
    cprof[0].types = sem.FbInt32

    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
    cb.SetRegisters(5, 5)
    sc := try cb.AllocSlot(sem.SlotKind.Call)
    k_str := try cb.consts.AddAtom(77, "tag")
    _ = try cb.Emit(ops.Op.LdConst, [lumen.OpReg(4), lumen.OpConst(k_str)][..])
    _ = try cb.Emit(ops.Op.CallUndefThis, [lumen.OpReg(3), lumen.OpReg(1), lumen.OpRegRun(2, 1), lumen.OpSlot(sc)][..])
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(3)][..])
    caller := try cb.Build()

    var profs := a.Slice[helios.SiteProfile](1) else { fail layout.CompileError.Internal() }
    profs[0] = helios.BuildEmptyProfile()
    profs[0].ntargets = 3
    profs[0].targets[0] = 40
    profs[0].targets[1] = 41
    profs[0].targets[2] = 42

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
    fn_sh0 := try ss.GetOrCreateRootShape(none, V12aMakeRoot(shape.InstanceFunction, 2))
    fn_sh1 := try ss.AddDataProperty(fn_sh0, 901, shape.AttrDefaultData)
    fn_sh2 := try ss.AddDataProperty(fn_sh0, 902, shape.AttrDefaultData)

    var callees := V12aCallees.Empty()
    callees.ids[0] = 40
    callees.recs[0] = some(&rec_c0)
    callees.profs[0] = cprof[..]
    callees.shapes[0] = helios.VerifiedFunctionShape(&ss, fn_sh0)
    callees.ids[1] = 41
    callees.recs[1] = some(&rec_c1)
    callees.profs[1] = cprof[..]
    callees.shapes[1] = helios.VerifiedFunctionShape(&ss, fn_sh1)
    callees.ids[2] = 42
    callees.recs[2] = some(&rec_c2)
    callees.profs[2] = cprof[..]
    callees.shapes[2] = helios.VerifiedFunctionShape(&ss, fn_sh2)
    callees.count = 3

    atoms: [1]helios.LowPublicAtom = [helios.LowPublicAtom(atom_id: 77, public_index: 0x5555)]
    var src := helios.LowClusterSource.Empty()
    src.public_atoms = atoms[..]

    input := helios.CompileInput(rec: &caller, profiles: profs[..])
    cells := helios.PipelineNoCells(unused: 0)

    var g2 := helios_ir.Graph.New(a)
    p2 := try helios.HeliosO2BuildRun(a, mut g2, &input, helios.LowClusterLive.New(src), &callees, cells, helios.PipelineNoPeaLayout(unused: 0), helios_ir.Abi.Win64, helios.PipelineLimits.O2(), 32, 0, helios.DefaultStepBudget)
    try V12aVerifyCore(a, &g2, try p2.Func(), try p2.Alloc(), p2.Deps().Len() > 0, false, p2.BceProofs())
    Assert(p2.Frames().Len() == 3)
    Assert((try CheckInlineGuards(&g2, p2.Frames(), a)).IsNone())
    Assert(CheckLowConsts(&g2, p2.ConstRefs(), &V12aPublicCells(pub_idx: 0x5555)).IsNone())
}

// 4. Full checking verify over O2 `ShapePeaLayout` PEA (`RematObject` recipe verification) + O2 SIMD `Vec*` loop.
test "O12A verify 4: O2 ShapePeaLayout RematObject deopt recipe and O2 SIMD Vec loop pass VerifyRecipeForms, J35, SSA, and VerifySharedMemPostAlloc" (sys: &System) {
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

    s0 := try ss.GetOrCreateRootShape(none, V12aMakeRoot(shape.InstanceOrdinary, 4))
    s1 := try ss.AddDataProperty(s0, 200, shape.AttrDefaultData)
    off0 := Trunc[u32](cell.InlineSlotOffset(0, 0))
    var assumps := try protector.AssumptionTable.New(a, 512, 512)
    defer assumps.Release()
    vc_add := try assumps.AllocCell()
    pcells: [1]helios.LowProtoCell = [helios.LowProtoCell(shape_id: s0, key_atom: 200, validity_cell: vc_add)]

    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    cb.SetRegisters(5, 5)
    sl0 := try cb.AllocSlot(sem.SlotKind.Alloc)
    sl1 := try cb.AllocSlot(sem.SlotKind.Prop)
    sl2 := try cb.AllocSlot(sem.SlotKind.Arith)
    sl3 := try cb.AllocSlot(sem.SlotKind.Prop)
    sl4 := try cb.AllocSlot(sem.SlotKind.Arith)
    k_bp := try cb.consts.AddObjectBlueprint(s0, 0, V12aEmptyBytes)
    k_x := try cb.consts.AddAtom(200, "x")
    _ = try cb.Emit(ops.Op.NewObject, [lumen.OpReg(2), lumen.OpConst(k_bp), lumen.OpSlot(sl0)][..])
    set_idx := try cb.Emit(ops.Op.SetNamed, [lumen.OpReg(2), lumen.OpConst(k_x), lumen.OpReg(1), lumen.OpSlot(sl1)][..])
    _ = try cb.Emit(ops.Op.AddImm, [lumen.OpReg(3), lumen.OpReg(1), lumen.OpImm(1), lumen.OpSlot(sl2)][..])
    get_idx := try cb.Emit(ops.Op.GetNamed, [lumen.OpReg(4), lumen.OpReg(2), lumen.OpConst(k_x), lumen.OpSlot(sl3)][..])
    _ = try cb.Emit(ops.Op.Add, [lumen.OpReg(4), lumen.OpReg(4), lumen.OpReg(3), lumen.OpSlot(sl4)][..])
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(4)][..])
    rec := try cb.Build()

    var ric := ic.RayIcCache.New(a)
    set_pc := try V12aInstrPc(&rec, set_idx)
    get_pc := try V12aInstrPc(&rec, get_idx)
    var add_ent := ic.EmptyPropIcEntry
    add_ent.kind = ic.PropKindAddInline
    add_ent.writable = true
    add_ent.shape_id = s0
    add_ent.target_shape_id = s1
    add_ent.byte_off = off0
    ric.AttachPropEntry(ric.PropSlot(33, set_pc), 33, set_pc, 200, 0, add_ent)
    var get_ent := ic.EmptyPropIcEntry
    get_ent.kind = ic.PropKindOwnInline
    get_ent.writable = true
    get_ent.shape_id = s1
    get_ent.byte_off = off0
    ric.AttachPropEntry(ric.PropSlot(33, get_pc), 33, get_pc, 200, 0, get_ent)

    var src := helios.LowClusterSource.Empty()
    src.shapes = some(&ss)
    src.ray_ic = some(&ric)
    src.proto_cells = pcells[..]
    var profs := a.Slice[helios.SiteProfile](5) else { fail layout.CompileError.Internal() }
    for i in 0..5 {
        profs[i] = helios.BuildEmptyProfile()
        profs[i].types = sem.FbInt32
    }
    input := helios.CompileInput(rec: &rec, profiles: profs[..])
    callees := V12aCallees.Empty()
    cells := helios.LiveValidityCells(realm_cells: some(&assumps), cluster_cells: none)

    var g2 := helios_ir.Graph.New(a)
    p2 := try helios.HeliosO2BuildRun(a, mut g2, &input, helios.LowClusterLive.New(src), &callees, cells, helios.ShapePeaLayout(shapes: &ss), helios_ir.Abi.Win64, helios.PipelineLimits.O2(), 33, 0, helios.DefaultStepBudget)
    f2 := try p2.Func()
    al2 := try p2.Alloc()
    try V12aVerifyCore(a, &g2, f2, al2, p2.Deps().Len() > 0, false, p2.BceProofs())
    try VerifyRecipeForms(&g2, f2, al2, a)

    // SIMD `VecLoad` + `VecAdd` + `VecStore` + `VecReduceAdd` loop with J35 CageMask + IndexClamp through O2 + full verify.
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

    ledger := helios.ReprLedger.Empty()
    pv := try helios.HeliosO2Run(a, mut gv, helios_ir.Abi.Win64, helios.PipelineLimits.O2(), &ledger, helios.DefaultStepBudget)
    try V12aVerifyCore(a, &gv, try pv.Func(), try pv.Alloc(), false, false, pv.BceProofs())
}
