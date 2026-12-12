// Why: regression tests must lock down guarded lowering, validity-cell, Spectre ordering, and A36/inlining fixes.
//
// What: 7 regression tests covering SAB TypedArray cage bases, SharedStruct Atomics key guards, dense array
// null/kind checks, AddInline/SetGlobal/BrandSlot VC guards, Spectre NewArrayFromRun ordering, Index32
// safepoint safety, and DataCageMask/polymorphic inlining propagation.
//
// How: compiles targeted bytecode kernels via LowClusterLive and Helios O1/O2 and asserts IR, flags, and verifier errors.

// Dedicated positive and negative regression suite for the Lane O12A pre-merge JIT IR review fix pass:
// - TypedArray SAB-only guarded data-cage base (`OffTaBuffer` -> `InstanceSharedArrayBuffer` ->
//            `OffBufferMeta & 0xFFFF_FFFF == store_idx` -> `data_offset + byte_offset`), Uint8Clamped store exclusion.
// - `SharedStruct` `Atomics` eager field-key string guard (`key_public_index`, `J5` `ConstRefs`, `J24`).
// - `Atomics.store` on TypedArray returns the already `CheckTag(Int32)`-guarded `v0` value directly.
// - Dense array `elems != 0` null-region guard, holey store refusal, and 8-byte kind restriction.
// - `PropKindAddInline` VC2/VC3 + slot-before-shape order (O1 & O2 PEA), Function `OffFunctionFlags == 0`,
//            cross-realm/key_atom RayIcCache checks, and `Exotic(SharedStruct/SharedArray) == true`.
// - `SetGlobal` requires live VC7 `ConstantType` + value-kind guard (`Mutable` & broken VC7 stay generic).
// - `BrandSlot` requires receiver `shape_id` + live VC4 validity cell (`0` / missing / broken stay generic).
// - `NewArrayFromRun` under `spectre_index_mask: true` hoists all `CheckBounds` before `AllocArray` (`J24`).
// - `Index32ToWord64` remat/pinned around safepoints + `SharedMemRow.A36DetachedIndex32` positive & negative.
// - `InlinePass.BuildCallee` propagates `Builder.DataCageMask`.
// - Polymorphic inlining rejects duplicate targets and non-function shapes (`VerifiedFunctionShape`).

import helios
import helios_ir
import layout
import oct_base.hash
import oct_exec.builtins.buffer
import oct_exec.builtins.typedarray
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
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.protector
import oct_object.shape
import oct_platform.vm

const RfEmptyProfs: []helios.SiteProfile = []
const RfEmptyBytes: []u8 = []

// Counts live nodes (including block terminators) with opcode `op` in graph `g`.
RfCount(g: &helios_ir.Graph, op: helios_ir.Op): int {
    var n := 0
    for bidx in 0..g.BlockCount() {
        blk := g.BlockAt(Trunc[u32](bidx))
        if blk.dead {
            continue
        }
        var nid := blk.first
        for nid != helios_ir.NoNode {
            nd := g.NodeAt(nid)
            if nd.op == op {
                n += 1
            }
            nid = nd.next
        }
        if blk.term != helios_ir.NoNode && g.Op(blk.term) == op {
            n += 1
        }
    }
    return n
}

// Returns true iff graph `g` contains an `Op.LoadField` at byte offset `off`.
RfHasLoadOff(g: &helios_ir.Graph, off: u64): bool {
    for bidx in 0..g.BlockCount() {
        var nid := g.BlockAt(Trunc[u32](bidx)).first
        for nid != helios_ir.NoNode {
            nd := g.NodeAt(nid)
            if nd.op == helios_ir.Op.LoadField && nd.imm == off {
                return true
            }
            nid = nd.next
        }
    }
    return false
}

// Returns true iff `op_a` appears strictly before `op_b` in block-order traversal of `g`.
// When `req_rep_b` is `some(r)`, `op_b` must also have representation `r`.
RfOrderOpRep(g: &helios_ir.Graph, op_a: helios_ir.Op, imm_a: u64, any_a: bool, op_b: helios_ir.Op, imm_b: u64, any_b: bool, req_rep_b: ?helios_ir.Rep): bool {
    var first_a := -1
    var first_b := -1
    var seq := 0
    for bidx in 0..g.BlockCount() {
        var nid := g.BlockAt(Trunc[u32](bidx)).first
        for nid != helios_ir.NoNode {
            nd := g.NodeAt(nid)
            if nd.op == op_a && (any_a || nd.imm == imm_a) && first_a < 0 {
                first_a = seq
            }
            rep_ok := if r := req_rep_b { nd.rep == r } else { true }
            if nd.op == op_b && (any_b || nd.imm == imm_b) && rep_ok && first_b < 0 {
                first_b = seq
            }
            seq += 1
            nid = nd.next
        }
    }
    return first_a >= 0 && first_b > first_a
}

RfOrderOp(g: &helios_ir.Graph, op_a: helios_ir.Op, imm_a: u64, any_a: bool, op_b: helios_ir.Op, imm_b: u64, any_b: bool): bool {
    return RfOrderOpRep(g, op_a, imm_a, any_a, op_b, imm_b, any_b, none)
}

// Builds `input` with `InlinePass` (no O1/O2 passes) and returns the finished pass for `CheckBuildEager` (`J24`) checks.
RfBuildInline[V: helios.ValidityCells + Plain](
    a: &Arena,
    g: mut helios_ir.Graph,
    input: &helios.CompileInput,
    src: helios.LowClusterSource,
    callees: &V12aCallees,
    cells: V,
    fn_index: u32,
    spectre: bool,
    data_mask: u64,
): layout.CompileError!helios.InlinePass[helios.LowClusterLive, V12aCallees, V] from a, input, src, callees, cells {
    var b := helios.Builder.New(a, helios.CompileInput(rec: input.rec, profiles: input.profiles), helios.BuildFrame.Outer())
    b.SetSpectreMask(spectre)
    b.SetDataCageMask(data_mask)
    try b.EnterDefault(g)
    var p := helios.InlinePass.New(a, b, helios.LowClusterLive.New(src), callees, cells, helios.InlineLimitsO2(), fn_index, 0)
    _ = try helios.RunStepped(mut p, g, helios.DefaultStepBudget)
    return p
}

// 1. TypedArray requires guarded SAB data-cage base and excludes Uint8Clamped stores.
test "O12A review [B-1]: TypedArray requires guarded SAB data-cage base and rejects Uint8Clamped stores" (sys: &System) {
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
    clamped_sh := try ss.GetOrCreateRootShape(none, V12aMakeRoot(cell.InstanceUint8ClampedArray, 0))
    sab_sh := try ss.GetOrCreateRootShape(none, V12aMakeRoot(cell.InstanceSharedArrayBuffer, 0))
    ord_sh := try ss.GetOrCreateRootShape(none, V12aMakeRoot(shape.InstanceOrdinary, 0))

    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 3)
    cb.SetRegisters(6, 6)
    sl0 := try cb.AllocSlot(sem.SlotKind.KeyedProp)
    sl1 := try cb.AllocSlot(sem.SlotKind.KeyedProp)
    get_idx := try cb.Emit(ops.Op.GetKeyed, &[lumen.OpReg(4), lumen.OpReg(1), lumen.OpReg(2), lumen.OpSlot(sl0)])
    set_idx := try cb.Emit(ops.Op.SetKeyed, &[lumen.OpReg(1), lumen.OpReg(2), lumen.OpReg(3), lumen.OpSlot(sl1)])
    _ = try cb.Emit(ops.Op.Return, &[lumen.OpReg(4)])
    rec := try cb.Build()
    get_pc := try V12aInstrPc(&rec, get_idx)
    set_pc := try V12aInstrPc(&rec, set_idx)

    var profs := a.Slice[helios.SiteProfile](2) else { fail layout.CompileError.Internal() }
    for i in 0..2 {
        profs[i] = helios.BuildEmptyProfile()
        profs[i].types = sem.FbInt32
    }
    input := helios.CompileInput(rec: &rec, profiles: profs[..])
    callees := V12aCallees.Empty()
    cells := helios.PipelineNoCells(unused: 0)

    var ric := ic.RayIcCache.New(a)
    ric.AttachKeyedEntry(ric.KeyedSlot(61, get_pc), 61, get_pc, ic.KeyedIcEntry(shape_id: ta_sh, elem_kind: elements.KindTypedInt32, is_array: false, writable: true))
    ric.AttachKeyedEntry(ric.KeyedSlot(61, set_pc), 61, set_pc, ic.KeyedIcEntry(shape_id: ta_sh, elem_kind: elements.KindTypedInt32, is_array: false, writable: true))

    // 1a: Unshared ArrayBuffer (no DataBufferFeedback) -> stays CallGeneric.
    var src_unshared := helios.LowClusterSource.Empty()
    src_unshared.shapes = some(&ss)
    src_unshared.ray_ic = some(&ric)
    var g_un := helios_ir.Graph.New(a)
    _ = try helios.HeliosO1BuildRun(a, mut g_un, &input, helios.LowClusterLive.New(src_unshared), &callees, cells, helios_ir.Abi.Win64, helios.PipelineLimits.O1(), 61, 0, helios.DefaultStepBudget)
    Assert(RfCount(&g_un, helios_ir.Op.LoadTypedArray) == 0 && RfCount(&g_un, helios_ir.Op.StoreTypedArray) == 0 && RfCount(&g_un, helios_ir.Op.CallGeneric) == 2)

    // 1b: Non-SAB buf_shape_id (InstanceOrdinary) -> stays CallGeneric.
    bad_db: [2]helios.LowDataBufferSite = [
        helios.LowDataBufferSite(fn_index: 61, pc: get_pc, info: helios.LowDataBufferInfo(buf_shape_id: ord_sh, store_idx: 2, data_offset: 1024)),
        helios.LowDataBufferSite(fn_index: 61, pc: set_pc, info: helios.LowDataBufferInfo(buf_shape_id: ord_sh, store_idx: 2, data_offset: 1024)),
    ]
    var src_bad := src_unshared
    src_bad.data_buffer_sites = &bad_db
    var g_bad := helios_ir.Graph.New(a)
    _ = try helios.HeliosO1BuildRun(a, mut g_bad, &input, helios.LowClusterLive.New(src_bad), &callees, cells, helios_ir.Abi.Win64, helios.PipelineLimits.O1(), 61, 0, helios.DefaultStepBudget)
    Assert(RfCount(&g_bad, helios_ir.Op.LoadTypedArray) == 0 && RfCount(&g_bad, helios_ir.Op.StoreTypedArray) == 0)

    // 1c: Valid SAB data-cage base -> lowers cleanly with OffBufferMeta guard, Word64Add, CageMask, J35 & J24.
    good_db: [2]helios.LowDataBufferSite = [
        helios.LowDataBufferSite(fn_index: 61, pc: get_pc, info: helios.LowDataBufferInfo(buf_shape_id: sab_sh, store_idx: 9, data_offset: 8192)),
        helios.LowDataBufferSite(fn_index: 61, pc: set_pc, info: helios.LowDataBufferInfo(buf_shape_id: sab_sh, store_idx: 9, data_offset: 8192)),
    ]
    var src_ok := src_unshared
    src_ok.data_buffer_sites = &good_db
    var g_raw := helios_ir.Graph.New(a)
    p_raw := try RfBuildInline(a, mut g_raw, &input, src_ok, &callees, cells, 61, false, vm.CompactDataMask)
    Assert((try CheckBuildEager(&g_raw, p_raw.Marks(), a)).IsNone())
    Assert(RfCount(&g_raw, helios_ir.Op.LoadTypedArray) == 1 && RfCount(&g_raw, helios_ir.Op.StoreTypedArray) == 1)
    Assert(RfHasLoadOff(&g_raw, typedarray.OffTaBuffer) && RfHasLoadOff(&g_raw, buffer.OffBufferMeta) && RfHasLoadOff(&g_raw, typedarray.OffTaByteOffset))
    Assert(RfCount(&g_raw, helios_ir.Op.Word64Add) >= 2 && RfCount(&g_raw, helios_ir.Op.CageMask) >= 2)
    try VerifySsa(&g_raw, a)
    try VerifyJ35(&g_raw)

    // 1d: Uint8ClampedArray with valid SAB -> load lowers, store stays CallGeneric (preserves clamp semantics).
    var ric_c := ic.RayIcCache.New(a)
    ric_c.AttachKeyedEntry(ric_c.KeyedSlot(62, get_pc), 62, get_pc, ic.KeyedIcEntry(shape_id: clamped_sh, elem_kind: elements.KindTypedUint8Clamped, is_array: false, writable: true))
    ric_c.AttachKeyedEntry(ric_c.KeyedSlot(62, set_pc), 62, set_pc, ic.KeyedIcEntry(shape_id: clamped_sh, elem_kind: elements.KindTypedUint8Clamped, is_array: false, writable: true))
    clamped_db: [2]helios.LowDataBufferSite = [
        helios.LowDataBufferSite(fn_index: 62, pc: get_pc, info: helios.LowDataBufferInfo(buf_shape_id: sab_sh, store_idx: 9, data_offset: 8192)),
        helios.LowDataBufferSite(fn_index: 62, pc: set_pc, info: helios.LowDataBufferInfo(buf_shape_id: sab_sh, store_idx: 9, data_offset: 8192)),
    ]
    var src_c := helios.LowClusterSource.Empty()
    src_c.shapes = some(&ss)
    src_c.ray_ic = some(&ric_c)
    src_c.data_buffer_sites = &clamped_db
    var g_c := helios_ir.Graph.New(a)
    _ = try helios.HeliosO1BuildRun(a, mut g_c, &input, helios.LowClusterLive.New(src_c), &callees, cells, helios_ir.Abi.Win64, helios.PipelineLimits.O1(), 62, 0, helios.DefaultStepBudget)
    Assert(RfCount(&g_c, helios_ir.Op.LoadTypedArray) == 1 && RfCount(&g_c, helios_ir.Op.StoreTypedArray) == 0 && RfCount(&g_c, helios_ir.Op.CallGeneric) == 1)

    // 1e: Atomics.add on TypedArray with non-SAB buf_shape_id stays CallGeneric.
    var acb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 3)
    acb.SetRegisters(5, 5)
    at_idx := try acb.Emit(ops.Op.CallIntrinsic, &[lumen.OpReg(4), lumen.OpIntrinsic(builtins.AtomicsIntrinsicId(builtins.AtomicsOp.Add)), lumen.OpRegRun(1, 3)])
    _ = try acb.Emit(ops.Op.Return, &[lumen.OpReg(4)])
    arec := try acb.Build()
    at_pc := try V12aInstrPc(&arec, at_idx)
    bad_at: [1]helios.LowAtomicsSite = [
        helios.LowAtomicsSite(fn_index: 63, pc: at_pc, info: helios.LowAtomicsInfo(op: builtins.AtomicsOp.Add, elem_kind: elements.KindTypedInt32, shape_id: ta_sh, field_off: 0, key_public_index: 0, buf_shape_id: ord_sh, store_idx: 1, data_offset: 0, is_shared_struct: false, result_unused: false)),
    ]
    var src_at := helios.LowClusterSource.Empty()
    src_at.shapes = some(&ss)
    src_at.atomics_sites = &bad_at
    ain := helios.CompileInput(rec: &arec, profiles: RfEmptyProfs)
    var g_at := helios_ir.Graph.New(a)
    _ = try helios.HeliosO1BuildRun(a, mut g_at, &ain, helios.LowClusterLive.New(src_at), &callees, cells, helios_ir.Abi.Win64, helios.PipelineLimits.O1(), 63, 0, helios.DefaultStepBudget)
    Assert(RfCount(&g_at, helios_ir.Op.Atomic) == 0 && RfCount(&g_at, helios_ir.Op.CallGeneric) == 1)
}

// 2. & SharedStruct Atomics field-key guard + Atomics.store return value.
test "O12A review [B-2] & [B-3]: SharedStruct Atomics guards field key (J5/J24) and Atomics.store returns original guarded Int32" (sys: &System) {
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

    sh_keys: [1]u32 = [300]
    ss_sh := try ss.CreateSharedStructShape(0xCC01, word.Null, &sh_keys, shape.AttrWritable)
    ss_off0 := Trunc[u32](exotic.SharedStructFieldOffset(0))
    u32_sh := try ss.GetOrCreateRootShape(none, V12aMakeRoot(cell.InstanceUint32Array, 0))
    sab_sh := try ss.GetOrCreateRootShape(none, V12aMakeRoot(cell.InstanceSharedArrayBuffer, 0))

    // Atomics.load(sharedStruct, key)
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
    cb.SetRegisters(4, 4)
    ld_idx := try cb.Emit(ops.Op.CallIntrinsic, &[lumen.OpReg(3), lumen.OpIntrinsic(builtins.AtomicsIntrinsicId(builtins.AtomicsOp.Load)), lumen.OpRegRun(1, 2)])
    _ = try cb.Emit(ops.Op.Return, &[lumen.OpReg(3)])
    rec := try cb.Build()
    ld_pc := try V12aInstrPc(&rec, ld_idx)
    in_ss := helios.CompileInput(rec: &rec, profiles: RfEmptyProfs)
    callees := V12aCallees.Empty()
    cells := helios.PipelineNoCells(unused: 0)

    // 2a: key_public_index == 0 -> refused, stays CallGeneric.
    at_zero: [1]helios.LowAtomicsSite = [
        helios.LowAtomicsSite(fn_index: 64, pc: ld_pc, info: helios.LowAtomicsInfo(op: builtins.AtomicsOp.Load, elem_kind: builtins.SharedStructAtomicKind, shape_id: ss_sh, field_off: ss_off0, key_public_index: 0, buf_shape_id: 0, store_idx: 0, data_offset: 0, is_shared_struct: true, result_unused: false)),
    ]
    var src0 := helios.LowClusterSource.Empty()
    src0.shapes = some(&ss)
    src0.atomics_sites = &at_zero
    var g0 := helios_ir.Graph.New(a)
    _ = try helios.HeliosO1BuildRun(a, mut g0, &in_ss, helios.LowClusterLive.New(src0), &callees, cells, helios_ir.Abi.Win64, helios.PipelineLimits.O1(), 64, 0, helios.DefaultStepBudget)
    Assert(RfCount(&g0, helios_ir.Op.Atomic) == 0 && RfCount(&g0, helios_ir.Op.CallGeneric) == 1)

    // 2b: key_public_index == 0x3111 -> emits TaggedEq + Guard(CaseMiss) before Op.Atomic, registers J5 ConstRef, passes J24.
    at_ok: [1]helios.LowAtomicsSite = [
        helios.LowAtomicsSite(fn_index: 64, pc: ld_pc, info: helios.LowAtomicsInfo(op: builtins.AtomicsOp.Load, elem_kind: builtins.SharedStructAtomicKind, shape_id: ss_sh, field_off: ss_off0, key_public_index: 0x3111, buf_shape_id: 0, store_idx: 0, data_offset: 0, is_shared_struct: true, result_unused: false)),
    ]
    var src_ok := helios.LowClusterSource.Empty()
    src_ok.shapes = some(&ss)
    src_ok.atomics_sites = &at_ok
    var g_raw := helios_ir.Graph.New(a)
    p_raw := try RfBuildInline(a, mut g_raw, &in_ss, src_ok, &callees, cells, 64, false, vm.CompactDataMask)
    Assert((try CheckBuildEager(&g_raw, p_raw.Marks(), a)).IsNone())
    Assert(RfCount(&g_raw, helios_ir.Op.Atomic) == 1 && RfCount(&g_raw, helios_ir.Op.TaggedEq) == 1)
    Assert(RfOrderOp(&g_raw, helios_ir.Op.TaggedEq, 0, true, helios_ir.Op.Atomic, 0, true))
    Assert(RfOrderOp(&g_raw, helios_ir.Op.Guard, 0, true, helios_ir.Op.Atomic, 0, true))
    Assert(CheckLowConsts(&g_raw, p_raw.ConstRefs(), &V12aPublicCells(pub_idx: 0x3111)).IsNone())

    // Atomics.store(u32_arr, idx, val) returns guarded val directly (no BoxUint32 on Op.Atomic result).
    var scb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 3)
    scb.SetRegisters(5, 5)
    st_idx := try scb.Emit(ops.Op.CallIntrinsic, &[lumen.OpReg(4), lumen.OpIntrinsic(builtins.AtomicsIntrinsicId(builtins.AtomicsOp.Store)), lumen.OpRegRun(1, 3)])
    _ = try scb.Emit(ops.Op.Return, &[lumen.OpReg(4)])
    srec := try scb.Build()
    st_pc := try V12aInstrPc(&srec, st_idx)
    at_st: [1]helios.LowAtomicsSite = [
        helios.LowAtomicsSite(fn_index: 65, pc: st_pc, info: helios.LowAtomicsInfo(op: builtins.AtomicsOp.Store, elem_kind: elements.KindTypedUint32, shape_id: u32_sh, field_off: 0, key_public_index: 0, buf_shape_id: sab_sh, store_idx: 4, data_offset: 4096, is_shared_struct: false, result_unused: false)),
    ]
    var src_st := helios.LowClusterSource.Empty()
    src_st.shapes = some(&ss)
    src_st.atomics_sites = &at_st
    sin := helios.CompileInput(rec: &srec, profiles: RfEmptyProfs)
    var g_st := helios_ir.Graph.New(a)
    _ = try helios.HeliosO1BuildRun(a, mut g_st, &sin, helios.LowClusterLive.New(src_st), &callees, cells, helios_ir.Abi.Win64, helios.PipelineLimits.O1(), 65, 0, helios.DefaultStepBudget)
    Assert(RfCount(&g_st, helios_ir.Op.Atomic) == 1 && RfCount(&g_st, helios_ir.Op.BoxUint32) == 0 && RfCount(&g_st, helios_ir.Op.BoxInt32) == 0)
    var ret_uses_atomic := false
    for bidx in 0..g_st.BlockCount() {
        t := g_st.BlockAt(Trunc[u32](bidx)).term
        if t != helios_ir.NoNode && g_st.Op(t) == helios_ir.Op.Return && g_st.NodeAt(t).ninputs >= 1 {
            rv := g_st.Input(t, 0)
            if g_st.Op(rv) == helios_ir.Op.Atomic {
                ret_uses_atomic = true
            }
        }
    }
    Assert(!ret_uses_atomic)
}

// 3. Dense array guards `elems != 0`, rejects holey stores and unsupported 4-byte/HoleyDouble kinds.
test "O12A review [B-4]: DenseArray guards non-null elements store and restricts to 8-byte supported kinds" (sys: &System) {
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

    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 3)
    cb.SetRegisters(5, 5)
    sl0 := try cb.AllocSlot(sem.SlotKind.KeyedProp)
    sl1 := try cb.AllocSlot(sem.SlotKind.KeyedProp)
    get_idx := try cb.Emit(ops.Op.GetKeyed, &[lumen.OpReg(4), lumen.OpReg(1), lumen.OpReg(2), lumen.OpSlot(sl0)])
    set_idx := try cb.Emit(ops.Op.SetKeyed, &[lumen.OpReg(1), lumen.OpReg(2), lumen.OpReg(3), lumen.OpSlot(sl1)])
    _ = try cb.Emit(ops.Op.Return, &[lumen.OpReg(4)])
    rec := try cb.Build()
    get_pc := try V12aInstrPc(&rec, get_idx)
    set_pc := try V12aInstrPc(&rec, set_idx)

    var profs := a.Slice[helios.SiteProfile](2) else { fail layout.CompileError.Internal() }
    for i in 0..2 {
        profs[i] = helios.BuildEmptyProfile()
        profs[i].types = sem.FbInt32
    }
    input := helios.CompileInput(rec: &rec, profiles: profs[..])
    callees := V12aCallees.Empty()
    cells := helios.PipelineNoCells(unused: 0)

    // 3a: Unsupported kinds (HoleyInt32 and HoleyDouble) stay CallGeneric on both get and set.
    for bad_k in [elements.KindHoleyInt32, elements.KindHoleyDouble] {
        var ric := ic.RayIcCache.New(a)
        ric.AttachKeyedEntry(ric.KeyedSlot(66, get_pc), 66, get_pc, ic.KeyedIcEntry(shape_id: arr_sh, elem_kind: bad_k, is_array: true, writable: true))
        ric.AttachKeyedEntry(ric.KeyedSlot(66, set_pc), 66, set_pc, ic.KeyedIcEntry(shape_id: arr_sh, elem_kind: bad_k, is_array: true, writable: true))
        var src := helios.LowClusterSource.Empty()
        src.shapes = some(&ss)
        src.ray_ic = some(&ric)
        var g := helios_ir.Graph.New(a)
        _ = try helios.HeliosO1BuildRun(a, mut g, &input, helios.LowClusterLive.New(src), &callees, cells, helios_ir.Abi.Win64, helios.PipelineLimits.O1(), 66, 0, helios.DefaultStepBudget)
        Assert(RfCount(&g, helios_ir.Op.LoadElement) == 0 && RfCount(&g, helios_ir.Op.StoreElement) == 0 && RfCount(&g, helios_ir.Op.CallGeneric) == 2)
    }

    // 3a-ref32: KindPackedRef32 lowers both GetKeyed and SetKeyed directly via 4B Index32 LoadElement/StoreElement.
    var ric_r := ic.RayIcCache.New(a)
    ric_r.AttachKeyedEntry(ric_r.KeyedSlot(70, get_pc), 70, get_pc, ic.KeyedIcEntry(shape_id: arr_sh, elem_kind: elements.KindPackedRef32, is_array: true, writable: true))
    ric_r.AttachKeyedEntry(ric_r.KeyedSlot(70, set_pc), 70, set_pc, ic.KeyedIcEntry(shape_id: arr_sh, elem_kind: elements.KindPackedRef32, is_array: true, writable: true))
    var src_r := helios.LowClusterSource.Empty()
    src_r.shapes = some(&ss)
    src_r.ray_ic = some(&ric_r)
    var g_r := helios_ir.Graph.New(a)
    _ = try helios.HeliosO1BuildRun(a, mut g_r, &input, helios.LowClusterLive.New(src_r), &callees, cells, helios_ir.Abi.Win64, helios.PipelineLimits.O1(), 70, 0, helios.DefaultStepBudget)
    Assert(RfCount(&g_r, helios_ir.Op.LoadElement) == 1 && RfCount(&g_r, helios_ir.Op.StoreElement) == 1 && RfCount(&g_r, helios_ir.Op.CallGeneric) == 0)
    try VerifySsa(&g_r, a)
    try VerifyJ35(&g_r)

    // 3a-int32 (O15A): KindPackedInt32 lowers both GetKeyed and SetKeyed directly via 4B Int32 LoadElement/StoreElement.
    var ric_i := ic.RayIcCache.New(a)
    ric_i.AttachKeyedEntry(ric_i.KeyedSlot(69, get_pc), 69, get_pc, ic.KeyedIcEntry(shape_id: arr_sh, elem_kind: elements.KindPackedInt32, is_array: true, writable: true))
    ric_i.AttachKeyedEntry(ric_i.KeyedSlot(69, set_pc), 69, set_pc, ic.KeyedIcEntry(shape_id: arr_sh, elem_kind: elements.KindPackedInt32, is_array: true, writable: true))
    var src_i := helios.LowClusterSource.Empty()
    src_i.shapes = some(&ss)
    src_i.ray_ic = some(&ric_i)
    var g_i := helios_ir.Graph.New(a)
    _ = try helios.HeliosO1BuildRun(a, mut g_i, &input, helios.LowClusterLive.New(src_i), &callees, cells, helios_ir.Abi.Win64, helios.PipelineLimits.O1(), 69, 0, helios.DefaultStepBudget)
    Assert(RfCount(&g_i, helios_ir.Op.LoadElement) == 1 && RfCount(&g_i, helios_ir.Op.StoreElement) == 1 && RfCount(&g_i, helios_ir.Op.CallGeneric) == 0)
    try VerifySsa(&g_i, a)
    try VerifyJ35(&g_i)

    // 3b: KindHoleyAny lowers GetKeyed (with elems != 0 guard) and refuses SetKeyed (stays CallGeneric).
    var ric_h := ic.RayIcCache.New(a)
    ric_h.AttachKeyedEntry(ric_h.KeyedSlot(67, get_pc), 67, get_pc, ic.KeyedIcEntry(shape_id: arr_sh, elem_kind: elements.KindHoleyAny, is_array: true, writable: true))
    ric_h.AttachKeyedEntry(ric_h.KeyedSlot(67, set_pc), 67, set_pc, ic.KeyedIcEntry(shape_id: arr_sh, elem_kind: elements.KindHoleyAny, is_array: true, writable: true))
    var src_h := helios.LowClusterSource.Empty()
    src_h.shapes = some(&ss)
    src_h.ray_ic = some(&ric_h)
    var g_h := helios_ir.Graph.New(a)
    p_h := try RfBuildInline(a, mut g_h, &input, src_h, &callees, cells, 67, false, vm.CompactDataMask)
    Assert((try CheckBuildEager(&g_h, p_h.Marks(), a)).IsNone())
    Assert(RfCount(&g_h, helios_ir.Op.LoadElement) == 1 && RfCount(&g_h, helios_ir.Op.StoreElement) == 0 && RfCount(&g_h, helios_ir.Op.CallGeneric) == 1)
    Assert(RfOrderOpRep(&g_h, helios_ir.Op.Word64Eq, 0, true, helios_ir.Op.LoadField, elements.OffStoreLength, false, some(helios_ir.Rep.Int32)))
    Assert(RfOrderOpRep(&g_h, helios_ir.Op.Guard, 0, true, helios_ir.Op.LoadField, elements.OffStoreLength, false, some(helios_ir.Rep.Int32)))
    try VerifySsa(&g_h, a)
    try VerifyJ35(&g_h)

    // 3c: KindPackedDouble lowers both GetKeyed and SetKeyed with non-null elems guard.
    var ric_d := ic.RayIcCache.New(a)
    ric_d.AttachKeyedEntry(ric_d.KeyedSlot(68, get_pc), 68, get_pc, ic.KeyedIcEntry(shape_id: arr_sh, elem_kind: elements.KindPackedDouble, is_array: true, writable: true))
    ric_d.AttachKeyedEntry(ric_d.KeyedSlot(68, set_pc), 68, set_pc, ic.KeyedIcEntry(shape_id: arr_sh, elem_kind: elements.KindPackedDouble, is_array: true, writable: true))
    var src_d := helios.LowClusterSource.Empty()
    src_d.shapes = some(&ss)
    src_d.ray_ic = some(&ric_d)
    var g_d := helios_ir.Graph.New(a)
    _ = try helios.HeliosO1BuildRun(a, mut g_d, &input, helios.LowClusterLive.New(src_d), &callees, cells, helios_ir.Abi.Win64, helios.PipelineLimits.O1(), 68, 0, helios.DefaultStepBudget)
    Assert(RfCount(&g_d, helios_ir.Op.LoadElement) == 1 && RfCount(&g_d, helios_ir.Op.StoreElement) == 1 && RfCount(&g_d, helios_ir.Op.CallGeneric) == 0)
    try VerifySsa(&g_d, a)
    try VerifyJ35(&g_d)
}

// 4. AddInline VC2/VC3 + slot-before-shape order, Function OffFunctionFlags guard, cross-realm & Exotic SharedStruct.
test "O12A review [B-5]: AddInline VC2/VC3 + slot-before-shape order, Function lazy-prototype guard, cross-realm & Exotic SharedStruct" (sys: &System) {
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
    fn_s0 := try ss.GetOrCreateRootShape(none, V12aMakeRoot(shape.InstanceFunction, 2))
    fn_s1 := try ss.AddDataProperty(fn_s0, 201, shape.AttrDefaultData)
    sh_keys: [1]u32 = [300]
    ss_sh := try ss.CreateSharedStructShape(0xDD01, word.Null, &sh_keys, shape.AttrWritable)
    sa_sh := try ss.GetOrCreateSharedArrayShape(word.Null)
    off0 := Trunc[u32](cell.InlineSlotOffset(0, 0))

    // 4a: LowClusterSource.Exotic returns true for SharedStruct & SharedArray, false for ordinary.
    var src_ex := helios.LowClusterSource.Empty()
    src_ex.shapes = some(&ss)
    Assert(src_ex.Exotic(ss_sh) && src_ex.Exotic(sa_sh) && !src_ex.Exotic(s0))

    // 4b: PropKindAddInline refuses missing or invalidated VC2/VC3, succeeds with live VC2/VC3 & slot-before-shape order.
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
    cb.SetRegisters(4, 4)
    sl0 := try cb.AllocSlot(sem.SlotKind.Prop)
    k_x := try cb.consts.AddAtom(200, "x")
    set_idx := try cb.Emit(ops.Op.SetNamed, &[lumen.OpReg(1), lumen.OpConst(k_x), lumen.OpReg(2), lumen.OpSlot(sl0)])
    _ = try cb.Emit(ops.Op.Return, &[lumen.OpReg(2)])
    rec := try cb.Build()
    set_pc := try V12aInstrPc(&rec, set_idx)
    var ric := ic.RayIcCache.New(a)
    var add_ent := ic.EmptyPropIcEntry
    add_ent.kind = ic.PropKindAddInline
    add_ent.writable = true
    add_ent.shape_id = s0
    add_ent.target_shape_id = s1
    add_ent.byte_off = off0
    ric.AttachPropEntry(ric.PropSlot(69, set_pc), 69, set_pc, 200, 0, add_ent)

    var profs := a.Slice[helios.SiteProfile](1) else { fail layout.CompileError.Internal() }
    profs[0] = helios.BuildEmptyProfile()
    profs[0].types = sem.FbInt32
    in_add := helios.CompileInput(rec: &rec, profiles: profs[..])
    callees := V12aCallees.Empty()

    var assumps := try protector.AssumptionTable.New(a, 512, 512)
    defer assumps.Release()
    deps := try protector.DepTable.New(16, 4)
    defer deps.Release()
    vc_live := try assumps.AllocCell()
    vc_dead := try assumps.AllocCell()
    _ = assumps.InvalidateCell(vc_dead, &deps, 1)
    live_cells := helios.LiveValidityCells(realm_cells: some(&assumps), cluster_cells: none)

    // Missing proto_cells -> CallGeneric
    var src_no_vc := helios.LowClusterSource.Empty()
    src_no_vc.shapes = some(&ss)
    src_no_vc.ray_ic = some(&ric)
    var g_novc := helios_ir.Graph.New(a)
    _ = try helios.HeliosO1BuildRun(a, mut g_novc, &in_add, helios.LowClusterLive.New(src_no_vc), &callees, live_cells, helios_ir.Abi.Win64, helios.PipelineLimits.O1(), 69, 0, helios.DefaultStepBudget)
    Assert(RfCount(&g_novc, helios_ir.Op.StoreField) == 0 && RfCount(&g_novc, helios_ir.Op.CallGeneric) == 1)

    // Invalidated VC -> CallGeneric
    dead_pcs: [1]helios.LowProtoCell = [helios.LowProtoCell(shape_id: s0, key_atom: 200, validity_cell: vc_dead)]
    var src_dead := src_no_vc
    src_dead.proto_cells = &dead_pcs
    var g_dead := helios_ir.Graph.New(a)
    _ = try helios.HeliosO1BuildRun(a, mut g_dead, &in_add, helios.LowClusterLive.New(src_dead), &callees, live_cells, helios_ir.Abi.Win64, helios.PipelineLimits.O1(), 69, 0, helios.DefaultStepBudget)
    Assert(RfCount(&g_dead, helios_ir.Op.StoreField) == 0 && RfCount(&g_dead, helios_ir.Op.CallGeneric) == 1)

    // Live VC -> StoreField(off0) strictly BEFORE StoreField(OffShapeId) + VC recorded in Deps().
    live_pcs: [1]helios.LowProtoCell = [helios.LowProtoCell(shape_id: s0, key_atom: 200, validity_cell: vc_live)]
    var src_live := src_no_vc
    src_live.proto_cells = &live_pcs
    var g_live := helios_ir.Graph.New(a)
    p_live := try helios.HeliosO1BuildRun(a, mut g_live, &in_add, helios.LowClusterLive.New(src_live), &callees, live_cells, helios_ir.Abi.Win64, helios.PipelineLimits.O1(), 69, 0, helios.DefaultStepBudget)
    Assert(RfCount(&g_live, helios_ir.Op.CallGeneric) == 0)
    Assert(RfOrderOp(&g_live, helios_ir.Op.StoreField, u64(off0), false, helios_ir.Op.StoreField, cage.OffShapeId, false))
    Assert(p_live.Deps().Len() == 1 && p_live.Deps()[0].cell == vc_live)

    // 4c: Cross-realm & wrong key_atom RayPropSite -> refused (stays CallGeneric).
    var src_realm := src_live
    src_realm.realm_id = 99
    var g_realm := helios_ir.Graph.New(a)
    _ = try helios.HeliosO1BuildRun(a, mut g_realm, &in_add, helios.LowClusterLive.New(src_realm), &callees, live_cells, helios_ir.Abi.Win64, helios.PipelineLimits.O1(), 69, 0, helios.DefaultStepBudget)
    Assert(RfCount(&g_realm, helios_ir.Op.StoreField) == 0 && RfCount(&g_realm, helios_ir.Op.CallGeneric) == 1)
    Assert(src_live.RayPropSite(69, set_pc, 999).IsNone())

    // 4d: Function shape property load emits `LoadField(OffFunctionFlags) == 0` guard before property load.
    var fcb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    fcb.SetRegisters(3, 3)
    fsl := try fcb.AllocSlot(sem.SlotKind.Prop)
    k_p := try fcb.consts.AddAtom(201, "prototype")
    fget_idx := try fcb.Emit(ops.Op.GetNamed, &[lumen.OpReg(2), lumen.OpReg(1), lumen.OpConst(k_p), lumen.OpSlot(fsl)])
    _ = try fcb.Emit(ops.Op.Return, &[lumen.OpReg(2)])
    frec := try fcb.Build()
    fget_pc := try V12aInstrPc(&frec, fget_idx)
    var fric := ic.RayIcCache.New(a)
    var fn_ent := ic.EmptyPropIcEntry
    fn_ent.kind = ic.PropKindOwnInline
    fn_ent.writable = true
    fn_ent.shape_id = fn_s1
    fn_ent.byte_off = off0
    fric.AttachPropEntry(fric.PropSlot(70, fget_pc), 70, fget_pc, 201, 0, fn_ent)
    var src_fn := helios.LowClusterSource.Empty()
    src_fn.shapes = some(&ss)
    src_fn.ray_ic = some(&fric)
    in_fn := helios.CompileInput(rec: &frec, profiles: profs[..])
    var g_fn := helios_ir.Graph.New(a)
    _ = try helios.HeliosO1BuildRun(a, mut g_fn, &in_fn, helios.LowClusterLive.New(src_fn), &callees, live_cells, helios_ir.Abi.Win64, helios.PipelineLimits.O1(), 70, 0, helios.DefaultStepBudget)
    Assert(RfCount(&g_fn, helios_ir.Op.CallGeneric) == 0)
    Assert(RfOrderOp(&g_fn, helios_ir.Op.LoadField, closure.OffFunctionIndex +% 4, false, helios_ir.Op.LoadField, u64(off0), false))
    Assert(RfOrderOp(&g_fn, helios_ir.Op.Guard, 0, true, helios_ir.Op.LoadField, u64(off0), false))
}

// 5. & SetGlobal requires live VC7 ConstantType + type guard; BrandSlot requires shape + live VC4.
test "O12A review [B-6] & [B-7]: SetGlobal requires live VC7 ConstantType + type guard, BrandSlot requires shape + live VC4" (sys: &System) {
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
    brand_sh := try ss.GetOrCreateRootShape(none, V12aMakeRoot(shape.InstanceOrdinary, 0))

    var assumps := try protector.AssumptionTable.New(a, 512, 512)
    defer assumps.Release()
    deps := try protector.DepTable.New(16, 4)
    defer deps.Release()
    var gdict := try protector.GlobalCellTable.New(a, hash.Secret(k0: 0x3333, k1: 0x4444))
    defer gdict.Release()
    // 700 -> Mutable (validity_cell == InvalidCellId)
    _ = try gdict.Define(700, word.BoxInt32(1), shape.AttrWritable, 0, mut assumps)
    _ = try gdict.Write(700, word.True, 0, mut assumps, &deps, 1)
    // 701 -> ConstantType(Int32) with live VC7 cell
    _ = try gdict.Define(701, word.BoxInt32(1), shape.AttrWritable, 0, mut assumps)
    c701 := try gdict.Write(701, word.BoxInt32(2), 0, mut assumps, &deps, 1)

    // 5a: SetGlobal on Mutable global stays CallGeneric.
    var cb_mut := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    cb_mut.SetRegisters(3, 3)
    sl_m := try cb_mut.AllocSlot(sem.SlotKind.Prop)
    k_m := try cb_mut.consts.AddAtom(700, "GMUT")
    _ = try cb_mut.Emit(ops.Op.SetGlobal, &[lumen.OpConst(k_m), lumen.OpReg(1), lumen.OpSlot(sl_m)])
    _ = try cb_mut.Emit(ops.Op.Return, &[lumen.OpReg(1)])
    rec_mut := try cb_mut.Build()
    var profs := a.Slice[helios.SiteProfile](1) else { fail layout.CompileError.Internal() }
    profs[0] = helios.BuildEmptyProfile()
    profs[0].types = sem.FbInt32
    in_mut := helios.CompileInput(rec: &rec_mut, profiles: profs[..])
    callees := V12aCallees.Empty()
    var src_g := helios.LowClusterSource.Empty()
    src_g.global_dict = some(&gdict)
    var g_mut := helios_ir.Graph.New(a)
    _ = try helios.HeliosO1BuildRun(a, mut g_mut, &in_mut, helios.LowClusterLive.New(src_g), &callees, helios.LiveValidityCells(realm_cells: some(&assumps), cluster_cells: none), helios_ir.Abi.Win64, helios.PipelineLimits.O1(), 71, 0, helios.DefaultStepBudget)
    Assert(RfCount(&g_mut, helios_ir.Op.StoreGlobal) == 0 && RfCount(&g_mut, helios_ir.Op.CallGeneric) == 1)

    // 5b: SetGlobal on ConstantType(Int32) emits CheckTag(Int32) + StoreGlobal + VC7 dep; after invalidation stays CallGeneric.
    var cb_ct := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    cb_ct.SetRegisters(3, 3)
    sl_ct := try cb_ct.AllocSlot(sem.SlotKind.Prop)
    k_ct := try cb_ct.consts.AddAtom(701, "GCT")
    _ = try cb_ct.Emit(ops.Op.SetGlobal, &[lumen.OpConst(k_ct), lumen.OpReg(1), lumen.OpSlot(sl_ct)])
    _ = try cb_ct.Emit(ops.Op.Return, &[lumen.OpReg(1)])
    rec_ct := try cb_ct.Build()
    in_ct := helios.CompileInput(rec: &rec_ct, profiles: profs[..])
    var g_ct := helios_ir.Graph.New(a)
    p_ct := try helios.HeliosO1BuildRun(a, mut g_ct, &in_ct, helios.LowClusterLive.New(src_g), &callees, helios.LiveValidityCells(realm_cells: some(&assumps), cluster_cells: none), helios_ir.Abi.Win64, helios.PipelineLimits.O1(), 72, 0, helios.DefaultStepBudget)
    Assert(RfCount(&g_ct, helios_ir.Op.StoreGlobal) == 1 && RfCount(&g_ct, helios_ir.Op.CheckTag) >= 1 && RfCount(&g_ct, helios_ir.Op.CallGeneric) == 0)
    Assert(p_ct.Deps().Len() == 1 && p_ct.Deps()[0].cell == c701.cell.validity_cell)
    try VerifySsa(&g_ct, a)
    Assert(CheckAssume(&g_ct, true).IsNone())

    _ = assumps.InvalidateCell(c701.cell.validity_cell, &deps, 2)
    var g_ct_inv := helios_ir.Graph.New(a)
    _ = try helios.HeliosO1BuildRun(a, mut g_ct_inv, &in_ct, helios.LowClusterLive.New(src_g), &callees, helios.LiveValidityCells(realm_cells: some(&assumps), cluster_cells: none), helios_ir.Abi.Win64, helios.PipelineLimits.O1(), 72, 0, helios.DefaultStepBudget)
    Assert(RfCount(&g_ct_inv, helios_ir.Op.StoreGlobal) == 0 && RfCount(&g_ct_inv, helios_ir.Op.CallGeneric) == 1)

    // 5c: BrandSlot refuses shape_id == 0 and broken VC4, succeeds with valid shape_id + live VC4.
    var cb_br := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    cb_br.SetRegisters(3, 3)
    sl_br := try cb_br.AllocSlot(sem.SlotKind.Prop)
    k_br := try cb_br.consts.AddAtom(800, "tag")
    br_idx := try cb_br.Emit(ops.Op.GetNamed, &[lumen.OpReg(2), lumen.OpReg(1), lumen.OpConst(k_br), lumen.OpSlot(sl_br)])
    _ = try cb_br.Emit(ops.Op.Return, &[lumen.OpReg(2)])
    rec_br := try cb_br.Build()
    br_pc := try V12aInstrPc(&rec_br, br_idx)
    in_br := helios.CompileInput(rec: &rec_br, profiles: profs[..])
    vc_br_live := try assumps.AllocCell()
    vc_br_dead := try assumps.AllocCell()
    _ = assumps.InvalidateCell(vc_br_dead, &deps, 2)
    cells_br := helios.LiveValidityCells(realm_cells: some(&assumps), cluster_cells: none)

    for bad_acc in [
        helios.LowBrandAccessor(brand_lo: 1, brand_hi: 4, member_off: 32, is_store: false, shape_id: 0, validity_cell: vc_br_live),
        helios.LowBrandAccessor(brand_lo: 1, brand_hi: 4, member_off: 32, is_store: false, shape_id: brand_sh, validity_cell: helios.BuildNoCell),
        helios.LowBrandAccessor(brand_lo: 1, brand_hi: 4, member_off: 32, is_store: false, shape_id: brand_sh, validity_cell: vc_br_dead),
    ] {
        bs: [1]helios.LowBrandSite = [helios.LowBrandSite(fn_index: 73, pc: br_pc, accessor: bad_acc)]
        var src_b := helios.LowClusterSource.Empty()
        src_b.brand_sites = &bs
        var g_b := helios_ir.Graph.New(a)
        _ = try helios.HeliosO1BuildRun(a, mut g_b, &in_br, helios.LowClusterLive.New(src_b), &callees, cells_br, helios_ir.Abi.Win64, helios.PipelineLimits.O1(), 73, 0, helios.DefaultStepBudget)
        Assert(RfCount(&g_b, helios_ir.Op.CheckBrandRange) == 0 && RfCount(&g_b, helios_ir.Op.CallGeneric) == 1)
    }

    good_bs: [1]helios.LowBrandSite = [
        helios.LowBrandSite(fn_index: 73, pc: br_pc, accessor: helios.LowBrandAccessor(brand_lo: 1, brand_hi: 4, member_off: 32, is_store: false, shape_id: brand_sh, validity_cell: vc_br_live)),
    ]
    var src_bg := helios.LowClusterSource.Empty()
    src_bg.brand_sites = &good_bs
    var g_bg := helios_ir.Graph.New(a)
    p_bg := try helios.HeliosO1BuildRun(a, mut g_bg, &in_br, helios.LowClusterLive.New(src_bg), &callees, cells_br, helios_ir.Abi.Win64, helios.PipelineLimits.O1(), 73, 0, helios.DefaultStepBudget)
    Assert(RfCount(&g_bg, helios_ir.Op.CheckShape) == 1 && RfCount(&g_bg, helios_ir.Op.CheckBrandRange) == 1 && RfCount(&g_bg, helios_ir.Op.CallGeneric) == 0)
    Assert(p_bg.Deps().Len() == 1 && p_bg.Deps()[0].cell == vc_br_live)
    try VerifySsa(&g_bg, a)
    Assert(CheckAssume(&g_bg, true).IsNone())
}

// 6. & NewArrayFromRun Spectre J24 ordering and Index32ToWord64 safepoint safety (A36DetachedIndex32).
test "O12A review [B-8] & [B-9]: NewArrayFromRun Spectre J24 ordering and Index32ToWord64 safepoint safety" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    // 6a : NewArrayFromRun under spectre_index_mask: true hoists all CheckBounds before AllocArray (J24).
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
    cb.SetRegisters(4, 4)
    sl0 := try cb.AllocSlot(sem.SlotKind.Alloc)
    _ = try cb.Emit(ops.Op.NewArrayFromRun, &[lumen.OpReg(3), lumen.OpRegRun(1, 2), lumen.OpSlot(sl0)])
    _ = try cb.Emit(ops.Op.Return, &[lumen.OpReg(3)])
    rec := try cb.Build()
    var profs := a.Slice[helios.SiteProfile](1) else { fail layout.CompileError.Internal() }
    profs[0] = helios.BuildEmptyProfile()
    profs[0].types = sem.FbInt32
    in_arr := helios.CompileInput(rec: &rec, profiles: profs[..])
    callees := V12aCallees.Empty()
    cells := helios.PipelineNoCells(unused: 0)
    src_empty := helios.LowClusterSource.Empty()

    var g_raw := helios_ir.Graph.New(a)
    p_raw := try RfBuildInline(a, mut g_raw, &in_arr, src_empty, &callees, cells, 74, true, vm.CompactDataMask)
    Assert((try CheckBuildEager(&g_raw, p_raw.Marks(), a)).IsNone())
    Assert(RfOrderOp(&g_raw, helios_ir.Op.CheckBounds, 0, true, helios_ir.Op.AllocArray, 0, true))
    try VerifySsa(&g_raw, a)

    var g_sp := helios_ir.Graph.New(a)
    p_sp := try helios.HeliosO2BuildRunWithOptions(a, mut g_sp, &in_arr, helios.LowClusterLive.New(src_empty), &callees, cells, helios.PipelineNoPeaLayout(unused: 0), helios_ir.Abi.Win64, helios.PipelineLimits.O2(), 74, 0, helios.PipelineOptions.Default().WithSpectreIndexMask(true), helios.DefaultStepBudget)
    try V12aVerifyCore(a, &g_sp, try p_sp.Func(), try p_sp.Alloc(), false, true, p_sp.BceProofs())

    // 6b ( positive): Loop with Poll + SharedStruct Atomics.load passes O1 & O2 + VerifySharedMemPostAlloc.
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
    sh_keys: [1]u32 = [300]
    ss_sh := try ss.CreateSharedStructShape(0xEE01, word.Null, &sh_keys, shape.AttrWritable)
    ss_off0 := Trunc[u32](exotic.SharedStructFieldOffset(0))

    var lcb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 3)
    lcb.SetRegisters(7, 7)
    lsl_lt := try lcb.AllocSlot(sem.SlotKind.Compare)
    lsl_inc := try lcb.AllocSlot(sem.SlotKind.Arith)
    lsl_lp := try lcb.AllocSlot(sem.SlotKind.Loop)
    lbl_hd := try lcb.NewLabel()
    lbl_ex := try lcb.NewLabel()
    _ = try lcb.Emit(ops.Op.LdInt, &[lumen.OpReg(4), lumen.OpImm(0)])
    _ = try lcb.Emit(ops.Op.LdInt, &[lumen.OpReg(5), lumen.OpImm(0)])
    try lcb.BindLabel(lbl_hd)
    _ = try lcb.Emit(ops.Op.Lt, &[lumen.OpReg(6), lumen.OpReg(4), lumen.OpReg(3), lumen.OpSlot(lsl_lt)])
    _ = try lcb.EmitCondJump(ops.Op.JmpFalse, 6, lbl_ex)
    lat_idx := try lcb.Emit(ops.Op.CallIntrinsic, &[lumen.OpReg(5), lumen.OpIntrinsic(builtins.AtomicsIntrinsicId(builtins.AtomicsOp.Load)), lumen.OpRegRun(1, 2)])
    _ = try lcb.Emit(ops.Op.AddImm, &[lumen.OpReg(4), lumen.OpReg(4), lumen.OpImm(1), lumen.OpSlot(lsl_inc)])
    _ = try lcb.EmitLoop(lbl_hd, lsl_lp)
    try lcb.BindLabel(lbl_ex)
    _ = try lcb.Emit(ops.Op.Return, &[lumen.OpReg(5)])
    lrec := try lcb.Build()
    lat_pc := try V12aInstrPc(&lrec, lat_idx)
    lat_sites: [1]helios.LowAtomicsSite = [
        helios.LowAtomicsSite(fn_index: 75, pc: lat_pc, info: helios.LowAtomicsInfo(op: builtins.AtomicsOp.Load, elem_kind: builtins.SharedStructAtomicKind, shape_id: ss_sh, field_off: ss_off0, key_public_index: 0x3222, buf_shape_id: 0, store_idx: 0, data_offset: 0, is_shared_struct: true, result_unused: false)),
    ]
    var lsrc := helios.LowClusterSource.Empty()
    lsrc.shapes = some(&ss)
    lsrc.atomics_sites = &lat_sites
    var lprofs := a.Slice[helios.SiteProfile](3) else { fail layout.CompileError.Internal() }
    for i in 0..3 {
        lprofs[i] = helios.BuildEmptyProfile()
        lprofs[i].types = sem.FbInt32
    }
    lin := helios.CompileInput(rec: &lrec, profiles: lprofs[..])
    var g_lp2 := helios_ir.Graph.New(a)
    p_lp2 := try helios.HeliosO2BuildRun(a, mut g_lp2, &lin, helios.LowClusterLive.New(lsrc), &callees, cells, helios.ShapePeaLayout(shapes: &ss), helios_ir.Abi.Win64, helios.PipelineLimits.O2(), 75, 0, helios.DefaultStepBudget)
    try V12aVerifyCore(a, &g_lp2, try p_lp2.Func(), try p_lp2.Alloc(), false, false, p_lp2.BceProofs())

    // 6c ( negative): Index32ToWord64 separated from Op.Atomic by Op.Poll is rejected with A36DetachedIndex32.
    var g_neg := helios_ir.Graph.New(a)
    b0 := try g_neg.AddBlock()
    p0 := try g_neg.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, 0, helios_ir.NoInputs)
    obj := try g_neg.Add(b0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, &[p0])
    w_raw := try g_neg.Add(b0, helios_ir.Op.Index32ToWord64, helios_ir.Rep.Word64, &[obj])
    w_base := try g_neg.AddImm(b0, helios_ir.Op.CageMask, helios_ir.Rep.Word64, 0xFFFF_FFFF, &[w_raw])
    _ = try g_neg.Add(b0, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
    koff := try g_neg.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, u64(ss_off0), helios_ir.NoInputs)
    at := try g_neg.AddImm(b0, helios_ir.Op.Atomic, helios_ir.Rep.Tagged, builtins.PackAtomicImm(builtins.AtomicsOp.Load, builtins.SharedStructAtomicKind, false), &[w_base, koff])
    try g_neg.SetFlags(at, helios_ir.LoadSharedMem)
    _ = try g_neg.SetReturn(b0, at)
    f_poll := try CheckSharedLoadA36(&g_neg, a)
    var ok_poll := false
    if f := f_poll {
        ok_poll = f.row == SharedMemRow.A36DetachedIndex32
    }
    Assert(ok_poll)

    // 6d ( negative cross-block): Index32ToWord64 in b0 used in b1 is rejected with A36DetachedIndex32.
    var g_xb := helios_ir.Graph.New(a)
    xb0 := try g_xb.AddBlock()
    xb1 := try g_xb.AddBlock()
    xp0 := try g_xb.AddImm(xb0, helios_ir.Op.Param, helios_ir.Rep.Tagged, 0, helios_ir.NoInputs)
    xobj := try g_xb.Add(xb0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, &[xp0])
    xw := try g_xb.Add(xb0, helios_ir.Op.Index32ToWord64, helios_ir.Rep.Word64, &[xobj])
    _ = try g_xb.SetJump(xb0, xb1)
    xbase := try g_xb.AddImm(xb1, helios_ir.Op.CageMask, helios_ir.Rep.Word64, 0xFFFF_FFFF, &[xw])
    xkoff := try g_xb.AddImm(xb1, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, u64(ss_off0), helios_ir.NoInputs)
    xat := try g_xb.AddImm(xb1, helios_ir.Op.Atomic, helios_ir.Rep.Tagged, builtins.PackAtomicImm(builtins.AtomicsOp.Load, builtins.SharedStructAtomicKind, false), &[xbase, xkoff])
    try g_xb.SetFlags(xat, helios_ir.LoadSharedMem)
    _ = try g_xb.SetReturn(xb1, xat)
    f_xb := try CheckSharedLoadA36(&g_xb, a)
    var ok_xb := false
    if f := f_xb {
        ok_xb = f.row == SharedMemRow.A36DetachedIndex32
    }
    Assert(ok_xb)
}

// 7. BuildCallee DataCageMask propagation, duplicate poly targets, and VerifiedFunctionShape.
test "O12A review [N-Promote 1 & 2]: BuildCallee propagates DataCageMask, rejects dup targets and non-function shapes" (sys: &System) {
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
    fn_sh := try ss.GetOrCreateRootShape(none, V12aMakeRoot(shape.InstanceFunction, 0))
    ord_sh := try ss.GetOrCreateRootShape(none, V12aMakeRoot(shape.InstanceOrdinary, 0))

    // 7a : Callee lowers SAB TypedArray GetKeyed; root compiles with BrowserDataMask -> inlined CageMask carries BrowserDataMask!
    var ccb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
    ccb.SetRegisters(4, 4)
    csl := try ccb.AllocSlot(sem.SlotKind.KeyedProp)
    cget_idx := try ccb.Emit(ops.Op.GetKeyed, &[lumen.OpReg(3), lumen.OpReg(1), lumen.OpReg(2), lumen.OpSlot(csl)])
    _ = try ccb.Emit(ops.Op.Return, &[lumen.OpReg(3)])
    crec := try ccb.Build()
    cget_pc := try V12aInstrPc(&crec, cget_idx)

    var rcb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 3)
    rcb.SetRegisters(5, 5)
    rsl := try rcb.AllocSlot(sem.SlotKind.Call)
    _ = try rcb.Emit(ops.Op.Mov, &[lumen.OpReg(4), lumen.OpReg(2)])
    _ = try rcb.Emit(ops.Op.CallUndefThis, &[lumen.OpReg(4), lumen.OpReg(1), lumen.OpRegRun(2, 2), lumen.OpSlot(rsl)])
    _ = try rcb.Emit(ops.Op.Return, &[lumen.OpReg(4)])
    rrec := try rcb.Build()

    var cprofs := a.Slice[helios.SiteProfile](1) else { fail layout.CompileError.Internal() }
    cprofs[0] = helios.BuildEmptyProfile()
    cprofs[0].types = sem.FbInt32
    var rprofs := a.Slice[helios.SiteProfile](1) else { fail layout.CompileError.Internal() }
    rprofs[0] = helios.BuildEmptyProfile()
    rprofs[0].ntargets = 1
    rprofs[0].targets[0] = 80

    var ric := ic.RayIcCache.New(a)
    ric.AttachKeyedEntry(ric.KeyedSlot(80, cget_pc), 80, cget_pc, ic.KeyedIcEntry(shape_id: ta_sh, elem_kind: elements.KindTypedInt32, is_array: false, writable: true))
    db_sites: [1]helios.LowDataBufferSite = [
        helios.LowDataBufferSite(fn_index: 80, pc: cget_pc, info: helios.LowDataBufferInfo(buf_shape_id: sab_sh, store_idx: 2, data_offset: 4096)),
    ]
    var src := helios.LowClusterSource.Empty()
    src.shapes = some(&ss)
    src.ray_ic = some(&ric)
    src.data_buffer_sites = &db_sites

    var callees := V12aCallees.Empty()
    callees.ids[0] = 80
    callees.recs[0] = some(&crec)
    callees.profs[0] = cprofs[..]
    callees.shapes[0] = helios.VerifiedFunctionShape(&ss, fn_sh)
    callees.count = 1
    rin := helios.CompileInput(rec: &rrec, profiles: rprofs[..])
    cells := helios.PipelineNoCells(unused: 0)

    var g_br := helios_ir.Graph.New(a)
    p_br := try RfBuildInline(a, mut g_br, &rin, src, &callees, cells, 79, false, vm.BrowserDataMask)
    Assert(p_br.Frames().Len() == 1 && RfCount(&g_br, helios_ir.Op.LoadTypedArray) == 1)
    var saw_browser_mask := false
    var saw_wrong_mask := false
    for bidx in 0..g_br.BlockCount() {
        var nid := g_br.BlockAt(Trunc[u32](bidx)).first
        for nid != helios_ir.NoNode {
            nd := g_br.NodeAt(nid)
            if nd.op == helios_ir.Op.CageMask {
                if nd.imm == vm.BrowserDataMask {
                    saw_browser_mask = true
                } else {
                    saw_wrong_mask = true
                }
            }
            nid = nd.next
        }
    }
    Assert(saw_browser_mask && !saw_wrong_mask)

    // 7e: HeliosO2BuildRunWithOptions threads `PipelineOptions.WithDataCageMask(vm.MicroDataMask)`
    // through both outer builder and inlined callee (`Op.CageMask.imm == vm.MicroDataMask`, never `CompactDataMask`).
    var g_micro := helios_ir.Graph.New(a)
    _ = try helios.HeliosO2BuildRunWithOptions(
        a, mut g_micro, &rin, helios.LowClusterLive.New(src), &callees, cells,
        helios.PipelineNoPeaLayout(unused: 0), helios_ir.Abi.Win64, helios.PipelineLimits.O2(), 79, 0,
        helios.PipelineOptions.Default().WithDataCageMask(vm.MicroDataMask), helios.DefaultStepBudget,
    )
    var saw_micro_mask := false
    var saw_bad_micro := false
    for bidx in 0..g_micro.BlockCount() {
        var nid := g_micro.BlockAt(Trunc[u32](bidx)).first
        for nid != helios_ir.NoNode {
            nd := g_micro.NodeAt(nid)
            if nd.op == helios_ir.Op.CageMask {
                if nd.imm == vm.MicroDataMask {
                    saw_micro_mask = true
                } else {
                    saw_bad_micro = true
                }
            }
            nid = nd.next
        }
    }
    Assert(saw_micro_mask && !saw_bad_micro)

    // 7b : VerifiedFunctionShape rejects InstanceOrdinary and accepts InstanceFunction.
    Assert(helios.VerifiedFunctionShape(&ss, ord_sh).Raw() == 0)
    Assert(helios.VerifiedFunctionShape(&ss, fn_sh).Raw() == fn_sh)

    // 7c : Duplicate targets `[80, 80]` refused by polymorphic inlining (`Switch == 0`).
    var dup_profs := a.Slice[helios.SiteProfile](1) else { fail layout.CompileError.Internal() }
    dup_profs[0] = helios.BuildEmptyProfile()
    dup_profs[0].ntargets = 2
    dup_profs[0].targets[0] = 80
    dup_profs[0].targets[1] = 80
    dup_in := helios.CompileInput(rec: &rrec, profiles: dup_profs[..])
    var g_dup := helios_ir.Graph.New(a)
    p_dup := try RfBuildInline(a, mut g_dup, &dup_in, src, &callees, cells, 79, false, vm.CompactDataMask)
    Assert(p_dup.Frames().Len() == 0 && RfCount(&g_dup, helios_ir.Op.Switch) == 0)

    // 7d : Non-function shape (`VerifiedFunctionShape(&ss, ord_sh)`) refused by polymorphic inlining.
    var poly_profs := a.Slice[helios.SiteProfile](1) else { fail layout.CompileError.Internal() }
    poly_profs[0] = helios.BuildEmptyProfile()
    poly_profs[0].ntargets = 2
    poly_profs[0].targets[0] = 80
    poly_profs[0].targets[1] = 81
    var poly_callees := V12aCallees.Empty()
    poly_callees.ids = [80, 81, 0, 0]
    poly_callees.recs = [some(&crec), some(&crec), none, none]
    poly_callees.profs = [cprofs[..], cprofs[..], RfEmptyProfs, RfEmptyProfs]
    poly_callees.shapes = [helios.VerifiedFunctionShape(&ss, ord_sh), helios.VerifiedFunctionShape(&ss, fn_sh), helios.NoFunctionShape, helios.NoFunctionShape]
    poly_callees.count = 2
    poly_in := helios.CompileInput(rec: &rrec, profiles: poly_profs[..])
    var g_badsh := helios_ir.Graph.New(a)
    p_badsh := try RfBuildInline(a, mut g_badsh, &poly_in, src, &poly_callees, cells, 79, false, vm.CompactDataMask)
    Assert(p_badsh.Frames().Len() == 0 && RfCount(&g_badsh, helios_ir.Op.Switch) == 0)

    // With both targets holding verified function shapes -> polymorphic inlining succeeds cleanly!
    poly_callees.shapes[0] = helios.VerifiedFunctionShape(&ss, fn_sh)
    var g_oksh := helios_ir.Graph.New(a)
    p_oksh := try RfBuildInline(a, mut g_oksh, &poly_in, src, &poly_callees, cells, 79, false, vm.CompactDataMask)
    Assert(p_oksh.Frames().Len() == 2 && RfCount(&g_oksh, helios_ir.Op.Switch) == 1)
    Assert((try CheckInlineGuards(&g_oksh, p_oksh.Frames(), a)).IsNone())
}
