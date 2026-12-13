// Helios IR lowering for TypedArray (`SharedArrayBuffer` and unshared object-cage `ArrayBuffer`, `[B-1]`)
// and `SharedArray` (`Op.Atomic` + A13) keyed accesses (`GetKeyed` / `SetKeyed`).

import helios_ir
import layout
import oct_exec.builtins.buffer
import oct_exec.ic
import oct_exec.builtins.typedarray
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.defs.builtins
import oct_heap.cage
import oct_object.elements
import oct_object.exotic

const LowUnsharedBufNonHeapFlags: u64 = buffer.FlagBufferExternalMem | buffer.FlagBufferDataStore | buffer.FlagBufferHostExt
const LowMaxU32Word: u64 = 0xFFFF_FFFF

// Emits eager `SharedArrayBuffer` backing-store guards (`OffTaBuffer` -> `CheckShape(buf_shape_id)` ->
// `OffBufferMeta & 0xFFFF_FFFF == store_idx`) and returns the `CageMask`-protected data-cage base offset
// `CageMask(data_offset + OffTaByteOffset, DataCageMask)` (`[B-1]`, `J35`).
LowEmitSabBase[V: ValidityCells](b: mut Builder, g: mut helios_ir.Graph, cells: &V, ta: helios_ir.NodeId, db: LowDataBufferInfo): layout.CompileError!helios_ir.NodeId {
    var blk := b.Block()
    buf_w := try g.AddImm(blk, helios_ir.Op.LoadField, helios_ir.Rep.Tagged, typedarray.OffTaBuffer, &[ta])
    try g.SetLocs(buf_w, helios_ir.LocSet.BufferState())
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Object, helios_ir.Op.CheckTag, buf_w, u64(u8(helios_ir.TagKind.Object)))
    blk = b.Block()
    buf := try g.Add(blk, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, &[buf_w])
    buf_sh_extra := try g.AddExtra(&[db.buf_shape_id])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Shape, helios_ir.Op.CheckShape, buf, buf_sh_extra)
    blk = b.Block()
    meta := try g.AddImm(blk, helios_ir.Op.LoadField, helios_ir.Rep.Word64, buffer.OffBufferMeta, &[buf])
    try g.SetLocs(meta, helios_ir.LocSet.BufferState())
    lo32 := try g.AddImm(blk, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, LowMaxU32Word, helios_ir.NoInputs)
    sid := try g.Add(blk, helios_ir.Op.Word64And, helios_ir.Rep.Word64, &[meta, lo32])
    want_sid := try g.AddImm(blk, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, u64(db.store_idx), helios_ir.NoInputs)
    same_sid := try g.Add(blk, helios_ir.Op.Word64Eq, helios_ir.Rep.Bit, &[sid, want_sid])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.CaseMiss, helios_ir.Op.Guard, same_sid, 0)
    blk = b.Block()
    byte_off := try g.AddImm(blk, helios_ir.Op.LoadField, helios_ir.Rep.Word64, typedarray.OffTaByteOffset, &[ta])
    try g.SetLocs(byte_off, helios_ir.LocSet.BufferState())
    store_off := try g.AddImm(blk, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, db.data_offset, helios_ir.NoInputs)
    raw_base := try g.Add(blk, helios_ir.Op.Word64Add, helios_ir.Rep.Word64, &[store_off, byte_off])
    return try g.AddImm(blk, helios_ir.Op.CageMask, helios_ir.Rep.Word64, b.DataCageMask(), &[raw_base])
}

// Emits eager unshared object-cage `ArrayBuffer` backing guards (`OffTaBuffer` -> `CheckShape(buf_shape_id)` ->
// non-resizable `OffBufferMeta`, non-external/non-DataStore/non-HostExt `OffBufferExt`, exact `OffTaByteOffset ==
// db.data_offset`, non-zero `buf.OffElements`) and returns the GC-tracked `store_idx: Rep.Index32`.
// Callers emit `Index32ToWord64` + `CageMask(0xFFFF_FFFF)` immediately adjacent to `LoadTypedArray`/`StoreTypedArray`
// with zero intervening safepoints (`[B-9]`, `A36DetachedIndex32`).
LowEmitUnsharedAbStoreIdx[V: ValidityCells](b: mut Builder, g: mut helios_ir.Graph, cells: &V, ta: helios_ir.NodeId, db: LowDataBufferInfo): layout.CompileError!helios_ir.NodeId {
    var blk := b.Block()
    buf_w := try g.AddImm(blk, helios_ir.Op.LoadField, helios_ir.Rep.Tagged, typedarray.OffTaBuffer, &[ta])
    try g.SetLocs(buf_w, helios_ir.LocSet.BufferState())
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Object, helios_ir.Op.CheckTag, buf_w, u64(u8(helios_ir.TagKind.Object)))
    blk = b.Block()
    buf := try g.Add(blk, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, &[buf_w])
    buf_sh_extra := try g.AddExtra(&[db.buf_shape_id])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Shape, helios_ir.Op.CheckShape, buf, buf_sh_extra)
    blk = b.Block()
    zero_w := try g.AddImm(blk, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 0, helios_ir.NoInputs)
    // Guard fixed-length (non-resizable) ArrayBuffer; detachment is also checked by `CheckNotDetached` + `store_idx != 0`.
    meta := try g.AddImm(blk, helios_ir.Op.LoadField, helios_ir.Rep.Word64, buffer.OffBufferMeta, &[buf])
    try g.SetLocs(meta, helios_ir.LocSet.BufferState())
    res_mask := try g.AddImm(blk, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, buffer.FlagBufferResizable, helios_ir.NoInputs)
    res_bits := try g.Add(blk, helios_ir.Op.Word64And, helios_ir.Rep.Word64, &[meta, res_mask])
    not_res := try g.Add(blk, helios_ir.Op.Word64Eq, helios_ir.Rep.Bit, &[res_bits, zero_w])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.CaseMiss, helios_ir.Op.Guard, not_res, 0)
    blk = b.Block()
    // Guard heap object-cage backing (neither ExternalMem, DataStore, nor HostExt).
    ext := try g.AddImm(blk, helios_ir.Op.LoadField, helios_ir.Rep.Word64, buffer.OffBufferExt, &[buf])
    try g.SetLocs(ext, helios_ir.LocSet.BufferState())
    ext_mask := try g.AddImm(blk, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, LowUnsharedBufNonHeapFlags, helios_ir.NoInputs)
    ext_bits := try g.Add(blk, helios_ir.Op.Word64And, helios_ir.Rep.Word64, &[ext, ext_mask])
    is_heap_buf := try g.Add(blk, helios_ir.Op.Word64Eq, helios_ir.Rep.Bit, &[ext_bits, zero_w])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.CaseMiss, helios_ir.Op.Guard, is_heap_buf, 0)
    blk = b.Block()
    // Guard exact view `byteOffset == db.data_offset` so x64 embeds `ElemsHeaderBytes + byteOffset` as a constant displacement.
    byte_off := try g.AddImm(blk, helios_ir.Op.LoadField, helios_ir.Rep.Word64, typedarray.OffTaByteOffset, &[ta])
    try g.SetLocs(byte_off, helios_ir.LocSet.BufferState())
    want_off := try g.AddImm(blk, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, db.data_offset, helios_ir.NoInputs)
    same_off := try g.Add(blk, helios_ir.Op.Word64Eq, helios_ir.Rep.Bit, &[byte_off, want_off])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.CaseMiss, helios_ir.Op.Guard, same_off, 0)
    blk = b.Block()
    // Load object-cage backing store `Index32` and guard non-zero (detached/zero-length buffers have `OffElements == 0`).
    store_idx := try g.AddImm(blk, helios_ir.Op.LoadField, helios_ir.Rep.Index32, cage.OffElements, &[buf])
    try g.SetLocs(store_idx, helios_ir.LocSet.BufferState())
    store_w := try g.Add(blk, helios_ir.Op.Index32ToWord64, helios_ir.Rep.Word64, &[store_idx])
    is_null := try g.Add(blk, helios_ir.Op.Word64Eq, helios_ir.Rep.Bit, &[store_w, zero_w])
    non_null := try g.Add(blk, helios_ir.Op.BitNot, helios_ir.Rep.Bit, &[is_null])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.CaseMiss, helios_ir.Op.Guard, non_null, 0)
    return store_idx
}

// Lowers monomorphic `SharedArrayBuffer` and unshared object-cage `ArrayBuffer` TypedArray `GetKeyed` / `SetKeyed`
// into buffer-backing guards + `CheckNotDetached` + `CheckBounds` + Spectre/Cage mask + `LoadTypedArray` /
// `StoreTypedArray` (`[B-1]`). `BigInt64`/`BigUint64` and `Uint8ClampedArray` stores stay generic.
LowEmitTypedArrayKeyed[S: LowSource, V: ValidityCells](src: &S, b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr, shape_id: u32, elem_kind: u8, is_set: bool): layout.CompileError!bool {
    if builtins.IsBigIntTypedKind(elem_kind) || (is_set && elem_kind == elements.KindTypedUint8Clamped) {
        // BigInt64/BigUint64 need BigInt boxing; Uint8ClampedArray stores need [0, 255] clamping ([B-1]).
        return false
    }
    db := src.DataBufferFeedback(b.FnIndex(), b.Pc()) else { return false }
    if db.buf_shape_id == 0 {
        return false
    }
    is_sab := src.IsSharedArrayBufferShape(db.buf_shape_id)
    is_ab := !is_sab && src.IsArrayBufferShape(db.buf_shape_id)
    if (!is_sab && !is_ab) || (is_ab && db.data_offset > TypedMaxUnsharedByteOffset) {
        return false
    }
    if b.SiteHolds(helios_ir.CheckKind.ElementsKind) || b.SiteHolds(helios_ir.CheckKind.NotDetached) || b.SiteHolds(helios_ir.CheckKind.CaseMiss) {
        return false
    }
    is_float := elem_kind == elements.KindTypedFloat32 || elem_kind == elements.KindTypedFloat64
    is_u32 := elem_kind == elements.KindTypedUint32
    if is_set && b.SiteHolds(helios_ir.CheckKind.Number) {
        return false
    }
    recv_val := try b.Reg(if is_set { int(ins.operands[0].val) } else { int(ins.operands[1].val) })
    key_val := try b.Reg(if is_set { int(ins.operands[1].val) } else { int(ins.operands[2].val) })
    store_val := if is_set { try b.Reg(int(ins.operands[2].val)) } else { helios_ir.NoNode }

    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Object, helios_ir.Op.CheckTag, recv_val, u64(u8(helios_ir.TagKind.Object)))
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Int32, helios_ir.Op.CheckTag, key_val, u64(u8(helios_ir.TagKind.Int32)))
    var unboxed_val := store_val
    if is_set {
        if is_float {
            try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Number, helios_ir.Op.CheckTag, store_val, u64(u8(helios_ir.TagKind.Number)))
            unboxed_val = try g.Add(b.Block(), helios_ir.Op.UnboxFloat64, helios_ir.Rep.Float64, &[store_val])
        } else {
            try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Int32, helios_ir.Op.CheckTag, store_val, u64(u8(helios_ir.TagKind.Int32)))
            unboxed_val = try g.Add(b.Block(), helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, &[store_val])
        }
    }
    var blk := b.Block()
    obj := try g.Add(blk, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, &[recv_val])
    idx := try g.Add(blk, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, &[key_val])
    sh_extra := try g.AddExtra(&[shape_id])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Shape, helios_ir.Op.CheckShape, obj, sh_extra)
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.ElementsKind, helios_ir.Op.CheckElementsKind, obj, u64(elem_kind))
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.NotDetached, helios_ir.Op.CheckNotDetached, obj, 0)
    var base_off := helios_ir.NoNode
    var store_idx := helios_ir.NoNode
    if is_sab {
        // [B-1]: guard `OffTaBuffer` is the expected `SharedArrayBuffer` & `SharedStore` and compute real data-cage base.
        base_off = try LowEmitSabBase(b, g, cells, obj, db)
    } else {
        // guard unshared object-cage `ArrayBuffer` and hold GC-tracked `store_idx` until right before access.
        store_idx = try LowEmitUnsharedAbStoreIdx(b, g, cells, obj, db)
    }
    blk = b.Block()
    len_w := try g.AddImm(blk, helios_ir.Op.LoadField, helios_ir.Rep.Word64, typedarray.OffTaArrayLength, &[obj])
    try g.SetLocs(len_w, helios_ir.LocSet.BufferState())
    // Guard fixed-length TypedArray (not AutoLength) and u32-bounded length before truncating to Uint32.
    max_u32 := try g.AddImm(blk, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, LowMaxU32Word, helios_ir.NoInputs)
    in_u32 := try g.Add(blk, helios_ir.Op.Word64Le, helios_ir.Rep.Bit, &[len_w, max_u32])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.CaseMiss, helios_ir.Op.Guard, in_u32, 0)
    blk = b.Block()
    len_i := try g.Add(blk, helios_ir.Op.Word64ToInt32, helios_ir.Rep.Int32, &[len_w])
    len_u := try g.Add(blk, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, &[len_i])
    try LowEmitCheck2(b, g, cells, helios_ir.CheckKind.Bounds, helios_ir.Op.CheckBounds, idx, len_u)
    blk = b.Block()
    masked_idx := try LowMaskWordIdx(&*b, g, blk, idx, len_w)
    if is_ab {
        // [B-9]: materialize untracked `Index32ToWord64` + `CageMask` immediately adjacent to the access (0 safepoints).
        raw_base := try g.Add(blk, helios_ir.Op.Index32ToWord64, helios_ir.Rep.Word64, &[store_idx])
        base_off = try g.AddImm(blk, helios_ir.Op.CageMask, helios_ir.Rep.Word64, LowMaxU32Word, &[raw_base])
    }
    ta_imm := if is_ab {
        u64(elem_kind) | TypedKindObjCageBit | (db.data_offset << TypedKindOffsetShift)
    } else {
        u64(elem_kind)
    }

    if is_set {
        st_n := try g.AddImm(blk, helios_ir.Op.StoreTypedArray, helios_ir.Rep.None, ta_imm, &[base_off, masked_idx, unboxed_val])
        try g.SetLocs(st_n, helios_ir.LocSet.TypedArrays())
        return true
    }
    rep := if is_float {
        helios_ir.Rep.Float64
    } else if is_u32 {
        helios_ir.Rep.Uint32
    } else {
        helios_ir.Rep.Int32
    }
    ld := try g.AddImm(blk, helios_ir.Op.LoadTypedArray, rep, ta_imm, &[base_off, masked_idx])
    try g.SetLocs(ld, helios_ir.LocSet.TypedArrays())
    if is_sab {
        try g.SetFlags(ld, helios_ir.LoadSharedMem)
    }
    boxed := if is_float {
        try g.Add(blk, helios_ir.Op.BoxFloat64, helios_ir.Rep.Tagged, &[ld])
    } else if is_u32 {
        try g.Add(blk, helios_ir.Op.BoxUint32, helios_ir.Rep.Tagged, &[ld])
    } else {
        try g.Add(blk, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, &[ld])
    }
    try b.SetReg(int(ins.operands[0].val), boxed)
    return true
}

// Lowers monomorphic `SharedArray` `GetKeyed` / `SetKeyed` into `CheckBounds` + Spectre/Cage mask + `Op.Atomic`
// (`SharedArrayAtomicKind`) with mandatory A13 value-shareability guard on stores (`04 5.1`, `O12A`).
LowEmitSharedArrayKeyed[V: ValidityCells](b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr, shape_id: u32, is_set: bool): layout.CompileError!bool {
    if is_set && b.SiteHolds(helios_ir.CheckKind.CaseMiss) {
        return false
    }
    recv_val := try b.Reg(if is_set { int(ins.operands[0].val) } else { int(ins.operands[1].val) })
    key_val := try b.Reg(if is_set { int(ins.operands[1].val) } else { int(ins.operands[2].val) })
    store_val := if is_set { try b.Reg(int(ins.operands[2].val)) } else { helios_ir.NoNode }

    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Object, helios_ir.Op.CheckTag, recv_val, u64(u8(helios_ir.TagKind.Object)))
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Int32, helios_ir.Op.CheckTag, key_val, u64(u8(helios_ir.TagKind.Int32)))
    if is_set {
        try LowEmitA13Guard(b, g, cells, store_val)
    }
    var blk := b.Block()
    obj := try g.Add(blk, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, &[recv_val])
    idx := try g.Add(blk, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, &[key_val])
    sh_extra := try g.AddExtra(&[shape_id])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Shape, helios_ir.Op.CheckShape, obj, sh_extra)
    blk = b.Block()
    len_w := try g.AddImm(blk, helios_ir.Op.LoadField, helios_ir.Rep.Word64, exotic.OffSharedArrayLength, &[obj])
    try g.SetLocs(len_w, helios_ir.LocSet.Lengths())
    len_i := try g.Add(blk, helios_ir.Op.Word64ToInt32, helios_ir.Rep.Int32, &[len_w])
    len_u := try g.Add(blk, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, &[len_i])
    try LowEmitCheck2(b, g, cells, helios_ir.CheckKind.Bounds, helios_ir.Op.CheckBounds, idx, len_u)
    blk = b.Block()
    masked_idx := try LowMaskWordIdx(&*b, g, blk, idx, len_w)
    // [B-9]: emit `Index32ToWord64` + `CageMask` immediately adjacent to `Op.Atomic` with zero intervening safepoints.
    raw_base := try g.Add(blk, helios_ir.Op.Index32ToWord64, helios_ir.Rep.Word64, &[obj])
    base_w := try g.AddImm(blk, helios_ir.Op.CageMask, helios_ir.Rep.Word64, LowMaxU32Word, &[raw_base])
    locs := helios_ir.LocSet.Field(0, Trunc[u32](exotic.OffSharedArrayElements)).Union(helios_ir.LocSet.TypedArrays())

    if is_set {
        imm := builtins.PackAtomicImm(builtins.AtomicsOp.Store, builtins.SharedArrayAtomicKind, true)
        at := try g.AddImm(blk, helios_ir.Op.Atomic, helios_ir.Rep.Tagged, imm, &[base_w, masked_idx, store_val])
        try g.SetLocs(at, locs)
        try g.SetFlags(at, helios_ir.StoreBarrier | helios_ir.StoreSharedStruct)
        return true
    }
    imm := builtins.PackAtomicImm(builtins.AtomicsOp.Load, builtins.SharedArrayAtomicKind, false)
    at := try g.AddImm(blk, helios_ir.Op.Atomic, helios_ir.Rep.Tagged, imm, &[base_w, masked_idx])
    try g.SetLocs(at, locs)
    try g.SetFlags(at, helios_ir.LoadSharedMem)
    try b.SetReg(int(ins.operands[0].val), at)
    return true
}

// Lowers monomorphic dense-array `GetKeyed` / `SetKeyed` (`KindPackedInt32`, `KindPackedDouble`, `KindPackedAny`,
// load-only `KindHoleyAny`) into `CheckShape` + `CheckElementsKind` + `elems != 0` guard + `CheckBounds` + mask +
// `LoadElement`/`StoreElement` (`[B-4]`, `O12B`).
LowEmitDenseArrayKeyed[V: ValidityCells](st: mut LowState, b: mut Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr, hint: &ic.PackedPush, is_set: bool, append: bool): layout.CompileError!bool {
    shape_id := hint.sid
    elem_kind := hint.kind
    push := ins.op == ops.Op.Call
    if !LowIsSupportedDenseElemKind(elem_kind, is_set) || b.SiteHolds(helios_ir.CheckKind.ElementsKind) || b.SiteHolds(helios_ir.CheckKind.CaseMiss) {
        return false
    }
    cell_t := elements.CellOf(elem_kind)
    holey := elem_kind == elements.KindHoleyAny
    if !is_set && holey && b.SiteHolds(helios_ir.CheckKind.NotHole) {
        return false
    }
    if is_set && cell_t == elements.CellDouble && b.SiteHolds(helios_ir.CheckKind.Number) {
        return false
    }
    recv_val := try b.Reg(if push { int(ins.operands[2].val) } else if is_set { int(ins.operands[0].val) } else { int(ins.operands[1].val) })
    key_val := if push { helios_ir.NoNode } else { try b.Reg(if is_set { int(ins.operands[1].val) } else { int(ins.operands[2].val) }) }
    store_val := if push { try b.Reg(int(ins.operands[3].val)) } else if is_set { try b.Reg(int(ins.operands[2].val)) } else { helios_ir.NoNode }

    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Object, helios_ir.Op.CheckTag, recv_val, u64(u8(helios_ir.TagKind.Object)))
    if !push {
        try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Int32, helios_ir.Op.CheckTag, key_val, u64(u8(helios_ir.TagKind.Int32)))
    }
    // Check stored value representation BEFORE any store (J24).
    var unboxed_val := store_val
    if is_set && cell_t == elements.CellInt32 {
        try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Int32, helios_ir.Op.CheckTag, store_val, u64(u8(helios_ir.TagKind.Int32)))
        unboxed_val = try g.Add(b.Block(), helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, &[store_val])
    } else if is_set && cell_t == elements.CellRef32 {
        try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Object, helios_ir.Op.CheckTag, store_val, u64(u8(helios_ir.TagKind.Object)))
        unboxed_val = try g.Add(b.Block(), helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, &[store_val])
    } else if is_set && cell_t == elements.CellDouble {
        try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Number, helios_ir.Op.CheckTag, store_val, u64(u8(helios_ir.TagKind.Number)))
        unboxed_val = try g.Add(b.Block(), helios_ir.Op.UnboxFloat64, helios_ir.Rep.Float64, &[store_val])
    }
    var blk := b.Block()
    obj := try g.Add(blk, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, &[recv_val])
    idx := if push { helios_ir.NoNode } else { try g.Add(blk, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, &[key_val]) }
    sh_extra := try g.AddExtra(&[shape_id])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.Shape, helios_ir.Op.CheckShape, obj, sh_extra)
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.ElementsKind, helios_ir.Op.CheckElementsKind, obj, u64(elem_kind))
    blk = b.Block()
    elems := try LowLoadField(g, blk, obj, cage.OffElements, helios_ir.Rep.Index32)
    // [B-4]: empty arrays (`[]`) have `OffElements == 0`; guard non-zero before reading `OffStoreLength` (no null-region fault).
    elems_w := try g.Add(blk, helios_ir.Op.Index32ToWord64, helios_ir.Rep.Word64, &[elems])
    zero_w := try g.AddImm(blk, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 0, helios_ir.NoInputs)
    is_null := try g.Add(blk, helios_ir.Op.Word64Eq, helios_ir.Rep.Bit, &[elems_w, zero_w])
    non_null := try g.Add(blk, helios_ir.Op.BitNot, helios_ir.Rep.Bit, &[is_null])
    try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.CaseMiss, helios_ir.Op.Guard, non_null, 0)
    blk = b.Block()
    len_i := try g.AddImm(blk, helios_ir.Op.LoadField, helios_ir.Rep.Int32, elements.OffStoreLength, &[elems])
    try g.SetLocs(len_i, helios_ir.LocSet.Lengths())
    if append {
        try LowPackedAppend(st, b, g, cells, ins, hint, obj, elems, if push { len_i } else { idx }, unboxed_val, len_i)
        return true
    }
    len_u := try g.Add(blk, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, &[len_i])
    try LowEmitCheck2(b, g, cells, helios_ir.CheckKind.Bounds, helios_ir.Op.CheckBounds, idx, len_u)
    blk = b.Block()
    len_w := try g.Add(blk, helios_ir.Op.Uint32ToWord64, helios_ir.Rep.Word64, &[len_u])
    masked_idx := try LowMaskElemIdx(&*b, g, blk, idx, len_w)
    locs := helios_ir.LocSet.Elements(elem_kind)

    if is_set {
        st_n := try g.AddImm(blk, helios_ir.Op.StoreElement, helios_ir.Rep.None, u64(elem_kind), &[elems, masked_idx, unboxed_val])
        try g.SetLocs(st_n, locs)
        if g.RepOf(unboxed_val).IsReference() {
            try g.SetFlags(st_n, helios_ir.StoreBarrier)
        }
        return true
    }
    rep := if cell_t == elements.CellInt32 {
        helios_ir.Rep.Int32
    } else if cell_t == elements.CellRef32 {
        helios_ir.Rep.Index32
    } else if cell_t == elements.CellDouble {
        helios_ir.Rep.Float64
    } else {
        helios_ir.Rep.Tagged
    }
    ld := try g.AddImm(blk, helios_ir.Op.LoadElement, rep, u64(elem_kind), &[elems, masked_idx])
    try g.SetLocs(ld, locs)
    var boxed := ld
    if rep == helios_ir.Rep.Int32 {
        boxed = try g.Add(blk, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, &[ld])
    } else if rep == helios_ir.Rep.Index32 {
        boxed = try g.AddImm(blk, helios_ir.Op.BoxIndex, helios_ir.Rep.Tagged, u64(u8(helios_ir.TagKind.Object)), &[ld])
    } else if rep == helios_ir.Rep.Float64 {
        boxed = try g.Add(blk, helios_ir.Op.BoxFloat64, helios_ir.Rep.Tagged, &[ld])
    } else if holey {
        try LowEmitCheck1(b, g, cells, helios_ir.CheckKind.NotHole, helios_ir.Op.CheckNotHole, ld, 0)
    }
    try b.SetReg(int(ins.operands[0].val), boxed)
    return true
}
