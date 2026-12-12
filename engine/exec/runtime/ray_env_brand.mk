// Ray IC attachment, fast-hit execution, and Helios re-verification for non-weak `InstanceNativeClass` `BrandSlot`
// prototype accessors.

import ic
import oct_heap.barrier
import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.string

/// Byte offset of raw internal word 0 (`(member_count << 32) | class_id`) in `InstanceNativeClass`.
const BrandNativeMetaOff: u64 = cage.ObjectHeaderBytes
/// Fixed internal word count on `InstanceNativeClass` (`OffNativeClassMeta` + `OffNativeExternalHandle`).
const BrandNativeInternalWords: u32 = 2
/// Minimum valid inline member byte offset (`32 = 16 header + 2 * 8 internal words`).
const BrandMinMemberOff: u64 = cell.InlineSlotOffset(BrandNativeInternalWords, 0)
/// Number of inline captures carried by `HostBrandSlotGet` / `HostBrandSlotSet`.
const BrandSlotCaptureCount: u32 = 4
/// Alignment mask for 8-byte aligned `Member` slot offsets.
const BrandAlignMask: u64 = 7
/// Low 32-bit mask extracting `class_id` from `OffNativeClassMeta`.
const BrandClassIdMask: u64 = 0xFFFF_FFFF

/// Validated non-weak `BrandSlot` prototype accessor metadata extracted from an `AccessorPair` cell.
export struct BrandSlotInfo {
    /// Inclusive lower bound of the accepted DFS native class brand range.
    export brand_min: u32
    /// Inclusive upper bound of the accepted DFS native class brand range.
    export brand_max: u32
    /// 8-byte aligned inline member byte offset (`>= 32`) on `InstanceNativeClass`.
    export member_off: u32
}

// Read the callable object in the current accessor pair. A shape guard
// alone cannot detect a replacement getter with unchanged attributes.
PrototypeAccessor(
    cells: string.Cells, p_idx: u32, p_rec: &trusted.ShapeRecord, acc_slot: u32, is_store: bool,
): ?u32 {
    pair_val := ReadNamedSlot(cells, p_idx, p_rec, acc_slot) else { return none }
    if !word.IsObject(pair_val) {
        return none
    }
    pair_idx := word.RefIndex(pair_val)
    if cells.bt.CheckCellAccess(pair_idx, cage.OffShapeId, 4, prop.AccessorPairBytes) != cage.Hv4Status.Ok {
        return none
    }
    if cells.bt.CellLoadShapeId(cells.c, pair_idx, prop.AccessorPairBytes) != u32(cell.InstanceInternalAccessorPair) {
        return none
    }
    acc_off := if is_store { prop.OffSetter } else { prop.OffGetter }
    fn_val := cells.bt.CellLoadValue(cells.c, pair_idx, prop.AccessorPairBytes, acc_off)
    if !word.IsObject(fn_val) {
        return none
    }
    fn_idx := word.RefIndex(fn_val)
    if !HasValidRayHeader(cells.bt, fn_idx) {
        return none
    }
    return some(fn_idx)
}

/// Inspects own accessor slot `acc_slot` on prototype cell `p_idx` (`p_rec`) and returns `BrandSlotInfo` iff
/// its getter (`!is_store`) or setter (`is_store`) is the cluster's registered non-weak `HostBrandSlotGet`/`Set`.
export ReadBrandSlotAccessor(
    cells: string.Cells,
    ss: &shape.ShapeSpace,
    jobs: &JobQueue,
    p_idx: u32,
    p_rec: &trusted.ShapeRecord,
    acc_slot: u32,
    is_store: bool,
): ?BrandSlotInfo {
    want_fn := if is_store { jobs.BrandSlotSetFn() } else { jobs.BrandSlotGetFn() }
    if want_fn == 0 {
        return none
    }
    fn_idx := PrototypeAccessor(cells, p_idx, p_rec, acc_slot, is_store) else { return none }
    fn_sid := cells.bt.CellLoadShapeId(cells.c, fn_idx, cage.ObjectHeaderBytes)
    fn_rec := ss.GetShape(fn_sid)
    if !fn_rec.IsValid() ||
        fn_rec.instance_type != cell.InstanceMethodFunction ||
        fn_rec.internal_words != Trunc[u8](closure.FunctionInternalWords(BrandSlotCaptureCount)) {
        return none
    }
    fn_size := closure.FunctionCellSize(BrandSlotCaptureCount, u32(fn_rec.inline_cap))
    if cells.bt.CheckCellAccess(fn_idx, cage.OffShapeId, 4, fn_size) != cage.Hv4Status.Ok {
        return none
    }
    fn_code_idx := cells.bt.CellLoadRef32(cells.c, fn_idx, fn_size, closure.OffFunctionIndex)
    if fn_code_idx != want_fn {
        return none
    }
    bmin_w := cells.bt.CellLoadValue(cells.c, fn_idx, fn_size, closure.CaptureOffset(0))
    bmax_w := cells.bt.CellLoadValue(cells.c, fn_idx, fn_size, closure.CaptureOffset(1))
    moff_w := cells.bt.CellLoadValue(cells.c, fn_idx, fn_size, closure.CaptureOffset(2))
    weak_w := cells.bt.CellLoadValue(cells.c, fn_idx, fn_size, closure.CaptureOffset(3))
    if !word.IsInt32(bmin_w) || !word.IsInt32(bmax_w) || !word.IsInt32(moff_w) || !word.IsInt32(weak_w) {
        return none
    }
    bmin := word.UnboxInt32(bmin_w)
    bmax := word.UnboxInt32(bmax_w)
    moff := word.UnboxInt32(moff_w)
    is_weak := word.UnboxInt32(weak_w)
    if is_weak != 0 || bmin < 0 || bmax < bmin || moff < 0 {
        return none
    }
    moff_u64 := Trunc[u64](moff)
    if moff_u64 < BrandMinMemberOff || (moff_u64 & BrandAlignMask) != 0 {
        return none
    }
    return some(BrandSlotInfo(
        brand_min: Trunc[u32](bmin),
        brand_max: Trunc[u32](bmax),
        member_off: Trunc[u32](moff),
    ))
}

// Attaches a `PropKindBrandSlot` IC entry when receiver `sid` (`rec`) is an `InstanceNativeClass` whose own-absent
// prototype property at `(p_idx, p_rec, acc_slot)` is a non-weak `HostBrandSlotGet`/`Set`.
TryAttachBrandSlotProto(
    cells: string.Cells,
    ss: &shape.ShapeSpace,
    r: mut realm.Realm,
    jobs: mut JobQueue,
    slot: int,
    fn_index: u32,
    pc: u32,
    atom: u32,
    rid: u32,
    sid: u32,
    rec: &trusted.ShapeRecord,
    p_idx: u32,
    p_rec: &trusted.ShapeRecord,
    acc_slot: u32,
    hop: int,
    proto_shapes: [ic.MaxRayProtoHops]u32,
    is_store: bool,
) {
    if rec.instance_type != cell.InstanceNativeClass || rec.realm_subspace != r.Subspace() {
        return
    }
    if u32(rec.internal_words) != BrandNativeInternalWords {
        return
    }
    info := ReadBrandSlotAccessor(cells, ss, &*jobs, p_idx, p_rec, acc_slot, is_store) else {
        return
    }
    recv_size := cell.ObjectCellSize(BrandNativeInternalWords, u32(rec.inline_cap))
    moff_u64 := u64(info.member_off)
    if moff_u64 +% 8 > recv_size || moff_u64 +% 8 < moff_u64 {
        return
    }
    var ent := ic.EmptyPropIcEntry
    ent.kind = ic.PropKindBrandSlot
    ent.holder_hops = Trunc[u8](hop)
    ent.writable = is_store
    ent.shape_id = sid
    ent.cell_size = Trunc[u32](recv_size)
    ent.byte_off = info.member_off
    ent.brand_min = info.brand_min
    ent.brand_max = info.brand_max
    ent.proto_version = r.ProtoVersion()
    ent.proto_shapes = proto_shapes
    AttachRayPropEntry(ss, mut jobs.ray_ic, slot, fn_index, pc, atom, rid, ent)
}

// Walks the prototype chain of an own-absent `InstanceNativeClass` after `SetNamed` to attach `PropKindBrandSlot`
// when a non-weak `HostBrandSlotSet` prototype accessor handled the store.
TryAttachRaySetBrandSlot(
    env: mut Env,
    slot: int,
    fn_index: u32,
    pc: u32,
    atom: u32,
    rid: u32,
    sid: u32,
    rec: &trusted.ShapeRecord,
    key_idx: u32,
    key_hash: u32,
) {
    if rec.instance_type != cell.InstanceNativeClass || rec.realm_subspace != env.realm.Subspace() {
        return
    }
    cells := env.s.Cells()
    var proto_shapes: [ic.MaxRayProtoHops]u32 = [0; ic.MaxRayProtoHops]
    var cur_rec := *rec
    var hop: int = 0
    for hop < ic.MaxRayProtoHops {
        p := ResolveProtoParts(&*env.realm, &*env.jobs, &cur_rec) else {
            return
        }
        if !word.IsObject(p) {
            return
        }
        p_idx := word.RefIndex(p)
        if !HasValidRayHeader(cells.bt, p_idx) {
            return
        }
        p_sid := cells.bt.CellLoadShapeId(cells.c, p_idx, cage.ObjectHeaderBytes)
        p_rec := env.ss.GetShape(p_sid)
        if !IsPlainRayIcShape(&p_rec) || p_rec.instance_type == cell.InstanceGlobalObject {
            return
        }
        proto_shapes[hop] = p_sid
        hop = hop + 1
        if found := env.ss.LookupOwn(p_sid, &p_rec, key_idx, key_hash).found {
            if (found.attrs & shape.AttrAccessor) != 0 {
                TryAttachBrandSlotProto(
                    cells, env.ss, mut *env.realm, mut *env.jobs, slot, fn_index, pc, atom, rid,
                    sid, rec, p_idx, &p_rec, found.slot, hop, proto_shapes, true,
                )
            }
            return
        }
        cur_rec = p_rec
    }
}

// Fast-hit inline `BrandSlot` getter in Tier 0 Ray (`PropKindBrandSlot`, `!writable`).
FastBrandSlotGetHit(env: mut Env, obj: u32, e: &ic.PropIcEntry): ?word.Value {
    if e.writable || e.proto_version != env.realm.ProtoVersion() {
        return none
    }
    if WalkGuardedProtos(&*env, e.shape_id, Cast[int](e.holder_hops), &e.proto_shapes).IsNone() {
        return none
    }
    cells := env.s.Cells()
    meta := cells.bt.CellLoadValue(cells.c, obj, u64(e.cell_size), BrandNativeMetaOff)
    cid := Trunc[u32](meta & BrandClassIdMask)
    if cid < e.brand_min || cid > e.brand_max {
        return none
    }
    val := cells.bt.CellLoadValue(cells.c, obj, u64(e.cell_size), u64(e.byte_off))
    env.jobs.ray_ic.prop_hits = env.jobs.ray_ic.prop_hits +% 1
    return some(val)
}

// Fast-hit inline `BrandSlot` setter in Tier 0 Ray (`PropKindBrandSlot`, `writable`).
FastBrandSlotSetHit(env: mut Env, obj: u32, e: &ic.PropIcEntry, val: word.Value): bool {
    if !e.writable || e.proto_version != env.realm.ProtoVersion() {
        return false
    }
    if WalkGuardedProtos(&*env, e.shape_id, Cast[int](e.holder_hops), &e.proto_shapes).IsNone() {
        return false
    }
    cells := env.s.Cells()
    meta := cells.bt.CellLoadValue(cells.c, obj, u64(e.cell_size), BrandNativeMetaOff)
    cid := Trunc[u32](meta & BrandClassIdMask)
    if cid < e.brand_min || cid > e.brand_max {
        return false
    }
    if !barrier.WriteBarrierValue(env.s.c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx, obj, u64(e.cell_size), u64(e.byte_off), val) {
        return false
    }
    env.jobs.ray_ic.prop_hits = env.jobs.ray_ic.prop_hits +% 1
    return true
}

// Read an existing property from a checked non-dictionary shape.
ReadNamedSlot(cells: string.Cells, p_idx: u32, p_rec: &trusted.ShapeRecord, slot: u32): ?word.Value {
    loc := shape.ResolveSlot(p_rec, slot)
    var v := word.Undefined
    if loc.is_inline {
        p_size := cell.ObjectCellSize(u32(p_rec.internal_words), u32(p_rec.inline_cap))
        v = cells.bt.CellLoadValue(cells.c, p_idx, p_size, loc.inline_byte_offset)
    } else {
        ov := cells.bt.CellLoadRef32(cells.c, p_idx, cage.ObjectHeaderBytes, cage.OffOverflow)
        if ov == 0 || !HasValidRayHeader(cells.bt, ov) {
            return none
        }
        ov_cap := cells.bt.CellLoadRef32(cells.c, ov, cell.OverflowHeaderBytes, cell.OffOverflowCap)
        if loc.overflow_slot_index >= ov_cap {
            return none
        }
        v = cells.bt.CellLoadValue(
            cells.c,
            ov,
            cell.OverflowCellSize(ov_cap),
            cell.OverflowSlotOffset(loc.overflow_slot_index),
        )
    }
    return some(v)
}
