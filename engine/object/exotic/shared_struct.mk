// Why: shared structs, shared arrays, Atomics.Mutex, and Atomics.Condition require cluster-public, pinned layouts with tear-free atomic field access.
// What: InstanceSharedStruct..InstanceCondition, layout offsets, descriptors, RegisterSharedTypes, SharedStructCreate, SharedArrayCreate, MutexCreate, ConditionCreate, IsAllowedSharedFieldValue, field/element atomic load/store helpers, condition sequence helpers, and SharedObjectIdentityHash.
// How: allocates directly in public pinned space with a 64-bit lock word at byte 16 and 32-bit identity hash at byte 24, enforcing shared-value restrictions and using relaxed 8-byte atomic loads/stores for JS slots.

import cell
import elements
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.trusted
import oct_heap.word
import oct_platform.vm
import shape
import std.atomic

// Shared structs, shared arrays, Atomics.Mutex and Atomics.Condition.
//
// Layout (public and pinned from birth, no elements store and no overflow store, `has_word1_refs == 0`):
// - Header (16 bytes): word 0 (shape_id, aux8 = KindNone, gc = GcPublic | GcPinned, hash16), word 1 (0 | 0).
// - Byte 16 (`OffSharedLockWord`): 64-bit lock word (bit 0 locked, bit 1 parked, bit 2 handoff, bits 32..47 owner).
// - Byte 24 (`OffSharedIdentityHash`): 32-bit identity hash in low 32 bits, 4 bytes reserved zero.
// - SharedStruct (`InstanceSharedStruct = 49`, `fixed_internal_words = 2`):
//     aligned 8-byte Value fields follow at byte `32 + 8 * slot` (`cell.InlineSlotOffset(2, slot)`).
// - SharedArray (`InstanceSharedArray = 50`, `fixed_internal_words = 3`):
//     byte 32 (`OffSharedArrayLength`): length in internal raw word (u32 at 32..35, high 32 bits 0);
//     byte 40 (`OffSharedArrayElements`): `length` aligned 8-byte Value elements inline.
// - Atomics.Mutex (`InstanceMutex = 51`, `fixed_internal_words = 2`):
//     zero JS fields; 32 bytes total; uses lock word at byte 16.
// - Atomics.Condition (`InstanceCondition = 52`, `fixed_internal_words = 3`):
//     zero JS fields; byte 32 (`OffConditionSeq`): 64-bit sequence word; 40 bytes total.

/// Re-exported instance type: SharedStruct.
export const InstanceSharedStruct: u16 = shape.InstanceSharedStruct

/// Re-exported instance type: SharedArray.
export const InstanceSharedArray: u16 = shape.InstanceSharedArray

/// Re-exported instance type: Atomics.Mutex.
export const InstanceMutex: u16 = shape.InstanceMutex

/// Re-exported instance type: Atomics.Condition.
export const InstanceCondition: u16 = shape.InstanceCondition

/// Byte offset of EX10's 64-bit lock word inside every shared struct / shared array / mutex / condition body.
export const OffSharedLockWord: u64 = 16

/// Byte offset of the 32-bit identity hash word inside every shared struct, shared array, mutex, or condition body.
export const OffSharedIdentityHash: u64 = 24

/// Fixed internal words of a SharedStruct (`OffSharedLockWord` and `OffSharedIdentityHash`).
export const SharedStructFixedWords: u32 = u32(shape.SharedStructFixedInternalWords)

/// Fixed internal words of a SharedArray (`OffSharedLockWord`, `OffSharedIdentityHash`, `OffSharedArrayLength`).
export const SharedArrayFixedWords: u32 = u32(shape.SharedArrayFixedInternalWords)

/// Byte offset of a SharedArray's length internal raw word.
export const OffSharedArrayLength: u64 = 32

/// Byte offset of a SharedArray's first inline 8-byte Value element.
export const OffSharedArrayElements: u64 = 40

/// Fixed internal words of an Atomics.Mutex (`OffSharedLockWord` and `OffSharedIdentityHash`).
export const MutexFixedWords: u32 = u32(shape.MutexFixedInternalWords)

/// Fixed byte size of an Atomics.Mutex cell (0 JS fields).
export const MutexCellSize: u64 = 32

/// Fixed internal words of an Atomics.Condition (`OffSharedLockWord`, `OffSharedIdentityHash`, `OffConditionSeq`).
export const ConditionFixedWords: u32 = u32(shape.ConditionFixedInternalWords)

/// Byte offset of an Atomics.Condition's 64-bit sequence word.
export const OffConditionSeq: u64 = 32

/// Fixed byte size of an Atomics.Condition cell (0 JS fields).
export const ConditionCellSize: u64 = 40

/// Maximum elements in a SharedArray (bounded by usable cage size).
export const MaxSharedArrayLength: u32 = 0x1000_0000

/// Byte offset of SharedStruct field `slot` (8-byte aligned after the lock word and identity hash).
export SharedStructFieldOffset(slot: u32): u64 {
    return cell.InlineSlotOffset(SharedStructFixedWords, slot)
}

/// Byte size of a SharedStruct cell with `field_count` fields (O1, O7, EX10).
export SharedStructCellSize(field_count: u32): u64 {
    return cell.ObjectCellSize(SharedStructFixedWords, field_count)
}

/// Byte offset of SharedArray element `index` (8-byte aligned after length internal word).
export SharedArrayElementOffset(index: u32): u64 {
    return OffSharedArrayElements +% (u64(index) << 3)
}

/// Byte size of a SharedArray cell of `length` elements.
export SharedArrayCellSize(length: u32): u64 {
    return OffSharedArrayElements +% (u64(length) << 3)
}

/// Instance-type descriptor for `SharedStruct` (49).
export SharedStructDesc(): trusted.InstanceTypeDesc {
    return trusted.InstanceTypeDesc(
        instance_type: InstanceSharedStruct,
        fixed_internal_words: shape.SharedStructFixedInternalWords,
        flags: 0,
        var_count_offset: 0,
        has_word1_refs: 0,
        var_unit: 0,
        var_kind: trusted.VarNone,
        field_kinds: [trusted.FieldKindRaw, trusted.FieldKindRaw, 0, 0, 0, 0, 0, 0],
    )
}

/// Instance-type descriptor for `SharedArray` (50).
export SharedArrayDesc(): trusted.InstanceTypeDesc {
    return trusted.InstanceTypeDesc(
        instance_type: InstanceSharedArray,
        fixed_internal_words: shape.SharedArrayFixedInternalWords,
        flags: 0,
        var_count_offset: Trunc[u8](OffSharedArrayLength),
        has_word1_refs: 0,
        var_unit: 8,
        var_kind: trusted.VarElements,
        field_kinds: [trusted.FieldKindRaw, trusted.FieldKindRaw, trusted.FieldKindRaw, 0, 0, 0, 0, 0],
    )
}

/// Instance-type descriptor for `Atomics.Mutex` (51).
export MutexDesc(): trusted.InstanceTypeDesc {
    return trusted.InstanceTypeDesc(
        instance_type: InstanceMutex,
        fixed_internal_words: shape.MutexFixedInternalWords,
        flags: 0,
        var_count_offset: 0,
        has_word1_refs: 0,
        var_unit: 0,
        var_kind: trusted.VarNone,
        field_kinds: [trusted.FieldKindRaw, trusted.FieldKindRaw, 0, 0, 0, 0, 0, 0],
    )
}

/// Instance-type descriptor for `Atomics.Condition` (52).
export ConditionDesc(): trusted.InstanceTypeDesc {
    return trusted.InstanceTypeDesc(
        instance_type: InstanceCondition,
        fixed_internal_words: shape.ConditionFixedInternalWords,
        flags: 0,
        var_count_offset: 0,
        has_word1_refs: 0,
        var_unit: 0,
        var_kind: trusted.VarNone,
        field_kinds: [trusted.FieldKindRaw, trusted.FieldKindRaw, trusted.FieldKindRaw, 0, 0, 0, 0, 0],
    )
}

/// Registers the shared instance types (`SharedStruct`, `SharedArray`, `Mutex`, `Condition`) in `tbl`.
export RegisterSharedTypes(tbl: mut trusted.InstanceTypeTable): vm.Error!void {
    try tbl.Register(SharedStructDesc())
    try tbl.Register(SharedArrayDesc())
    try tbl.Register(MutexDesc())
    try tbl.Register(ConditionDesc())
}

/// Allocates a public, pinned cell of `size_bytes` for shape `shape_id` via `pub_alloc` and clears
/// word 1, EX10's lock word, and EX10's identity hash word.
AllocSharedHeader(
    pub_alloc: mut halo.PublicBlockAllocator,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    chunks: mut halo.ChunkPool,
    agent_cx: &cx.Cx,
    shape_id: u32,
    size_bytes: u64,
): vm.Error!u32 {
    idx := pub_alloc.AllocPublic(c, tbl, pool, mut *bt, mut *chunks, agent_cx, size_bytes, shape_id, elements.KindNone, true, none) else {
        fail OutOfMemory
    }
    if !bt.CellInitWord1(c, idx, size_bytes, 0, 0) {
        fail vm.RangeError
    }
    if !bt.CellStoreValue(c, idx, size_bytes, OffSharedLockWord, 0) || !bt.CellStoreValue(c, idx, size_bytes, OffSharedIdentityHash, 0) {
        fail vm.RangeError
    }
    return idx
}

/// Validates that `rec` is an immutable cluster-shared shape of `want_type` with `want_internal_words`.
ValidSharedShape(rec: &trusted.ShapeRecord, want_type: u16, want_internal_words: u8): bool {
    return rec.IsValid() && rec.instance_type == want_type && rec.owner == 0 && rec.internal_words == want_internal_words && (rec.flags & shape.ShapeFlagNoTransitions) != 0 && (rec.flags & shape.ShapeFlagExtensible) == 0
}

/// Allocates a `SharedStruct` instance of cluster shape `shape_id` (record `rec`) directly in public space
/// `EX10`, `A9`), initializing every field to `undefined` before publishing with a release fence.
export SharedStructCreate(
    pub_alloc: mut halo.PublicBlockAllocator,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    chunks: mut halo.ChunkPool,
    agent_cx: &cx.Cx,
    shape_id: u32,
    rec: &trusted.ShapeRecord,
): vm.Error!u32 {
    if !ValidSharedShape(rec, InstanceSharedStruct, shape.SharedStructFixedInternalWords) || rec.prop_count != u16(rec.inline_cap) {
        fail vm.RangeError
    }
    n := u32(rec.inline_cap)
    size := SharedStructCellSize(n)
    idx := try AllocSharedHeader(mut *pub_alloc, c, tbl, pool, mut *bt, mut *chunks, agent_cx, shape_id, size)
    var s: u32 = 0
    for s < n {
        if !bt.CellInitValue(c, idx, size, SharedStructFieldOffset(s), word.Undefined) {
            fail vm.RangeError
        }
        s = s +% 1
    }
    // release; pairs with the acquire in SharedStructLoadField and shared reference readers (A9)
    atomic.Fence(atomic.Release)
    return idx
}

/// Allocates a `SharedArray` instance of `length` elements in public space, storing `length`
/// in `OffSharedArrayLength` and initializing every element to `undefined`.
export SharedArrayCreate(
    pub_alloc: mut halo.PublicBlockAllocator,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    chunks: mut halo.ChunkPool,
    agent_cx: &cx.Cx,
    shape_id: u32,
    rec: &trusted.ShapeRecord,
    length: u32,
): vm.Error!u32 {
    if !ValidSharedShape(rec, InstanceSharedArray, shape.SharedArrayFixedInternalWords) || rec.inline_cap != 0 || rec.prop_count != 0 || length > MaxSharedArrayLength {
        fail vm.RangeError
    }
    size := SharedArrayCellSize(length)
    idx := try AllocSharedHeader(mut *pub_alloc, c, tbl, pool, mut *bt, mut *chunks, agent_cx, shape_id, size)
    if !bt.CellStoreValue(c, idx, size, OffSharedArrayLength, u64(length)) {
        fail vm.RangeError
    }
    var i: u32 = 0
    for i < length {
        if !bt.CellInitValue(c, idx, size, SharedArrayElementOffset(i), word.Undefined) {
            fail vm.RangeError
        }
        i = i +% 1
    }
    // release; pairs with the acquire in SharedArrayLoadElement and shared reference readers (A9)
    atomic.Fence(atomic.Release)
    return idx
}

/// Allocates an `Atomics.Mutex` instance in public space with zero JS fields and zeroed lock word.
export MutexCreate(
    pub_alloc: mut halo.PublicBlockAllocator,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    chunks: mut halo.ChunkPool,
    agent_cx: &cx.Cx,
    shape_id: u32,
    rec: &trusted.ShapeRecord,
): vm.Error!u32 {
    if !ValidSharedShape(rec, InstanceMutex, shape.MutexFixedInternalWords) || rec.inline_cap != 0 || rec.prop_count != 0 {
        fail vm.RangeError
    }
    idx := try AllocSharedHeader(mut *pub_alloc, c, tbl, pool, mut *bt, mut *chunks, agent_cx, shape_id, MutexCellSize)
    // release; pairs with the acquire in mutex lock/reference readers (A9)
    atomic.Fence(atomic.Release)
    return idx
}

/// Allocates an `Atomics.Condition` instance in public space with zero JS fields and zeroed
/// sequence word at `OffConditionSeq`.
export ConditionCreate(
    pub_alloc: mut halo.PublicBlockAllocator,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    chunks: mut halo.ChunkPool,
    agent_cx: &cx.Cx,
    shape_id: u32,
    rec: &trusted.ShapeRecord,
): vm.Error!u32 {
    if !ValidSharedShape(rec, InstanceCondition, shape.ConditionFixedInternalWords) || rec.inline_cap != 0 || rec.prop_count != 0 {
        fail vm.RangeError
    }
    idx := try AllocSharedHeader(mut *pub_alloc, c, tbl, pool, mut *bt, mut *chunks, agent_cx, shape_id, ConditionCellSize)
    if !bt.CellStoreValue(c, idx, ConditionCellSize, OffConditionSeq, 0) {
        fail vm.RangeError
    }
    // release; pairs with the acquire in ConditionLoadSeq and shared reference readers (A9)
    atomic.Fence(atomic.Release)
    return idx
}

/// Returns true iff `v` is allowed in a shared struct field or shared array element without further publishing
/// `A13`): primitives (excluding internal specials/sentinels) and public strings, symbols, BigInts, SharedStructs,
/// SharedArrays, Mutexes, or Conditions.
export IsAllowedSharedFieldValue(
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    shapes: &trusted.ShapeTable,
    v: word.Value,
): bool {
    if word.IsSentinel(v) || word.IsInternalSpecial(v) {
        return false
    }
    if !word.IsReference(v) {
        return true
    }
    idx := word.RefIndex(v)
    if u64(idx) < (cage.NullRegionSize >> 3) {
        return false
    }
    b := idx >> 12
    if b >= bt.CommittedLen() {
        return false
    }
    state := bt.LoadState(b)
    if state == trusted.BlockStateFree || state == trusted.BlockStateNursery {
        return false
    }
    if state != trusted.BlockStatePublic && state != trusted.BlockStateImage {
        gc := bt.CellLoadGc(c, idx, cage.CellHeaderBytes)
        if (gc & cage.GcPublic) == 0 {
            return false
        }
    }
    if word.IsString(v) || word.IsBigInt(v) || word.IsSymbol(v) {
        return true
    }
    if !word.IsObject(v) {
        return false
    }
    sid := bt.CellLoadShapeId(c, idx, cage.ObjectHeaderBytes)
    if sid < trusted.FirstDynamicShapeId {
        return false
    }
    return shape.IsSharedImmutableType(shapes.Get(sid).instance_type)
}

/// Loads field `slot` of SharedStruct `obj` (record `rec`) as an unordered, tear-free 8-byte atomic load.
export SharedStructLoadField(
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    obj: u32,
    rec: &trusted.ShapeRecord,
    slot: u32,
): vm.Error!word.Value {
    if rec.instance_type != InstanceSharedStruct || slot >= u32(rec.inline_cap) {
        fail vm.RangeError
    }
    size := SharedStructCellSize(u32(rec.inline_cap))
    v := bt.CellLoadValue(c, obj, size, SharedStructFieldOffset(slot))
    if word.IsReference(v) {
        // acquire; pairs with the release in SharedStructStoreField and SharedStructCreate (A9)
        atomic.Fence(atomic.Acquire)
    }
    return v
}

/// Stores `val` into field `slot` of SharedStruct `obj` (record `rec`) after checking `A13`, as an unordered tear-free
/// 8-byte atomic store.
export SharedStructStoreField(
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    shapes: &trusted.ShapeTable,
    obj: u32,
    rec: &trusted.ShapeRecord,
    slot: u32,
    val: word.Value,
): vm.Error!void {
    if rec.instance_type != InstanceSharedStruct || slot >= u32(rec.inline_cap) {
        fail vm.RangeError
    }
    if !IsAllowedSharedFieldValue(c, bt, shapes, val) {
        fail vm.RangeError
    }
    if word.IsReference(val) {
        // release; pairs with the acquire in SharedStructLoadField (A9)
        atomic.Fence(atomic.Release)
    }
    size := SharedStructCellSize(u32(rec.inline_cap))
    if !bt.CellStoreValue(c, obj, size, SharedStructFieldOffset(slot), val) {
        fail vm.RangeError
    }
}

/// Returns SharedArray `arr`'s length from its internal word (`OffSharedArrayLength`).
export SharedArrayLength(c: &cage.Cage, bt: &trusted.BlockTable, arr: u32): u32 {
    return bt.CellLoadRef32(c, arr, OffSharedArrayElements, OffSharedArrayLength)
}

/// Loads element `index` of SharedArray `arr`.
export SharedArrayLoadElement(
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    arr: u32,
    index: u32,
): vm.Error!word.Value {
    len := SharedArrayLength(c, bt, arr)
    if index >= len {
        fail vm.RangeError
    }
    size := SharedArrayCellSize(len)
    v := bt.CellLoadValue(c, arr, size, SharedArrayElementOffset(index))
    if word.IsReference(v) {
        // acquire; pairs with the release in SharedArrayStoreElement and SharedArrayCreate (A9)
        atomic.Fence(atomic.Acquire)
    }
    return v
}

/// Stores `val` into element `index` of SharedArray `arr` after checking shared-value eligibility.
export SharedArrayStoreElement(
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    shapes: &trusted.ShapeTable,
    arr: u32,
    index: u32,
    val: word.Value,
): vm.Error!void {
    len := SharedArrayLength(c, bt, arr)
    if index >= len || !IsAllowedSharedFieldValue(c, bt, shapes, val) {
        fail vm.RangeError
    }
    if word.IsReference(val) {
        // release; pairs with the acquire in SharedArrayLoadElement (A9)
        atomic.Fence(atomic.Release)
    }
    size := SharedArrayCellSize(len)
    if !bt.CellStoreValue(c, arr, size, SharedArrayElementOffset(index), val) {
        fail vm.RangeError
    }
}

/// Reads Atomics.Condition `cond`'s 64-bit sequence word (`OffConditionSeq`).
export ConditionLoadSeq(c: &cage.Cage, bt: &trusted.BlockTable, cond: u32): u64 {
    v := bt.CellLoadValue(c, cond, ConditionCellSize, OffConditionSeq)
    // acquire; pairs with ConditionStoreSeq's release fence
    atomic.Fence(atomic.Acquire)
    return v
}

/// Stores `seq` into Atomics.Condition `cond`'s sequence word (`OffConditionSeq`).
export ConditionStoreSeq(c: &cage.Cage, bt: &trusted.BlockTable, cond: u32, seq: u64): bool {
    // release; pairs with ConditionLoadSeq's acquire fence
    atomic.Fence(atomic.Release)
    return bt.CellStoreValue(c, cond, ConditionCellSize, OffConditionSeq, seq)
}

/// Returns the 32-bit identity hash stored in EX10's body word (`OffSharedIdentityHash`) for a SharedStruct,
/// SharedArray, Mutex or Condition, publishing one once via 4-byte CAS from 0 across concurrent agents.
export SharedObjectIdentityHash(
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    obj_idx: u32,
    obj_size: u64,
    hasher: &cell.AgentHashGen,
): vm.Error!u32 {
    if obj_size < MutexCellSize {
        fail vm.RangeError
    }
    var h := bt.CellLoadRef32(c, obj_idx, obj_size, OffSharedIdentityHash)
    if h == 0 {
        cand := hasher.Next()
        cas := bt.CellCasU32(c, obj_idx, obj_size, OffSharedIdentityHash, 0, cand)
        h = if cas.ok { cand } else { cas.value }
    }
    if h == 0 {
        fail vm.RangeError
    }
    _ = bt.CellCasAux16(c, obj_idx, obj_size, 0, Trunc[u16](h))
    return h
}
