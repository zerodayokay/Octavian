// Why: Define the heap cell layouts, tag encodings, brand checks, and write-barrier-safe accessors for `%WrapForValidIteratorPrototype%` and `%IteratorHelperPrototype%` instances.
// What: Tag/state/slot constants (`Helper*`, `Gen*`, `FlagInnerAlive`, `Slot*`), tag helpers (`EncodeHelperTag`, `TagKind`, `TagState`, `TagInnerAlive`), constructors (`CreateWrapIterator`, `CreateIteratorHelper`), brand validators (`RequireWrapIterator`, `RequireIteratorHelper`), and cell accessors.
// How: Stores the 64-bit tag/state word, numeric counter/limit, and a `ref32` to an `InstanceInternalOverflow` state cell, mutating traced fields through `h.StoreValue` and `h.StoreRef32` to preserve GC write barriers.

import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.realm
import oct_object.shape
import oct_object.value
import runtime

/// Instance type used for iterator helper and wrapper objects until dedicated `cell.mk` types are assigned.
const IterInstanceType: u16 = cell.InstanceGenerator

/// Fixed cell size in bytes for `IterInstanceType` with 0 inline property slots (`16 + 3 * 8 = 40`).
const IterCellBytes: u64 = 40

/// Byte offset of raw 64-bit tag/state word (internal word 0).
const OffIterTag: u64 = 16

/// Byte offset of auxiliary traced `Value` word (internal word 1: `counter` or `remaining`).
const OffIterAuxVal: u64 = 24

/// Byte offset of `ref32` pointing to `InstanceInternalOverflow` state cell (internal word 2 low).
const OffIterStateRef: u64 = 32

/// Byte offset of unused high 32 bits of internal word 2.
const OffIterAux32: u64 = 36

/// Magic prefix mask (high 32 bits of `OffIterTag`).
const MagicMask: u64 = 0xFFFF_FFFF_0000_0000

/// Magic tag for `%WrapForValidIteratorPrototype%` instances.
const MagicIterWrap: u64 = 0x4C58_4957_0000_0000

/// Magic tag for `%IteratorHelperPrototype%` instances.
const MagicIterHelper: u64 = 0x4C58_4948_0000_0000

/// Helper kind for `Iterator.prototype.map`.
export const HelperMap: u8 = 1
/// Helper kind for `Iterator.prototype.filter`.
export const HelperFilter: u8 = 2
/// Helper kind for `Iterator.prototype.take`.
export const HelperTake: u8 = 3
/// Helper kind for `Iterator.prototype.drop`.
export const HelperDrop: u8 = 4
/// Helper kind for `Iterator.prototype.flatMap`.
export const HelperFlatMap: u8 = 5
const HelperChunks: u8 = 6
const HelperWindows: u8 = 7
const HelperPartialWindows: u8 = 8
const HelperConcat: u8 = 9
const HelperZipShortest: u8 = 10
const HelperZipLongest: u8 = 11
const HelperZipStrict: u8 = 12

/// Generator state: suspended before first `.next()` (`27.1.2.1`, `27.8.3`).
export const GenSuspendedStart: u8 = 0
/// Generator state: currently executing (`27.1.2.1`, `27.8.3`).
export const GenExecuting: u8 = 1
/// Generator state: suspended at a yield (`27.1.2.1`, `27.8.3`).
export const GenSuspendedYield: u8 = 2
/// Generator state: completed (`27.1.2.1`, `27.8.3`).
export const GenCompleted: u8 = 3

/// Flag bit in `OffIterTag` indicating `flatMap` has an active inner iterator.
export const FlagInnerAlive: u64 = 1 << 24

/// Slot count of `%WrapForValidIteratorPrototype%`'s `InstanceInternalOverflow` state cell.
const WrapStateSlots: u32 = 2

/// Slot count of `%IteratorHelperPrototype%`'s `InstanceInternalOverflow` state cell.
const HelperStateSlots: u32 = 5

/// Overflow store slot for outer iterator object.
export const SlotIter: u32 = 0
/// Overflow store slot for outer iterator's cached `next` method.
export const SlotNext: u32 = 1
/// Overflow store slot for callback (`mapper` / `predicate`).
export const SlotCallback: u32 = 2
/// Overflow store slot for `flatMap` active inner iterator object.
export const SlotInnerIter: u32 = 3
/// Overflow store slot for `flatMap` active inner iterator's `next` method.
export const SlotInnerNext: u32 = 4

/// Encodes an iterator helper tag word.
export EncodeHelperTag(kind: u8, state: u8, inner_alive: bool): u64 {
    alive_bit: u64 = if inner_alive { FlagInnerAlive } else { 0 }
    return MagicIterHelper | u64(kind) | (u64(state) << 8) | alive_bit
}

/// Extracts helper kind from a helper tag word.
export TagKind(tag: u64): u8 {
    return Trunc[u8](tag & 0xFF)
}

/// Extracts generator state from a helper tag word.
export TagState(tag: u64): u8 {
    return Trunc[u8]((tag >> 8) & 0xFF)
}

/// Returns true if `FlagInnerAlive` is set in `tag`.
export TagInnerAlive(tag: u64): bool {
    return (tag & FlagInnerAlive) != 0
}

/// Allocates the outer iterator cell in `t[out_slot]` from prototype in `t[out_slot]`, raw tag `tag`, and optional numeric `aux_num`.
AllocIterShell(env: mut runtime.Env, tag: u64, aux_num: ?f64, out_slot: u64, t: &runtime.Temps): bool {
    pk := RootProtoShapeKey(env, t, out_slot, realm.IntrinsicId.IteratorProto) else {
        _ = runtime.InternalIn(env)
        return false
    }
    owner_agent := if pk.owner != 0 { env.agent } else { none }
    sid := env.ss.GetOrCreateRootShape(owner_agent, shape.MakeRootShapeKey(IterInstanceType, pk.key, 0, 3, env.realm.Subspace(), pk.owner)) else {
        _ = runtime.InternalIn(env)
        return false
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, &closure.NoSlots) else {
        _ = runtime.InternalIn(env)
        return false
    }
    aux_word := if n := aux_num { value.FromNumber(n) } else { word.Undefined }
    if !h.StoreRaw64(o.idx, o.size, OffIterTag, tag) || !h.InitValue(o.idx, o.size, OffIterAuxVal, aux_word) || !h.StoreRaw32(o.idx, o.size, OffIterStateRef, 0) || !h.StoreRaw32(o.idx, o.size, OffIterAux32, 0) {
        _ = runtime.InternalIn(env)
        return false
    }
    t.Store(mut *env.vs, out_slot, word.EncodeObjectUnchecked(o.idx))
    return true
}

/// Allocates a `%WrapForValidIteratorPrototype%` wrapper in `t[out_slot]` from `t[iter_slot]` and `t[next_slot]`.
export CreateWrapIterator(env: mut runtime.Env, t: &runtime.Temps, iter_slot: u64, next_slot: u64, out_slot: u64): word.Value {
    t.Store(mut *env.vs, out_slot, WrapForValidIteratorProtoObject(env))
    if !AllocIterShell(env, MagicIterWrap, none, out_slot, t) {
        return word.Exc
    }
    state_size := cell.OverflowCellSize(WrapStateSlots)
    var h := runtime.HeapOf(mut *env.s)
    state_idx := h.Alloc(state_size, cell.InternalShapeOverflowStore, 0) else {
        return runtime.InternalIn(env)
    }
    if !h.StoreRaw32(state_idx, state_size, cell.OffOverflowHash, 0) || !h.StoreRaw32(state_idx, state_size, cell.OffOverflowCap, WrapStateSlots) {
        return runtime.InternalIn(env)
    }
    if !h.InitValue(state_idx, state_size, cell.OverflowSlotOffset(SlotIter), t.Load(&*env.vs, iter_slot)) || !h.InitValue(state_idx, state_size, cell.OverflowSlotOffset(SlotNext), t.Load(&*env.vs, next_slot)) {
        return runtime.InternalIn(env)
    }
    wrap_idx := word.RefIndex(t.Load(&*env.vs, out_slot))
    if !h.StoreRef32(wrap_idx, IterCellBytes, OffIterStateRef, state_idx) {
        return runtime.InternalIn(env)
    }
    return t.Load(&*env.vs, out_slot)
}

/// Allocates an `%IteratorHelperPrototype%` object in `t[out_slot]` in `GenSuspendedStart` state.
export CreateIteratorHelper(
    env: mut runtime.Env,
    t: &runtime.Temps,
    kind: u8,
    iter_slot: u64,
    next_slot: u64,
    cb_slot: ?u64,
    aux_num: f64,
    out_slot: u64,
): word.Value {
    t.Store(mut *env.vs, out_slot, IteratorHelperProtoObject(env))
    tag := EncodeHelperTag(kind, GenSuspendedStart, false)
    if !AllocIterShell(env, tag, some(aux_num), out_slot, t) {
        return word.Exc
    }
    state_size := cell.OverflowCellSize(HelperStateSlots)
    var h := runtime.HeapOf(mut *env.s)
    state_idx := h.Alloc(state_size, cell.InternalShapeOverflowStore, 0) else {
        return runtime.InternalIn(env)
    }
    if !h.StoreRaw32(state_idx, state_size, cell.OffOverflowHash, 0) || !h.StoreRaw32(state_idx, state_size, cell.OffOverflowCap, HelperStateSlots) {
        return runtime.InternalIn(env)
    }
    cb := if slot := cb_slot { t.Load(&*env.vs, slot) } else { word.Undefined }
    if !h.InitValue(state_idx, state_size, cell.OverflowSlotOffset(SlotIter), t.Load(&*env.vs, iter_slot)) || !h.InitValue(state_idx, state_size, cell.OverflowSlotOffset(SlotNext), t.Load(&*env.vs, next_slot)) || !h.InitValue(state_idx, state_size, cell.OverflowSlotOffset(SlotCallback), cb) || !h.InitValue(state_idx, state_size, cell.OverflowSlotOffset(SlotInnerIter), word.Undefined) || !h.InitValue(state_idx, state_size, cell.OverflowSlotOffset(SlotInnerNext), word.Undefined) {
        return runtime.InternalIn(env)
    }
    helper_idx := word.RefIndex(t.Load(&*env.vs, out_slot))
    if !h.StoreRef32(helper_idx, IterCellBytes, OffIterStateRef, state_idx) {
        return runtime.InternalIn(env)
    }
    return t.Load(&*env.vs, out_slot)
}

/// Checks that `v` is an object of `IterInstanceType` whose `OffIterTag` matches `magic`, returning its tag or `none`.
MatchIterTag(env: mut runtime.Env, v: word.Value, magic: u64): ?u64 {
    if !word.IsObject(v) {
        return none
    }
    idx := word.RefIndex(v)
    var h := runtime.HeapOf(mut *env.s)
    if env.ss.GetShape(h.ShapeId(idx)).instance_type != IterInstanceType {
        return none
    }
    tag := h.LoadValue(idx, IterCellBytes, OffIterTag)
    if (tag & MagicMask) != magic {
        return none
    }
    return some(tag)
}

/// Checks `[[Iterated]]` brand on `t[self_slot]` (`%WrapForValidIteratorPrototype%`); throws TypeError otherwise.
export RequireWrapIterator(env: mut runtime.Env, t: &runtime.Temps, self_slot: u64): bool {
    if MatchIterTag(env, t.Load(&*env.vs, self_slot), MagicIterWrap).IsNone() {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Method called on incompatible receiver (expected WrapForValidIterator)")
        return false
    }
    return true
}

/// Checks `[[UnderlyingIterators]]` brand on `t[self_slot]` (`%IteratorHelperPrototype%`); throws TypeError otherwise.
export RequireIteratorHelper(env: mut runtime.Env, t: &runtime.Temps, self_slot: u64): ?u64 {
    tag := MatchIterTag(env, t.Load(&*env.vs, self_slot), MagicIterHelper) else {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Method called on incompatible receiver (expected Iterator Helper)")
        return none
    }
    return some(tag)
}

/// Loads `OffIterTag` from `t[self_slot]`.
export LoadTag(env: mut runtime.Env, t: &runtime.Temps, self_slot: u64): u64 {
    var h := runtime.HeapOf(mut *env.s)
    return h.LoadValue(word.RefIndex(t.Load(&*env.vs, self_slot)), IterCellBytes, OffIterTag)
}

/// Stores raw `tag` into `OffIterTag` of `t[self_slot]`.
export StoreTag(env: mut runtime.Env, t: &runtime.Temps, self_slot: u64, tag: u64) {
    var h := runtime.HeapOf(mut *env.s)
    _ = h.StoreRaw64(word.RefIndex(t.Load(&*env.vs, self_slot)), IterCellBytes, OffIterTag, tag)
}

/// Loads `OffIterAuxVal` from `t[self_slot]`.
export LoadAux(env: mut runtime.Env, t: &runtime.Temps, self_slot: u64): word.Value {
    var h := runtime.HeapOf(mut *env.s)
    return h.LoadValue(word.RefIndex(t.Load(&*env.vs, self_slot)), IterCellBytes, OffIterAuxVal)
}

/// Stores numeric `n` into `OffIterAuxVal` of `t[self_slot]` through the write barrier.
export StoreAux(env: mut runtime.Env, t: &runtime.Temps, self_slot: u64, n: f64) {
    var h := runtime.HeapOf(mut *env.s)
    _ = h.StoreValue(word.RefIndex(t.Load(&*env.vs, self_slot)), IterCellBytes, OffIterAuxVal, value.FromNumber(n))
}

/// Loads slot `slot` from the overflow state cell of `t[self_slot]`.
export LoadStateSlot(env: mut runtime.Env, t: &runtime.Temps, self_slot: u64, slot: u32, cap: u32): word.Value {
    var h := runtime.HeapOf(mut *env.s)
    state_idx := h.LoadU32(word.RefIndex(t.Load(&*env.vs, self_slot)), IterCellBytes, OffIterStateRef)
    if state_idx == 0 {
        return word.Undefined
    }
    return h.LoadValue(state_idx, cell.OverflowCellSize(cap), cell.OverflowSlotOffset(slot))
}

/// Stores `t[val_slot]` into slot `slot` of the helper state cell of `t[self_slot]` through the write barrier.
export StoreHelperSlotFrom(env: mut runtime.Env, t: &runtime.Temps, self_slot: u64, slot: u32, val_slot: u64): bool {
    var h := runtime.HeapOf(mut *env.s)
    state_idx := h.LoadU32(word.RefIndex(t.Load(&*env.vs, self_slot)), IterCellBytes, OffIterStateRef)
    if state_idx == 0 {
        return false
    }
    return h.StoreValue(state_idx, cell.OverflowCellSize(HelperStateSlots), cell.OverflowSlotOffset(slot), t.Load(&*env.vs, val_slot))
}

/// Clears one helper state slot `slot` of `t[self_slot]` to `undefined`.
ClearOneHelperSlot(env: mut runtime.Env, t: &runtime.Temps, self_slot: u64, slot: u32) {
    var h := runtime.HeapOf(mut *env.s)
    state_idx := h.LoadU32(word.RefIndex(t.Load(&*env.vs, self_slot)), IterCellBytes, OffIterStateRef)
    if state_idx != 0 {
        _ = h.StoreValue(state_idx, cell.OverflowCellSize(HelperStateSlots), cell.OverflowSlotOffset(slot), word.Undefined)
    }
}

/// Clears `flatMap` inner iterator slots to `undefined`.
export ClearInnerState(env: mut runtime.Env, t: &runtime.Temps, self_slot: u64) {
    ClearOneHelperSlot(env, t, self_slot, SlotInnerIter)
    ClearOneHelperSlot(env, t, self_slot, SlotInnerNext)
}

/// Clears all helper state slots to `undefined` when entering `GenCompleted` so closed iterators/callbacks are not retained.
export ClearHelperState(env: mut runtime.Env, t: &runtime.Temps, self_slot: u64) {
    ClearOneHelperSlot(env, t, self_slot, SlotIter)
    ClearOneHelperSlot(env, t, self_slot, SlotNext)
    ClearOneHelperSlot(env, t, self_slot, SlotCallback)
    ClearOneHelperSlot(env, t, self_slot, SlotInnerIter)
    ClearOneHelperSlot(env, t, self_slot, SlotInnerNext)
}
