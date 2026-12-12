// Why: Map and Set iteration must survive deletions, compaction and growth.
// What: CreateCollectionIterator, CollectionIteratorNext and GetSetRecord.
// How: Store the collection, lookup hint and sequence in traced iterator state.

import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.realm
import oct_object.shape
import oct_object.value
import runtime
import stdmath = std.math

const IterStateSlots: u32 = 4
const ISlotCol: u32 = 0
const ISlotHint: u32 = 1
const ISlotGen: u32 = 2
const ISlotLastSeq: u32 = 3

IterStateBytes(): u64 {
    return cell.OverflowCellSize(IterStateSlots)
}

/// Allocates a collection iterator object in `t[out_slot]` over `t[col_slot]` (ECMA-262 24.1.5.1, 24.2.6.1).
CreateCollectionIterator(env: mut runtime.Env, t: &runtime.Temps, col_slot: u64, out_slot: u64, instance_type: u16, proto_id: realm.IntrinsicId, kind: u64): word.Value {
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(instance_type, realm.EncodeIntrinsicProto(proto_id), 0, 2, env.realm.Subspace(), 0)) else {
        return runtime.InternalIn(env)
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, &closure.NoSlots) else {
        return runtime.InternalIn(env)
    }
    if !h.StoreRaw32(o.idx, o.size, OffTableRef, 0) || !h.StoreRaw32(o.idx, o.size, OffAux32, 0) || !h.StoreRaw64(o.idx, o.size, OffColTag, TagIterator | (kind << 8)) {
        return runtime.InternalIn(env)
    }
    t.Store(mut *env.vs, out_slot, word.EncodeObjectUnchecked(o.idx))
    state_size := IterStateBytes()
    var h2 := runtime.HeapOf(mut *env.s)
    state_idx := h2.Alloc(state_size, cell.InternalShapeOverflowStore, 0) else {
        return runtime.InternalIn(env)
    }
    if !h2.StoreRaw32(state_idx, state_size, cell.OffOverflowHash, 0) || !h2.StoreRaw32(state_idx, state_size, cell.OffOverflowCap, IterStateSlots) {
        return runtime.InternalIn(env)
    }
    if !h2.InitValue(state_idx, state_size, SlotOff(ISlotCol), t.Load(&*env.vs, col_slot)) || !h2.InitValue(state_idx, state_size, SlotOff(ISlotHint), 0) || !h2.InitValue(state_idx, state_size, SlotOff(ISlotGen), 0) || !h2.InitValue(state_idx, state_size, SlotOff(ISlotLastSeq), 0) {
        return runtime.InternalIn(env)
    }
    // Link state_idx immediately after allocation while both `t[out_slot]` and `t[col_slot]` are rooted.
    iter_idx := word.RefIndex(t.Load(&*env.vs, out_slot))
    if !h2.StoreRef32(iter_idx, CollectionCellBytes, OffTableRef, state_idx) {
        return runtime.InternalIn(env)
    }
    return t.Load(&*env.vs, out_slot)
}

/// Shared body for `%MapIteratorPrototype%.next` and `%SetIteratorPrototype%.next` (24.1.5.2.1, 24.2.6.2.1).
CollectionIteratorNext(env: mut runtime.Env, fp: u64, is_map: bool): word.Value {
    instance_type := if is_map { cell.InstanceMap } else { cell.InstanceSet }
    kind := RequireIterator(env, fp, instance_type) else {
        return word.Exc
    }
    t := runtime.Reserve(env, fp, 0, 4) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return IteratorNextIn(env, fp, &t, is_map, kind)
}

/// Temporaries for `IteratorNextIn`: `0` iterator, `1` key / value, `2` map value, `3` pair array / result object.
const INIter: u64 = 0
const INVal1: u64 = 1
const INVal2: u64 = 2
const INObj: u64 = 3

IteratorNextIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, is_map: bool, kind: u64): word.Value {
    t.Store(mut *env.vs, INIter, runtime.ThisArg(&*env, fp))
    state_idx := TableRefOf(&*env, word.RefIndex(t.Load(&*env.vs, INIter)))
    if state_idx == 0 {
        t.Store(mut *env.vs, INVal1, word.Undefined)
        return runtime.CreateIterResultIn(env, t, INVal1, INObj, true)
    }
    state_size := IterStateBytes()
    col := env.s.bt.CellLoadValue(env.s.c, state_idx, state_size, SlotOff(ISlotCol))
    if word.IsUndefined(col) {
        t.Store(mut *env.vs, INVal1, word.Undefined)
        return runtime.CreateIterResultIn(env, t, INVal1, INObj, true)
    }
    var cur := TableCursor(
        hint_idx: Trunc[u32](env.s.bt.CellLoadValue(env.s.c, state_idx, state_size, SlotOff(ISlotHint))),
        compact_gen: Trunc[u32](env.s.bt.CellLoadValue(env.s.c, state_idx, state_size, SlotOff(ISlotGen))),
        last_seq: env.s.bt.CellLoadValue(env.s.c, state_idx, state_size, SlotOff(ISlotLastSeq)),
    )
    stride := if is_map { StrideMap } else { StrideSet }
    entry_idx := TableNextLive(&*env, word.RefIndex(col), stride, mut cur) else {
        done_state := TableRefOf(&*env, word.RefIndex(t.Load(&*env.vs, INIter)))
        _ = env.s.bt.CellStoreValue(env.s.c, done_state, state_size, SlotOff(ISlotCol), word.Undefined)
        t.Store(mut *env.vs, INVal1, word.Undefined)
        return runtime.CreateIterResultIn(env, t, INVal1, INObj, true)
    }
    _ = env.s.bt.CellStoreValue(env.s.c, state_idx, state_size, SlotOff(ISlotHint), u64(cur.hint_idx))
    _ = env.s.bt.CellStoreValue(env.s.c, state_idx, state_size, SlotOff(ISlotGen), u64(cur.compact_gen))
    _ = env.s.bt.CellStoreValue(env.s.c, state_idx, state_size, SlotOff(ISlotLastSeq), cur.last_seq)
    tbl_idx := TableRefOf(&*env, word.RefIndex(col))
    tv := ViewTable(&*env, tbl_idx, stride)
    key := EntryKey(&*env, &tv, entry_idx)
    if kind == IterKindKeys {
        t.Store(mut *env.vs, INVal1, key)
        return runtime.CreateIterResultIn(env, t, INVal1, INObj, false)
    }
    if kind == IterKindValues {
        val := if is_map { EntryVal(&*env, &tv, entry_idx) } else { key }
        t.Store(mut *env.vs, INVal1, val)
        return runtime.CreateIterResultIn(env, t, INVal1, INObj, false)
    }
    t.Store(mut *env.vs, INVal1, key)
    t.Store(mut *env.vs, INVal2, if is_map { EntryVal(&*env, &tv, entry_idx) } else { key })
    if !runtime.NewListIn(env, t, INObj) {
        return word.Exc
    }
    if !runtime.SetItemIn(env, t, INObj, 0, t.Load(&*env.vs, INVal1)) || !runtime.SetItemIn(env, t, INObj, 1, t.Load(&*env.vs, INVal2)) {
        return word.Exc
    }
    return runtime.CreateIterResultIn(env, t, INObj, INVal1, false)
}

/// ToIntegerOrInfinity on an already-converted Number `d` (7.1.5 steps 2-6).
ToIntegerOrInfinityDouble(d: f64): f64 {
    if d != d || d == 0.0 {
        return 0.0
    }
    return if d < 0.0 { -stdmath.Floor(-d) } else { stdmath.Floor(d) }
}

// ECMA-262 24.2.1.2 GetSetRecord (sec-getsetrecord)
/// Validates set-like object `t[obj_slot]` and stores its `has` and `keys` callables into `t[has_slot]` and
/// `t[keys_slot]`. Returns its non-negative integer `[[Size]]` (may be `+Inf`), or `none` with an error pending.
GetSetRecord(env: mut runtime.Env, t: &runtime.Temps, obj_slot: u64, has_slot: u64, keys_slot: u64): ?f64 {
    // 1. If obj is not an Object, throw a TypeError exception.
    if !word.IsObject(t.Load(&*env.vs, obj_slot)) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Argument is not an object")
        return none
    }
    // 2. Let rawSize be ? Get(obj, "size").
    raw_size := GetNamedProp(env, t, obj_slot, "size")
    if word.IsSentinel(raw_size) {
        return none
    }
    // 3. Let numSize be ? ToNumber(rawSize).
    num_size := runtime.ToNumber(env, raw_size)
    if word.IsSentinel(num_size) {
        return none
    }
    d := value.NumberValue(num_size)
    // 4-5. If numSize is NaN, throw a TypeError exception.
    if d != d {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Set-like object .size is NaN")
        return none
    }
    // 6. Let intSize be ! ToIntegerOrInfinity(numSize).
    int_size := ToIntegerOrInfinityDouble(d)
    // 7. If intSize < 0, throw a RangeError exception.
    if int_size < 0.0 {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Set-like object .size must be non-negative")
        return none
    }
    // 8. Let has be ? Get(obj, "has").
    has_fn := GetNamedProp(env, t, obj_slot, "has")
    if word.IsSentinel(has_fn) {
        return none
    }
    t.Store(mut *env.vs, has_slot, has_fn)
    // 9. If IsCallable(has) is false, throw a TypeError exception.
    if !runtime.IsCallable(env, t.Load(&*env.vs, has_slot)) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Set-like object .has is not a function")
        return none
    }
    // 10. Let keys be ? Get(obj, "keys").
    keys_fn := GetNamedProp(env, t, obj_slot, "keys")
    if word.IsSentinel(keys_fn) {
        return none
    }
    t.Store(mut *env.vs, keys_slot, keys_fn)
    // 11. If IsCallable(keys) is false, throw a TypeError exception.
    if !runtime.IsCallable(env, t.Load(&*env.vs, keys_slot)) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Set-like object .keys is not a function")
        return none
    }
    // 12. Return the Set Record.
    return some(int_size)
}
