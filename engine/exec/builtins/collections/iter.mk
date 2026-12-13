// Why: Map and Set iteration must survive deletions, compaction and growth.
// What: CreateCollectionIterator, CollectionIteratorNext and GetSetRecord.
// How: Store the collection, lookup hint and sequence in traced iterator state.

import oct_heap.cage
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.realm
import oct_object.shape
import oct_object.value
import runtime
import stdmath = std.math

// The owner is the only traced field. The high half of the lookup
// hint holds the immutable iteration kind. Keeping them in one cell
// lets a moving collector update the iterator and its owner directly.
const CursorBytes: u64 = cell.ObjectCellSize(u32(cell.CollectionIteratorWords), 0)
const OffCursorOwner: u64 = cage.ObjectHeaderBytes
const OffCursorHint: u64 = OffCursorOwner + 8
const OffCursorKind: u64 = OffCursorHint + 4
const OffCursorGen: u64 = OffCursorHint + 8
const OffCursorCap: u64 = OffCursorGen + 4
const OffCursorSeq: u64 = OffCursorGen + 8

CursorPosition(hint: u32, kind: u64): u64 {
    return (kind << 32) | u64(hint)
}

CursorClass(is_map: bool): u16 {
    return if is_map { cell.InstanceMapIterator } else { cell.InstanceSetIterator }
}

/// Allocate an ordered iterator (ECMA-262 24.1.5.1, 24.2.6.1).
CreateCollectionIterator(env: mut runtime.Env, t: &runtime.Temps, col_slot: u64, out_slot: u64, is_map: bool, kind: u64): word.Value {
    proto := if is_map { realm.IntrinsicId.MapIteratorProto } else { realm.IntrinsicId.SetIteratorProto }
    key := shape.MakeRootShapeKey(CursorClass(is_map), realm.EncodeIntrinsicProto(proto), 0, cell.CollectionIteratorWords, env.realm.Subspace(), 0)
    sid := env.ss.GetOrCreateRootShape(none, key) else {
        return runtime.InternalIn(env)
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, &closure.NoSlots) else {
        return runtime.InternalIn(env)
    }
    // Reload the owner after allocation. Growth before the first step
    // will change the generation and trigger the usual ordered search.
    owner := word.RefIndex(t.Load(&*env.vs, col_slot))
    generation := InitialCursorGeneration(&*env, owner, is_map)
    var init := runtime.HeapOf(mut *env.s)
    if !init.InitValue(o.idx, o.size, OffCursorOwner, t.Load(&*env.vs, col_slot)) ||
        !init.StoreRaw64(o.idx, o.size, OffCursorHint, CursorPosition(0, kind)) ||
        !init.StoreRaw64(o.idx, o.size, OffCursorGen, generation) ||
        !init.StoreRaw64(o.idx, o.size, OffCursorSeq, 0) {
        return runtime.InternalIn(env)
    }
    t.Store(mut *env.vs, out_slot, word.EncodeObjectUnchecked(o.idx))
    return t.Load(&*env.vs, out_slot)
}

InitialCursorGeneration(env: &runtime.Env, owner: u32, is_map: bool): u64 {
    table := TableRefOf(env, owner)
    if table == 0 { return 0 }
    tv := ViewTable(env, table, if is_map { StrideMap } else { StrideSet })
    return CursorGeneration(tv.cap, TableCompactGen(env, &tv))
}

// Capacities are at most MaxTableEntries. The combined word cannot
// be a reference tag, even at a generation wrap. Native readers check
// the capacity against the table's physical slot count before using it.
CursorGeneration(cap: u32, generation: u32): u64 {
    return (u64(cap) << 32) | u64(generation)
}

/// Shared body for `%MapIteratorPrototype%.next` and `%SetIteratorPrototype%.next` (24.1.5.2.1, 24.2.6.2.1).
CollectionIteratorNext(env: mut runtime.Env, fp: u64, is_map: bool): word.Value {
    t := runtime.Reserve(env, fp, 0, 3) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    iter := runtime.ThisArg(&*env, fp)
    kind := IteratorKind(&*env, iter, CursorClass(is_map)) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Iterator method called on incompatible receiver")
    }
    item := NextCollection(env, word.RefIndex(iter), is_map, kind)
    t.Store(mut *env.vs, INVal1, item.value)
    if item.done || kind != IterKindEntries {
        return runtime.CreateIterResultIn(env, &t, INVal1, INObj, item.done)
    }
    t.Store(mut *env.vs, INVal2, item.second)
    return EntryResult(env, &t)
}

/// Steps an unmodified builtin method for keys or values. Entries still
/// allocate a fresh pair, so they stay on the ordinary native call path.
export StepCollection(env: mut runtime.Env, iter: word.Value, is_map: bool): ?runtime.IteratorItem {
    kind := IteratorKind(&*env, iter, CursorClass(is_map)) else { return none }
    if kind != IterKindKeys && kind != IterKindValues {
        return none
    }
    item := NextCollection(env, word.RefIndex(iter), is_map, kind)
    return some(runtime.IteratorItem(done: item.done, value: item.value))
}

struct CollectionItem {
    done: bool
    value: word.Value
    second: word.Value
}

const CollectionDone: CollectionItem = CollectionItem(done: true, value: word.Undefined, second: word.Undefined)

// No allocation between opening the cursor and returning its values.
// Re-read the table on every step as even clear followed by insert is
// observable to an iterator until the first time it reports done.
NextCollection(env: mut runtime.Env, iter: u32, is_map: bool, kind: u64): CollectionItem {
    reader := env.s.bt.ReadCell(env.s.c, iter, CursorBytes) else { return CollectionDone }
    col := reader.Value(OffCursorOwner)
    if !IsCollectionOf(&*env, col, if is_map { cell.InstanceMap } else { cell.InstanceSet }) {
        return CollectionDone
    }
    table_idx := TableRefOf(&*env, word.RefIndex(col))
    var cur := TableCursor(
        hint_idx: Trunc[u32](reader.Value(OffCursorHint)),
        compact_gen: Trunc[u32](reader.Value(OffCursorGen)),
        last_seq: reader.Value(OffCursorSeq),
    )
    if table_idx != 0 {
        stride := if is_map { StrideMap } else { StrideSet }
        tv := ViewTable(&*env, table_idx, stride)
        if i := NextInTable(&*env, &tv, mut cur) {
            offsets := [OffCursorHint, OffCursorGen, OffCursorSeq]
            generation := CursorGeneration(tv.cap, cur.compact_gen)
            values := [CursorPosition(cur.hint_idx, kind), generation, cur.last_seq]
            _ = reader.StoreRawFields(&offsets, &values)
            first := if is_map && kind == IterKindValues { EntryVal(&*env, &tv, i) } else { EntryKey(&*env, &tv, i) }
            second := if is_map && kind == IterKindEntries { EntryVal(&*env, &tv, i) } else { first }
            return CollectionItem(done: false, value: first, second: second)
        }
    }
    // Drop the old collection through the marking barrier. The cursor's
    // other slots are bounded integer counters with no heap references.
    var h := runtime.HeapOf(mut *env.s)
    _ = h.StoreValue(iter, CursorBytes, OffCursorOwner, word.Undefined)
    return CollectionDone
}

const INVal1: u64 = 0
const INVal2: u64 = 1
const INObj: u64 = 2

EntryResult(env: mut runtime.Env, t: &runtime.Temps): word.Value {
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
