// Why: Implements `%MapIteratorPrototype%` / `%SetIteratorPrototype%` stepping, `GetSetRecord`, sync iterator protocol helpers, and built-in iterable fast adapters.
// What: `IterStep`, `BuiltinIterableKind`, `CreateCollectionIterator`, `CollectionIteratorNext`, `CreateIterResult`, `GetSetRecord`, `GetIteratorFromMethod`, `IteratorStepValue`, `IteratorClose`, `ClassifyIterable`, `NextStringCodePoint`, `ArrayLengthOf`, `ArrayGetIndex`.
// How: Tracks `(col, hint, compact_gen, last_seq)` in `InstanceArray` iterator state so iterators survive mid-iteration deletions, compactions, and table growths, and closes iterators cleanly on early exit or throw.

import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.realm
import oct_object.shape
import oct_object.string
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
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, closure.NoSlots[..]) else {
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
        return CreateIterResult(env, t, INVal1, INObj, true)
    }
    state_size := IterStateBytes()
    col := env.s.bt.CellLoadValue(env.s.c, state_idx, state_size, SlotOff(ISlotCol))
    if word.IsUndefined(col) {
        t.Store(mut *env.vs, INVal1, word.Undefined)
        return CreateIterResult(env, t, INVal1, INObj, true)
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
        return CreateIterResult(env, t, INVal1, INObj, true)
    }
    _ = env.s.bt.CellStoreValue(env.s.c, state_idx, state_size, SlotOff(ISlotHint), u64(cur.hint_idx))
    _ = env.s.bt.CellStoreValue(env.s.c, state_idx, state_size, SlotOff(ISlotGen), u64(cur.compact_gen))
    _ = env.s.bt.CellStoreValue(env.s.c, state_idx, state_size, SlotOff(ISlotLastSeq), cur.last_seq)
    tbl_idx := TableRefOf(&*env, word.RefIndex(col))
    tv := ViewTable(&*env, tbl_idx, stride)
    key := EntryKey(&*env, &tv, entry_idx)
    if kind == IterKindKeys {
        t.Store(mut *env.vs, INVal1, key)
        return CreateIterResult(env, t, INVal1, INObj, false)
    }
    if kind == IterKindValues {
        val := if is_map { EntryVal(&*env, &tv, entry_idx) } else { key }
        t.Store(mut *env.vs, INVal1, val)
        return CreateIterResult(env, t, INVal1, INObj, false)
    }
    t.Store(mut *env.vs, INVal1, key)
    t.Store(mut *env.vs, INVal2, if is_map { EntryVal(&*env, &tv, entry_idx) } else { key })
    if !runtime.NewListIn(env, t, INObj) {
        return word.Exc
    }
    if !runtime.SetItemIn(env, t, INObj, 0, t.Load(&*env.vs, INVal1)) || !runtime.SetItemIn(env, t, INObj, 1, t.Load(&*env.vs, INVal2)) {
        return word.Exc
    }
    return CreateIterResult(env, t, INObj, INVal1, false)
}

// ECMA-262 7.4.17 CreateIteratorResultObject (sec-createiterresultobject)
/// Creates `{ value: t[val_slot], done }` using `t[obj_slot]` as scratch temporary.
CreateIterResult(env: mut runtime.Env, t: &runtime.Temps, val_slot: u64, obj_slot: u64, done: bool): word.Value {
    // 1. Assert: done is a Boolean. 2. Let obj be OrdinaryObjectCreate(%Object.prototype%).
    obj := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(obj) {
        return obj
    }
    t.Store(mut *env.vs, obj_slot, obj)
    // 3. Perform ! CreateDataPropertyOrThrow(obj, "value", value).
    av := InternAtom(env, "value") else {
        return word.Exc
    }
    rv := runtime.GenericDefineNamed(env, t.Load(&*env.vs, obj_slot), av, t.Load(&*env.vs, val_slot))
    if word.IsSentinel(rv) {
        return rv
    }
    // 4. Perform ! CreateDataPropertyOrThrow(obj, "done", done).
    ad := InternAtom(env, "done") else {
        return word.Exc
    }
    rd := runtime.GenericDefineNamed(env, t.Load(&*env.vs, obj_slot), ad, word.BoxBool(done))
    if word.IsSentinel(rd) {
        return rd
    }
    // 5. Return obj.
    return t.Load(&*env.vs, obj_slot)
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

// ECMA-262 7.4.3 GetIteratorFromMethod (sec-getiteratorfrommethod)
/// Calls `t[method_slot]` with `t[obj_slot]` as `this`, validates the returned iterator object, and stores the
/// iterator and its `.next` property into `t[iter_slot]` and `t[next_slot]`.
GetIteratorFromMethod(env: mut runtime.Env, t: &runtime.Temps, obj_slot: u64, method_slot: u64, iter_slot: u64, next_slot: u64): bool {
    // 1. Let iterator be ? Call(method, obj).
    iter := runtime.Call0(env, t.Load(&*env.vs, method_slot), t.Load(&*env.vs, obj_slot))
    if word.IsSentinel(iter) {
        return false
    }
    // 2. If iterator is not an Object, throw a TypeError exception.
    if !word.IsObject(iter) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Iterator result is not an object")
        return false
    }
    t.Store(mut *env.vs, iter_slot, iter)
    // 3. Return ? GetIteratorDirect(iterator): Get(iterator, "next").
    next_fn := GetNamedProp(env, t, iter_slot, "next")
    if word.IsSentinel(next_fn) {
        return false
    }
    t.Store(mut *env.vs, next_slot, next_fn)
    return true
}

/// Outcome of `IteratorStepValue` (7.4.10).
enum IterStep {
    Value
    Done
    Error
}

// ECMA-262 7.4.10 IteratorStepValue (sec-iteratorstepvalue)
/// Steps `t[iter_slot]` via `t[next_slot]`, placing the yielded value in `t[val_slot]` (`scratch_slot` holds the
/// intermediate result object).
IteratorStepValue(env: mut runtime.Env, t: &runtime.Temps, iter_slot: u64, next_slot: u64, val_slot: u64, scratch_slot: u64): IterStep {
    // 7.4.9 IteratorStep 1. Let result be ? IteratorNext(iteratorRecord).
    res := runtime.Call0(env, t.Load(&*env.vs, next_slot), t.Load(&*env.vs, iter_slot))
    if word.IsSentinel(res) {
        return IterStep.Error
    }
    if !word.IsObject(res) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Iterator result is not an object")
        return IterStep.Error
    }
    t.Store(mut *env.vs, scratch_slot, res)
    // 7.4.7 IteratorComplete: Get(iterResult, "done").
    done := GetNamedProp(env, t, scratch_slot, "done")
    if word.IsSentinel(done) {
        return IterStep.Error
    }
    if Truthy(env, done) {
        return IterStep.Done
    }
    // 7.4.8 IteratorValue: Get(iterResult, "value").
    val := GetNamedProp(env, t, scratch_slot, "value")
    if word.IsSentinel(val) {
        return IterStep.Error
    }
    t.Store(mut *env.vs, val_slot, val)
    return IterStep.Value
}

// ECMA-262 7.4.11 IteratorClose (sec-iteratorclose)
/// Closes `t[iter_slot]` on early exit (`is_throw = false`, returning `word.False` when `false_result`, else
/// `word.Undefined`) or abrupt exception (`is_throw = true`, preserving original pending exception in `t[err_slot]`);
/// uses `t[ret_slot]` to root the `.return` method across `IsCallable` and `Call0`.
IteratorClose(env: mut runtime.Env, t: &runtime.Temps, iter_slot: u64, err_slot: u64, ret_slot: u64, is_throw: bool, false_result: bool): word.Value {
    normal_val := if false_result { word.False } else { word.Undefined }
    if is_throw {
        t.Store(mut *env.vs, err_slot, runtime.TakePending(env))
    }
    // 3. Let innerResult be Completion(GetMethod(iterator, "return")).
    ret_fn := GetNamedProp(env, t, iter_slot, "return")
    if word.IsSentinel(ret_fn) {
        if ret_fn == word.Term {
            return word.Term
        }
        if is_throw {
            env.s.agent_cx.pending = t.Load(&*env.vs, err_slot)
            return word.Exc
        }
        return ret_fn
    }
    if word.IsUndefinedOrNull(ret_fn) {
        if is_throw {
            env.s.agent_cx.pending = t.Load(&*env.vs, err_slot)
            return word.Exc
        }
        return normal_val
    }
    t.Store(mut *env.vs, ret_slot, ret_fn)
    if !runtime.IsCallable(env, t.Load(&*env.vs, ret_slot)) {
        if is_throw {
            env.s.agent_cx.pending = t.Load(&*env.vs, err_slot)
            return word.Exc
        }
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Iterator .return is not a function")
    }
    // 4.a. Set innerResult to Completion(Call(return, iterator)).
    inner := runtime.Call0(env, t.Load(&*env.vs, ret_slot), t.Load(&*env.vs, iter_slot))
    // 5. If completion is a throw completion, return ? completion.
    if is_throw {
        if inner == word.Term {
            return word.Term
        }
        env.s.agent_cx.pending = t.Load(&*env.vs, err_slot)
        return word.Exc
    }
    // 6. If innerResult is a throw completion, return ? innerResult.
    if word.IsSentinel(inner) {
        return inner
    }
    // 7. If innerResult.[[Value]] is not an Object, throw a TypeError exception.
    if !word.IsObject(inner) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Iterator .return result is not an object")
    }
    // 8. Return ? completion.
    return normal_val
}

/// Kind of built-in iterable accepted by `Map`, `Set`, and `Map.groupBy` when `@@iterator` is not yet installed on `Env`.
enum BuiltinIterableKind {
    Array
    Map
    Set
    String
    IteratorObj
    Invalid
}

ClassifyIterable(env: mut runtime.Env, v: word.Value): BuiltinIterableKind {
    if word.IsString(v) {
        return BuiltinIterableKind.String
    }
    if !word.IsObject(v) {
        return BuiltinIterableKind.Invalid
    }
    idx := word.RefIndex(v)
    var h := runtime.HeapOf(mut *env.s)
    t := env.ss.GetShape(h.ShapeId(idx)).instance_type
    if t == cell.InstanceArray {
        return BuiltinIterableKind.Array
    }
    if t == cell.InstanceStringWrapper {
        return BuiltinIterableKind.String
    }
    if t == cell.InstanceMap {
        tag := h.LoadValue(idx, CollectionCellBytes, OffColTag)
        return if tag == TagCollection { BuiltinIterableKind.Map } else { BuiltinIterableKind.IteratorObj }
    }
    if t == cell.InstanceSet {
        tag := h.LoadValue(idx, CollectionCellBytes, OffColTag)
        return if tag == TagCollection { BuiltinIterableKind.Set } else { BuiltinIterableKind.IteratorObj }
    }
    return BuiltinIterableKind.Invalid
}

/// Reads the next UTF-16 code point of string/StringWrapper in `t[str_slot]` at UTF-16 offset `pos`, advancing `pos`
/// by 1 or 2 and storing the 1-code-point string into `t[val_slot]` (22.1.5.2.1 `%StringIteratorPrototype%.next`).
NextStringCodePoint(env: mut runtime.Env, t: &runtime.Temps, str_slot: u64, scratch_slot: u64, val_slot: u64, pos: mut u64): IterStep {
    s_word := t.Load(&*env.vs, str_slot)
    raw_idx := if word.IsString(s_word) {
        word.RefIndex(s_word)
    } else {
        word.RefIndex(exotic.StringData(&runtime.HeapOf(mut *env.s), word.RefIndex(s_word)))
    }
    res := env.s.Flattened(raw_idx) else {
        _ = runtime.InternalIn(env)
        return IterStep.Error
    }
    t.Store(mut *env.vs, scratch_slot, word.EncodeStringUnchecked(res.idx))
    flat_idx := word.RefIndex(t.Load(&*env.vs, scratch_slot))
    cl := env.s.Cells()
    len := u64(cl.Units(flat_idx))
    if *pos >= len {
        return IterStep.Done
    }
    span := cl.SpanOf(flat_idx) else {
        _ = runtime.InternalIn(env)
        return IterStep.Error
    }
    bytes := cl.SpanBytes(span) else {
        _ = runtime.InternalIn(env)
        return IterStep.Error
    }
    p := string.Advance(bytes, string.Pos(byte: 0, odd: false), *pos)
    first := string.UnitAt(bytes, p) else {
        _ = runtime.InternalIn(env)
        return IterStep.Error
    }
    var step: u64 = 1
    if first >= 0xD800 && first <= 0xDBFF && (*pos +% 1) < len {
        p2 := string.Advance(bytes, p, 1)
        second := string.UnitAt(bytes, p2) else { 0 }
        if second >= 0xDC00 && second <= 0xDFFF {
            step = 2
        }
    }
    // Reload `flat_idx` across `Substring` allocation; `t[scratch_slot]` keeps it rooted.
    sub := env.s.Substring(word.RefIndex(t.Load(&*env.vs, scratch_slot)), *pos, *pos +% step) else {
        _ = runtime.InternalIn(env)
        return IterStep.Error
    }
    t.Store(mut *env.vs, val_slot, word.EncodeStringUnchecked(sub))
    *pos = *pos +% step
    return IterStep.Value
}

/// Array length helper for iterable array in `t[arr_slot]` (23.1 / 7.3.18).
ArrayLengthOf(env: mut runtime.Env, t: &runtime.Temps, arr_slot: u64): ?u64 {
    var h := runtime.HeapOf(mut *env.s)
    return some(u64(elements.ArrayLength(&h, word.RefIndex(t.Load(&*env.vs, arr_slot)))))
}

/// Array element read helper for iterable array in `t[arr_slot]`.
ArrayGetIndex(env: mut runtime.Env, t: &runtime.Temps, arr_slot: u64, k: u64): word.Value {
    if !word.IsObject(t.Load(&*env.vs, arr_slot)) {
        return word.Undefined
    }
    if k <= 0xFFFF_FFFE {
        var h := runtime.HeapOf(mut *env.s)
        obj := word.RefIndex(t.Load(&*env.vs, arr_slot))
        if elements.IsLatticeKind(h.Kind(obj)) {
            if v := elements.GetElement(&h, obj, Trunc[u32](k)) {
                return v
            }
        }
    }
    kword := if k <= 0x7FFF_FFFF { word.BoxInt32(Cast[i32](k)) } else { word.Box(Cast[f64](k)) }
    return runtime.GenericGetKeyed(env, t.Load(&*env.vs, arr_slot), kword)
}
