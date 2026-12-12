// Why: Implements the `WeakMap` constructor and `%WeakMap.prototype%` methods (`delete`, `get`, `getOrInsert`, `getOrInsertComputed`, `has`, `set`).
// What: `WeakMapConstructor`, `WeakMapProtoDelete`, `WeakMapProtoGet`, `WeakMapProtoGetOrInsert`, `WeakMapProtoGetOrInsertComputed`, `WeakMapProtoHas`, `WeakMapProtoSet`.
// How: Validates `CanBeHeldWeakly` keys before mutating the backing weak table, populates initial entries from iterables with `IteratorClose`, and roots receiver/key/callback values in `runtime.Temps`.

import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.realm
import runtime

/// Temps for `WeakMapConstructor` (matches `AddEntriesFromIterable` layout 0..7):
/// 0 map, 1 adder, 2 iterable, 3 item, 4 key, 5 val, 6 scratch, 7 scratch2.
const WMCMap: u64 = 0
const WMCAdder: u64 = 1
const WMCIter: u64 = 2
const WMCScratch: u64 = 6

// ECMA-262 24.3.1.1 WeakMap (sec-weakmap-iterable)
/// `new WeakMap([iterable])`.
export WeakMapConstructor(env: mut runtime.Env, fp: u64): word.Value {
    // 1. If NewTarget is undefined, throw a TypeError exception.
    if word.IsUndefined(runtime.NewTargetArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Constructor WeakMap requires 'new'")
    }
    t := runtime.Reserve(env, fp, 1, 9) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    // 2. Let map be ? OrdinaryCreateFromConstructor(NewTarget, "%WeakMap.prototype%", « [[WeakMapData]] »).
    proto := runtime.IntrinsicConstructorPrototype(env, runtime.NewTargetArg(&*env, fp), realm.IntrinsicId.WeakMap, realm.IntrinsicId.WeakMapProto)
    if word.IsSentinel(proto) {
        return proto
    }
    t.Store(mut *env.vs, WMCScratch, proto)
    if !NewWeakCell(env, &t, WMCMap, WMCScratch, cell.InstanceWeakMap, 1, elements.KindPackedAny, realm.IntrinsicId.WeakMapProto) {
        return word.Exc
    }
    // 4. If iterable is either undefined or null, return map.
    iterable := runtime.Arg(&*env, fp, 0)
    if word.IsUndefinedOrNull(iterable) {
        return t.Load(&*env.vs, WMCMap)
    }
    t.Store(mut *env.vs, WMCIter, iterable)
    // 5. Let adder be ? Get(map, "set").
    adder := GetNamedProp(env, &t, WMCMap, "set")
    if word.IsSentinel(adder) {
        return adder
    }
    t.Store(mut *env.vs, WMCAdder, adder)
    // 6. If IsCallable(adder) is false, throw a TypeError exception.
    if !runtime.IsCallable(env, t.Load(&*env.vs, WMCAdder)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "WeakMap.prototype.set is not callable")
    }
    // 7. Return ? AddEntriesFromIterable(map, iterable, adder).
    return AddEntriesFromIterable(env, &t)
}

// ECMA-262 24.3.3.2 WeakMap.prototype.delete (sec-weakmap.prototype.delete)
/// `WeakMap.prototype.delete(key)`.
export WeakMapProtoDelete(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let M be the this value. 2. Perform ? RequireInternalSlot(M, [[WeakMapData]]).
    _ = RequireWeakReceiver(env, fp, cell.InstanceWeakMap, "Method WeakMap.prototype.delete called on incompatible receiver") else {
        return word.Exc
    }
    t := runtime.Reserve(env, fp, 1, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 0))
    // 3-6. If !CanBeHeldWeakly(key) return false; else delete matching entry.
    deleted := WeakDelete(env, &t, 0, 1, WStrideMap) else {
        return word.Exc
    }
    return word.BoxBool(deleted)
}

// ECMA-262 24.3.3.3 WeakMap.prototype.get (sec-weakmap.prototype.get)
/// `WeakMap.prototype.get(key)`.
export WeakMapProtoGet(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let M be the this value. 2. Perform ? RequireInternalSlot(M, [[WeakMapData]]).
    _ = RequireWeakReceiver(env, fp, cell.InstanceWeakMap, "Method WeakMap.prototype.get called on incompatible receiver") else {
        return word.Exc
    }
    t := runtime.Reserve(env, fp, 1, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 0))
    // 3-5. If !CanBeHeldWeakly(key) return undefined; else return value if present.
    res := WeakFind(env, &t, 0, 1, WStrideMap)
    if !res.ok {
        return word.Exc
    }
    if !res.found {
        return word.Undefined
    }
    if word.IsReference(res.val) {
        t.Store(mut *env.vs, 0, res.val)
        var h := runtime.HeapOf(mut *env.s)
        h.SatbLogValue(t.Load(&*env.vs, 0))
        return t.Load(&*env.vs, 0)
    }
    return res.val
}

// ECMA-262 24.3.3.4 WeakMap.prototype.getOrInsert (sec-weakmap.prototype.getorinsert)
/// `WeakMap.prototype.getOrInsert(key, value)`.
export WeakMapProtoGetOrInsert(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let M be the this value. 2. Perform ? RequireInternalSlot(M, [[WeakMapData]]).
    _ = RequireWeakReceiver(env, fp, cell.InstanceWeakMap, "Method WeakMap.prototype.getOrInsert called on incompatible receiver") else {
        return word.Exc
    }
    // 3. If CanBeHeldWeakly(key) is false, throw a TypeError exception.
    if !CanBeHeldWeakly(&*env, runtime.Arg(&*env, fp, 0)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Invalid value used as weak map key")
    }
    t := runtime.Reserve(env, fp, 2, 3) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, 2, runtime.Arg(&*env, fp, 1))
    // 4-6. Return existing value if present, else insert (key, value) and return value.
    put := WeakPut(env, &t, 0, 1, 2, WStrideMap, false)
    if !put.ok {
        return word.Exc
    }
    if put.inserted {
        return t.Load(&*env.vs, 2)
    }
    if word.IsReference(put.existing) {
        t.Store(mut *env.vs, 2, put.existing)
        var h := runtime.HeapOf(mut *env.s)
        h.SatbLogValue(t.Load(&*env.vs, 2))
        return t.Load(&*env.vs, 2)
    }
    return put.existing
}

// ECMA-262 24.3.3.5 WeakMap.prototype.getOrInsertComputed (sec-weakmap.prototype.getorinsertcomputed)
/// `WeakMap.prototype.getOrInsertComputed(key, callback)`.
export WeakMapProtoGetOrInsertComputed(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let M be the this value. 2. Perform ? RequireInternalSlot(M, [[WeakMapData]]).
    _ = RequireWeakReceiver(env, fp, cell.InstanceWeakMap, "Method WeakMap.prototype.getOrInsertComputed called on incompatible receiver") else {
        return word.Exc
    }
    // 3. If CanBeHeldWeakly(key) is false, throw a TypeError exception.
    if !CanBeHeldWeakly(&*env, runtime.Arg(&*env, fp, 0)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Invalid value used as weak map key")
    }
    // 4. If IsCallable(callback) is false, throw a TypeError exception.
    if !runtime.IsCallable(env, runtime.Arg(&*env, fp, 1)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "WeakMap.prototype.getOrInsertComputed callback is not a function")
    }
    t := runtime.Reserve(env, fp, 2, 4) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, 2, runtime.Arg(&*env, fp, 1))
    // 5. If present, return existing value without invoking callback.
    found := WeakFind(env, &t, 0, 1, WStrideMap)
    if !found.ok {
        return word.Exc
    }
    if found.found {
        if word.IsReference(found.val) {
            t.Store(mut *env.vs, 0, found.val)
            var h := runtime.HeapOf(mut *env.s)
            h.SatbLogValue(t.Load(&*env.vs, 0))
            return t.Load(&*env.vs, 0)
        }
        return found.val
    }
    // 6. Let value be ? Call(callback, undefined, « key »).
    val := runtime.Call(env, t.Load(&*env.vs, 2), word.Undefined, &[t.Load(&*env.vs, 1)])
    if word.IsSentinel(val) {
        return val
    }
    t.Store(mut *env.vs, 3, val)
    // 7-8. Re-lookup and overwrite because `callback` may have mutated the WeakMap while computing `value`.
    put := WeakPut(env, &t, 0, 1, 3, WStrideMap, true)
    if !put.ok {
        return word.Exc
    }
    // 9. Return value.
    return t.Load(&*env.vs, 3)
}

// ECMA-262 24.3.3.6 WeakMap.prototype.has (sec-weakmap.prototype.has)
/// `WeakMap.prototype.has(key)`.
export WeakMapProtoHas(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let M be the this value. 2. Perform ? RequireInternalSlot(M, [[WeakMapData]]).
    _ = RequireWeakReceiver(env, fp, cell.InstanceWeakMap, "Method WeakMap.prototype.has called on incompatible receiver") else {
        return word.Exc
    }
    t := runtime.Reserve(env, fp, 1, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 0))
    // 3-5. Return true iff key can be held weakly and is present.
    res := WeakFind(env, &t, 0, 1, WStrideMap)
    if !res.ok {
        return word.Exc
    }
    return word.BoxBool(res.found)
}

// ECMA-262 24.3.3.7 WeakMap.prototype.set (sec-weakmap.prototype.set)
/// `WeakMap.prototype.set(key, value)`.
export WeakMapProtoSet(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let M be the this value. 2. Perform ? RequireInternalSlot(M, [[WeakMapData]]).
    _ = RequireWeakReceiver(env, fp, cell.InstanceWeakMap, "Method WeakMap.prototype.set called on incompatible receiver") else {
        return word.Exc
    }
    // 3. If CanBeHeldWeakly(key) is false, throw a TypeError exception.
    if !CanBeHeldWeakly(&*env, runtime.Arg(&*env, fp, 0)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Invalid value used as weak map key")
    }
    t := runtime.Reserve(env, fp, 2, 3) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, 2, runtime.Arg(&*env, fp, 1))
    // 4-6. Update existing or append new entry; 7. Return M.
    put := WeakPut(env, &t, 0, 1, 2, WStrideMap, true)
    if !put.ok {
        return word.Exc
    }
    return t.Load(&*env.vs, 0)
}
