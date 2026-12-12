// Why: Implements the `WeakSet` constructor and `%WeakSet.prototype%` methods (`add`, `delete`, `has`).
// What: `WeakSetConstructor`, `WeakSetProtoAdd`, `WeakSetProtoDelete`, `WeakSetProtoHas`.
// How: Enforces `CanBeHeldWeakly` key validation, inserts initial iterable entries via `GetIterator`/`IteratorClose`, and shares `weak.mk`'s `LayoutAnyStore` hash table.

import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.realm
import runtime

/// Temps for `WeakSetConstructor` (matches `AddSetEntriesFromIterable` layout 0..6):
/// 0 set, 1 adder, 2 iterable, 3 item, 4 scratch, 5 scratch2, 6 scratch3.
const WSCSet: u64 = 0
const WSCAdder: u64 = 1
const WSCIter: u64 = 2
const WSCScratch: u64 = 4

// ECMA-262 24.4.1.1 WeakSet (sec-weakset-iterable)
/// `new WeakSet([iterable])`.
export WeakSetConstructor(env: mut runtime.Env, fp: u64): word.Value {
    // 1. If NewTarget is undefined, throw a TypeError exception.
    if word.IsUndefined(runtime.NewTargetArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Constructor WeakSet requires 'new'")
    }
    t := runtime.Reserve(env, fp, 1, 7) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    // 2. Let set be ? OrdinaryCreateFromConstructor(NewTarget, "%WeakSet.prototype%", « [[WeakSetData]] »).
    proto := runtime.IntrinsicConstructorPrototype(env, runtime.NewTargetArg(&*env, fp), realm.IntrinsicId.WeakSet, realm.IntrinsicId.WeakSetProto)
    if word.IsSentinel(proto) {
        return proto
    }
    t.Store(mut *env.vs, WSCScratch, proto)
    if !NewWeakCell(env, &t, WSCSet, WSCScratch, cell.InstanceWeakSet, 1, elements.KindPackedAny, realm.IntrinsicId.WeakSetProto) {
        return word.Exc
    }
    // 4. If iterable is either undefined or null, return set.
    iterable := runtime.Arg(&*env, fp, 0)
    if word.IsUndefinedOrNull(iterable) {
        return t.Load(&*env.vs, WSCSet)
    }
    t.Store(mut *env.vs, WSCIter, iterable)
    // 5. Let adder be ? Get(set, "add").
    adder := GetNamedProp(env, &t, WSCSet, "add")
    if word.IsSentinel(adder) {
        return adder
    }
    t.Store(mut *env.vs, WSCAdder, adder)
    // 6. If IsCallable(adder) is false, throw a TypeError exception.
    if !runtime.IsCallable(env, t.Load(&*env.vs, WSCAdder)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "WeakSet.prototype.add is not callable")
    }
    // 7-9. Populate via iterable using `adder`.
    return AddSetEntriesFromIterable(env, &t)
}

// ECMA-262 24.4.3.1 WeakSet.prototype.add (sec-weakset.prototype.add)
/// `WeakSet.prototype.add(value)`.
export WeakSetProtoAdd(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let S be the this value. 2. Perform ? RequireInternalSlot(S, [[WeakSetData]]).
    _ = RequireWeakReceiver(env, fp, cell.InstanceWeakSet, "Method WeakSet.prototype.add called on incompatible receiver") else {
        return word.Exc
    }
    // 3. If CanBeHeldWeakly(value) is false, throw a TypeError exception.
    if !CanBeHeldWeakly(&*env, runtime.Arg(&*env, fp, 0)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Invalid value used in weak set")
    }
    t := runtime.Reserve(env, fp, 1, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 0))
    // 4-6. Insert value if absent; 7. Return S.
    put := WeakPut(env, &t, 0, 1, 1, WStrideSet, true)
    if !put.ok {
        return word.Exc
    }
    return t.Load(&*env.vs, 0)
}

// ECMA-262 24.4.3.3 WeakSet.prototype.delete (sec-weakset.prototype.delete)
/// `WeakSet.prototype.delete(value)`.
export WeakSetProtoDelete(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let S be the this value. 2. Perform ? RequireInternalSlot(S, [[WeakSetData]]).
    _ = RequireWeakReceiver(env, fp, cell.InstanceWeakSet, "Method WeakSet.prototype.delete called on incompatible receiver") else {
        return word.Exc
    }
    t := runtime.Reserve(env, fp, 1, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 0))
    // 3-6. Return false if !CanBeHeldWeakly(value), else delete matching entry.
    deleted := WeakDelete(env, &t, 0, 1, WStrideSet) else {
        return word.Exc
    }
    return word.BoxBool(deleted)
}

// ECMA-262 24.4.3.4 WeakSet.prototype.has (sec-weakset.prototype.has)
/// `WeakSet.prototype.has(value)`.
export WeakSetProtoHas(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let S be the this value. 2. Perform ? RequireInternalSlot(S, [[WeakSetData]]).
    _ = RequireWeakReceiver(env, fp, cell.InstanceWeakSet, "Method WeakSet.prototype.has called on incompatible receiver") else {
        return word.Exc
    }
    t := runtime.Reserve(env, fp, 1, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 0))
    // 3-5. Return true iff value can be held weakly and is present.
    res := WeakFind(env, &t, 0, 1, WStrideSet)
    if !res.ok {
        return word.Exc
    }
    return word.BoxBool(res.found)
}
