// Why: Implements the `Set` constructor, `Set[Symbol.species]`, core `%Set.prototype%` methods/getters, and `%SetIteratorPrototype%.next`.
// What: `SetConstructor`, `SetSpecies`, `SetProtoAdd`, `SetProtoClear`, `SetProtoDelete`, `SetProtoEntries`, `SetProtoForEach`, `SetProtoHas`, `SetProtoSize`, `SetProtoValues`, `SetIteratorNext`.
// How: Shares ordered-table storage and iterator stepping with `Map`, supports ES2025 `values`/`keys` sharing, and roots temporary values across callback invocations and allocations.

import oct_heap.word
import oct_object.cell
import oct_object.realm
import runtime

/// Temps for `SetConstructor`: 0 set, 1 adder, 2 iterable, 3 item, 4 scratch, 5 scratch2, 6 scratch3.
const SCSet: u64 = 0
const SCAdder: u64 = 1
const SCIter: u64 = 2
const SCItem: u64 = 3
const SCScratch: u64 = 4
const SCScratch2: u64 = 5
const SCScratch3: u64 = 6

/// Populates set `t[SCSet]` using `t[SCAdder]` from iterable `t[SCIter]`, routing through `runtime.GetIterator` +
/// `IteratorClose` on abrupt completions when `%Symbol.iterator%` is wired (`env.names.iterator != 0`) (24.2.2.1 step 6-8).
AddSetEntriesFromIterable(env: mut runtime.Env, t: &runtime.Temps): word.Value {
    if env.names.iterator != 0 {
        gi := runtime.GetIterator(env, t, SCIter, SCIter, SCScratch, SCScratch2)
        if word.IsSentinel(gi) {
            return gi
        }
        var i: u64 = 0
        for {
            if Poll(env, i) == word.Term {
                return word.Term
            }
            step := runtime.IteratorStepValue(env, t, SCIter, SCScratch, SCItem, SCScratch2)
            if step == runtime.IterStep.Term {
                return word.Term
            }
            if step == runtime.IterStep.Throw {
                return word.Exc
            }
            if step == runtime.IterStep.Done {
                return t.Load(&*env.vs, SCSet)
            }
            res := runtime.Call(env, t.Load(&*env.vs, SCAdder), t.Load(&*env.vs, SCSet), &[t.Load(&*env.vs, SCItem)])
            if word.IsSentinel(res) {
                return runtime.IfAbruptCloseIterator(env, t, SCIter, SCScratch3, SCItem, res)
            }
            i = i +% 1
        }
    }
    match ClassifyIterable(env, t.Load(&*env.vs, SCIter)) {
        .Invalid {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Set constructor argument is not iterable")
        }
        .Array {
            var i: u64 = 0
            for {
                if Poll(env, i) == word.Term {
                    return word.Term
                }
                len := ArrayLengthOf(env, t, SCIter) else {
                    return word.Exc
                }
                if i >= len {
                    return t.Load(&*env.vs, SCSet)
                }
                elem := ArrayGetIndex(env, t, SCIter, i)
                if word.IsSentinel(elem) {
                    return elem
                }
                t.Store(mut *env.vs, SCItem, elem)
                res := runtime.Call(env, t.Load(&*env.vs, SCAdder), t.Load(&*env.vs, SCSet), &[t.Load(&*env.vs, SCItem)])
                if word.IsSentinel(res) {
                    return res
                }
                i = i +% 1
            }
        }
        .Map {
            var cur := TableCursor(hint_idx: 0, compact_gen: 0, last_seq: 0)
            var i: u64 = 0
            for {
                if Poll(env, i) == word.Term {
                    return word.Term
                }
                src_idx := word.RefIndex(t.Load(&*env.vs, SCIter))
                entry_idx := TableNextLive(&*env, src_idx, StrideMap, mut cur) else {
                    return t.Load(&*env.vs, SCSet)
                }
                tbl := ViewTable(&*env, TableRefOf(&*env, src_idx), StrideMap)
                t.Store(mut *env.vs, SCScratch, EntryKey(&*env, &tbl, entry_idx))
                t.Store(mut *env.vs, SCScratch2, EntryVal(&*env, &tbl, entry_idx))
                if !runtime.NewListIn(env, t, SCItem) {
                    return word.Exc
                }
                if !runtime.SetItemIn(env, t, SCItem, 0, t.Load(&*env.vs, SCScratch)) || !runtime.SetItemIn(env, t, SCItem, 1, t.Load(&*env.vs, SCScratch2)) {
                    return word.Exc
                }
                res := runtime.Call(env, t.Load(&*env.vs, SCAdder), t.Load(&*env.vs, SCSet), &[t.Load(&*env.vs, SCItem)])
                if word.IsSentinel(res) {
                    return res
                }
                i = i +% 1
            }
        }
        .Set {
            var cur := TableCursor(hint_idx: 0, compact_gen: 0, last_seq: 0)
            var i: u64 = 0
            for {
                if Poll(env, i) == word.Term {
                    return word.Term
                }
                src_idx := word.RefIndex(t.Load(&*env.vs, SCIter))
                entry_idx := TableNextLive(&*env, src_idx, StrideSet, mut cur) else {
                    return t.Load(&*env.vs, SCSet)
                }
                tbl := ViewTable(&*env, TableRefOf(&*env, src_idx), StrideSet)
                t.Store(mut *env.vs, SCItem, EntryKey(&*env, &tbl, entry_idx))
                res := runtime.Call(env, t.Load(&*env.vs, SCAdder), t.Load(&*env.vs, SCSet), &[t.Load(&*env.vs, SCItem)])
                if word.IsSentinel(res) {
                    return res
                }
                i = i +% 1
            }
        }
        .String {
            var pos: u64 = 0
            var i: u64 = 0
            for {
                if Poll(env, i) == word.Term {
                    return word.Term
                }
                step := NextStringCodePoint(env, t, SCIter, SCScratch, SCItem, mut pos)
                if step == IterStep.Error {
                    return word.Exc
                }
                if step == IterStep.Done {
                    return t.Load(&*env.vs, SCSet)
                }
                res := runtime.Call(env, t.Load(&*env.vs, SCAdder), t.Load(&*env.vs, SCSet), &[t.Load(&*env.vs, SCItem)])
                if word.IsSentinel(res) {
                    return res
                }
                i = i +% 1
            }
        }
        .IteratorObj {
            next_fn := GetNamedProp(env, t, SCIter, "next")
            if word.IsSentinel(next_fn) {
                return next_fn
            }
            t.Store(mut *env.vs, SCScratch, next_fn)
            if !runtime.IsCallable(env, t.Load(&*env.vs, SCScratch)) {
                return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Iterator .next is not a function")
            }
            var i: u64 = 0
            for {
                if Poll(env, i) == word.Term {
                    return word.Term
                }
                step := IteratorStepValue(env, t, SCIter, SCScratch, SCItem, SCScratch2)
                if step == IterStep.Error {
                    return word.Exc
                }
                if step == IterStep.Done {
                    return t.Load(&*env.vs, SCSet)
                }
                res := runtime.Call(env, t.Load(&*env.vs, SCAdder), t.Load(&*env.vs, SCSet), &[t.Load(&*env.vs, SCItem)])
                if res == word.Term {
                    return word.Term
                }
                if res == word.Exc {
                    return IteratorClose(env, t, SCIter, SCScratch3, SCItem, true, false)
                }
                i = i +% 1
            }
        }
    }
}

// ECMA-262 24.2.2.1 Set (sec-set-iterable)
/// `new Set([iterable])`.
export SetConstructor(env: mut runtime.Env, fp: u64): word.Value {
    if word.IsUndefined(runtime.NewTargetArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Constructor Set requires 'new'")
    }
    t := runtime.Reserve(env, fp, 1, 7) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    proto := runtime.IntrinsicConstructorPrototype(env, runtime.NewTargetArg(&*env, fp), realm.IntrinsicId.Set, realm.IntrinsicId.SetProto)
    if word.IsSentinel(proto) {
        return proto
    }
    t.Store(mut *env.vs, SCScratch, proto)
    if !NewCollectionCell(env, &t, SCSet, SCScratch, cell.InstanceSet, realm.IntrinsicId.SetProto) {
        return word.Exc
    }
    iterable := runtime.Arg(&*env, fp, 0)
    if word.IsUndefinedOrNull(iterable) {
        return t.Load(&*env.vs, SCSet)
    }
    t.Store(mut *env.vs, SCIter, iterable)
    adder := GetNamedProp(env, &t, SCSet, "add")
    if word.IsSentinel(adder) {
        return adder
    }
    t.Store(mut *env.vs, SCAdder, adder)
    if !runtime.IsCallable(env, t.Load(&*env.vs, SCAdder)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Set.prototype.add is not callable")
    }
    return AddSetEntriesFromIterable(env, &t)
}

// ECMA-262 24.2.3.2 get Set [ %Symbol.species% ] (sec-get-set-%symbol.species%)
/// `get Set[Symbol.species]`.
export SetSpecies(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.ThisArg(&*env, fp)
}

// ECMA-262 24.2.4.1 Set.prototype.add (sec-set.prototype.add)
/// `Set.prototype.add(value)`.
export SetProtoAdd(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireSet(env, fp) else {
        return word.Exc
    }
    t := runtime.Reserve(env, fp, 1, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, CanonicalizeKeyedCollectionKey(runtime.Arg(&*env, fp, 0)))
    put := CollectionPut(env, &t, 0, 1, 1, StrideSet, true)
    if !put.ok {
        return word.Exc
    }
    return t.Load(&*env.vs, 0)
}

// ECMA-262 24.2.4.2 Set.prototype.clear (sec-set.prototype.clear)
/// `Set.prototype.clear()`.
export SetProtoClear(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireSet(env, fp) else {
        return word.Exc
    }
    if !CollectionClear(env, fp, StrideSet) {
        return word.Exc
    }
    return word.Undefined
}

// ECMA-262 24.2.4.4 Set.prototype.delete (sec-set.prototype.delete)
/// `Set.prototype.delete(value)`.
export SetProtoDelete(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireSet(env, fp) else {
        return word.Exc
    }
    t := runtime.Reserve(env, fp, 1, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 0))
    deleted := CollectionDelete(env, &t, 0, 1, StrideSet) else {
        return word.Exc
    }
    return word.BoxBool(deleted)
}

// ECMA-262 24.2.4.6 Set.prototype.entries (sec-set.prototype.entries)
/// `Set.prototype.entries()`.
export SetProtoEntries(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireSet(env, fp) else {
        return word.Exc
    }
    t := runtime.Reserve(env, fp, 0, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    return CreateCollectionIterator(env, &t, 0, 1, cell.InstanceSet, realm.IntrinsicId.SetIteratorProto, IterKindEntries)
}

// ECMA-262 24.2.4.7 Set.prototype.forEach (sec-set.prototype.foreach)
/// `Set.prototype.forEach(callbackfn[, thisArg])`.
export SetProtoForEach(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireSet(env, fp) else {
        return word.Exc
    }
    if !runtime.IsCallable(env, runtime.Arg(&*env, fp, 0)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Set.prototype.forEach callback is not a function")
    }
    t := runtime.Reserve(env, fp, 2, 4) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, 2, runtime.Arg(&*env, fp, 1))
    var cur := TableCursor(hint_idx: 0, compact_gen: 0, last_seq: 0)
    var poll_i: u64 = 0
    for {
        if Poll(env, poll_i) == word.Term {
            return word.Term
        }
        col_idx := word.RefIndex(t.Load(&*env.vs, 0))
        entry_idx := TableNextLive(&*env, col_idx, StrideSet, mut cur) else {
            return word.Undefined
        }
        tbl := ViewTable(&*env, TableRefOf(&*env, col_idx), StrideSet)
        t.Store(mut *env.vs, 3, EntryKey(&*env, &tbl, entry_idx))
        res := runtime.Call(env, t.Load(&*env.vs, 1), t.Load(&*env.vs, 2), &[t.Load(&*env.vs, 3), t.Load(&*env.vs, 3), t.Load(&*env.vs, 0)])
        if word.IsSentinel(res) {
            return res
        }
        poll_i = poll_i +% 1
    }
}

// ECMA-262 24.2.4.8 Set.prototype.has (sec-set.prototype.has)
/// `Set.prototype.has(value)`.
export SetProtoHas(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireSet(env, fp) else {
        return word.Exc
    }
    t := runtime.Reserve(env, fp, 1, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 0))
    res := CollectionFind(env, &t, 0, 1, StrideSet)
    if !res.ok {
        return word.Exc
    }
    return word.BoxBool(res.found)
}

// ECMA-262 24.2.4.14 get Set.prototype.size (sec-get-set.prototype.size)
/// `get Set.prototype.size`.
export SetProtoSize(env: mut runtime.Env, fp: u64): word.Value {
    col_idx := RequireSet(env, fp) else {
        return word.Exc
    }
    n := CollectionSize(&*env, col_idx, StrideSet)
    if n <= 0x7FFF_FFFF {
        return word.BoxInt32(Cast[i32](n))
    }
    return word.Box(Cast[f64](n))
}

// ECMA-262 24.2.4.17 Set.prototype.values (sec-set.prototype.values)
/// `Set.prototype.values()` (also shared as `Set.prototype.keys`, 24.2.4.13).
export SetProtoValues(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireSet(env, fp) else {
        return word.Exc
    }
    t := runtime.Reserve(env, fp, 0, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    return CreateCollectionIterator(env, &t, 0, 1, cell.InstanceSet, realm.IntrinsicId.SetIteratorProto, IterKindValues)
}

// ECMA-262 24.2.6.2.1 %SetIteratorPrototype%.next (sec-%setiteratorprototype%.next)
/// `%SetIteratorPrototype%.next()`.
export SetIteratorNext(env: mut runtime.Env, fp: u64): word.Value {
    return CollectionIteratorNext(env, fp, false)
}
