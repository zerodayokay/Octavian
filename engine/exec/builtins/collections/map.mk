// Why: Implements the `Map` constructor, `Map.groupBy`, `Map[Symbol.species]`, `%Map.prototype%` methods/getters, and `%MapIteratorPrototype%.next`.
// What: `MapConstructor`, `MapGroupBy`, `MapSpecies`, `MapProtoClear`, `MapProtoDelete`, `MapProtoEntries`, `MapProtoForEach`, `MapProtoGet`, `MapProtoGetOrInsert`, `MapProtoGetOrInsertComputed`, `MapProtoHas`, `MapProtoKeys`, `MapProtoSet`, `MapProtoSize`, `MapProtoValues`, `MapIteratorNext`.
// How: Routes iterable population through `runtime.GetIterator` + `IteratorClose` when `@@iterator` is wired, keeps all receivers, keys, callbacks, and iterators rooted in `runtime.Temps`, and polls interrupts during loops.

import oct_heap.word
import oct_object.cell
import oct_object.realm
import runtime

/// Temps for `MapConstructor`: 0 map, 1 adder, 2 iterable/iterator, 3 item, 4 key, 5 val, 6 next/scratch, 7 scratch2, 8 ret.
const MCMap: u64 = 0
const MCAdder: u64 = 1
const MCIter: u64 = 2
const MCItem: u64 = 3
const MCKey: u64 = 4
const MCVal: u64 = 5
const MCScratch: u64 = 6
const MCScratch2: u64 = 7
const MCRet: u64 = 8

/// Temps for `MapGroupBy`: 0 map, 1 items/iterator, 2 callback, 3 item, 4 key, 5 group array, 6 next/scratch, 7 scratch2, 8 ret.
const MGMap: u64 = 0
const MGItems: u64 = 1
const MGCb: u64 = 2
const MGItem: u64 = 3
const MGKey: u64 = 4
const MGGroup: u64 = 5
const MGScratch: u64 = 6
const MGScratch2: u64 = 7
const MGRet: u64 = 8

/// Resolves prototype for `NewTarget` against `default_ctor` (ECMA-262 10.1.14 GetPrototypeFromConstructor).
GetProtoFromConstructor(env: mut runtime.Env, new_target: word.Value, default_ctor: realm.IntrinsicId): word.Value {
    if new_target == env.realm.GetIntrinsic(default_ctor) {
        return word.Undefined
    }
    return runtime.GenericGetNamed(env, new_target, env.names.prototype)
}

/// Pushes `[t[MCKey], t[MCVal]]` into `t[MCMap]` via `t[MCAdder]` (24.1.1.2 step 8.e-j).
AddMapPair(env: mut runtime.Env, t: &runtime.Temps): word.Value {
    item := t.Load(&*env.vs, MCItem)
    if !word.IsObject(item) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Iterator value is not an entry object")
    }
    k := runtime.GenericGetKeyed(env, t.Load(&*env.vs, MCItem), word.BoxInt32(0))
    if word.IsSentinel(k) {
        return k
    }
    t.Store(mut *env.vs, MCKey, k)
    v := runtime.GenericGetKeyed(env, t.Load(&*env.vs, MCItem), word.BoxInt32(1))
    if word.IsSentinel(v) {
        return v
    }
    t.Store(mut *env.vs, MCVal, v)
    return runtime.Call(env, t.Load(&*env.vs, MCAdder), t.Load(&*env.vs, MCMap), [t.Load(&*env.vs, MCKey), t.Load(&*env.vs, MCVal)][..])
}

// ECMA-262 24.1.1.2 AddEntriesFromIterable (sec-add-entries-from-iterable)
/// Populates map `t[MCMap]` using `t[MCAdder]` from iterable `t[MCIter]`, routing through `runtime.GetIterator` +
/// `IteratorClose` on abrupt completions when `%Symbol.iterator%` is wired (`env.names.iterator != 0`).
AddEntriesFromIterable(env: mut runtime.Env, t: &runtime.Temps): word.Value {
    if env.names.iterator != 0 {
        gi := runtime.GetIterator(env, t, MCIter, MCIter, MCScratch, MCScratch2)
        if word.IsSentinel(gi) {
            return gi
        }
        var i: u64 = 0
        for {
            if Poll(env, i) == word.Term {
                return word.Term
            }
            step := runtime.IteratorStepValue(env, t, MCIter, MCScratch, MCItem, MCScratch2)
            if step == runtime.IterStep.Term {
                return word.Term
            }
            if step == runtime.IterStep.Throw {
                return word.Exc
            }
            if step == runtime.IterStep.Done {
                return t.Load(&*env.vs, MCMap)
            }
            res := AddMapPair(env, t)
            if word.IsSentinel(res) {
                return runtime.IfAbruptCloseIterator(env, t, MCIter, MCScratch2, MCRet, res)
            }
            i = i +% 1
        }
    }
    match ClassifyIterable(env, t.Load(&*env.vs, MCIter)) {
        BuiltinIterableKind.Invalid {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Map constructor argument is not iterable")
        }
        BuiltinIterableKind.Array {
            var i: u64 = 0
            for {
                if Poll(env, i) == word.Term {
                    return word.Term
                }
                len := ArrayLengthOf(env, t, MCIter) else {
                    return word.Exc
                }
                if i >= len {
                    return t.Load(&*env.vs, MCMap)
                }
                elem := ArrayGetIndex(env, t, MCIter, i)
                if word.IsSentinel(elem) {
                    return elem
                }
                t.Store(mut *env.vs, MCItem, elem)
                res := AddMapPair(env, t)
                if word.IsSentinel(res) {
                    return res
                }
                i = i +% 1
            }
        }
        BuiltinIterableKind.Map {
            var cur := TableCursor(hint_idx: 0, compact_gen: 0, last_seq: 0)
            var i: u64 = 0
            for {
                if Poll(env, i) == word.Term {
                    return word.Term
                }
                src_idx := word.RefIndex(t.Load(&*env.vs, MCIter))
                entry_idx := TableNextLive(&*env, src_idx, StrideMap, mut cur) else {
                    return t.Load(&*env.vs, MCMap)
                }
                tbl := ViewTable(&*env, TableRefOf(&*env, src_idx), StrideMap)
                t.Store(mut *env.vs, MCKey, EntryKey(&*env, &tbl, entry_idx))
                t.Store(mut *env.vs, MCVal, EntryVal(&*env, &tbl, entry_idx))
                res := runtime.Call(env, t.Load(&*env.vs, MCAdder), t.Load(&*env.vs, MCMap), [t.Load(&*env.vs, MCKey), t.Load(&*env.vs, MCVal)][..])
                if word.IsSentinel(res) {
                    return res
                }
                i = i +% 1
            }
        }
        BuiltinIterableKind.Set {
            var cur := TableCursor(hint_idx: 0, compact_gen: 0, last_seq: 0)
            var i: u64 = 0
            for {
                if Poll(env, i) == word.Term {
                    return word.Term
                }
                src_idx := word.RefIndex(t.Load(&*env.vs, MCIter))
                entry_idx := TableNextLive(&*env, src_idx, StrideSet, mut cur) else {
                    return t.Load(&*env.vs, MCMap)
                }
                tbl := ViewTable(&*env, TableRefOf(&*env, src_idx), StrideSet)
                t.Store(mut *env.vs, MCItem, EntryKey(&*env, &tbl, entry_idx))
                res := AddMapPair(env, t)
                if word.IsSentinel(res) {
                    return res
                }
                i = i +% 1
            }
        }
        BuiltinIterableKind.String {
            var pos: u64 = 0
            var i: u64 = 0
            for {
                if Poll(env, i) == word.Term {
                    return word.Term
                }
                step := NextStringCodePoint(env, t, MCIter, MCScratch, MCItem, mut pos)
                if step == IterStep.Error {
                    return word.Exc
                }
                if step == IterStep.Done {
                    return t.Load(&*env.vs, MCMap)
                }
                res := AddMapPair(env, t)
                if word.IsSentinel(res) {
                    return res
                }
                i = i +% 1
            }
        }
        BuiltinIterableKind.IteratorObj {
            next_fn := GetNamedProp(env, t, MCIter, "next")
            if word.IsSentinel(next_fn) {
                return next_fn
            }
            t.Store(mut *env.vs, MCScratch, next_fn)
            if !runtime.IsCallable(env, t.Load(&*env.vs, MCScratch)) {
                return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Iterator .next is not a function")
            }
            var i: u64 = 0
            for {
                if Poll(env, i) == word.Term {
                    return word.Term
                }
                step := IteratorStepValue(env, t, MCIter, MCScratch, MCItem, MCScratch2)
                if step == IterStep.Error {
                    return word.Exc
                }
                if step == IterStep.Done {
                    return t.Load(&*env.vs, MCMap)
                }
                res := AddMapPair(env, t)
                if res == word.Term {
                    return word.Term
                }
                if res == word.Exc {
                    return IteratorClose(env, t, MCIter, MCScratch2, MCItem, true, false)
                }
                i = i +% 1
            }
        }
    }
}

// ECMA-262 24.1.1.1 Map (sec-map-iterable)
/// `new Map([iterable])`.
export MapConstructor(env: mut runtime.Env, fp: u64): word.Value {
    if word.IsUndefined(runtime.NewTargetArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Constructor Map requires 'new'")
    }
    t := runtime.Reserve(env, fp, 1, 9) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    proto := GetProtoFromConstructor(env, runtime.NewTargetArg(&*env, fp), realm.IntrinsicId.Map)
    if word.IsSentinel(proto) {
        return proto
    }
    t.Store(mut *env.vs, MCScratch, proto)
    if !NewCollectionCell(env, &t, MCMap, MCScratch, cell.InstanceMap, realm.IntrinsicId.MapProto) {
        return word.Exc
    }
    iterable := runtime.Arg(&*env, fp, 0)
    if word.IsUndefinedOrNull(iterable) {
        return t.Load(&*env.vs, MCMap)
    }
    t.Store(mut *env.vs, MCIter, iterable)
    adder := GetNamedProp(env, &t, MCMap, "set")
    if word.IsSentinel(adder) {
        return adder
    }
    t.Store(mut *env.vs, MCAdder, adder)
    if !runtime.IsCallable(env, t.Load(&*env.vs, MCAdder)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Map.prototype.set is not callable")
    }
    return AddEntriesFromIterable(env, &t)
}

/// Inserts `t[MGItem]` into `t[MGMap]` under key `t[MGKey]` (canonicalizing `-0` to `+0`).
GroupByAppend(env: mut runtime.Env, t: &runtime.Temps): bool {
    canon := CanonicalizeKeyedCollectionKey(t.Load(&*env.vs, MGKey))
    t.Store(mut *env.vs, MGKey, canon)
    found := CollectionFind(env, t, MGMap, MGKey, StrideMap)
    if !found.ok {
        return false
    }
    if !found.found {
        if !runtime.NewListIn(env, t, MGGroup) {
            return false
        }
        if !runtime.SetItemIn(env, t, MGGroup, 0, t.Load(&*env.vs, MGItem)) {
            return false
        }
        put := CollectionPut(env, t, MGMap, MGKey, MGGroup, StrideMap, true)
        return put.ok
    }
    t.Store(mut *env.vs, MGGroup, found.val)
    glen := ArrayLengthOf(env, t, MGGroup) else {
        return false
    }
    if glen >= 0xFFFF_FFFF {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Group array exceeds maximum length")
        return false
    }
    return runtime.SetItemIn(env, t, MGGroup, Trunc[u32](glen), t.Load(&*env.vs, MGItem))
}

/// Boxes non-negative loop index `k` as a JS number.
GroupIndexWord(k: u64): word.Value {
    if k <= 0x7FFF_FFFF {
        return word.BoxInt32(Cast[i32](k))
    }
    return word.Box(Cast[f64](k))
}

// ECMA-262 24.1.2.1 Map.groupBy (sec-map.groupby)
/// `Map.groupBy(items, callbackfn)`.
export MapGroupBy(env: mut runtime.Env, fp: u64): word.Value {
    if word.IsUndefinedOrNull(runtime.Arg(&*env, fp, 0)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Map.groupBy requires non-null iterable")
    }
    if !runtime.IsCallable(env, runtime.Arg(&*env, fp, 1)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Map.groupBy callback is not a function")
    }
    t := runtime.Reserve(env, fp, 2, 9) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, MGItems, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, MGCb, runtime.Arg(&*env, fp, 1))
    if env.names.iterator != 0 {
        gi := runtime.GetIterator(env, &t, MGItems, MGItems, MGScratch, MGScratch2)
        if word.IsSentinel(gi) {
            return gi
        }
        t.Store(mut *env.vs, MGScratch2, word.Undefined)
        if !NewCollectionCell(env, &t, MGMap, MGScratch2, cell.InstanceMap, realm.IntrinsicId.MapProto) {
            return word.Exc
        }
        var i: u64 = 0
        for {
            if Poll(env, i) == word.Term {
                return word.Term
            }
            if i >= 0x1F_FFFF_FFFF_FFFF {
                _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Map.groupBy exceeded maximum safe integer")
                return runtime.IfAbruptCloseIterator(env, &t, MGItems, MGScratch2, MGRet, word.Exc)
            }
            step := runtime.IteratorStepValue(env, &t, MGItems, MGScratch, MGItem, MGScratch2)
            if step == runtime.IterStep.Term {
                return word.Term
            }
            if step == runtime.IterStep.Throw {
                return word.Exc
            }
            if step == runtime.IterStep.Done {
                return t.Load(&*env.vs, MGMap)
            }
            k := runtime.Call(env, t.Load(&*env.vs, MGCb), word.Undefined, [t.Load(&*env.vs, MGItem), GroupIndexWord(i)][..])
            if word.IsSentinel(k) {
                return runtime.IfAbruptCloseIterator(env, &t, MGItems, MGScratch2, MGRet, k)
            }
            t.Store(mut *env.vs, MGKey, k)
            if !GroupByAppend(env, &t) {
                sent := if runtime.TermPending(&*env) { word.Term } else { word.Exc }
                return runtime.IfAbruptCloseIterator(env, &t, MGItems, MGScratch2, MGRet, sent)
            }
            i = i +% 1
        }
    }
    t.Store(mut *env.vs, MGScratch, word.Undefined)
    if !NewCollectionCell(env, &t, MGMap, MGScratch, cell.InstanceMap, realm.IntrinsicId.MapProto) {
        return word.Exc
    }
    match ClassifyIterable(env, t.Load(&*env.vs, MGItems)) {
        BuiltinIterableKind.Invalid {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Map.groupBy items argument is not iterable")
        }
        BuiltinIterableKind.Array {
            var i: u64 = 0
            for {
                if Poll(env, i) == word.Term {
                    return word.Term
                }
                len := ArrayLengthOf(env, &t, MGItems) else {
                    return word.Exc
                }
                if i >= len {
                    return t.Load(&*env.vs, MGMap)
                }
                elem := ArrayGetIndex(env, &t, MGItems, i)
                if word.IsSentinel(elem) {
                    return elem
                }
                t.Store(mut *env.vs, MGItem, elem)
                k := runtime.Call(env, t.Load(&*env.vs, MGCb), word.Undefined, [t.Load(&*env.vs, MGItem), GroupIndexWord(i)][..])
                if word.IsSentinel(k) {
                    return k
                }
                t.Store(mut *env.vs, MGKey, k)
                if !GroupByAppend(env, &t) {
                    return word.Exc
                }
                i = i +% 1
            }
        }
        BuiltinIterableKind.Map {
            var cur := TableCursor(hint_idx: 0, compact_gen: 0, last_seq: 0)
            var i: u64 = 0
            for {
                if Poll(env, i) == word.Term {
                    return word.Term
                }
                src_idx := word.RefIndex(t.Load(&*env.vs, MGItems))
                entry_idx := TableNextLive(&*env, src_idx, StrideMap, mut cur) else {
                    return t.Load(&*env.vs, MGMap)
                }
                tbl := ViewTable(&*env, TableRefOf(&*env, src_idx), StrideMap)
                t.Store(mut *env.vs, MGKey, EntryKey(&*env, &tbl, entry_idx))
                t.Store(mut *env.vs, MGScratch, EntryVal(&*env, &tbl, entry_idx))
                if !runtime.NewListIn(env, &t, MGItem) {
                    return word.Exc
                }
                if !runtime.SetItemIn(env, &t, MGItem, 0, t.Load(&*env.vs, MGKey)) || !runtime.SetItemIn(env, &t, MGItem, 1, t.Load(&*env.vs, MGScratch)) {
                    return word.Exc
                }
                k := runtime.Call(env, t.Load(&*env.vs, MGCb), word.Undefined, [t.Load(&*env.vs, MGItem), GroupIndexWord(i)][..])
                if word.IsSentinel(k) {
                    return k
                }
                t.Store(mut *env.vs, MGKey, k)
                if !GroupByAppend(env, &t) {
                    return word.Exc
                }
                i = i +% 1
            }
        }
        BuiltinIterableKind.Set {
            var cur := TableCursor(hint_idx: 0, compact_gen: 0, last_seq: 0)
            var i: u64 = 0
            for {
                if Poll(env, i) == word.Term {
                    return word.Term
                }
                src_idx := word.RefIndex(t.Load(&*env.vs, MGItems))
                entry_idx := TableNextLive(&*env, src_idx, StrideSet, mut cur) else {
                    return t.Load(&*env.vs, MGMap)
                }
                tbl := ViewTable(&*env, TableRefOf(&*env, src_idx), StrideSet)
                t.Store(mut *env.vs, MGItem, EntryKey(&*env, &tbl, entry_idx))
                k := runtime.Call(env, t.Load(&*env.vs, MGCb), word.Undefined, [t.Load(&*env.vs, MGItem), GroupIndexWord(i)][..])
                if word.IsSentinel(k) {
                    return k
                }
                t.Store(mut *env.vs, MGKey, k)
                if !GroupByAppend(env, &t) {
                    return word.Exc
                }
                i = i +% 1
            }
        }
        BuiltinIterableKind.String {
            var pos: u64 = 0
            var i: u64 = 0
            for {
                if Poll(env, i) == word.Term {
                    return word.Term
                }
                step := NextStringCodePoint(env, &t, MGItems, MGScratch, MGItem, mut pos)
                if step == IterStep.Error {
                    return word.Exc
                }
                if step == IterStep.Done {
                    return t.Load(&*env.vs, MGMap)
                }
                k := runtime.Call(env, t.Load(&*env.vs, MGCb), word.Undefined, [t.Load(&*env.vs, MGItem), GroupIndexWord(i)][..])
                if word.IsSentinel(k) {
                    return k
                }
                t.Store(mut *env.vs, MGKey, k)
                if !GroupByAppend(env, &t) {
                    return word.Exc
                }
                i = i +% 1
            }
        }
        BuiltinIterableKind.IteratorObj {
            next_fn := GetNamedProp(env, &t, MGItems, "next")
            if word.IsSentinel(next_fn) {
                return next_fn
            }
            t.Store(mut *env.vs, MGScratch, next_fn)
            if !runtime.IsCallable(env, t.Load(&*env.vs, MGScratch)) {
                return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Iterator .next is not a function")
            }
            var i: u64 = 0
            for {
                if Poll(env, i) == word.Term {
                    return word.Term
                }
                step := IteratorStepValue(env, &t, MGItems, MGScratch, MGItem, MGScratch2)
                if step == IterStep.Error {
                    return word.Exc
                }
                if step == IterStep.Done {
                    return t.Load(&*env.vs, MGMap)
                }
                k := runtime.Call(env, t.Load(&*env.vs, MGCb), word.Undefined, [t.Load(&*env.vs, MGItem), GroupIndexWord(i)][..])
                if k == word.Term {
                    return word.Term
                }
                if k == word.Exc {
                    return IteratorClose(env, &t, MGItems, MGScratch2, MGItem, true, false)
                }
                t.Store(mut *env.vs, MGKey, k)
                if !GroupByAppend(env, &t) {
                    return IteratorClose(env, &t, MGItems, MGScratch2, MGItem, true, false)
                }
                i = i +% 1
            }
        }
    }
}

// ECMA-262 24.1.2.3 get Map [ %Symbol.species% ] (sec-get-map-%symbol.species%)
/// `get Map[Symbol.species]`.
export MapSpecies(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.ThisArg(&*env, fp)
}

// ECMA-262 24.1.3.1 Map.prototype.clear (sec-map.prototype.clear)
/// `Map.prototype.clear()`.
export MapProtoClear(env: mut runtime.Env, fp: u64): word.Value {
    col_idx := RequireMap(env, fp) else {
        return word.Exc
    }
    if !CollectionClear(env, col_idx, StrideMap) {
        return word.Exc
    }
    return word.Undefined
}

// ECMA-262 24.1.3.3 Map.prototype.delete (sec-map.prototype.delete)
/// `Map.prototype.delete(key)`.
export MapProtoDelete(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireMap(env, fp) else {
        return word.Exc
    }
    t := runtime.Reserve(env, fp, 1, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 0))
    deleted := CollectionDelete(env, &t, 0, 1, StrideMap) else {
        return word.Exc
    }
    return word.BoxBool(deleted)
}

// ECMA-262 24.1.3.4 Map.prototype.entries (sec-map.prototype.entries)
/// `Map.prototype.entries()`.
export MapProtoEntries(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireMap(env, fp) else {
        return word.Exc
    }
    t := runtime.Reserve(env, fp, 0, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    return CreateCollectionIterator(env, &t, 0, 1, cell.InstanceMap, realm.IntrinsicId.MapIteratorProto, IterKindEntries)
}

// ECMA-262 24.1.3.5 Map.prototype.forEach (sec-map.prototype.foreach)
/// `Map.prototype.forEach(callbackfn[, thisArg])`.
export MapProtoForEach(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireMap(env, fp) else {
        return word.Exc
    }
    if !runtime.IsCallable(env, runtime.Arg(&*env, fp, 0)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Map.prototype.forEach callback is not a function")
    }
    t := runtime.Reserve(env, fp, 2, 5) else {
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
        entry_idx := TableNextLive(&*env, col_idx, StrideMap, mut cur) else {
            return word.Undefined
        }
        tv := ViewTable(&*env, TableRefOf(&*env, col_idx), StrideMap)
        t.Store(mut *env.vs, 3, EntryKey(&*env, &tv, entry_idx))
        t.Store(mut *env.vs, 4, EntryVal(&*env, &tv, entry_idx))
        res := runtime.Call(env, t.Load(&*env.vs, 1), t.Load(&*env.vs, 2), [t.Load(&*env.vs, 4), t.Load(&*env.vs, 3), t.Load(&*env.vs, 0)][..])
        if word.IsSentinel(res) {
            return res
        }
        poll_i = poll_i +% 1
    }
}

// ECMA-262 24.1.3.6 Map.prototype.get (sec-map.prototype.get)
/// `Map.prototype.get(key)`.
export MapProtoGet(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireMap(env, fp) else {
        return word.Exc
    }
    t := runtime.Reserve(env, fp, 1, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 0))
    res := CollectionFind(env, &t, 0, 1, StrideMap)
    if !res.ok {
        return word.Exc
    }
    return if res.found { res.val } else { word.Undefined }
}

// ECMA-262 24.1.3.7 Map.prototype.getOrInsert (sec-map.prototype.getorinsert)
/// `Map.prototype.getOrInsert(key, defaultValue)`.
export MapProtoGetOrInsert(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireMap(env, fp) else {
        return word.Exc
    }
    t := runtime.Reserve(env, fp, 2, 3) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, CanonicalizeKeyedCollectionKey(runtime.Arg(&*env, fp, 0)))
    t.Store(mut *env.vs, 2, runtime.Arg(&*env, fp, 1))
    put := CollectionPut(env, &t, 0, 1, 2, StrideMap, false)
    if !put.ok {
        return word.Exc
    }
    return if put.inserted { t.Load(&*env.vs, 2) } else { put.existing }
}

// ECMA-262 24.1.3.8 Map.prototype.getOrInsertComputed (sec-map.prototype.getorinsertcomputed)
/// `Map.prototype.getOrInsertComputed(key, callbackfn)`.
export MapProtoGetOrInsertComputed(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireMap(env, fp) else {
        return word.Exc
    }
    if !runtime.IsCallable(env, runtime.Arg(&*env, fp, 1)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Map.prototype.getOrInsertComputed callback is not a function")
    }
    t := runtime.Reserve(env, fp, 2, 4) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, CanonicalizeKeyedCollectionKey(runtime.Arg(&*env, fp, 0)))
    t.Store(mut *env.vs, 2, runtime.Arg(&*env, fp, 1))
    found := CollectionFind(env, &t, 0, 1, StrideMap)
    if !found.ok {
        return word.Exc
    }
    if found.found {
        return found.val
    }
    val := runtime.Call(env, t.Load(&*env.vs, 2), word.Undefined, [t.Load(&*env.vs, 1)][..])
    if word.IsSentinel(val) {
        return val
    }
    t.Store(mut *env.vs, 3, val)
    // Re-lookup and overwrite because `callbackfn` may have mutated the Map while computing `val` (24.1.3.8 step 8).
    put := CollectionPut(env, &t, 0, 1, 3, StrideMap, true)
    if !put.ok {
        return word.Exc
    }
    return t.Load(&*env.vs, 3)
}

// ECMA-262 24.1.3.9 Map.prototype.has (sec-map.prototype.has)
/// `Map.prototype.has(key)`.
export MapProtoHas(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireMap(env, fp) else {
        return word.Exc
    }
    t := runtime.Reserve(env, fp, 1, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 0))
    res := CollectionFind(env, &t, 0, 1, StrideMap)
    if !res.ok {
        return word.Exc
    }
    return word.BoxBool(res.found)
}

// ECMA-262 24.1.3.10 Map.prototype.keys (sec-map.prototype.keys)
/// `Map.prototype.keys()`.
export MapProtoKeys(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireMap(env, fp) else {
        return word.Exc
    }
    t := runtime.Reserve(env, fp, 0, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    return CreateCollectionIterator(env, &t, 0, 1, cell.InstanceMap, realm.IntrinsicId.MapIteratorProto, IterKindKeys)
}

// ECMA-262 24.1.3.11 Map.prototype.set (sec-map.prototype.set)
/// `Map.prototype.set(key, value)`.
export MapProtoSet(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireMap(env, fp) else {
        return word.Exc
    }
    t := runtime.Reserve(env, fp, 2, 3) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, CanonicalizeKeyedCollectionKey(runtime.Arg(&*env, fp, 0)))
    t.Store(mut *env.vs, 2, runtime.Arg(&*env, fp, 1))
    put := CollectionPut(env, &t, 0, 1, 2, StrideMap, true)
    if !put.ok {
        return word.Exc
    }
    return t.Load(&*env.vs, 0)
}

// ECMA-262 24.1.3.12 get Map.prototype.size (sec-get-map.prototype.size)
/// `get Map.prototype.size`.
export MapProtoSize(env: mut runtime.Env, fp: u64): word.Value {
    col_idx := RequireMap(env, fp) else {
        return word.Exc
    }
    n := CollectionSize(&*env, col_idx, StrideMap)
    if n <= 0x7FFF_FFFF {
        return word.BoxInt32(Cast[i32](n))
    }
    return word.Box(Cast[f64](n))
}

// ECMA-262 24.1.3.13 Map.prototype.values (sec-map.prototype.values)
/// `Map.prototype.values()`.
export MapProtoValues(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireMap(env, fp) else {
        return word.Exc
    }
    t := runtime.Reserve(env, fp, 0, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    return CreateCollectionIterator(env, &t, 0, 1, cell.InstanceMap, realm.IntrinsicId.MapIteratorProto, IterKindValues)
}

// ECMA-262 24.1.5.2.1 %MapIteratorPrototype%.next (sec-%mapiteratorprototype%.next)
/// `%MapIteratorPrototype%.next()`.
export MapIteratorNext(env: mut runtime.Env, fp: u64): word.Value {
    return CollectionIteratorNext(env, fp, true)
}
