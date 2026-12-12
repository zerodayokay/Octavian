// Why: Implements the ES2025 set-algebraic and predicate methods on `%Set.prototype%`.
// What: `SetProtoUnion`, `SetProtoIntersection`, `SetProtoDifference`, `SetProtoSymmetricDifference`, `SetProtoIsSubsetOf`, `SetProtoIsSupersetOf`, `SetProtoIsDisjointFrom`.
// How: Validates set-like `other` objects via `GetSetRecord`, chooses iteration direction by size (`Set` vs `other.keys()`), closes iterators on early exit or throw, and roots all intermediates in `runtime.Temps`.

import oct_heap.word
import oct_object.cell
import oct_object.realm
import runtime

/// Shared temp layout for ES2025 Set methods:
/// 0 this Set, 1 other set-like, 2 other.has, 3 other.keys, 4 keysIter, 5 keysNext, 6 result Set, 7 val, 8 scratch.
const SOThis: u64 = 0
const SOOther: u64 = 1
const SOHas: u64 = 2
const SOKeys: u64 = 3
const SOIter: u64 = 4
const SONext: u64 = 5
const SOResult: u64 = 6
const SOVal: u64 = 7
const SOScratch: u64 = 8

/// Allocates an empty Set result cell into `t[SOResult]`.
NewResultSet(env: mut runtime.Env, t: &runtime.Temps): bool {
    t.Store(mut *env.vs, SOScratch, word.Undefined)
    return NewCollectionCell(env, t, SOResult, SOScratch, cell.InstanceSet, realm.IntrinsicId.SetProto)
}

/// Validates `this` Set and `other` via `GetSetRecord`, returning `otherRec.[[Size]]` or `none` (error pending).
PrepareSetOp(env: mut runtime.Env, fp: u64, t: &runtime.Temps): ?f64 {
    t.Store(mut *env.vs, SOThis, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, SOOther, runtime.Arg(&*env, fp, 0))
    return GetSetRecord(env, t, SOOther, SOHas, SOKeys)
}

// ECMA-262 24.2.4.16 Set.prototype.union (sec-set.prototype.union)
/// `Set.prototype.union(other)`.
export SetProtoUnion(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireSet(env, fp) else {
        return word.Exc
    }
    t := runtime.Reserve(env, fp, 1, 9) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    _ = PrepareSetOp(env, fp, &t) else {
        return word.Exc
    }
    status := runtime.GetIteratorFromMethod(env, &t, SOOther, SOKeys, SOIter, SONext)
    if word.IsSentinel(status) {
        return status
    }
    if !NewResultSet(env, &t) {
        return runtime.IfAbruptCloseIterator(env, &t, SOIter, SOScratch, SOVal, word.Exc)
    }
    if !CollectionCopy(env, &t, SOThis, SOResult, StrideSet) {
        return runtime.IfAbruptCloseIterator(env, &t, SOIter, SOScratch, SOVal, word.Exc)
    }
    var i: u64 = 0
    for {
        if Poll(env, i) == word.Term {
            return word.Term
        }
        step := runtime.IteratorStepValue(env, &t, SOIter, SONext, SOVal, SOScratch)
        if step == runtime.IterStep.Term {
            return word.Term
        }
        if step == runtime.IterStep.Throw {
            return word.Exc
        }
        if step == runtime.IterStep.Done {
            return t.Load(&*env.vs, SOResult)
        }
        t.Store(mut *env.vs, SOVal, CanonicalizeKeyedCollectionKey(t.Load(&*env.vs, SOVal)))
        put := CollectionPut(env, &t, SOResult, SOVal, SOVal, StrideSet, false)
        if !put.ok {
            return runtime.IfAbruptCloseIterator(env, &t, SOIter, SOScratch, SOVal, word.Exc)
        }
        i = i +% 1
    }
}

// ECMA-262 24.2.4.9 Set.prototype.intersection (sec-set.prototype.intersection)
/// `Set.prototype.intersection(other)`.
export SetProtoIntersection(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireSet(env, fp) else {
        return word.Exc
    }
    t := runtime.Reserve(env, fp, 1, 9) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    other_size := PrepareSetOp(env, fp, &t) else {
        return word.Exc
    }
    if !NewResultSet(env, &t) {
        return word.Exc
    }
    this_size := CollectionSize(&*env, word.RefIndex(t.Load(&*env.vs, SOThis)), StrideSet)
    if Cast[f64](this_size) <= other_size {
        var cur := TableCursor(hint_idx: 0, compact_gen: 0, last_seq: 0)
        var i: u64 = 0
        for {
            if Poll(env, i) == word.Term {
                return word.Term
            }
            col_idx := word.RefIndex(t.Load(&*env.vs, SOThis))
            entry_idx := TableNextLive(&*env, col_idx, StrideSet, mut cur) else {
                return t.Load(&*env.vs, SOResult)
            }
            tbl := ViewTable(&*env, TableRefOf(&*env, col_idx), StrideSet)
            t.Store(mut *env.vs, SOVal, EntryKey(&*env, &tbl, entry_idx))
            has_res := runtime.Call(env, t.Load(&*env.vs, SOHas), t.Load(&*env.vs, SOOther), &[t.Load(&*env.vs, SOVal)])
            if word.IsSentinel(has_res) {
                return has_res
            }
            if Truthy(env, has_res) {
                t.Store(mut *env.vs, SOVal, CanonicalizeKeyedCollectionKey(t.Load(&*env.vs, SOVal)))
                put := CollectionPut(env, &t, SOResult, SOVal, SOVal, StrideSet, false)
                if !put.ok {
                    return word.Exc
                }
            }
            i = i +% 1
        }
    }
    status := runtime.GetIteratorFromMethod(env, &t, SOOther, SOKeys, SOIter, SONext)
    if word.IsSentinel(status) {
        return status
    }
    var i: u64 = 0
    for {
        if Poll(env, i) == word.Term {
            return word.Term
        }
        step := runtime.IteratorStepValue(env, &t, SOIter, SONext, SOVal, SOScratch)
        if step == runtime.IterStep.Term {
            return word.Term
        }
        if step == runtime.IterStep.Throw {
            return word.Exc
        }
        if step == runtime.IterStep.Done {
            return t.Load(&*env.vs, SOResult)
        }
        t.Store(mut *env.vs, SOVal, CanonicalizeKeyedCollectionKey(t.Load(&*env.vs, SOVal)))
        found := CollectionFind(env, &t, SOThis, SOVal, StrideSet)
        if !found.ok {
            return runtime.IfAbruptCloseIterator(env, &t, SOIter, SOScratch, SOVal, word.Exc)
        }
        if found.found {
            put := CollectionPut(env, &t, SOResult, SOVal, SOVal, StrideSet, false)
            if !put.ok {
                return runtime.IfAbruptCloseIterator(env, &t, SOIter, SOScratch, SOVal, word.Exc)
            }
        }
        i = i +% 1
    }
}

// ECMA-262 24.2.4.5 Set.prototype.difference (sec-set.prototype.difference)
/// `Set.prototype.difference(other)`.
export SetProtoDifference(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireSet(env, fp) else {
        return word.Exc
    }
    t := runtime.Reserve(env, fp, 1, 9) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    other_size := PrepareSetOp(env, fp, &t) else {
        return word.Exc
    }
    if !NewResultSet(env, &t) || !CollectionCopy(env, &t, SOThis, SOResult, StrideSet) {
        return word.Exc
    }
    this_size := CollectionSize(&*env, word.RefIndex(t.Load(&*env.vs, SOResult)), StrideSet)
    if Cast[f64](this_size) <= other_size {
        var cur := TableCursor(hint_idx: 0, compact_gen: 0, last_seq: 0)
        var i: u64 = 0
        for {
            if Poll(env, i) == word.Term {
                return word.Term
            }
            res_idx := word.RefIndex(t.Load(&*env.vs, SOResult))
            entry_idx := TableNextLive(&*env, res_idx, StrideSet, mut cur) else {
                return t.Load(&*env.vs, SOResult)
            }
            tbl := ViewTable(&*env, TableRefOf(&*env, res_idx), StrideSet)
            t.Store(mut *env.vs, SOVal, EntryKey(&*env, &tbl, entry_idx))
            has_res := runtime.Call(env, t.Load(&*env.vs, SOHas), t.Load(&*env.vs, SOOther), &[t.Load(&*env.vs, SOVal)])
            if word.IsSentinel(has_res) {
                return has_res
            }
            if Truthy(env, has_res) {
                _ = CollectionDelete(env, &t, SOResult, SOVal, StrideSet) else {
                    return word.Exc
                }
            }
            i = i +% 1
        }
    }
    status := runtime.GetIteratorFromMethod(env, &t, SOOther, SOKeys, SOIter, SONext)
    if word.IsSentinel(status) {
        return status
    }
    var i: u64 = 0
    for {
        if Poll(env, i) == word.Term {
            return word.Term
        }
        step := runtime.IteratorStepValue(env, &t, SOIter, SONext, SOVal, SOScratch)
        if step == runtime.IterStep.Term {
            return word.Term
        }
        if step == runtime.IterStep.Throw {
            return word.Exc
        }
        if step == runtime.IterStep.Done {
            return t.Load(&*env.vs, SOResult)
        }
        t.Store(mut *env.vs, SOVal, CanonicalizeKeyedCollectionKey(t.Load(&*env.vs, SOVal)))
        _ = CollectionDelete(env, &t, SOResult, SOVal, StrideSet) else {
            return runtime.IfAbruptCloseIterator(env, &t, SOIter, SOScratch, SOVal, word.Exc)
        }
        i = i +% 1
    }
}

// ECMA-262 24.2.4.15 Set.prototype.symmetricDifference (sec-set.prototype.symmetricdifference)
/// `Set.prototype.symmetricDifference(other)`.
export SetProtoSymmetricDifference(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireSet(env, fp) else {
        return word.Exc
    }
    t := runtime.Reserve(env, fp, 1, 9) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    _ = PrepareSetOp(env, fp, &t) else {
        return word.Exc
    }
    status := runtime.GetIteratorFromMethod(env, &t, SOOther, SOKeys, SOIter, SONext)
    if word.IsSentinel(status) {
        return status
    }
    if !NewResultSet(env, &t) || !CollectionCopy(env, &t, SOThis, SOResult, StrideSet) {
        return runtime.IfAbruptCloseIterator(env, &t, SOIter, SOScratch, SOVal, word.Exc)
    }
    var i: u64 = 0
    for {
        if Poll(env, i) == word.Term {
            return word.Term
        }
        step := runtime.IteratorStepValue(env, &t, SOIter, SONext, SOVal, SOScratch)
        if step == runtime.IterStep.Term {
            return word.Term
        }
        if step == runtime.IterStep.Throw {
            return word.Exc
        }
        if step == runtime.IterStep.Done {
            return t.Load(&*env.vs, SOResult)
        }
        t.Store(mut *env.vs, SOVal, CanonicalizeKeyedCollectionKey(t.Load(&*env.vs, SOVal)))
        in_res := CollectionFind(env, &t, SOResult, SOVal, StrideSet)
        if !in_res.ok {
            return runtime.IfAbruptCloseIterator(env, &t, SOIter, SOScratch, SOVal, word.Exc)
        }
        in_this := CollectionFind(env, &t, SOThis, SOVal, StrideSet)
        if !in_this.ok {
            return runtime.IfAbruptCloseIterator(env, &t, SOIter, SOScratch, SOVal, word.Exc)
        }
        if in_this.found {
            if in_res.found {
                _ = CollectionDelete(env, &t, SOResult, SOVal, StrideSet) else {
                    return runtime.IfAbruptCloseIterator(env, &t, SOIter, SOScratch, SOVal, word.Exc)
                }
            }
        } else if !in_res.found {
            put := CollectionPut(env, &t, SOResult, SOVal, SOVal, StrideSet, false)
            if !put.ok {
                return runtime.IfAbruptCloseIterator(env, &t, SOIter, SOScratch, SOVal, word.Exc)
            }
        }
        i = i +% 1
    }
}

// ECMA-262 24.2.4.11 Set.prototype.isSubsetOf (sec-set.prototype.issubsetof)
/// `Set.prototype.isSubsetOf(other)`.
export SetProtoIsSubsetOf(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireSet(env, fp) else {
        return word.Exc
    }
    t := runtime.Reserve(env, fp, 1, 9) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    other_size := PrepareSetOp(env, fp, &t) else {
        return word.Exc
    }
    this_size := CollectionSize(&*env, word.RefIndex(t.Load(&*env.vs, SOThis)), StrideSet)
    if Cast[f64](this_size) > other_size {
        return word.False
    }
    var cur := TableCursor(hint_idx: 0, compact_gen: 0, last_seq: 0)
    var i: u64 = 0
    for {
        if Poll(env, i) == word.Term {
            return word.Term
        }
        col_idx := word.RefIndex(t.Load(&*env.vs, SOThis))
        entry_idx := TableNextLive(&*env, col_idx, StrideSet, mut cur) else {
            return word.True
        }
        tbl := ViewTable(&*env, TableRefOf(&*env, col_idx), StrideSet)
        t.Store(mut *env.vs, SOVal, EntryKey(&*env, &tbl, entry_idx))
        has_res := runtime.Call(env, t.Load(&*env.vs, SOHas), t.Load(&*env.vs, SOOther), &[t.Load(&*env.vs, SOVal)])
        if word.IsSentinel(has_res) {
            return has_res
        }
        if !Truthy(env, has_res) {
            return word.False
        }
        i = i +% 1
    }
}

// ECMA-262 24.2.4.12 Set.prototype.isSupersetOf (sec-set.prototype.issupersetof)
/// `Set.prototype.isSupersetOf(other)`.
export SetProtoIsSupersetOf(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireSet(env, fp) else {
        return word.Exc
    }
    t := runtime.Reserve(env, fp, 1, 9) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    other_size := PrepareSetOp(env, fp, &t) else {
        return word.Exc
    }
    this_size := CollectionSize(&*env, word.RefIndex(t.Load(&*env.vs, SOThis)), StrideSet)
    if Cast[f64](this_size) < other_size {
        return word.False
    }
    status := runtime.GetIteratorFromMethod(env, &t, SOOther, SOKeys, SOIter, SONext)
    if word.IsSentinel(status) {
        return status
    }
    var i: u64 = 0
    for {
        if Poll(env, i) == word.Term {
            return word.Term
        }
        step := runtime.IteratorStepValue(env, &t, SOIter, SONext, SOVal, SOScratch)
        if step == runtime.IterStep.Term {
            return word.Term
        }
        if step == runtime.IterStep.Throw {
            return word.Exc
        }
        if step == runtime.IterStep.Done {
            return word.True
        }
        found := CollectionFind(env, &t, SOThis, SOVal, StrideSet)
        if !found.ok {
            return runtime.IfAbruptCloseIterator(env, &t, SOIter, SOScratch, SOVal, word.Exc)
        }
        if !found.found {
            return runtime.IteratorClose(env, &t, SOIter, SOScratch, SOVal, false, word.False)
        }
        i = i +% 1
    }
}

// ECMA-262 24.2.4.10 Set.prototype.isDisjointFrom (sec-set.prototype.isdisjointfrom)
/// `Set.prototype.isDisjointFrom(other)`.
export SetProtoIsDisjointFrom(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireSet(env, fp) else {
        return word.Exc
    }
    t := runtime.Reserve(env, fp, 1, 9) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    other_size := PrepareSetOp(env, fp, &t) else {
        return word.Exc
    }
    this_size := CollectionSize(&*env, word.RefIndex(t.Load(&*env.vs, SOThis)), StrideSet)
    if Cast[f64](this_size) <= other_size {
        var cur := TableCursor(hint_idx: 0, compact_gen: 0, last_seq: 0)
        var i: u64 = 0
        for {
            if Poll(env, i) == word.Term {
                return word.Term
            }
            col_idx := word.RefIndex(t.Load(&*env.vs, SOThis))
            entry_idx := TableNextLive(&*env, col_idx, StrideSet, mut cur) else {
                return word.True
            }
            tbl := ViewTable(&*env, TableRefOf(&*env, col_idx), StrideSet)
            t.Store(mut *env.vs, SOVal, EntryKey(&*env, &tbl, entry_idx))
            has_res := runtime.Call(env, t.Load(&*env.vs, SOHas), t.Load(&*env.vs, SOOther), &[t.Load(&*env.vs, SOVal)])
            if word.IsSentinel(has_res) {
                return has_res
            }
            if Truthy(env, has_res) {
                return word.False
            }
            i = i +% 1
        }
    }
    status := runtime.GetIteratorFromMethod(env, &t, SOOther, SOKeys, SOIter, SONext)
    if word.IsSentinel(status) {
        return status
    }
    var i: u64 = 0
    for {
        if Poll(env, i) == word.Term {
            return word.Term
        }
        step := runtime.IteratorStepValue(env, &t, SOIter, SONext, SOVal, SOScratch)
        if step == runtime.IterStep.Term {
            return word.Term
        }
        if step == runtime.IterStep.Throw {
            return word.Exc
        }
        if step == runtime.IterStep.Done {
            return word.True
        }
        found := CollectionFind(env, &t, SOThis, SOVal, StrideSet)
        if !found.ok {
            return runtime.IfAbruptCloseIterator(env, &t, SOIter, SOScratch, SOVal, word.Exc)
        }
        if found.found {
            return runtime.IteratorClose(env, &t, SOIter, SOScratch, SOVal, false, word.False)
        }
        i = i +% 1
    }
}
