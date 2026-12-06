// Why: Promise static combinators coordinate multiple promises over iterables or object keys and settle a single derived capability.
//
// What: PromiseAll, PromiseAllSettled, PromiseAny, PromiseRace, PromiseAllKeyed, and PromiseAllSettledKeyed.
//
// How: Drives runtime combinator helpers over sync iterators or own enumerable keys, keeping all live state in frame temporaries across callbacks and closing iterators on abrupt completion.

import oct_heap.word
import oct_object.prop
import oct_object.shape
import runtime

// ECMA-262 27.5.4.1 Promise.all (sec-promise.all)
/// Promise.all: a promise of every element's value, rejected by the first rejection.
export PromiseAll(env: mut runtime.Env, fp: u64): word.Value {
    return Combine(env, fp, some(runtime.Combinator.All))
}

// ECMA-262 27.5.4.2 Promise.allSettled (sec-promise.allsettled)
/// Promise.allSettled: a promise of every element's settlement record.
export PromiseAllSettled(env: mut runtime.Env, fp: u64): word.Value {
    return Combine(env, fp, some(runtime.Combinator.AllSettled))
}

// ECMA-262 27.5.4.3 Promise.any (sec-promise.any)
/// Promise.any: a promise of the first fulfilment, rejected with an AggregateError when all reject.
export PromiseAny(env: mut runtime.Env, fp: u64): word.Value {
    return Combine(env, fp, some(runtime.Combinator.Any))
}

// ECMA-262 27.5.4.5 Promise.race (sec-promise.race)
/// Promise.race: a promise settled as the first element settles.
export PromiseRace(env: mut runtime.Env, fp: u64): word.Value {
    return Combine(env, fp, none)
}

const CombIter: u64 = runtime.CombTemps
const CombIterNext: u64 = runtime.CombTemps + 1
const CombIterErr: u64 = runtime.CombTemps + 2
const CombIterScratch: u64 = runtime.CombTemps + 3
const CombIterTemps: u64 = runtime.CombTemps + 4

// ECMA-262 27.5.4.1 Promise.all (sec-promise.all), 27.5.4.2 allSettled, 27.5.4.3 any, 27.5.4.5 race (`form` none).
Combine(env: mut runtime.Env, fp: u64, form: ?runtime.Combinator): word.Value {
    t := runtime.Reserve(env, fp, 1, CombIterTemps) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    // 1. Let C be the this value. 2-4. NewPromiseCapability(C) and GetPromiseResolve(C).
    t.Store(mut *env.vs, runtime.CombCap, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, runtime.CombArg, runtime.Arg(&*env, fp, 0))
    started := runtime.CombinatorStart(env, &t, form)
    if started != word.Undefined {
        return started
    }
    // 5. Let iteratorRecord be Completion(GetIterator(iterable, sync)).
    // 6. IfAbruptRejectPromise(iteratorRecord, promiseCapability).
    it := runtime.GetIterator(env, &t, runtime.CombArg, CombIter, CombIterNext, CombIterScratch)
    if word.IsSentinel(it) {
        return runtime.RejectAbrupt(env, &t, it)
    }
    // 7. Let result be Completion(PerformPromiseAll/AllSettled/Any/Race(...)).
    // 8. If result is an abrupt completion (with [[Done]] == false closed inside PerformCombine),
    //    IfAbruptRejectPromise(result, promiseCapability). 9. Return ? result.
    result := PerformCombine(env, &t, form)
    if word.IsSentinel(result) {
        return runtime.RejectAbrupt(env, &t, result)
    }
    return result
}

// ECMA-262 27.5.4.1.2 PerformPromiseAll, 27.5.4.2.1 PerformPromiseAllSettled, 27.5.4.3.1 PerformPromiseAny,
// 27.5.4.5.1 PerformPromiseRace (`form` none).
PerformCombine(env: mut runtime.Env, t: &runtime.Temps, form: ?runtime.Combinator): word.Value {
    var index: i32 = 0
    for {
        // 4.a / 1.a. Let next be IteratorStepValue(iteratorRecord).
        // If IteratorStepValue completes abruptly, iteratorRecord.[[Done]] is set to true (no IteratorClose).
        step := runtime.IteratorStepValue(env, t, CombIter, CombIterNext, runtime.CombNext, CombIterScratch)
        match step {
            runtime.IterStep.Term {
                return word.Term
            }
            runtime.IterStep.Throw {
                return word.Exc
            }
            runtime.IterStep.Done {
                // 4.b / 1.a.iii. If next is DONE, settle/decrement remaining elements (or return promise for race).
                if f := form {
                    return runtime.CombinatorEnd(env, t, f, false)
                }
                return t.Load(&*env.vs, runtime.CombCap)
            }
            runtime.IterStep.Value {
                if f := form {
                    if index >= runtime.KeyedBit {
                        err := runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Too many elements for a Promise combinator")
                        return runtime.IfAbruptCloseIterator(env, t, CombIter, CombIterErr, CombIterScratch, err)
                    }
                    res := runtime.CombinatorElement(env, f, t, index)
                    if word.IsSentinel(res) {
                        return runtime.IfAbruptCloseIterator(env, t, CombIter, CombIterErr, CombIterScratch, res)
                    }
                    index = index +% 1
                } else {
                    res := runtime.RaceElement(env, t)
                    if word.IsSentinel(res) {
                        return runtime.IfAbruptCloseIterator(env, t, CombIter, CombIterErr, CombIterScratch, res)
                    }
                }
            }
        }
    }
}

/// Promise.allKeyed (proposal-await-dictionary): a promise of a null-prototype object of every own enumerable
/// key's value.
export PromiseAllKeyed(env: mut runtime.Env, fp: u64): word.Value {
    return CombineKeyed(env, fp, runtime.Combinator.All)
}

/// Promise.allSettledKeyed (proposal-await-dictionary): a promise of a null-prototype object of every own
/// enumerable key's settlement record.
export PromiseAllSettledKeyed(env: mut runtime.Env, fp: u64): word.Value {
    return CombineKeyed(env, fp, runtime.Combinator.AllSettled)
}

// Promise.allKeyed ( promises ) and Promise.allSettledKeyed ( promises ) (proposal-await-dictionary,
// sec-promise.allkeyed): the combinator over the own enumerable keys of `promises`, its result a null-prototype
// object with the same keys.
CombineKeyed(env: mut runtime.Env, fp: u64, form: runtime.Combinator): word.Value {
    t := runtime.Reserve(env, fp, 1, runtime.CombTemps) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    // 1. Let C be the this value. 2. Let promiseCapability be ? NewPromiseCapability(C). 3-4. promiseResolve.
    t.Store(mut *env.vs, runtime.CombCap, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, runtime.CombArg, runtime.Arg(&*env, fp, 0))
    started := runtime.CombinatorStart(env, &t, some(form))
    if started != word.Undefined {
        return started
    }
    // 5. If promises is not an Object, then a. Let error be a newly created TypeError object. b. Perform ?
    // Call(promiseCapability.[[Reject]], undefined, « error »). c. Return promiseCapability.[[Promise]].
    if !word.IsObject(t.Load(&*env.vs, runtime.CombArg)) {
        return runtime.RejectAbrupt(env, &t, runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "keyed Promise combinator argument is not an object"))
    }
    // 6. Let result be Completion(PerformPromiseAllKeyed(...)). 7. IfAbruptRejectPromise(result, promiseCapability).
    result := PerformKeyed(env, &t, form)
    if word.IsSentinel(result) {
        return runtime.RejectAbrupt(env, &t, result)
    }
    // 8. Return ? result.
    return result
}

// PerformPromiseAllKeyed ( variant, promises, constructor, resultCapability, promiseResolve )
// (sec-performpromiseallkeyed) over the combinator in `t`.
PerformKeyed(env: mut runtime.Env, t: &runtime.Temps, form: runtime.Combinator): word.Value {
    // Use a fresh sub-arena per call instead of mark/release on the agent's scratch arena.
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    var indexes := List[u32].New(&sc)
    var names := List[word.Value].New(&sc)
    // 1. Let allKeys be ? promises.[[OwnPropertyKeys]](): their names rooted in an Array, as Get may run script.
    oi := word.RefIndex(t.Load(&*env.vs, runtime.CombArg))
    keys_st := runtime.OwnPropertyKeysStatus(env, oi, mut indexes, mut names)
    if word.IsSentinel(keys_st) {
        return keys_st
    }
    if !runtime.NewListIn(env, t, runtime.CombKeys) {
        return word.Exc
    }
    name_count := names.Len()
    for i in 0..name_count {
        if !runtime.SetItemIn(env, t, runtime.CombKeys, Trunc[u32](Cast[u64](i)), names.Items()[i]) {
            return word.Exc
        }
    }
    // 2-4. keys, values, remainingElementsCount (the record's), index.
    var index: i32 = 0
    // 5. For each element key of allKeys, do
    for idx in indexes.Items() {
        step := KeyedElement(env, t, true, idx, 0, form, index)
        if word.IsSentinel(step) {
            return step
        }
        if step == word.True {
            index = index +% 1
        }
    }
    for j in 0..name_count {
        step := KeyedElement(env, t, false, 0, Trunc[u32](Cast[u64](j)), form, index)
        if word.IsSentinel(step) {
            return step
        }
        if step == word.True {
            index = index +% 1
        }
    }
    // 6-8. remainingElementsCount - 1; at 0 the result object; return promiseCapability.[[Promise]].
    return runtime.CombinatorEnd(env, t, form, true)
}

KeyedKey(env: mut runtime.Env, t: &runtime.Temps, is_index: bool, idx: u32, name_pos: u32): prop.PropertyKey {
    if is_index {
        return prop.PropertyKey.Index(i: idx)
    }
    w := runtime.ItemIn(env, t, runtime.CombKeys, name_pos)
    cl := env.s.Cells()
    if word.IsSymbol(w) {
        return prop.PropertyKey.Named(k: prop.SymbolPropertyKey(cl, word.RefIndex(w)))
    }
    return prop.AtomPropertyKey(cl, word.RefIndex(w))
}

// PerformPromiseAllKeyed's step 5 for one own key, the `index`th enumerable one so far: true when the key was an
// element, false when it was skipped, or a sentinel.
KeyedElement(env: mut runtime.Env, t: &runtime.Temps, is_index: bool, idx: u32, name_pos: u32, form: runtime.Combinator, index: i32): word.Value {
    // a. Let desc be ? promises.[[GetOwnProperty]](key). b. If desc is not undefined and desc.[[Enumerable]] is true:
    res := runtime.GetOwnPropertyStatus(env, word.RefIndex(t.Load(&*env.vs, runtime.CombArg)), KeyedKey(env, t, is_index, idx, name_pos))
    if res.outcome == runtime.ProxyOwnOutcome.Term {
        return word.Term
    }
    if res.outcome == runtime.ProxyOwnOutcome.Exc {
        return word.Exc
    }
    if res.outcome == runtime.ProxyOwnOutcome.Absent || (res.desc.attrs & shape.AttrEnumerable) == 0 {
        return word.False
    }
    // The packed index reserves its high bit for the keyed flag, with two list positions per key.
    if index >= runtime.KeyedBit / 2 {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Too many keys for a Promise combinator")
    }
    // i. Let value be ? Get(promises, key).
    value := runtime.GetProperty(env, word.RefIndex(t.Load(&*env.vs, runtime.CombArg)), KeyedKey(env, t, is_index, idx, name_pos), t.Load(&*env.vs, runtime.CombArg))
    if word.IsSentinel(value) {
        return value
    }
    t.Store(mut *env.vs, runtime.CombNext, value)
    // ii. Append key to keys (the pairs list's even slot).
    kv := if is_index {
        runtime.ToString(env, word.Box(f64(idx)))
    } else {
        runtime.ItemIn(env, t, runtime.CombKeys, name_pos)
    }
    if word.IsSentinel(kv) {
        return kv
    }
    t.Store(mut *env.vs, runtime.CombKey, kv)
    if !runtime.CombinatorKey(env, t, Cast[u32](index) *% 2) {
        return runtime.InternalIn(env)
    }
    // iii-xii. Append undefined to values; nextPromise; the element functions; remainingElementsCount + 1; Invoke
    // then; index + 1.
    done := runtime.CombinatorElement(env, form, t, runtime.KeyedBit | ((index *% 2) +% 1))
    if word.IsSentinel(done) {
        return done
    }
    return word.True
}
