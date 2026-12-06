// Why: Implements the 11 callback-driven `Array.prototype` traversal and reduction methods (`forEach`, `some`, `every`, `map`, `filter`, `reduce`, `reduceRight`, `find`, `findIndex`, `findLast`, `findLastIndex`).
// What: `ArrayForEach`, `ArraySome`, `ArrayEvery`, `ArrayMap`, `ArrayFilter`, `ArrayReduce`, `ArrayReduceRight`, `ArrayFind`, `ArrayFindIndex`, `ArrayFindLast`, `ArrayFindLastIndex`.
// How: Walks index ranges up to the initial length using `ops.GetIfPresent` fast paths on lattice arrays, polls interrupts periodically, and reloads rooted objects from `runtime.Temps` after every callback.

import oct_heap.word
import runtime

/// Steps 1 to 3 of a callback walk over the frame at `fp`, "Let O be ? ToObject(this value). Let len be ?
/// LengthOfArrayLike(O). If IsCallable(callbackfn) is false, throw a TypeError exception.": O in TmpO of `t`; the
/// length, or none with a sentinel pending.
StartWalk(env: mut runtime.Env, fp: u64, t: &runtime.Temps): ?u64 {
    len := ThisObjLenIn(env, fp, t) else {
        return none
    }
    if !IsCallable(env, runtime.Arg(&*env, fp, 0)) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "callback is not a function")
        return none
    }
    return some(len)
}

/// Call(callbackfn, thisArg, « kValue, 𝔽(k), O »), the callback and thisArg the frame's arguments 0 and 1.
CallWalker(env: mut runtime.Env, fp: u64, t: &runtime.Temps, v: word.Value, k: u64): word.Value {
    args := [v, Num(k), t.Load(&*env.vs, TmpO)]
    return runtime.Call(env, runtime.Arg(&*env, fp, 0), runtime.Arg(&*env, fp, 1), args[..])
}

/// How a walk treats each callback result.
enum Mode {
    /// forEach: ignore it.
    Each
    /// some: stop with true on a truthy result.
    Some
    /// every: stop with false on a falsy result.
    Every
}

/// The walk of forEach, some and every (23.1.3.15, .29, .6): for each present index in order, the callback; then
/// undefined (Each), false (Some) or true (Every).
SkipWalk(env: mut runtime.Env, fp: u64, t: &runtime.Temps, mode: Mode): word.Value {
    len := StartWalk(env, fp, t) else {
        return word.Exc
    }
    // 4. Let k be 0. 5. Repeat, while k < len: a. Let Pk be ! ToString(𝔽(k)). b. Let kPresent be ? HasProperty(O, Pk).
    for k in 0..len {
        p := Poll(env, k)
        if word.IsSentinel(p) {
            return p
        }
        // c. If kPresent is true: i. Let kValue be ? Get(O, Pk). ii. Let testResult be ? Call(callbackfn, thisArg,
        // « kValue, 𝔽(k), O »).
        v := GetIfPresent(env, t, TmpO, k) else {
            continue
        }
        if word.IsSentinel(v) {
            return v
        }
        r := CallWalker(env, fp, t, v, k)
        if word.IsSentinel(r) {
            return r
        }
        // some: iii. If ToBoolean(testResult) is true, return true. every: iii. If it is false, return false.
        if mode != Mode.Each {
            truthy := Truthy(env, r)
            if mode == Mode.Some && truthy {
                return word.True
            }
            if mode == Mode.Every && !truthy {
                return word.False
            }
        }
    }
    // forEach: 6. Return undefined. some: 6. Return false. every: 6. Return true.
    return match mode {
        Mode.Each { word.Undefined }
        Mode.Some { word.False }
        Mode.Every { word.True }
    }
}

// ECMA-262 23.1.3.15 Array.prototype.forEach (sec-array.prototype.foreach)
/// `Array.prototype.forEach(callbackfn, thisArg)`.
export ArrayForEach(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, TmpCells, ForEachIn)
}

ForEachIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return SkipWalk(env, fp, t, Mode.Each)
}

// ECMA-262 23.1.3.29 Array.prototype.some (sec-array.prototype.some)
/// `Array.prototype.some(callbackfn, thisArg)`.
export ArraySome(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, TmpCells, SomeIn)
}

SomeIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return SkipWalk(env, fp, t, Mode.Some)
}

// ECMA-262 23.1.3.6 Array.prototype.every (sec-array.prototype.every)
/// `Array.prototype.every(callbackfn, thisArg)`.
export ArrayEvery(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, TmpCells, EveryIn)
}

EveryIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return SkipWalk(env, fp, t, Mode.Every)
}

// ECMA-262 23.1.3.21 Array.prototype.map (sec-array.prototype.map)
/// `Array.prototype.map(callbackfn, thisArg)`.
export ArrayMap(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, TmpCells, MapIn)
}

/// Array.prototype.map's steps over its temporaries `t`.
MapIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1-3. O, len and the callable check.
    len := StartWalk(env, fp, t) else {
        return word.Exc
    }
    // 4. Let A be ? ArraySpeciesCreate(O, len).
    a := SpeciesCreate(env, t.Load(&*env.vs, TmpO), len)
    if word.IsSentinel(a) {
        return a
    }
    t.Store(mut *env.vs, TmpA, a)
    // 5. Let k be 0. 6. Repeat, while k < len: a-b. kPresent. c. If kPresent is true: i. Let kValue be ? Get(O, Pk).
    // ii. Let mappedValue be ? Call(callbackfn, thisArg, « kValue, 𝔽(k), O »). iii. Perform ?
    // CreateDataPropertyOrThrow(A, Pk, mappedValue). d. Set k to k + 1.
    for k in 0..len {
        p := Poll(env, k)
        if word.IsSentinel(p) {
            return p
        }
        v := GetIfPresent(env, t, TmpO, k) else {
            continue
        }
        if word.IsSentinel(v) {
            return v
        }
        mapped := CallWalker(env, fp, t, v, k)
        if word.IsSentinel(mapped) {
            return mapped
        }
        r := CreateIndex(env, t.Load(&*env.vs, TmpA), k, mapped)
        if word.IsSentinel(r) {
            return r
        }
    }
    // 7. Return A.
    return t.Load(&*env.vs, TmpA)
}

// ECMA-262 23.1.3.8 Array.prototype.filter (sec-array.prototype.filter)
/// `Array.prototype.filter(callbackfn, thisArg)`.
export ArrayFilter(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, TmpCells, FilterIn)
}

/// Array.prototype.filter's steps over its temporaries `t`: kValue waits in TmpV while the callback runs.
FilterIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1-3. O, len and the callable check.
    len := StartWalk(env, fp, t) else {
        return word.Exc
    }
    // 4. Let A be ? ArraySpeciesCreate(O, 0).
    a := SpeciesCreate(env, t.Load(&*env.vs, TmpO), 0)
    if word.IsSentinel(a) {
        return a
    }
    t.Store(mut *env.vs, TmpA, a)
    // 5. Let k be 0. 6. Let to be 0. 7. Repeat, while k < len:
    var to: u64 = 0
    for k in 0..len {
        p := Poll(env, k)
        if word.IsSentinel(p) {
            return p
        }
        // a-c. If kPresent: i. kValue. ii. Let selected be ToBoolean(? Call(callbackfn, thisArg, « kValue, 𝔽(k), O »)).
        v := GetIfPresent(env, t, TmpO, k) else {
            continue
        }
        if word.IsSentinel(v) {
            return v
        }
        t.Store(mut *env.vs, TmpV, v)
        selected := CallWalker(env, fp, t, v, k)
        if word.IsSentinel(selected) {
            return selected
        }
        // iii. If selected is true: 1. Perform ? CreateDataPropertyOrThrow(A, ! ToString(𝔽(to)), kValue). 2. to + 1.
        if Truthy(env, selected) {
            r := CreateIndex(env, t.Load(&*env.vs, TmpA), to, t.Load(&*env.vs, TmpV))
            if word.IsSentinel(r) {
                return r
            }
            to += 1
        }
    }
    // 8. Return A.
    return t.Load(&*env.vs, TmpA)
}

// ECMA-262 23.1.3.24 Array.prototype.reduce (sec-array.prototype.reduce)
/// `Array.prototype.reduce(callbackfn, initialValue)`.
export ArrayReduce(env: mut runtime.Env, fp: u64): word.Value {
    return Reduce(env, fp, false)
}

// ECMA-262 23.1.3.25 Array.prototype.reduceRight (sec-array.prototype.reduceright)
/// `Array.prototype.reduceRight(callbackfn, initialValue)`.
export ArrayReduceRight(env: mut runtime.Env, fp: u64): word.Value {
    return Reduce(env, fp, true)
}

/// The native reduce and reduceRight share, walking from the end when `right`: whether initialValue is present is
/// read before the temporaries are reserved (ArgCount then counts them too).
Reduce(env: mut runtime.Env, fp: u64, right: bool): word.Value {
    has_initial := runtime.ArgCount(&*env, fp) >= 2
    t := runtime.Reserve(env, fp, 2, TmpCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return ReduceIn(env, fp, &t, right, has_initial)
}

/// reduce's and reduceRight's steps over their temporaries `t`: the accumulator lives in TmpV.
ReduceIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, right: bool, has_initial: bool): word.Value {
    // 1-3. O, len and the callable check.
    len := StartWalk(env, fp, t) else {
        return word.Exc
    }
    // 4. If len = 0 and initialValue is not present, throw a TypeError exception.
    if len == 0 && !has_initial {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Reduce of empty array with no initial value")
    }
    // 5. Let k be 0 (len - 1 for reduceRight). 6. Let accumulator be undefined. 7. If initialValue is present, set
    // accumulator to initialValue. 8. Else: the first present element (FirstPresent).
    var i: u64 = 0
    t.Store(mut *env.vs, TmpV, runtime.Arg(&*env, fp, 1))
    if !has_initial {
        r := FirstPresent(env, t, len, right)
        if word.IsSentinel(r.r) {
            return r.r
        }
        i = r.n
    }
    // 9. Repeat, while k < len (k >= 0): c. If kPresent: i. kValue. ii. Set accumulator to ? Call(callbackfn,
    // undefined, « accumulator, kValue, 𝔽(k), O »).
    for i < len {
        p := Poll(env, i)
        if word.IsSentinel(p) {
            return p
        }
        k := if right { len -% 1 -% i } else { i }
        i += 1
        v := GetIfPresent(env, t, TmpO, k) else {
            continue
        }
        if word.IsSentinel(v) {
            return v
        }
        args := [t.Load(&*env.vs, TmpV), v, Num(k), t.Load(&*env.vs, TmpO)]
        acc := runtime.Call(env, runtime.Arg(&*env, fp, 0), word.Undefined, args[..])
        if word.IsSentinel(acc) {
            return acc
        }
        t.Store(mut *env.vs, TmpV, acc)
    }
    // 10. Return accumulator.
    return t.Load(&*env.vs, TmpV)
}

/// 23.1.3.24 step 8: a. Let kPresent be false. b. Repeat, while kPresent is false and k < len (k >= 0): the first
/// present element becomes the accumulator (TmpV of `t`). c. If kPresent is false, throw a TypeError exception. The
/// next walk position, or a sentinel.
FirstPresent(env: mut runtime.Env, t: &runtime.Temps, len: u64, right: bool): Step {
    for i in 0..len {
        p := Poll(env, i)
        if word.IsSentinel(p) {
            return Threw(p)
        }
        k := if right { len -% 1 -% i } else { i }
        if v := GetIfPresent(env, t, TmpO, k) {
            if word.IsSentinel(v) {
                return Threw(v)
            }
            t.Store(mut *env.vs, TmpV, v)
            return Next(i +% 1)
        }
    }
    return Threw(runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Reduce of empty array with no initial value"))
}

// ECMA-262 23.1.3.12.1 FindViaPredicate (sec-findviapredicate)
/// The walk of find, findIndex, findLast and findLastIndex: every index (holes read through Get), ascending or, when
/// `last`, descending; the matching value (or its index when `index`), else undefined (or -1). kValue waits in TmpV
/// while the predicate runs.
FindVia(env: mut runtime.Env, fp: u64, t: &runtime.Temps, last: bool, index: bool): word.Value {
    // 1. Let O be ? ToObject(this value). 2. Let len be ? LengthOfArrayLike(O). 3. If IsCallable(predicate) is false,
    // throw a TypeError exception.
    len := StartWalk(env, fp, t) else {
        return word.Exc
    }
    // FindViaPredicate 1-2. Let indices be the ascending (or descending) integers of [0, len). 3. For each k:
    for i in 0..len {
        p := Poll(env, i)
        if word.IsSentinel(p) {
            return p
        }
        k := if last { len -% 1 -% i } else { i }
        // a. Let Pk be ! ToString(𝔽(k)). b. Let kValue be ? Get(O, Pk). c. Let testResult be ? Call(predicate,
        // thisArg, « kValue, 𝔽(k), O »).
        v := GetIndex(env, t.Load(&*env.vs, TmpO), k)
        if word.IsSentinel(v) {
            return v
        }
        t.Store(mut *env.vs, TmpV, v)
        r := CallWalker(env, fp, t, v, k)
        if word.IsSentinel(r) {
            return r
        }
        // d. If ToBoolean(testResult) is true, return the Record { [[Index]]: 𝔽(k), [[Value]]: kValue }.
        if Truthy(env, r) {
            return if index { Num(k) } else { t.Load(&*env.vs, TmpV) }
        }
    }
    // 4. Return the Record { [[Index]]: -1𝔽, [[Value]]: undefined }.
    return if index { word.BoxInt32(-1) } else { word.Undefined }
}

// ECMA-262 23.1.3.9 Array.prototype.find (sec-array.prototype.find)
/// `Array.prototype.find(predicate, thisArg)`.
export ArrayFind(env: mut runtime.Env, fp: u64): word.Value {
    // 4. Let findRec be ? FindViaPredicate(O, len, ascending, predicate, thisArg). 5. Return findRec.[[Value]].
    return runtime.WithTemps(env, fp, 2, TmpCells, FindIn)
}

FindIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return FindVia(env, fp, t, false, false)
}

// ECMA-262 23.1.3.10 Array.prototype.findIndex (sec-array.prototype.findindex)
/// `Array.prototype.findIndex(predicate, thisArg)`.
export ArrayFindIndex(env: mut runtime.Env, fp: u64): word.Value {
    // 4. Let findRec be ? FindViaPredicate(O, len, ascending, predicate, thisArg). 5. Return findRec.[[Index]].
    return runtime.WithTemps(env, fp, 2, TmpCells, FindIndexIn)
}

FindIndexIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return FindVia(env, fp, t, false, true)
}

// ECMA-262 23.1.3.11 Array.prototype.findLast (sec-array.prototype.findlast)
/// `Array.prototype.findLast(predicate, thisArg)`.
export ArrayFindLast(env: mut runtime.Env, fp: u64): word.Value {
    // 4. Let findRec be ? FindViaPredicate(O, len, descending, predicate, thisArg). 5. Return findRec.[[Value]].
    return runtime.WithTemps(env, fp, 2, TmpCells, FindLastIn)
}

FindLastIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return FindVia(env, fp, t, true, false)
}

// ECMA-262 23.1.3.12 Array.prototype.findLastIndex (sec-array.prototype.findlastindex)
/// `Array.prototype.findLastIndex(predicate, thisArg)`.
export ArrayFindLastIndex(env: mut runtime.Env, fp: u64): word.Value {
    // 4. Let findRec be ? FindViaPredicate(O, len, descending, predicate, thisArg). 5. Return findRec.[[Index]].
    return runtime.WithTemps(env, fp, 2, TmpCells, FindLastIndexIn)
}

FindLastIndexIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return FindVia(env, fp, t, true, true)
}

/// True when ToBoolean(`v`) (7.1.2) is true. It allocates nothing and runs no script (it reads at most a String's
/// length).
Truthy(env: mut runtime.Env, v: word.Value): bool {
    return runtime.ToBoolean(env, v) == word.True
}
