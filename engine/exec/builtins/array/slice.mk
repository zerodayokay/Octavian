// Why: Implements `Array.prototype.concat` and `Array.prototype.slice` with `@@species` allocation and hole preservation.
// What: `ArrayConcat`, `Step`, `Threw`, `Next`, `ArraySlice`.
// How: Tests `@@isConcatSpreadable` per argument, preserves sparse holes, creates result objects via `SpeciesCreate`, and roots receiver, result, and current element in `runtime.Temps`.

import oct_heap.word
import runtime

// ECMA-262 23.1.3.2 Array.prototype.concat (sec-array.prototype.concat)
/// `Array.prototype.concat(...items)`: the item count is read before the temporaries are reserved above the items.
export ArrayConcat(env: mut runtime.Env, fp: u64): word.Value {
    argc := runtime.ArgCount(&*env, fp)
    t := runtime.Reserve(env, fp, 0, TmpCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return ConcatIn(env, fp, &t, argc)
}

/// Array.prototype.concat's steps over its temporaries `t`, for `argc` items: E waits in TmpV.
ConcatIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, argc: u32): word.Value {
    // 1. Let O be ? ToObject(this value).
    o := runtime.ToObject(env, runtime.ThisArg(&*env, fp))
    if word.IsSentinel(o) {
        return o
    }
    t.Store(mut *env.vs, TmpO, o)
    // 2. Let A be ? ArraySpeciesCreate(O, 0).
    a := SpeciesCreate(env, t.Load(&*env.vs, TmpO), 0)
    if word.IsSentinel(a) {
        return a
    }
    t.Store(mut *env.vs, TmpA, a)
    // 3. Let n be 0. 4. Prepend O to items. 5. For each element E of items:
    var n: u64 = 0
    for i in 0..argc +% 1 {
        e := if i == 0 { t.Load(&*env.vs, TmpO) } else { runtime.Arg(&*env, fp, i -% 1) }
        t.Store(mut *env.vs, TmpV, e)
        step := ConcatOne(env, t, n)
        if word.IsSentinel(step.r) {
            return step.r
        }
        n = step.n
    }
    // 6. Perform ? Set(A, "length", 𝔽(n), true). 7. Return A.
    r := SetLength(env, t.Load(&*env.vs, TmpA), n)
    return if word.IsSentinel(r) { r } else { t.Load(&*env.vs, TmpA) }
}

/// What one step of a filling loop did: a sentinel in `r` when it threw, else the next index `n`.
export struct Step {
    export r: word.Value
    export n: u64
}

/// A step that threw `r`.
export Threw(r: word.Value): Step {
    return Step(r: r, n: 0)
}

/// A step that went on to index `n`.
export Next(n: u64): Step {
    return Step(r: word.True, n: n)
}

// ECMA-262 23.1.3.2.1 IsConcatSpreadable (sec-isconcatspreadable)
/// Returns `word.True`, `word.False`, or a sentinel for rooted value `t[at]`.
IsConcatSpreadable(env: mut runtime.Env, t: &runtime.Temps, at: u64): word.Value {
    // 1. If O is not an Object, return false.
    o := t.Load(&*env.vs, at)
    if !word.IsObject(o) {
        return word.False
    }
    // 2. Let spreadable be ? Get(O, %Symbol.isConcatSpreadable%).
    if env.names.is_concat_spreadable != 0 {
        spreadable := runtime.GenericGetKeyed(env, o, word.EncodeSymbolUnchecked(env.names.is_concat_spreadable))
        if word.IsSentinel(spreadable) {
            return spreadable
        }
        // 3. If spreadable is not undefined, return ToBoolean(spreadable).
        if !word.IsUndefined(spreadable) {
            return runtime.ToBoolean(env, spreadable)
        }
    }
    // 4. Return ? IsArray(O).
    return IsArrayStatus(env, t.Load(&*env.vs, at))
}

/// 23.1.3.2 step 5 for the element E in TmpV of `t`, appended to A (TmpA) from index `n`: the next `n`, or a
/// sentinel.
ConcatOne(env: mut runtime.Env, t: &runtime.Temps, n: u64): Step {
    // a. Let spreadable be ? IsConcatSpreadable(E).
    spreadable := IsConcatSpreadable(env, t, TmpV)
    if word.IsSentinel(spreadable) {
        return Threw(spreadable)
    }
    if spreadable == word.False {
        // c. Else: i. NOTE: E is added as a single item. ii. If n >= 2^53 - 1, throw a TypeError exception.
        if n >= MaxSafeLength {
            return Threw(runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Concatenating past the maximum array length"))
        }
        // iii. Perform ? CreateDataPropertyOrThrow(A, ! ToString(𝔽(n)), E). iv. Set n to n + 1.
        r := CreateIndex(env, t.Load(&*env.vs, TmpA), n, t.Load(&*env.vs, TmpV))
        return if word.IsSentinel(r) { Threw(r) } else { Next(n +% 1) }
    }
    // b. If spreadable is true: i. Let len be ? LengthOfArrayLike(E).
    elem_v := t.Load(&*env.vs, TmpV)
    len := LengthOf(env, elem_v) else {
        return Threw(word.Exc)
    }
    // ii. If n + len > 2^53 - 1, throw a TypeError exception.
    if n +% len > MaxSafeLength {
        return Threw(runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Concatenating past the maximum array length"))
    }
    // iii. Let k be 0. iv. Repeat, while k < len: 1-3. If ? HasProperty(E, P), CreateDataPropertyOrThrow(A, n,
    // ? Get(E, P)). 4-5. Set n to n + 1 and k to k + 1.
    for k in 0..len {
        p := Poll(env, k)
        if word.IsSentinel(p) {
            return Threw(p)
        }
        if v := GetIfPresent(env, t, TmpV, k) {
            if word.IsSentinel(v) {
                return Threw(v)
            }
            r := CreateIndex(env, t.Load(&*env.vs, TmpA), n +% k, v)
            if word.IsSentinel(r) {
                return Threw(r)
            }
        }
    }
    return Next(n +% len)
}

// ECMA-262 23.1.3.28 Array.prototype.slice (sec-array.prototype.slice)
/// `Array.prototype.slice(start, end)`.
export ArraySlice(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, TmpCells, SliceIn)
}

/// Array.prototype.slice's steps over its temporaries `t`.
SliceIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let O be ? ToObject(this value). 2. Let len be ? LengthOfArrayLike(O).
    len := ThisObjLenIn(env, fp, t) else {
        return word.Exc
    }
    // 3-6. Let k be the relative start clamped to [0, len]. 7-10. Let final be the relative end, len when undefined.
    arg0 := runtime.Arg(&*env, fp, 0)
    k := RelativeArg(env, arg0, len, 0) else {
        return word.Exc
    }
    arg1 := runtime.Arg(&*env, fp, 1)
    end := RelativeArg(env, arg1, len, len) else {
        return word.Exc
    }
    // 11. Let count be max(final - k, 0). 12. Let A be ? ArraySpeciesCreate(O, count).
    count: u64 = if end > k { end -% k } else { 0 }
    a := SpeciesCreate(env, t.Load(&*env.vs, TmpO), count)
    if word.IsSentinel(a) {
        return a
    }
    t.Store(mut *env.vs, TmpA, a)
    // 13. Let n be 0. 14. Repeat, while k < final: a-c. If ? HasProperty(O, Pk), CreateDataPropertyOrThrow(A, n,
    // ? Get(O, Pk)). d-e. Set k to k + 1 and n to n + 1.
    for n in 0..count {
        p := Poll(env, n)
        if word.IsSentinel(p) {
            return p
        }
        if v := GetIfPresent(env, t, TmpO, k +% n) {
            if word.IsSentinel(v) {
                return v
            }
            r := CreateIndex(env, t.Load(&*env.vs, TmpA), n, v)
            if word.IsSentinel(r) {
                return r
            }
        }
    }
    // 15. Perform ? Set(A, "length", 𝔽(n), true). 16. Return A.
    r := SetLength(env, t.Load(&*env.vs, TmpA), count)
    return if word.IsSentinel(r) { r } else { t.Load(&*env.vs, TmpA) }
}
