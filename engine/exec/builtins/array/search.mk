// Why: Implements `Array.prototype` search and indexed lookup methods (`indexOf`, `lastIndexOf`, `includes`, `at`).
// What: `ArrayIndexOf`, `ArrayLastIndexOf`, `ArrayIncludes`, `ArrayAt`.
// How: Resolves relative indices against `LengthOfArrayLike`, takes O(1) reads on lattice arrays with fast `Int32`/word equality checks before full `IsStrictlyEqual`/`SameValueZero`, and polls interrupts in search loops.

import oct_heap.word
import runtime

/// IsStrictlyEqual (`zero` false) or SameValueZero (`zero` true) of `x` and `y`: one word compare for two Int32s or
/// two identical non-Number words, else the runtime's comparison. True, False or a sentinel.
Equal(env: mut runtime.Env, x: word.Value, y: word.Value, zero: bool): word.Value {
    if word.IsInt32(x) && word.IsInt32(y) {
        return word.BoxBool(x == y)
    }
    return if zero { runtime.SameValueZero(env, x, y) } else { runtime.IsStrictlyEqual(env, x, y) }
}

/// The start index of indexOf and includes (23.1.3.17 steps 4 to 9): `fromIndex` relative to `len`, or none when
/// it is +inf (nothing to search) or a conversion threw (`threw`).
struct From {
    k: u64
    empty: bool
    threw: bool
}

/// 23.1.3.17 steps 4 to 9 for argument `from_arg`.
FromIndex(env: mut runtime.Env, from_arg: word.Value, len: u64): From {
    // 4. Let n be ? ToIntegerOrInfinity(fromIndex). 5. Assert: if fromIndex is undefined, then n is 0.
    n := runtime.ToIntegerOrInfinity(env, from_arg) else {
        return From(k: 0, empty: true, threw: true)
    }
    // 6. If n = +inf, return -1. 7. Else if n = -inf, set n to 0. 8-9. k is n, or len + n clamped at 0 when n < 0.
    if n >= Cast[f64](len) {
        return From(k: len, empty: true, threw: false)
    }
    return From(k: RelativeIndex(n, len), empty: false, threw: false)
}

// ECMA-262 23.1.3.17 Array.prototype.indexOf (sec-array.prototype.indexof)
/// `Array.prototype.indexOf(searchElement, fromIndex)`.
export ArrayIndexOf(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, 1, IndexOfIn)
}

/// Array.prototype.indexOf's steps over its temporaries `t`.
IndexOfIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let O be ? ToObject(this value). 2. Let len be ? LengthOfArrayLike(O).
    len := ThisObjLenIn(env, fp, t) else {
        return word.Exc
    }
    // 3. If len = 0, return -1𝔽.
    if len == 0 {
        return word.BoxInt32(-1)
    }
    f := FromIndex(env, runtime.Arg(&*env, fp, 1), len)
    if f.threw {
        return word.Exc
    }
    // 10. Repeat, while k < len: a. Let kPresent be ? HasProperty(O, ! ToString(𝔽(k))). b. If kPresent is true:
    // i. Let elementK be ? Get(O, ! ToString(𝔽(k))). ii. If IsStrictlyEqual(searchElement, elementK) is true, return
    // 𝔽(k). c. Set k to k + 1.
    for k in f.k..len {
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
        eq := Equal(env, runtime.Arg(&*env, fp, 0), v, false)
        if eq != word.False {
            return if eq == word.True { Num(k) } else { eq }
        }
    }
    // 11. Return -1𝔽.
    return word.BoxInt32(-1)
}

// ECMA-262 23.1.3.20 Array.prototype.lastIndexOf (sec-array.prototype.lastindexof)
/// `Array.prototype.lastIndexOf(searchElement, fromIndex)`.
export ArrayLastIndexOf(env: mut runtime.Env, fp: u64): word.Value {
    // Whether fromIndex is present is read before the temporaries are reserved (ArgCount then counts them too).
    has_from := runtime.ArgCount(&*env, fp) >= 2
    t := runtime.Reserve(env, fp, 2, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return LastIndexOfIn(env, fp, &t, has_from)
}

/// Array.prototype.lastIndexOf's steps over its temporaries `t`.
LastIndexOfIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, has_from: bool): word.Value {
    // 1. Let O be ? ToObject(this value). 2. Let len be ? LengthOfArrayLike(O). 3. If len = 0, return -1𝔽.
    len := ThisObjLenIn(env, fp, t) else {
        return word.Exc
    }
    if len == 0 {
        return word.BoxInt32(-1)
    }
    // 4. If fromIndex is present, let n be ? ToIntegerOrInfinity(fromIndex); else let n be len - 1.
    var n := Cast[f64](len) - 1.0
    if has_from {
        n = runtime.ToIntegerOrInfinity(env, runtime.Arg(&*env, fp, 1)) else {
            return word.Exc
        }
    }
    // 5. If n = -inf, return -1𝔽. 6. If n >= 0, let k be min(n, len - 1). 7. Else, let k be len + n.
    var top: u64 = 0
    if n >= 0.0 {
        top = if n >= Cast[f64](len) - 1.0 { len } else { Cast[u64](n) +% 1 }
    } else {
        r := Cast[f64](len) + n
        if r < 0.0 {
            return word.BoxInt32(-1)
        }
        top = Cast[u64](r) +% 1
    }
    // 8. Repeat, while k >= 0: a-b. If ? HasProperty(O, k) and IsStrictlyEqual(searchElement, ? Get(O, k)), return
    // 𝔽(k). c. Set k to k - 1.
    var i := top
    for i > 0 {
        p := Poll(env, i)
        if word.IsSentinel(p) {
            return p
        }
        i -= 1
        v := GetIfPresent(env, t, TmpO, i) else {
            continue
        }
        if word.IsSentinel(v) {
            return v
        }
        eq := Equal(env, runtime.Arg(&*env, fp, 0), v, false)
        if eq != word.False {
            return if eq == word.True { Num(i) } else { eq }
        }
    }
    // 9. Return -1𝔽.
    return word.BoxInt32(-1)
}

// ECMA-262 23.1.3.16 Array.prototype.includes (sec-array.prototype.includes)
/// `Array.prototype.includes(searchElement, fromIndex)`.
export ArrayIncludes(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, 1, IncludesIn)
}

/// Array.prototype.includes's steps over its temporaries `t`.
IncludesIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let O be ? ToObject(this value). 2. Let len be ? LengthOfArrayLike(O). 3. If len = 0, return false.
    len := ThisObjLenIn(env, fp, t) else {
        return word.Exc
    }
    if len == 0 {
        return word.False
    }
    // 4-9. The start index, as indexOf's.
    f := FromIndex(env, runtime.Arg(&*env, fp, 1), len)
    if f.threw {
        return word.Exc
    }
    // 10. Repeat, while k < len: a. Let elementK be ? Get(O, ! ToString(𝔽(k))). b. If SameValueZero(searchElement,
    // elementK) is true, return true. c. Set k to k + 1.
    for k in f.k..len {
        p := Poll(env, k)
        if word.IsSentinel(p) {
            return p
        }
        v := GetIndex(env, t.Load(&*env.vs, TmpO), k)
        if word.IsSentinel(v) {
            return v
        }
        eq := Equal(env, runtime.Arg(&*env, fp, 0), v, true)
        if eq != word.False {
            return eq
        }
    }
    // 11. Return false.
    return word.False
}

// ECMA-262 23.1.3.1 Array.prototype.at (sec-array.prototype.at)
/// `Array.prototype.at(index)`.
export ArrayAt(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, 1, AtIn)
}

/// Array.prototype.at's steps over its temporaries `t`.
AtIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let O be ? ToObject(this value). 2. Let len be ? LengthOfArrayLike(O).
    len := ThisObjLenIn(env, fp, t) else {
        return word.Exc
    }
    // 3. Let relativeIndex be ? ToIntegerOrInfinity(index).
    rel := runtime.ToIntegerOrInfinity(env, runtime.Arg(&*env, fp, 0)) else {
        return word.Exc
    }
    // 4. If relativeIndex >= 0, let k be relativeIndex. 5. Else, let k be len + relativeIndex.
    k := if rel >= 0.0 { rel } else { Cast[f64](len) + rel }
    // 6. If k < 0 or k >= len, return undefined. 7. Return ? Get(O, ! ToString(𝔽(k))).
    if k < 0.0 || k >= Cast[f64](len) {
        return word.Undefined
    }
    return GetIndex(env, t.Load(&*env.vs, TmpO), Cast[u64](k))
}
