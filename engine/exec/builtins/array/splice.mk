// Why: Implements in-place array mutation methods `splice`, `reverse`, `fill`, and `copyWithin`.
// What: `ArraySplice`, `ArrayReverse`, `Thrown`, `ArrayFill`, `ArrayCopyWithin`.
// How: Follows ECMA-262 step order (including backward copy direction on overlapping `copyWithin` ranges), routes reads/writes/deletes through `ops.mk` fast paths, and polls interrupts in every loop.

import oct_heap.word
import runtime

// ECMA-262 23.1.3.31 Array.prototype.splice (sec-array.prototype.splice)
/// `Array.prototype.splice(start, skipCount, ...items)`: the argument count is read before the temporaries are
/// reserved above the items.
export ArraySplice(env: mut runtime.Env, fp: u64): word.Value {
    argc := runtime.ArgCount(&*env, fp)
    t := runtime.Reserve(env, fp, 2, TmpCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return SpliceIn(env, fp, &t, argc)
}

/// Array.prototype.splice's steps over its temporaries `t`, for `argc` arguments.
SpliceIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, argc: u32): word.Value {
    // 1. Let O be ? ToObject(this value). 2. Let len be ? LengthOfArrayLike(O).
    len := ThisObjLenIn(env, fp, t) else {
        return word.Exc
    }
    // 3-6. Let actualStart be the relative start clamped to [0, len].
    arg0 := runtime.Arg(&*env, fp, 0)
    start := RelativeArg(env, arg0, len, 0) else {
        return word.Exc
    }
    // 7. Let itemCount be the number of elements in items.
    items := if argc > 2 { u64(argc) -% 2 } else { 0 }
    // 8. If start is not present, let actualSkipCount be 0. 9. Else if skipCount is not present, let it be len -
    // actualStart. 10. Else: a. Let sc be ? ToIntegerOrInfinity(skipCount). b. Clamp it to [0, len - actualStart].
    var skip: u64 = 0
    if argc == 1 {
        skip = len -% start
    } else if argc >= 2 {
        sc := runtime.ToIntegerOrInfinity(env, runtime.Arg(&*env, fp, 1)) else {
            return word.Exc
        }
        skip = RelativeIndex(if sc < 0.0 { 0.0 } else { sc }, len -% start)
    }
    // 11. If len + itemCount - actualSkipCount > 2^53 - 1, throw a TypeError exception.
    if len +% items -% skip > MaxSafeLength {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Splicing past the maximum array length")
    }
    // 12. Let A be ? ArraySpeciesCreate(O, actualSkipCount).
    a := SpeciesCreate(env, t.Load(&*env.vs, TmpO), skip)
    if word.IsSentinel(a) {
        return a
    }
    t.Store(mut *env.vs, TmpA, a)
    // 13-16. Copy the removed elements into A and set A's length.
    r := CopyRemoved(env, t, start, skip)
    if word.IsSentinel(r) {
        return r
    }
    // 17-19. Shift the elements after the removed ones to their places.
    m := ShiftForItems(env, t, len, start, skip, items)
    if word.IsSentinel(m) {
        return m
    }
    // 20. For each element E of items: a. Perform ? Set(O, ! ToString(𝔽(k)), E, true). b. Set k to k + 1.
    for i in 0..items {
        w := SetIndex(env, t.Load(&*env.vs, TmpO), start +% i, runtime.Arg(&*env, fp, Trunc[u32](i +% 2)))
        if word.IsSentinel(w) {
            return w
        }
    }
    // 21. Perform ? Set(O, "length", 𝔽(len - actualSkipCount + itemCount), true). 22. Return A.
    n := SetLength(env, t.Load(&*env.vs, TmpO), len -% skip +% items)
    return if word.IsSentinel(n) { n } else { t.Load(&*env.vs, TmpA) }
}

/// 23.1.3.31 steps 13 to 16: the `skip` elements from `start` of O (TmpO of `t`) become A's (TmpA), then A's `length`
/// is set.
CopyRemoved(env: mut runtime.Env, t: &runtime.Temps, start: u64, skip: u64): word.Value {
    // 13. Let k be 0. 14. Repeat, while k < actualSkipCount: a. Let from be actualStart + k. b. If ? HasProperty(O,
    // from): i. Let fromValue be ? Get(O, from). ii. Perform ? CreateDataPropertyOrThrow(A, k, fromValue).
    for k in 0..skip {
        p := Poll(env, k)
        if word.IsSentinel(p) {
            return p
        }
        if v := GetIfPresent(env, t, TmpO, start +% k) {
            if word.IsSentinel(v) {
                return v
            }
            r := CreateIndex(env, t.Load(&*env.vs, TmpA), k, v)
            if word.IsSentinel(r) {
                return r
            }
        }
    }
    // 15. Perform ? Set(A, "length", 𝔽(actualSkipCount), true).
    return SetLength(env, t.Load(&*env.vs, TmpA), skip)
}

/// 23.1.3.31 steps 17 to 19: the elements of O (TmpO of `t`) after the removed ones move left (fewer items than
/// removed, deleting the tail) or right (more items), each with MoveIndex.
ShiftForItems(env: mut runtime.Env, t: &runtime.Temps, len: u64, start: u64, skip: u64, items: u64): word.Value {
    if items < skip {
        // 18. a. Let k be actualStart. b. Repeat, while k < (len - actualSkipCount): from = k + skip, to = k + items.
        for k in start..len -% skip {
            p := Poll(env, k)
            if word.IsSentinel(p) {
                return p
            }
            r := MoveIndex(env, t, TmpO, k +% skip, k +% items)
            if word.IsSentinel(r) {
                return r
            }
        }
        // c. Let k be len. d. Repeat, while k > (len - actualSkipCount + itemCount): DeletePropertyOrThrow(O, k - 1).
        var k := len
        for k > len -% skip +% items {
            p := Poll(env, k)
            if word.IsSentinel(p) {
                return p
            }
            d := DeleteIndex(env, t.Load(&*env.vs, TmpO), k -% 1)
            if word.IsSentinel(d) {
                return d
            }
            k -= 1
        }
    } else if items > skip {
        // 19. a. Let k be (len - actualSkipCount). b. Repeat, while k > actualStart: from = k + skip - 1, to = k +
        // items - 1.
        var k := len -% skip
        for k > start {
            p := Poll(env, k)
            if word.IsSentinel(p) {
                return p
            }
            r := MoveIndex(env, t, TmpO, k +% skip -% 1, k +% items -% 1)
            if word.IsSentinel(r) {
                return r
            }
            k -= 1
        }
    }
    return word.True
}

// ECMA-262 23.1.3.26 Array.prototype.reverse (sec-array.prototype.reverse)
/// `Array.prototype.reverse()`.
export ArrayReverse(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, TmpCells, ReverseIn)
}

/// Array.prototype.reverse's steps over its temporaries `t`.
ReverseIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let O be ? ToObject(this value). 2. Let len be ? LengthOfArrayLike(O).
    len := ThisObjLenIn(env, fp, t) else {
        return word.Exc
    }
    // 3. Let middle be floor(len / 2). 4. Let lower be 0. 5. Repeat, while lower != middle:
    middle := len / 2
    for lower in 0..middle {
        p := Poll(env, lower)
        if word.IsSentinel(p) {
            return p
        }
        // a. Let upper be len - lower - 1. b-c. Let upperP and lowerP be their keys.
        r := SwapIndexes(env, t, lower, len -% lower -% 1)
        if word.IsSentinel(r) {
            return r
        }
    }
    // 6. Return O.
    return t.Load(&*env.vs, TmpO)
}

/// 23.1.3.26 steps 5.d to 5.k for `lower` and `upper` of O (TmpO of `t`): each present value moves to the other
/// index, an absent one deletes there. lowerValue waits in TmpV while upperValue is read.
SwapIndexes(env: mut runtime.Env, t: &runtime.Temps, lower: u64, upper: u64): word.Value {
    // d. Let lowerExists be ? HasProperty(O, lowerP). e. If lowerExists, let lowerValue be ? Get(O, lowerP).
    lv := GetIfPresent(env, t, TmpO, lower)
    if e := Thrown(lv) {
        return e
    }
    lower_exists := lv.IsSome()
    t.Store(mut *env.vs, TmpV, lv else { word.Undefined })
    // f. Let upperExists be ? HasProperty(O, upperP). g. If upperExists, let upperValue be ? Get(O, upperP).
    uv := GetIfPresent(env, t, TmpO, upper)
    if e := Thrown(uv) {
        return e
    }
    // h-k. Both: set both. Only upper: set lower, delete upper. Only lower: delete lower, set upper. Neither: nothing.
    if !lower_exists && uv.IsNone() {
        return word.True
    }
    r := PutOrDelete(env, t.Load(&*env.vs, TmpO), lower, uv)
    if word.IsSentinel(r) {
        return r
    }
    if lower_exists {
        return SetIndex(env, t.Load(&*env.vs, TmpO), upper, t.Load(&*env.vs, TmpV))
    }
    return DeleteIndex(env, t.Load(&*env.vs, TmpO), upper)
}

/// The sentinel a GetIfPresent result carries, if any.
export Thrown(v: ?word.Value): ?word.Value {
    if x := v {
        if word.IsSentinel(x) {
            return some(x)
        }
    }
    return none
}

/// Set(O, k, v, true) for a present value, DeletePropertyOrThrow(O, k) for an absent one.
PutOrDelete(env: mut runtime.Env, o: word.Value, k: u64, v: ?word.Value): word.Value {
    if x := v {
        return SetIndex(env, o, k, x)
    }
    return DeleteIndex(env, o, k)
}

// ECMA-262 23.1.3.7 Array.prototype.fill (sec-array.prototype.fill)
/// `Array.prototype.fill(value, start, end)`.
export ArrayFill(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 3, 1, FillIn)
}

/// Array.prototype.fill's steps over its temporaries `t`.
FillIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let O be ? ToObject(this value). 2. Let len be ? LengthOfArrayLike(O).
    len := ThisObjLenIn(env, fp, t) else {
        return word.Exc
    }
    // 3-6. Let k be the relative start clamped to [0, len]. 7-10. Let final be the relative end, len when undefined.
    arg1 := runtime.Arg(&*env, fp, 1)
    k := RelativeArg(env, arg1, len, 0) else {
        return word.Exc
    }
    arg2 := runtime.Arg(&*env, fp, 2)
    end := RelativeArg(env, arg2, len, len) else {
        return word.Exc
    }
    if k < end {
        if result := FillDense(env, fp, t, k, end) {
            return result
        }
    }
    // 11. Repeat, while k < final: a. Let Pk be ! ToString(𝔽(k)). b. Perform ? Set(O, Pk, value, true). c. k + 1.
    for i in k..end {
        p := Poll(env, i)
        if word.IsSentinel(p) {
            return p
        }
        r := SetIndex(env, t.Load(&*env.vs, TmpO), i, runtime.Arg(&*env, fp, 0))
        if word.IsSentinel(r) {
            return r
        }
    }
    // 12. Return O.
    return t.Load(&*env.vs, TmpO)
}

// ECMA-262 23.1.3.4 Array.prototype.copyWithin (sec-array.prototype.copywithin)
/// `Array.prototype.copyWithin(target, start, end)`.
export ArrayCopyWithin(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 3, 1, CopyWithinIn)
}

/// Array.prototype.copyWithin's steps over its temporaries `t`.
CopyWithinIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let O be ? ToObject(this value). 2. Let len be ? LengthOfArrayLike(O).
    len := ThisObjLenIn(env, fp, t) else {
        return word.Exc
    }
    // 3-5. Let to be the relative target. 6-8. Let from be the relative start. 9-11. Let final be the relative end.
    arg0 := runtime.Arg(&*env, fp, 0)
    to := RelativeArg(env, arg0, len, 0) else {
        return word.Exc
    }
    arg1 := runtime.Arg(&*env, fp, 1)
    from := RelativeArg(env, arg1, len, 0) else {
        return word.Exc
    }
    arg2 := runtime.Arg(&*env, fp, 2)
    end := RelativeArg(env, arg2, len, len) else {
        return word.Exc
    }
    // 12. Let count be min(final - from, len - to).
    var count: u64 = if end > from { end -% from } else { 0 }
    if len -% to < count {
        count = len -% to
    }
    // 13. If from < to and to < from + count: a. Let direction be -1. b-c. from and to start at their last index.
    backward := from < to && to < from +% count
    // 15. Repeat, while count > 0: a-e. Move from `from` to `to`, then step both by direction.
    for i in 0..count {
        p := Poll(env, i)
        if word.IsSentinel(p) {
            return p
        }
        off := if backward { count -% 1 -% i } else { i }
        r := MoveIndex(env, t, TmpO, from +% off, to +% off)
        if word.IsSentinel(r) {
            return r
        }
    }
    // 16. Return O.
    return t.Load(&*env.vs, TmpO)
}
