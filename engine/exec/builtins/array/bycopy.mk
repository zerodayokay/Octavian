// Why: Implements the non-mutating `Array.prototype` methods (`toReversed`, `toSpliced`, `with`, `flat`, `flatMap`) that build new arrays without modifying the receiver.
// What: `ArrayToReversed`, `ArrayToSpliced`, `ArrayWith`, `ArrayFlat`, `ArrayFlatMap`.
// How: Allocates fresh target arrays via `ArrayCreate` and keeps receivers and targets rooted in `runtime.Temps`; `FlattenIntoArray` guards recursion depth against the native stack limit (`FlattenReserveBytes`), throwing `RangeError` before overflow.

import oct_heap.word
import runtime

/// The native stack FlattenIntoArray needs for one more level: its frame and the calls it makes before the next check.
const FlattenReserveBytes: u64 = 16384

// ECMA-262 23.1.3.33 Array.prototype.toReversed (sec-array.prototype.toreversed)
/// `Array.prototype.toReversed()`.
export ArrayToReversed(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, TmpCells, ToReversedIn)
}

/// Array.prototype.toReversed's steps over its temporaries `t`.
ToReversedIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let O be ? ToObject(this value). 2. Let len be ? LengthOfArrayLike(O). 3. Let A be ? ArrayCreate(len).
    len := ThisObjLenIn(env, fp, t) else {
        return word.Exc
    }
    a := NewArray(env, len)
    if word.IsSentinel(a) {
        return a
    }
    t.Store(mut *env.vs, TmpA, a)
    // 4. Let k be 0. 5. Repeat, while k < len: a. Let from be ! ToString(𝔽(len - k - 1)). b. Let Pk be ! ToString(𝔽(k)).
    // c. Let fromValue be ? Get(O, from). d. Perform ! CreateDataPropertyOrThrow(A, Pk, fromValue). e. Set k to k + 1.
    for k in 0..len {
        p := Poll(env, k)
        if word.IsSentinel(p) {
            return p
        }
        v := GetIndex(env, t.Load(&*env.vs, TmpO), len -% k -% 1)
        if word.IsSentinel(v) {
            return v
        }
        r := CreateIndex(env, t.Load(&*env.vs, TmpA), k, v)
        if word.IsSentinel(r) {
            return r
        }
    }
    // 6. Return A.
    return t.Load(&*env.vs, TmpA)
}

/// Copies `count` elements of O (TmpO of `t`) from index `from` into A (TmpA) from index `to` (Get, then
/// CreateDataPropertyOrThrow; holes read as undefined): `word.True` or a sentinel.
CopyRange(env: mut runtime.Env, t: &runtime.Temps, from: u64, to: u64, count: u64): word.Value {
    for i in 0..count {
        p := Poll(env, i)
        if word.IsSentinel(p) {
            return p
        }
        v := GetIndex(env, t.Load(&*env.vs, TmpO), from +% i)
        if word.IsSentinel(v) {
            return v
        }
        r := CreateIndex(env, t.Load(&*env.vs, TmpA), to +% i, v)
        if word.IsSentinel(r) {
            return r
        }
    }
    return word.True
}

// ECMA-262 23.1.3.35 Array.prototype.toSpliced (sec-array.prototype.tospliced)
/// `Array.prototype.toSpliced(start, skipCount, ...items)`: the argument count is read before the temporaries are
/// reserved above the items.
export ArrayToSpliced(env: mut runtime.Env, fp: u64): word.Value {
    argc := runtime.ArgCount(&*env, fp)
    t := runtime.Reserve(env, fp, 2, TmpCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return ToSplicedIn(env, fp, &t, argc)
}

/// Array.prototype.toSpliced's steps over its temporaries `t`, for `argc` arguments.
ToSplicedIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, argc: u32): word.Value {
    // 1. Let O be ? ToObject(this value). 2. Let len be ? LengthOfArrayLike(O).
    len := ThisObjLenIn(env, fp, t) else {
        return word.Exc
    }
    // 3-6. Let actualStart be the relative start clamped to [0, len].
    arg0 := runtime.Arg(&*env, fp, 0)
    start := RelativeArg(env, arg0, len, 0) else {
        return word.Exc
    }
    // 7. Let insertCount be the number of elements in items. 8-10. actualSkipCount as splice's.
    items := if argc > 2 { u64(argc) -% 2 } else { 0 }
    var skip: u64 = 0
    if argc == 1 {
        skip = len -% start
    } else if argc >= 2 {
        sc := runtime.ToIntegerOrInfinity(env, runtime.Arg(&*env, fp, 1)) else {
            return word.Exc
        }
        skip = RelativeIndex(if sc < 0.0 { 0.0 } else { sc }, len -% start)
    }
    // 11. Let newLen be len + insertCount - actualSkipCount. 12. If newLen > 2^53 - 1, throw a TypeError exception.
    new_len := len +% items -% skip
    if new_len > MaxSafeLength {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "toSpliced past the maximum array length")
    }
    // 13. Let A be ? ArrayCreate(newLen).
    a := NewArray(env, new_len)
    if word.IsSentinel(a) {
        return a
    }
    t.Store(mut *env.vs, TmpA, a)
    // 14-16. Let i be 0, r be actualStart + actualSkipCount; copy O's first actualStart elements.
    head := CopyRange(env, t, 0, 0, start)
    if word.IsSentinel(head) {
        return head
    }
    // 17. For each element E of items: a-c. CreateDataPropertyOrThrow(A, ! ToString(𝔽(i)), E); i + 1.
    for j in 0..items {
        r := CreateIndex(env, t.Load(&*env.vs, TmpA), start +% j, runtime.Arg(&*env, fp, Trunc[u32](j +% 2)))
        if word.IsSentinel(r) {
            return r
        }
    }
    // 18. Repeat, while i < newLen: a-e. A[i] is ? Get(O, r); i + 1, r + 1.
    tail := CopyRange(env, t, start +% skip, start +% items, new_len -% start -% items)
    // 19. Return A.
    return if word.IsSentinel(tail) { tail } else { t.Load(&*env.vs, TmpA) }
}

// ECMA-262 23.1.3.39 Array.prototype.with (sec-array.prototype.with)
/// `Array.prototype.with(index, value)`.
export ArrayWith(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, TmpCells, WithIn)
}

/// Array.prototype.with's steps over its temporaries `t`.
WithIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let O be ? ToObject(this value). 2. Let len be ? LengthOfArrayLike(O).
    len := ThisObjLenIn(env, fp, t) else {
        return word.Exc
    }
    // 3. Let relativeIndex be ? ToIntegerOrInfinity(index). 4-5. actualIndex is it, or len + it when negative.
    rel := runtime.ToIntegerOrInfinity(env, runtime.Arg(&*env, fp, 0)) else {
        return word.Exc
    }
    at := if rel >= 0.0 { rel } else { Cast[f64](len) + rel }
    // 6. If actualIndex >= len or actualIndex < 0, throw a RangeError exception.
    if at < 0.0 || at >= Cast[f64](len) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid index")
    }
    index := Cast[u64](at)
    // 7. Let A be ? ArrayCreate(len).
    a := NewArray(env, len)
    if word.IsSentinel(a) {
        return a
    }
    t.Store(mut *env.vs, TmpA, a)
    // 8-9. For each k < len: fromValue is value at actualIndex, else ? Get(O, Pk); ! CreateDataPropertyOrThrow(A, Pk,
    // fromValue).
    before := CopyRange(env, t, 0, 0, index)
    if word.IsSentinel(before) {
        return before
    }
    r := CreateIndex(env, t.Load(&*env.vs, TmpA), index, runtime.Arg(&*env, fp, 1))
    if word.IsSentinel(r) {
        return r
    }
    after := CopyRange(env, t, index +% 1, index +% 1, len -% index -% 1)
    // 10. Return A.
    return if word.IsSentinel(after) { after } else { t.Load(&*env.vs, TmpA) }
}

/// One FlattenIntoArray level's temporaries: its source and the element in hand. flat's and flatMap's own temporaries
/// start with the same two (O is the first level's source), then the target A.
const FlSource: u64 = 0
const FlElement: u64 = 1
const FlTarget: u64 = 2
const FlLevelCells: u64 = 2
const FlCells: u64 = 3

// ECMA-262 23.1.3.13.1 FlattenIntoArray (sec-flattenintoarray)
/// Appends the `len` elements of level `l`'s source to the target (FlTarget of `t`) from `start`, flattening nested
/// arrays `depth` levels (+inf for any), each element through the mapper (the frame's argument 0, its this argument
/// 1) when `mapping`: the next target index, or a sentinel.
Flatten(env: mut runtime.Env, fp: u64, t: &runtime.Temps, l: &runtime.Temps, len: u64, start: u64, depth: f64, mapping: bool): Step {
    // Check remaining native stack before recursing one level, throwing `RangeError` on exhaustion.
    room := StackRoomFor(env, FlattenReserveBytes)
    if word.IsSentinel(room) {
        return Threw(room)
    }
    // 1-2. Assert: if mapper is present, depth is 1. 3. Let targetIndex be start. 4. Let sourceIndex be +0𝔽.
    var target_index := start
    // 5. Repeat, while ℝ(sourceIndex) < sourceLen:
    for k in 0..len {
        p := Poll(env, k)
        if word.IsSentinel(p) {
            return Threw(p)
        }
        // a. Let P be ! ToString(sourceIndex). b. Let exists be ? HasProperty(source, P). c. If exists is true:
        // i. Let element be ? Get(source, P).
        var element := GetIfPresent(env, l, FlSource, k) else {
            continue
        }
        if word.IsSentinel(element) {
            return Threw(element)
        }
        // ii. If mapper is present: 1. Set element to ? Call(mapper, thisArg, « element, sourceIndex, source »).
        if mapping {
            args := [element, Num(k), l.Load(&*env.vs, FlSource)]
            element = runtime.Call(env, runtime.Arg(&*env, fp, 0), runtime.Arg(&*env, fp, 1), args[..])
            if word.IsSentinel(element) {
                return Threw(element)
            }
        }
        l.Store(mut *env.vs, FlElement, element)
        step := FlattenElement(env, fp, t, l, target_index, depth)
        if word.IsSentinel(step.r) {
            return step
        }
        target_index = step.n
        // d. Set sourceIndex to sourceIndex + 1𝔽.
    }
    // 6. Return targetIndex.
    return Next(target_index)
}

/// FlattenIntoArray step 5.c.iii to vi for the element in FlElement of level `l`, at target index `target_index`: the
/// next target index, or a sentinel.
FlattenElement(env: mut runtime.Env, fp: u64, t: &runtime.Temps, l: &runtime.Temps, target_index: u64, depth: f64): Step {
    // iii. Let shouldFlatten be false. iv. If depth > 0, set shouldFlatten to ? IsArray(element).
    var should_flatten := false
    if depth > 0.0 {
        is_arr := IsArrayStatus(env, l.Load(&*env.vs, FlElement))
        if word.IsSentinel(is_arr) {
            return Threw(is_arr)
        }
        should_flatten = is_arr == word.True
    }
    if should_flatten {
        // v. If shouldFlatten is true: 1-2. newDepth is depth - 1 (+inf stays). 3. Let elementLen be ?
        // LengthOfArrayLike(element). 4. Set targetIndex to ? FlattenIntoArray(target, element, elementLen,
        // targetIndex, newDepth): a level of its own, its source the element.
        elem_v := l.Load(&*env.vs, FlElement)
        element_len := LengthOf(env, elem_v) else {
            return Threw(word.Exc)
        }
        nested := runtime.Reserve(env, fp, 0, FlLevelCells) else {
            return Threw(word.Exc)
        }
        nested.Store(mut *env.vs, FlSource, l.Load(&*env.vs, FlElement))
        defer runtime.Release(env, nested)
        return Flatten(env, fp, t, &nested, element_len, target_index, depth - 1.0, false)
    }
    // vi. Else: 1. If targetIndex >= 2^53 - 1, throw a TypeError exception. 2. Perform ?
    // CreateDataPropertyOrThrow(target, ! ToString(𝔽(targetIndex)), element). 3. Set targetIndex to + 1.
    if target_index >= MaxSafeLength {
        return Threw(runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Flattening past the maximum array length"))
    }
    r := CreateIndex(env, t.Load(&*env.vs, FlTarget), target_index, l.Load(&*env.vs, FlElement))
    return if word.IsSentinel(r) { Threw(r) } else { Next(target_index +% 1) }
}

// ECMA-262 23.1.3.13 Array.prototype.flat (sec-array.prototype.flat)
/// `Array.prototype.flat(depth)`.
export ArrayFlat(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, FlCells, FlatIn)
}

/// Array.prototype.flat's steps over its temporaries `t` (O in FlSource, A in FlTarget).
FlatIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let O be ? ToObject(this value). 2. Let sourceLen be ? LengthOfArrayLike(O).
    len := ThisObjLenIn(env, fp, t) else {
        return word.Exc
    }
    // 3. Let depthNum be 1. 4. If depth is not undefined: a. Set depthNum to ? ToIntegerOrInfinity(depth). b. If
    // depthNum < 0, set depthNum to 0.
    var depth := 1.0
    d := runtime.Arg(&*env, fp, 0)
    if !word.IsUndefined(d) {
        depth = runtime.ToIntegerOrInfinity(env, d) else {
            return word.Exc
        }
        if depth < 0.0 {
            depth = 0.0
        }
    }
    // 5. Let A be ? ArraySpeciesCreate(O, 0).
    a := SpeciesCreate(env, t.Load(&*env.vs, FlSource), 0)
    if word.IsSentinel(a) {
        return a
    }
    t.Store(mut *env.vs, FlTarget, a)
    // 6. Perform ? FlattenIntoArray(A, O, sourceLen, 0, depthNum). 7. Return A.
    r := Flatten(env, fp, t, t, len, 0, depth, false)
    return if word.IsSentinel(r.r) { r.r } else { t.Load(&*env.vs, FlTarget) }
}

// ECMA-262 23.1.3.14 Array.prototype.flatMap (sec-array.prototype.flatmap)
/// `Array.prototype.flatMap(mapper, thisArg)`.
export ArrayFlatMap(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, FlCells, FlatMapIn)
}

/// Array.prototype.flatMap's steps over its temporaries `t` (O in FlSource, A in FlTarget).
FlatMapIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let O be ? ToObject(this value). 2. Let sourceLen be ? LengthOfArrayLike(O). 3. If IsCallable(mapper) is
    // false, throw a TypeError exception.
    len := ThisObjLenIn(env, fp, t) else {
        return word.Exc
    }
    if !IsCallable(env, runtime.Arg(&*env, fp, 0)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "flatMap mapper is not a function")
    }
    // 4. Let A be ? ArraySpeciesCreate(O, 0).
    a := SpeciesCreate(env, t.Load(&*env.vs, FlSource), 0)
    if word.IsSentinel(a) {
        return a
    }
    t.Store(mut *env.vs, FlTarget, a)
    // 5. Perform ? FlattenIntoArray(A, O, sourceLen, 0, 1, mapper, thisArg). 6. Return A.
    r := Flatten(env, fp, t, t, len, 0, 1.0, true)
    return if word.IsSentinel(r.r) { r.r } else { t.Load(&*env.vs, FlTarget) }
}
