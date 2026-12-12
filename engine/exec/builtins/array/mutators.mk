// Why: Implements `Array.prototype` stack and queue mutators (`push`, `pop`, `shift`, `unshift`) and `MoveIndex`.
// What: `ArrayPush`, `ArrayPop`, `ArrayShift`, `MoveIndex`, `ArrayUnshift`.
// How: Takes O(1) amortized `elements` store fast paths when the receiver is a plain writable lattice array with element-free prototypes, and falls back to specification property operations over `runtime.Temps` otherwise.

import oct_heap.stack
import oct_heap.word
import oct_object.elements
import oct_object.shape
import oct_object.cell
import runtime

/// The most arguments `unshift`'s fast path copies out of its frame (a stack buffer); more take the generic steps.
const UnshiftFastMax: u32 = 16

/// The fast path's array for `o`: an array of the fast write path whose prototypes hold no elements, else none.
FastPlain(env: mut runtime.Env, o: word.Value): ?u32 {
    arr := FastArray(env, o) else {
        return none
    }
    return if ProtosElementFree(env, arr) { some(arr) } else { none }
}

// ECMA-262 23.1.3.23 Array.prototype.push (sec-array.prototype.push)
/// `Array.prototype.push(...items)`: a fast array takes PushFast with no temporary (`this` and the items stay in the
/// frame, and nothing there runs script); any other receiver reserves one above the items.
export ArrayPush(env: mut runtime.Env, fp: u64): word.Value {
    // 3. Let argCount be the number of elements in items.
    argc := runtime.ArgCount(&*env, fp)
    if argc == 1 {
        receiver := runtime.ThisArg(&*env, fp)
        if len := runtime.TryPushElement(env, receiver, runtime.Arg(&*env, fp, 0)) {
            runtime.ObservePush(env, word.RefIndex(runtime.ThisArg(&*env, fp)))
            return Num(u64(len))
        }
    }
    if r := PushFast(env, fp, u64(argc)) {
        return r
    }
    t := runtime.Reserve(env, fp, 0, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return PushIn(env, fp, &t, u64(argc))
}

/// Steps 1 to 7 on an array of the fast write path whose prototypes hold no elements: each item stored in place, the
/// length following (10.4.2.1 step 2.i), so step 6 is done with it; none for any other receiver or a length past
/// 2^32 - 1. The array is read from the frame's `this` again after each store, which may grow the store.
PushFast(env: mut runtime.Env, fp: u64, argc: u64): ?word.Value {
    this_v := runtime.ThisArg(&*env, fp)
    arr := FastPlain(env, this_v) else {
        return none
    }
    len := u64(ArrayLen(env, arr))
    if len +% argc > MaxIndex +% 1 {
        return none
    }
    var h := runtime.HeapOf(mut *env.s)
    for i in 0..argc {
        // The frame's argument cell, read beside the heap view (arguments follow the fixed cells).
        // OCT: SetElement may grow the store, an allocation inside the elements layer holding the item across the call.
        v := env.vs.ReadFrameCell(fp, stack.CellArgsBase +% i)
        _ = elements.SetElement(mut h, word.RefIndex(env.vs.ReadFrameCell(fp, stack.CellThis)), Trunc[u32](len +% i), v) else {
            return some(runtime.InternalIn(env))
        }
    }
    if !elements.SetArrayLengthField(mut h, word.RefIndex(env.vs.ReadFrameCell(fp, stack.CellThis)), Trunc[u32](len +% argc)) {
        return some(runtime.InternalIn(env))
    }
    if argc == 1 { runtime.ObservePush(env, word.RefIndex(env.vs.ReadFrameCell(fp, stack.CellThis))) }
    return some(Num(len +% argc))
}

/// Array.prototype.push's steps over its temporaries `t`, for `argc` items, on the generic paths.
PushIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, argc: u64): word.Value {
    // 1. Let O be ? ToObject(this value). 2. Let len be ? LengthOfArrayLike(O).
    len := ThisObjLenIn(env, fp, t) else {
        return word.Exc
    }
    // 4. If len + argCount > 2^53 - 1, throw a TypeError exception.
    if len +% argc > MaxSafeLength {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Pushing past the maximum array length")
    }
    // 5. For each element E of items: a. Perform ? Set(O, ! ToString(𝔽(len)), E, true). b. Set len to len + 1.
    for i in 0..argc {
        r := SetIndex(env, t.Load(&*env.vs, TmpO), len +% i, runtime.Arg(&*env, fp, Trunc[u32](i)))
        if word.IsSentinel(r) {
            return r
        }
    }
    // 6. Perform ? Set(O, "length", 𝔽(len), true). 7. Return 𝔽(len).
    r := SetLength(env, t.Load(&*env.vs, TmpO), len +% argc)
    return if word.IsSentinel(r) { r } else { Num(len +% argc) }
}

// ECMA-262 23.1.3.22 Array.prototype.pop (sec-array.prototype.pop)
/// `Array.prototype.pop()`.
export ArrayPop(env: mut runtime.Env, fp: u64): word.Value {
    receiver := runtime.ThisArg(&*env, fp)
    if word.IsObject(receiver) {
        var h := runtime.HeapOf(mut *env.s)
        arr := word.RefIndex(env.vs.ReadFrameCell(fp, stack.CellThis))
        rec := env.ss.GetShape(h.ShapeId(arr))
        if rec.instance_type == cell.InstanceArray && shape.LengthWritable(rec.flags) &&
            (rec.flags & (shape.ShapeFlagExtensible | shape.ShapeFlagIsPrototype | shape.ShapeFlagHasWatched)) == shape.ShapeFlagExtensible {
            if v := elements.PopOwn(mut h, arr) {
                return if word.IsSentinel(v) { runtime.InternalIn(env) } else { v }
            }
        }
    }
    return runtime.WithTemps(env, fp, 0, TmpCells, PopIn)
}

/// Array.prototype.pop's steps over its temporaries `t`: the element waits in TmpV.
PopIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let O be ? ToObject(this value). 2. Let len be ? LengthOfArrayLike(O).
    len := ThisObjLenIn(env, fp, t) else {
        return word.Exc
    }
    // 3. If len = 0: a. Perform ? Set(O, "length", +0𝔽, true). b. Return undefined.
    if len == 0 {
        r := SetLength(env, t.Load(&*env.vs, TmpO), 0)
        return if word.IsSentinel(r) { r } else { word.Undefined }
    }
    // 4. Else: a. Assert: len > 0. b. Let newLen be 𝔽(len - 1). c. Let index be ! ToString(newLen).
    index := len -% 1
    // The fast path: a present last element of a plain array is read and dropped by one length store.
    if arr := FastPlain(env, t.Load(&*env.vs, TmpO)) {
        flags := LookAt(env, arr).flags
        var h := runtime.HeapOf(mut *env.s)
        // The element waits in TmpV: a shortening may replace the store with a smaller allocation.
        t.Store(mut *env.vs, TmpV, elements.GetElement(&h, arr, Trunc[u32](index)) else { word.Undefined })
        _ = elements.SetArrayLength(mut h, arr, Trunc[u32](index), flags) else {
            return runtime.InternalIn(env)
        }
        return t.Load(&*env.vs, TmpV)
    }
    // d. Let element be ? Get(O, index).
    element := GetIndex(env, t.Load(&*env.vs, TmpO), index)
    if word.IsSentinel(element) {
        return element
    }
    t.Store(mut *env.vs, TmpV, element)
    // e. Perform ? DeletePropertyOrThrow(O, index).
    d := DeleteIndex(env, t.Load(&*env.vs, TmpO), index)
    if word.IsSentinel(d) {
        return d
    }
    // f. Perform ? Set(O, "length", newLen, true). g. Return element.
    r := SetLength(env, t.Load(&*env.vs, TmpO), index)
    return if word.IsSentinel(r) { r } else { t.Load(&*env.vs, TmpV) }
}

// ECMA-262 23.1.3.27 Array.prototype.shift (sec-array.prototype.shift)
/// `Array.prototype.shift()`.
export ArrayShift(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, TmpCells, ShiftIn)
}

/// Array.prototype.shift's steps over its temporaries `t`.
ShiftIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let O be ? ToObject(this value). 2. Let len be ? LengthOfArrayLike(O).
    len := ThisObjLenIn(env, fp, t) else {
        return word.Exc
    }
    // 3. If len = 0: a. Perform ? Set(O, "length", +0𝔽, true). b. Return undefined.
    if len == 0 {
        r := SetLength(env, t.Load(&*env.vs, TmpO), 0)
        return if word.IsSentinel(r) { r } else { word.Undefined }
    }
    // The fast path: the store's window moves by one in O(1); a hole moves as a hole, as step 6.d.iv's delete
    // keeps it, and reads `undefined` since no prototype holds elements.
    if arr := FastPlain(env, t.Load(&*env.vs, TmpO)) {
        var h := runtime.HeapOf(mut *env.s)
        shifted := elements.ShiftElements(mut h, arr) else {
            return runtime.InternalIn(env)
        }
        if res := shifted {
            if !elements.SetArrayLengthField(mut h, arr, Trunc[u32](len -% 1)) {
                return runtime.InternalIn(env)
            }
            return res.value else { word.Undefined }
        }
    }
    return ShiftGeneric(env, t, len)
}

/// 23.1.3.27 steps 4 to 9 over the generic paths, for O (TmpO of `t`) of length `len` > 0: `first` waits in TmpV.
ShiftGeneric(env: mut runtime.Env, t: &runtime.Temps, len: u64): word.Value {
    // 4. Let first be ? Get(O, "0").
    first := GetIndex(env, t.Load(&*env.vs, TmpO), 0)
    if word.IsSentinel(first) {
        return first
    }
    t.Store(mut *env.vs, TmpV, first)
    // 5. Let k be 1. 6. Repeat, while k < len: a-b. from = k, to = k - 1.
    for k in 1..len {
        p := Poll(env, k)
        if word.IsSentinel(p) {
            return p
        }
        r := MoveIndex(env, t, TmpO, k, k -% 1)
        if word.IsSentinel(r) {
            return r
        }
    }
    // 7. Perform ? DeletePropertyOrThrow(O, ! ToString(𝔽(len - 1))).
    d := DeleteIndex(env, t.Load(&*env.vs, TmpO), len -% 1)
    if word.IsSentinel(d) {
        return d
    }
    // 8. Perform ? Set(O, "length", 𝔽(len - 1), true). 9. Return first.
    r := SetLength(env, t.Load(&*env.vs, TmpO), len -% 1)
    return if word.IsSentinel(r) { r } else { t.Load(&*env.vs, TmpV) }
}

/// The move step the shifting loops of 23.1.3 share: "Let fromPresent be ? HasProperty(O, from). If fromPresent is
/// true, let fromValue be ? Get(O, from) and perform ? Set(O, to, fromValue, true). Else, perform ?
/// DeletePropertyOrThrow(O, to)." O is the object in temporary `at` of `t`. `word.True` or a sentinel.
export MoveIndex(env: mut runtime.Env, t: &runtime.Temps, at: u64, from: u64, to: u64): word.Value {
    v := GetIfPresent(env, t, at, from) else {
        return DeleteIndex(env, t.Load(&*env.vs, at), to)
    }
    if word.IsSentinel(v) {
        return v
    }
    return SetIndex(env, t.Load(&*env.vs, at), to, v)
}

// ECMA-262 23.1.3.37 Array.prototype.unshift (sec-array.prototype.unshift)
/// `Array.prototype.unshift(...items)`: a fast array takes UnshiftFast with no temporary, as push does.
export ArrayUnshift(env: mut runtime.Env, fp: u64): word.Value {
    // 3. Let argCount be the number of items: read before the temporaries are reserved above them.
    argc := runtime.ArgCount(&*env, fp)
    if r := UnshiftFast(env, fp, argc) {
        return r
    }
    t := runtime.Reserve(env, fp, 0, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return UnshiftIn(env, fp, &t, argc)
}

/// Steps 1 to 6 on an array of the fast write path whose prototypes hold no elements, for 1 to UnshiftFastMax items:
/// they go into the room before the store's window in amortized O(1) each; none for any other case.
UnshiftFast(env: mut runtime.Env, fp: u64, argc: u32): ?word.Value {
    if argc == 0 || argc > UnshiftFastMax {
        return none
    }
    this_v := runtime.ThisArg(&*env, fp)
    arr := FastPlain(env, this_v) else {
        return none
    }
    len := u64(ArrayLen(env, arr))
    if len +% u64(argc) > MaxIndex +% 1 {
        return none
    }
    // The items are copied out of the frame with nothing allocating before UnshiftElements takes them.
    // OCT: UnshiftElements may grow the store with the items in hand (callee-internal, as SetElement in push).
    var items: [16]word.Value = [word.Undefined; 16]
    for i in 0..argc {
        items[i] = runtime.Arg(&*env, fp, i)
    }
    var h := runtime.HeapOf(mut *env.s)
    done := elements.UnshiftElements(mut h, arr, items[0..argc]) else {
        return some(runtime.InternalIn(env))
    }
    if done.IsNone() {
        return none
    }
    // The array is read from the frame again: UnshiftElements may have allocated.
    if !elements.SetArrayLengthField(mut h, word.RefIndex(env.vs.ReadFrameCell(fp, stack.CellThis)), Trunc[u32](len +% u64(argc))) {
        return some(runtime.InternalIn(env))
    }
    return some(Num(len +% u64(argc)))
}

/// Array.prototype.unshift's steps over its temporaries `t`, for `argc` items, on the generic paths.
UnshiftIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, argc: u32): word.Value {
    // 1. Let O be ? ToObject(this value). 2. Let len be ? LengthOfArrayLike(O).
    len := ThisObjLenIn(env, fp, t) else {
        return word.Exc
    }
    // 4. If argCount > 0: a. If len + argCount > 2^53 - 1, throw a TypeError exception.
    if len +% u64(argc) > MaxSafeLength {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Unshifting past the maximum array length")
    }
    return UnshiftGeneric(env, fp, t, len, argc)
}

/// 23.1.3.37 steps 4.b to 6 over the generic paths, for O in TmpO of `t`.
UnshiftGeneric(env: mut runtime.Env, fp: u64, t: &runtime.Temps, len: u64, argc: u32): word.Value {
    if argc > 0 {
        // b. Let k be len. c. Repeat, while k > 0: i-vi. from = k - 1, to = k + argCount - 1; move; k = k - 1.
        var k := len
        for k > 0 {
            p := Poll(env, k)
            if word.IsSentinel(p) {
                return p
            }
            r := MoveIndex(env, t, TmpO, k -% 1, k -% 1 +% u64(argc))
            if word.IsSentinel(r) {
                return r
            }
            k -= 1
        }
        // d. Let j be +0𝔽. e. For each element E of items: i. Perform ? Set(O, ! ToString(j), E, true).
        for j in 0..argc {
            r := SetIndex(env, t.Load(&*env.vs, TmpO), u64(j), runtime.Arg(&*env, fp, j))
            if word.IsSentinel(r) {
                return r
            }
        }
    }
    // 5. Perform ? Set(O, "length", 𝔽(len + argCount), true). 6. Return 𝔽(len + argCount).
    r := SetLength(env, t.Load(&*env.vs, TmpO), len +% u64(argc))
    return if word.IsSentinel(r) { r } else { Num(len +% u64(argc)) }
}
