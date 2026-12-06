// Why: Implements the `Array` constructor and static factory/predicate methods (`isArray`, `of`, `from`).
// What: `ArrayConstructor`, `ArrayIsArray`, `ArrayOf`, `ArrayFrom`.
// How: Resolves `NewTarget` prototypes via `GetPrototypeFromConstructor`, populates from iterables with `IteratorClose` on abrupt completion or falls back to array-like indexing, and roots target arrays in `runtime.Temps` across callbacks and constructors.

import oct_heap.word
import oct_object.cell
import oct_object.exotic
import oct_object.realm
import oct_object.shape
import oct_object.value
import runtime

/// A new array of length `len` whose prototype is `proto` (an object), or the realm's %Array.prototype% when `proto`
/// is none of one (ArrayCreate with its proto argument, 10.4.2.2): the array or a sentinel.
NewArrayWithProto(env: mut runtime.Env, len: u64, proto: word.Value): word.Value {
    if !word.IsObject(proto) || proto == env.realm.GetIntrinsic(realm.IntrinsicId.ArrayProto) {
        return NewArray(env, len)
    }
    if len > 0xFFFF_FFFF {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid array length")
    }
    proto_idx := word.RefIndex(proto)
    var h := runtime.HeapOf(mut *env.s)
    info := runtime.PrototypeKey(mut h, env.ss, proto_idx) else {
        return runtime.InternalIn(env)
    }
    owner := if info.private { env.realm.AgentId() } else { 0 }
    sid := env.ss.GetOrCreateRootShape(env.agent, shape.MakeRootShapeKey(cell.InstanceArray, info.key, 0, 1, env.realm.Subspace(), owner)) else {
        return runtime.InternalIn(env)
    }
    rec := env.ss.GetShape(sid)
    a := exotic.ArrayCreate(mut h, sid, &rec, len) else {
        return runtime.InternalIn(env)
    }
    return word.EncodeObjectUnchecked(a)
}

// ECMA-262 10.1.14 GetPrototypeFromConstructor (sec-getprototypefromconstructor), for %Array.prototype%
/// The prototype an array made by `new_target` gets: its `prototype` when that is an object, else undefined (the
/// realm's %Array.prototype%); or a sentinel.
ArrayProtoFrom(env: mut runtime.Env, new_target: word.Value): word.Value {
    // %Array%'s own `prototype` is non-writable and non-configurable (23.1.2.5): no Get needed.
    if new_target == env.realm.GetIntrinsic(realm.IntrinsicId.Array) {
        return word.Undefined
    }
    // 1. Assert: IsCallable(constructor). 2. Let proto be ? Get(constructor, "prototype").
    proto := runtime.GenericGetNamed(env, new_target, env.names.prototype)
    // 3. If proto is not an Object: a. Let realm be ? GetFunctionRealm(constructor). b. Set proto to realm's
    // intrinsic: the current realm's (OCT: GetFunctionRealm uses the current realm until functions record their own).
    return proto
}

// ECMA-262 23.1.1.1 Array (sec-array)
/// `Array(...values)` and `new Array(...values)`: the value count is read before the temporary is reserved above
/// the values.
export ArrayConstructor(env: mut runtime.Env, fp: u64): word.Value {
    argc := runtime.ArgCount(&*env, fp)
    t := runtime.Reserve(env, fp, 0, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return ConstructorIn(env, fp, &t, argc)
}

/// The Array constructor's steps over its temporary `t` (the array, TmpO), for `argc` values.
ConstructorIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, argc: u32): word.Value {
    // 1. If NewTarget is undefined, let newTarget be the active function object; else let newTarget be NewTarget.
    var nt := runtime.NewTargetArg(&*env, fp)
    if word.IsUndefined(nt) {
        nt = runtime.CalleeArg(&*env, fp)
    }
    // 2. Let proto be ? GetPrototypeFromConstructor(newTarget, "%Array.prototype%"). It is used at once, by the
    // ArrayCreate below, before anything else allocates.
    proto := ArrayProtoFrom(env, nt)
    if word.IsSentinel(proto) {
        return proto
    }
    // 3. Let numberOfArgs be the number of elements in values.
    // 4. If numberOfArgs = 0, return ! ArrayCreate(0, proto).
    if argc == 0 {
        return NewArrayWithProto(env, 0, proto)
    }
    // 5. Else if numberOfArgs = 1:
    if argc == 1 {
        return ArrayOfLength(env, fp, t, proto)
    }
    // 6. Else: a. Assert: numberOfArgs >= 2. b. Let array be ? ArrayCreate(numberOfArgs, proto).
    array := NewArrayWithProto(env, u64(argc), proto)
    if word.IsSentinel(array) {
        return array
    }
    t.Store(mut *env.vs, TmpO, array)
    // c. Let k be 0. d. Repeat, while k < numberOfArgs: i-iii. CreateDataPropertyOrThrow(array, Pk, values[k]).
    for k in 0..argc {
        r := CreateIndex(env, t.Load(&*env.vs, TmpO), u64(k), runtime.Arg(&*env, fp, k))
        if word.IsSentinel(r) {
            return r
        }
    }
    // e. Assert: the mathematical value of array's "length" property is numberOfArgs. f. Return array.
    return t.Load(&*env.vs, TmpO)
}

/// 23.1.1.1 step 5: `Array(len)` with its one argument `len` (argument 0 of the frame at `fp`), the array in TmpO of
/// `t`.
ArrayOfLength(env: mut runtime.Env, fp: u64, t: &runtime.Temps, proto: word.Value): word.Value {
    // a. Let len be values[0]. b. Let array be ! ArrayCreate(0, proto).
    array := NewArrayWithProto(env, 0, proto)
    if word.IsSentinel(array) {
        return array
    }
    t.Store(mut *env.vs, TmpO, array)
    // c. If len is not a Number: i. Perform ! CreateDataPropertyOrThrow(array, "0", len). ii. Let intLen be 1.
    if !word.IsNumber(runtime.Arg(&*env, fp, 0)) {
        r := CreateIndex(env, t.Load(&*env.vs, TmpO), 0, runtime.Arg(&*env, fp, 0))
        return if word.IsSentinel(r) { r } else { t.Load(&*env.vs, TmpO) }
    }
    // d. Else: i. Let intLen be ! ToUint32(len). ii. If SameValueZero(intLen, len) is false, throw a RangeError.
    n := value.NumberValue(runtime.Arg(&*env, fp, 0))
    if !(n >= 0.0 && n <= 4294967295.0 && n == Cast[f64](Cast[u64](n))) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid array length")
    }
    // e. Perform ! Set(array, "length", intLen, true). f. Return array.
    r := SetLength(env, t.Load(&*env.vs, TmpO), Cast[u64](n))
    return if word.IsSentinel(r) { r } else { t.Load(&*env.vs, TmpO) }
}

// ECMA-262 23.1.2.3 Array.isArray (sec-array.isarray)
/// `Array.isArray(arg)`: recursively unwraps Proxy targets and throws TypeError on a revoked Proxy (7.2.2).
export ArrayIsArray(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Return ? IsArray(arg).
    return IsArrayStatus(env, runtime.Arg(&*env, fp, 0))
}

/// `Construct(C, « len »)` when `c` is a constructor, else ArrayCreate(len): the start of `Array.of` (step 3-4) and of
/// `Array.from`'s array-like path (steps 10-11). Reads `C` from `this` of frame `fp` so nothing unrooted crosses calls.
NewFromThisCtor(env: mut runtime.Env, fp: u64, len: u64): word.Value {
    c := runtime.ThisArg(&*env, fp)
    if IsConstructor(env, c) && runtime.ThisArg(&*env, fp) != env.realm.GetIntrinsic(realm.IntrinsicId.Array) {
        args := [Num(len)]
        ctor := runtime.ThisArg(&*env, fp)
        return runtime.Construct(env, ctor, args[..], ctor)
    }
    return NewArray(env, len)
}

/// `Construct(C)` (zero arguments) when `this` of frame `fp` is a constructor, else ArrayCreate(0): `Array.from`'s
/// iterable path (ECMA-262 23.1.2.1 steps 5.a-b).
NewFromThisCtorEmpty(env: mut runtime.Env, fp: u64): word.Value {
    c := runtime.ThisArg(&*env, fp)
    if IsConstructor(env, c) && runtime.ThisArg(&*env, fp) != env.realm.GetIntrinsic(realm.IntrinsicId.Array) {
        ctor := runtime.ThisArg(&*env, fp)
        var empty: [0]word.Value = []
        return runtime.Construct(env, ctor, empty[..], ctor)
    }
    return NewArray(env, 0)
}

// ECMA-262 23.1.2.4 Array.of (sec-array.of)
/// `Array.of(...items)`: the item count is read before the temporary is reserved above the items.
export ArrayOf(env: mut runtime.Env, fp: u64): word.Value {
    argc := runtime.ArgCount(&*env, fp)
    t := runtime.Reserve(env, fp, 0, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return OfIn(env, fp, &t, argc)
}

/// Array.of's steps over its temporary `t` (A, TmpO), for `len` items.
OfIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, len: u32): word.Value {
    // 1. Let len be the number of elements in items. 2. Let lenNumber be 𝔽(len). 3. Let C be the this value.
    // 4. If IsConstructor(C) is true, let A be ? Construct(C, « lenNumber »). 5. Else, let A be ? ArrayCreate(len).
    a := NewFromThisCtor(env, fp, u64(len))
    if word.IsSentinel(a) {
        return a
    }
    t.Store(mut *env.vs, TmpO, a)
    // 6. Let k be 0. 7. Repeat, while k < len: a-c. Perform ? CreateDataPropertyOrThrow(A, Pk, items[k]).
    for k in 0..len {
        r := CreateIndex(env, t.Load(&*env.vs, TmpO), u64(k), runtime.Arg(&*env, fp, k))
        if word.IsSentinel(r) {
            return r
        }
    }
    // 8. Perform ? Set(A, "length", lenNumber, true). 9. Return A.
    r := SetLength(env, t.Load(&*env.vs, TmpO), u64(len))
    return if word.IsSentinel(r) { r } else { t.Load(&*env.vs, TmpO) }
}

/// Extra temporaries for `Array.from`'s iterable path (ECMA-262 23.1.2.1 step 5).
const FromIter: u64 = 2
const FromNext: u64 = 3
const FromVal: u64 = 4
const FromScratch: u64 = 5
const FromRet: u64 = 6
const FromCells: u64 = 7

// ECMA-262 23.1.2.1 Array.from (sec-array.from)
/// `Array.from(items, mapper, thisArg)` over any iterable or array-like `items`, with `IteratorClose` on abrupt
/// completions (ECMA-262 7.4.11, 23.1.2.1).
export ArrayFrom(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 3, FromCells, FromIn)
}

/// Array.from's iterable path (23.1.2.1 step 5): `t[FromScratch]` holds the callable `usingIterator` method.
FromIterableIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, mapping: bool): word.Value {
    // 5.a. If IsConstructor(C), let A be ? Construct(C). 5.b. Else, let A be ! ArrayCreate(0).
    a := NewFromThisCtorEmpty(env, fp)
    if word.IsSentinel(a) {
        return a
    }
    t.Store(mut *env.vs, TmpA, a)
    // 5.c. Let iteratorRecord be ? GetIteratorFromMethod(items, usingIterator).
    iter := runtime.Call0(env, t.Load(&*env.vs, FromScratch), runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(iter) {
        return iter
    }
    if !word.IsObject(iter) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Iterator result is not an object")
    }
    t.Store(mut *env.vs, FromIter, iter)
    next_atom := Atom(env, "next") else {
        return word.Exc
    }
    next_fn := runtime.GenericGetNamed(env, t.Load(&*env.vs, FromIter), next_atom)
    if word.IsSentinel(next_fn) {
        return next_fn
    }
    t.Store(mut *env.vs, FromNext, next_fn)
    // 5.d. Let k be 0. 5.e. Repeat,
    var k: u64 = 0
    for {
        p := Poll(env, k)
        if word.IsSentinel(p) {
            return p
        }
        // 5.e.i. If k >= 2^53 - 1, then close iterator with a TypeError.
        if k >= MaxSafeLength {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Array.from exceeded maximum array length")
            return runtime.IfAbruptCloseIterator(env, t, FromIter, FromScratch, FromRet, word.Exc)
        }
        // 5.e.iii-iv. Let next be ? IteratorStepValue(iteratorRecord). If next is DONE, Set(A, "length", k, true) and return A.
        step := runtime.IteratorStepValue(env, t, FromIter, FromNext, FromVal, FromScratch)
        if step == runtime.IterStep.Term {
            return word.Term
        }
        if step == runtime.IterStep.Throw {
            return word.Exc
        }
        if step == runtime.IterStep.Done {
            r := SetLength(env, t.Load(&*env.vs, TmpA), k)
            return if word.IsSentinel(r) { r } else { t.Load(&*env.vs, TmpA) }
        }
        // 5.e.v. If mapping is true, call mapper(next, k) and close iterator on abrupt completion.
        if mapping {
            args := [t.Load(&*env.vs, FromVal), Num(k)]
            mv := runtime.Call(env, runtime.Arg(&*env, fp, 1), runtime.Arg(&*env, fp, 2), args[..])
            if word.IsSentinel(mv) {
                return runtime.IfAbruptCloseIterator(env, t, FromIter, FromScratch, FromRet, mv)
            }
            t.Store(mut *env.vs, FromVal, mv)
        }
        // 5.e.vii-viii. CreateDataPropertyOrThrow(A, Pk, mappedValue) and close iterator on abrupt completion.
        r := CreateIndex(env, t.Load(&*env.vs, TmpA), k, t.Load(&*env.vs, FromVal))
        if word.IsSentinel(r) {
            return runtime.IfAbruptCloseIterator(env, t, FromIter, FromScratch, FromRet, r)
        }
        k = k +% 1
    }
}

/// Array.from's steps over its temporaries `t`: arrayLike in TmpO, A in TmpA; C, mapper and thisArg are the frame's
/// this and arguments 1 and 2, read again for each use.
FromIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let C be the this value.
    // 2. If mapper is undefined, let mapping be false. 3. Else: a. If IsCallable(mapper) is false, throw a TypeError.
    if !word.IsUndefined(runtime.Arg(&*env, fp, 1)) && !IsCallable(env, runtime.Arg(&*env, fp, 1)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Array.from: mapper is not a function")
    }
    // 4. Let usingIterator be ? GetMethod(items, %Symbol.iterator%).
    if env.names.iterator != 0 {
        using_iter := runtime.GenericGetKeyed(env, runtime.Arg(&*env, fp, 0), word.EncodeSymbolUnchecked(env.names.iterator))
        if word.IsSentinel(using_iter) {
            return using_iter
        }
        if !word.IsUndefinedOrNull(using_iter) {
            t.Store(mut *env.vs, FromScratch, using_iter)
            if !IsCallable(env, t.Load(&*env.vs, FromScratch)) {
                return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Symbol.iterator is not a function")
            }
            return FromIterableIn(env, fp, t, !word.IsUndefined(runtime.Arg(&*env, fp, 1)))
        }
    }
    // 7. NOTE: items is not an Iterable, so assume it is an array-like object. 8. Let arrayLike be ! ToObject(items).
    array_like := runtime.ToObject(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(array_like) {
        return array_like
    }
    t.Store(mut *env.vs, TmpO, array_like)
    // 9. Let len be ? LengthOfArrayLike(arrayLike).
    len := LengthOf(env, t.Load(&*env.vs, TmpO)) else {
        return word.Exc
    }
    t.Store(mut *env.vs, FromScratch, Num(len))
    // 10. If IsConstructor(C), let A be ? Construct(C, « 𝔽(len) »). 11. Else, let A be ? ArrayCreate(len).
    a := NewFromThisCtor(env, fp, len)
    if word.IsSentinel(a) {
        return a
    }
    t.Store(mut *env.vs, TmpA, a)
    // 12. Let k be 0. 13. Repeat, while k < len:
    total := Cast[u64](value.NumberValue(t.Load(&*env.vs, FromScratch)))
    for k in 0..total {
        p := Poll(env, k)
        if word.IsSentinel(p) {
            return p
        }
        // a. Let Pk be ! ToString(𝔽(k)). b. Let kValue be ? Get(arrayLike, Pk).
        var v := GetIndex(env, t.Load(&*env.vs, TmpO), k)
        if word.IsSentinel(v) {
            return v
        }
        // c. If mapping is true, let mappedValue be ? Call(mapper, thisArg, « kValue, 𝔽(k) »).
        if !word.IsUndefined(runtime.Arg(&*env, fp, 1)) {
            args := [v, Num(k)]
            v = runtime.Call(env, runtime.Arg(&*env, fp, 1), runtime.Arg(&*env, fp, 2), args[..])
            if word.IsSentinel(v) {
                return v
            }
        }
        // d. Else, let mappedValue be kValue. e. Perform ? CreateDataPropertyOrThrow(A, Pk, mappedValue).
        r := CreateIndex(env, t.Load(&*env.vs, TmpA), k, v)
        if word.IsSentinel(r) {
            return r
        }
    }
    // 14. Perform ? Set(A, "length", 𝔽(len), true). 15. Return A.
    final_len := Cast[u64](value.NumberValue(t.Load(&*env.vs, FromScratch)))
    r := SetLength(env, t.Load(&*env.vs, TmpA), final_len)
    return if word.IsSentinel(r) { r } else { t.Load(&*env.vs, TmpA) }
}
