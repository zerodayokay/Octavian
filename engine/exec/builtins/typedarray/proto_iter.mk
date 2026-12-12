// Why: %TypedArray%.prototype iteration, search, join, and sort methods traverse or reorder typed views over user callbacks and comparators.
//
// What: TypedArrayProtoForEach, TypedArrayProtoSome, TypedArrayProtoEvery, TypedArrayProtoFind, TypedArrayProtoFindIndex, TypedArrayProtoFindLast, TypedArrayProtoFindLastIndex, TypedArrayProtoMap, TypedArrayProtoFilter, TypedArrayProtoReduce, TypedArrayProtoReduceRight, TypedArrayProtoIncludes, TypedArrayProtoIndexOf, TypedArrayProtoLastIndexOf, TypedArrayProtoJoin, TypedArrayProtoToLocaleString, TypedArrayProtoToString, TypedArrayProtoSort, and TypedArrayProtoToSorted.
//
// How: Reads elements through rooted cells on each step, polls termination every 4,096 elements, and sorts via a scratch/rooted buffer before copying back to handle detaching comparators.

import builtins.array
import builtins.bigint
import oct_heap.roots
import oct_heap.word
import oct_object.elements
import runtime

// ---- every, some, forEach ----

enum WalkMode {
    Each
    Some
    Every
}

WalkIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, mode: WalkMode): word.Value {
    // 1-2. ValidateTypedArray -> len.
    w := ValidateTypedArray(env, runtime.ThisArg(&*env, fp), "TypedArray iteration method called on incompatible receiver") else {
        return word.Exc
    }
    len := TypedArrayLength(&w)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    // 3-4. If IsCallable(callbackfn) is false, throw TypeError.
    if !IsCallable(&*env, runtime.Arg(&*env, fp, 0)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "TypedArray callback is not a function")
    }
    for k in 0..len {
        p := Poll(env, k)
        if word.IsSentinel(p) {
            return p
        }
        kv := ReadRootedElement(env, t, 0, k)
        if word.IsSentinel(kv) {
            return kv
        }
        args: [3]word.Value = [kv, LenWord(k), t.Load(&*env.vs, 0)]
        r := runtime.Call(env, runtime.Arg(&*env, fp, 0), runtime.Arg(&*env, fp, 1), &args)
        if word.IsSentinel(r) {
            return r
        }
        truthy := runtime.ToBoolean(env, r) == word.True
        match mode {
            WalkMode.Each {}
            WalkMode.Some {
                if truthy {
                    return word.True
                }
            }
            WalkMode.Every {
                if !truthy {
                    return word.False
                }
            }
        }
    }
    return match mode {
        WalkMode.Each { word.Undefined }
        WalkMode.Some { word.False }
        WalkMode.Every { word.True }
    }
}

ForEachBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return WalkIn(env, fp, t, WalkMode.Each) }
SomeBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return WalkIn(env, fp, t, WalkMode.Some) }
EveryBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return WalkIn(env, fp, t, WalkMode.Every) }

// ECMA-262 23.2.3.15 %TypedArray%.prototype.forEach (sec-%typedarray%.prototype.foreach)
/// The native of `%TypedArray%.prototype.forEach(callbackfn[, thisArg])`.
export TypedArrayProtoForEach(env: mut runtime.Env, fp: u64): word.Value { return runtime.WithTemps(env, fp, 2, 1, ForEachBody) }

// ECMA-262 23.2.3.28 %TypedArray%.prototype.some (sec-%typedarray%.prototype.some)
/// The native of `%TypedArray%.prototype.some(callbackfn[, thisArg])`.
export TypedArrayProtoSome(env: mut runtime.Env, fp: u64): word.Value { return runtime.WithTemps(env, fp, 2, 1, SomeBody) }

// ECMA-262 23.2.3.8 %TypedArray%.prototype.every (sec-%typedarray%.prototype.every)
/// The native of `%TypedArray%.prototype.every(callbackfn[, thisArg])`.
export TypedArrayProtoEvery(env: mut runtime.Env, fp: u64): word.Value { return runtime.WithTemps(env, fp, 2, 1, EveryBody) }

// ---- find, findIndex, findLast, findLastIndex ----

FindIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, reverse: bool, return_index: bool): word.Value {
    w := ValidateTypedArray(env, runtime.ThisArg(&*env, fp), "TypedArray find method called on incompatible receiver") else {
        return word.Exc
    }
    len := TypedArrayLength(&w)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    if !IsCallable(&*env, runtime.Arg(&*env, fp, 0)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "TypedArray predicate is not a function")
    }
    for i in 0..len {
        p := Poll(env, i)
        if word.IsSentinel(p) {
            return p
        }
        k := if reverse { len -% 1 -% i } else { i }
        kv := ReadRootedElement(env, t, 0, k)
        if word.IsSentinel(kv) {
            return kv
        }
        t.Store(mut *env.vs, 1, kv)
        args: [3]word.Value = [t.Load(&*env.vs, 1), LenWord(k), t.Load(&*env.vs, 0)]
        r := runtime.Call(env, runtime.Arg(&*env, fp, 0), runtime.Arg(&*env, fp, 1), &args)
        if word.IsSentinel(r) {
            return r
        }
        if runtime.ToBoolean(env, r) == word.True {
            return if return_index { LenWord(k) } else { t.Load(&*env.vs, 1) }
        }
    }
    return if return_index { word.BoxInt32(-1) } else { word.Undefined }
}

FindBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return FindIn(env, fp, t, false, false) }
FindIndexBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return FindIn(env, fp, t, false, true) }
FindLastBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return FindIn(env, fp, t, true, false) }
FindLastIndexBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return FindIn(env, fp, t, true, true) }

// ECMA-262 23.2.3.11 %TypedArray%.prototype.find (sec-%typedarray%.prototype.find)
/// The native of `%TypedArray%.prototype.find(predicate[, thisArg])`.
export TypedArrayProtoFind(env: mut runtime.Env, fp: u64): word.Value { return runtime.WithTemps(env, fp, 2, 2, FindBody) }

// ECMA-262 23.2.3.12 %TypedArray%.prototype.findIndex (sec-%typedarray%.prototype.findindex)
/// The native of `%TypedArray%.prototype.findIndex(predicate[, thisArg])`.
export TypedArrayProtoFindIndex(env: mut runtime.Env, fp: u64): word.Value { return runtime.WithTemps(env, fp, 2, 2, FindIndexBody) }

// ECMA-262 23.2.3.13 %TypedArray%.prototype.findLast (sec-%typedarray%.prototype.findlast)
/// The native of `%TypedArray%.prototype.findLast(predicate[, thisArg])`.
export TypedArrayProtoFindLast(env: mut runtime.Env, fp: u64): word.Value { return runtime.WithTemps(env, fp, 2, 2, FindLastBody) }

// ECMA-262 23.2.3.14 %TypedArray%.prototype.findLastIndex (sec-%typedarray%.prototype.findlastindex)
/// The native of `%TypedArray%.prototype.findLastIndex(predicate[, thisArg])`.
export TypedArrayProtoFindLastIndex(env: mut runtime.Env, fp: u64): word.Value { return runtime.WithTemps(env, fp, 2, 2, FindLastIndexBody) }

// ---- map & filter ----

MapIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    w := ValidateTypedArray(env, runtime.ThisArg(&*env, fp), "%TypedArray%.prototype.map called on incompatible receiver") else {
        return word.Exc
    }
    len := TypedArrayLength(&w)
    kind := w.kind
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    if !IsCallable(&*env, runtime.Arg(&*env, fp, 0)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "%TypedArray%.prototype.map callback is not a function")
    }
    // 5. Let A be ? TypedArraySpeciesCreate(O, « 𝔽(len) »).
    args: [1]word.Value = [LenWord(len)]
    sp := TypedArraySpeciesCreate(env, t, 0, 1, 2, 3, kind, &args)
    if word.IsSentinel(sp) {
        return sp
    }
    // 6-7. Map elements.
    for k in 0..len {
        p := Poll(env, k)
        if word.IsSentinel(p) {
            return p
        }
        kv := ReadRootedElement(env, t, 0, k)
        if word.IsSentinel(kv) {
            return kv
        }
        c_args: [3]word.Value = [kv, LenWord(k), t.Load(&*env.vs, 0)]
        mapped := runtime.Call(env, runtime.Arg(&*env, fp, 0), runtime.Arg(&*env, fp, 1), &c_args)
        if word.IsSentinel(mapped) {
            return mapped
        }
        if !TypedArraySetElement(env, t, 2, k, mapped) {
            return word.Exc
        }
    }
    return t.Load(&*env.vs, 2)
}

// ECMA-262 23.2.3.22 %TypedArray%.prototype.map (sec-%typedarray%.prototype.map)
/// The native of `%TypedArray%.prototype.map(callbackfn[, thisArg])`.
export TypedArrayProtoMap(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, 4, MapIn)
}

FilterIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    w := ValidateTypedArray(env, runtime.ThisArg(&*env, fp), "%TypedArray%.prototype.filter called on incompatible receiver") else {
        return word.Exc
    }
    len := TypedArrayLength(&w)
    kind := w.kind
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    if !IsCallable(&*env, runtime.Arg(&*env, fp, 0)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "%TypedArray%.prototype.filter callback is not a function")
    }
    if !runtime.NewListIn(env, t, 1) {
        return word.Exc
    }
    var captured: u64 = 0
    for k in 0..len {
        p := Poll(env, k)
        if word.IsSentinel(p) {
            return p
        }
        kv := ReadRootedElement(env, t, 0, k)
        if word.IsSentinel(kv) {
            return kv
        }
        t.Store(mut *env.vs, 2, kv)
        c_args: [3]word.Value = [t.Load(&*env.vs, 2), LenWord(k), t.Load(&*env.vs, 0)]
        selected := runtime.Call(env, runtime.Arg(&*env, fp, 0), runtime.Arg(&*env, fp, 1), &c_args)
        if word.IsSentinel(selected) {
            return selected
        }
        if runtime.ToBoolean(env, selected) == word.True {
            if !runtime.SetItemIn(env, t, 1, Trunc[u32](captured), t.Load(&*env.vs, 2)) {
                return word.Exc
            }
            captured = captured +% 1
        }
    }
    args: [1]word.Value = [LenWord(captured)]
    sp := TypedArraySpeciesCreate(env, t, 0, 2, 3, 4, kind, &args)
    if word.IsSentinel(sp) {
        return sp
    }
    for n in 0..captured {
        p := Poll(env, n)
        if word.IsSentinel(p) {
            return p
        }
        v := array.GetIndex(env, t.Load(&*env.vs, 1), n)
        if word.IsSentinel(v) {
            return v
        }
        if !TypedArraySetElement(env, t, 3, n, v) {
            return word.Exc
        }
    }
    return t.Load(&*env.vs, 3)
}

// ECMA-262 23.2.3.10 %TypedArray%.prototype.filter (sec-%typedarray%.prototype.filter)
/// The native of `%TypedArray%.prototype.filter(callbackfn[, thisArg])`.
export TypedArrayProtoFilter(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, 5, FilterIn)
}

// ---- reduce & reduceRight ----

ReduceIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, right: bool, has_initial: bool): word.Value {
    w := ValidateTypedArray(env, runtime.ThisArg(&*env, fp), "TypedArray reduce method called on incompatible receiver") else {
        return word.Exc
    }
    len := TypedArrayLength(&w)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    if !IsCallable(&*env, runtime.Arg(&*env, fp, 0)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "TypedArray reduce callback is not a function")
    }
    if len == 0 && !has_initial {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Reduce of empty TypedArray with no initial value")
    }
    var i: u64 = 0
    if has_initial {
        t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 1))
    } else {
        first_k := if right { len -% 1 } else { 0 }
        first_v := ReadRootedElement(env, t, 0, first_k)
        if word.IsSentinel(first_v) {
            return first_v
        }
        t.Store(mut *env.vs, 1, first_v)
        i = 1
    }
    for i < len {
        p := Poll(env, i)
        if word.IsSentinel(p) {
            return p
        }
        k := if right { len -% 1 -% i } else { i }
        i = i +% 1
        kv := ReadRootedElement(env, t, 0, k)
        if word.IsSentinel(kv) {
            return kv
        }
        args: [4]word.Value = [t.Load(&*env.vs, 1), kv, LenWord(k), t.Load(&*env.vs, 0)]
        acc := runtime.Call(env, runtime.Arg(&*env, fp, 0), word.Undefined, &args)
        if word.IsSentinel(acc) {
            return acc
        }
        t.Store(mut *env.vs, 1, acc)
    }
    return t.Load(&*env.vs, 1)
}

RunReduce(env: mut runtime.Env, fp: u64, right: bool): word.Value {
    has_initial := runtime.ArgCount(&*env, fp) >= 2
    t := runtime.Reserve(env, fp, 2, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return ReduceIn(env, fp, &t, right, has_initial)
}

// ECMA-262 23.2.3.23 %TypedArray%.prototype.reduce (sec-%typedarray%.prototype.reduce)
/// The native of `%TypedArray%.prototype.reduce(callbackfn[, initialValue])`.
export TypedArrayProtoReduce(env: mut runtime.Env, fp: u64): word.Value { return RunReduce(env, fp, false) }

// ECMA-262 23.2.3.24 %TypedArray%.prototype.reduceRight (sec-%typedarray%.prototype.reduceright)
/// The native of `%TypedArray%.prototype.reduceRight(callbackfn[, initialValue])`.
export TypedArrayProtoReduceRight(env: mut runtime.Env, fp: u64): word.Value { return RunReduce(env, fp, true) }

// ---- includes, indexOf, lastIndexOf ----

IncludesIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    w0 := ValidateTypedArray(env, runtime.ThisArg(&*env, fp), "%TypedArray%.prototype.includes called on incompatible receiver") else {
        return word.Exc
    }
    len := TypedArrayLength(&w0)
    if len == 0 {
        return word.False
    }
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    n := runtime.ToIntegerOrInfinity(env, runtime.Arg(&*env, fp, 1)) else {
        return word.Exc
    }
    if n >= Cast[f64](len) {
        return word.False
    }
    start := RelativeIndex(n, len)
    if answer := SearchHeap(&*env, fp, start, len, SearchMode.Includes) {
        return answer
    }
    for k in start..len {
        p := Poll(env, k)
        if word.IsSentinel(p) {
            return p
        }
        elem := ReadRootedElement(env, t, 0, k)
        if word.IsSentinel(elem) {
            return elem
        }
        eq := EqualValue(env, runtime.Arg(&*env, fp, 0), elem, true)
        if eq != word.False {
            return eq
        }
    }
    return word.False
}

// ECMA-262 23.2.3.16 %TypedArray%.prototype.includes (sec-%typedarray%.prototype.includes)
/// The native of `%TypedArray%.prototype.includes(searchElement[, fromIndex])`.
export TypedArrayProtoIncludes(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, 1, IncludesIn)
}

IndexOfIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    w0 := ValidateTypedArray(env, runtime.ThisArg(&*env, fp), "%TypedArray%.prototype.indexOf called on incompatible receiver") else {
        return word.Exc
    }
    len := TypedArrayLength(&w0)
    if len == 0 {
        return word.BoxInt32(-1)
    }
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    n := runtime.ToIntegerOrInfinity(env, runtime.Arg(&*env, fp, 1)) else {
        return word.Exc
    }
    if n >= Cast[f64](len) {
        return word.BoxInt32(-1)
    }
    start := RelativeIndex(n, len)
    if answer := SearchHeap(&*env, fp, start, len, SearchMode.IndexOf) {
        return answer
    }
    for k in start..len {
        p := Poll(env, k)
        if word.IsSentinel(p) {
            return p
        }
        ta_val := t.Load(&*env.vs, 0)
        kind := TypedArrayKindOf(&*env, ta_val) else {
            continue
        }
        w := MakeTypedArrayWithBufferWitnessRecord(&*env, word.RefIndex(ta_val), kind)
        // indexOf checks HasProperty(O, k) which is false if detached or k >= TypedArrayLength(w).
        if IsTypedArrayOutOfBounds(&w) || k >= TypedArrayLength(&w) {
            continue
        }
        elem := TypedArrayGetElement(env, &w, k)
        if word.IsSentinel(elem) {
            return elem
        }
        eq := EqualValue(env, runtime.Arg(&*env, fp, 0), elem, false)
        if eq != word.False {
            return if eq == word.True { LenWord(k) } else { eq }
        }
    }
    return word.BoxInt32(-1)
}

// ECMA-262 23.2.3.17 %TypedArray%.prototype.indexOf (sec-%typedarray%.prototype.indexof)
/// The native of `%TypedArray%.prototype.indexOf(searchElement[, fromIndex])`.
export TypedArrayProtoIndexOf(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, 1, IndexOfIn)
}

LastIndexOfIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, has_from: bool): word.Value {
    w0 := ValidateTypedArray(env, runtime.ThisArg(&*env, fp), "%TypedArray%.prototype.lastIndexOf called on incompatible receiver") else {
        return word.Exc
    }
    len := TypedArrayLength(&w0)
    if len == 0 {
        return word.BoxInt32(-1)
    }
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    var n := Cast[f64](len) - 1.0
    if has_from {
        n = runtime.ToIntegerOrInfinity(env, runtime.Arg(&*env, fp, 1)) else {
            return word.Exc
        }
    }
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
    if answer := SearchHeap(&*env, fp, 0, top, SearchMode.LastIndexOf) {
        return answer
    }
    var i := top
    for i > 0 {
        p := Poll(env, i)
        if word.IsSentinel(p) {
            return p
        }
        i = i -% 1
        ta_val := t.Load(&*env.vs, 0)
        kind := TypedArrayKindOf(&*env, ta_val) else {
            continue
        }
        w := MakeTypedArrayWithBufferWitnessRecord(&*env, word.RefIndex(ta_val), kind)
        if IsTypedArrayOutOfBounds(&w) || i >= TypedArrayLength(&w) {
            continue
        }
        elem := TypedArrayGetElement(env, &w, i)
        if word.IsSentinel(elem) {
            return elem
        }
        eq := EqualValue(env, runtime.Arg(&*env, fp, 0), elem, false)
        if eq != word.False {
            return if eq == word.True { LenWord(i) } else { eq }
        }
    }
    return word.BoxInt32(-1)
}

// ECMA-262 23.2.3.20 %TypedArray%.prototype.lastIndexOf (sec-%typedarray%.prototype.lastindexof)
/// The native of `%TypedArray%.prototype.lastIndexOf(searchElement[, fromIndex])`.
export TypedArrayProtoLastIndexOf(env: mut runtime.Env, fp: u64): word.Value {
    has_from := runtime.ArgCount(&*env, fp) >= 2
    t := runtime.Reserve(env, fp, 2, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return LastIndexOfIn(env, fp, &t, has_from)
}

// ---- join, toLocaleString, toString ----

const JoinCells: u64 = 3 + array.BuilderCells

JoinElementsIn(env: mut runtime.Env, t: &runtime.Temps, len: u64, locale: bool): word.Value {
    var hr := roots.Heap.New(mut *env.s.agent_cx, env.pk) else {
        return runtime.InternalIn(env)
    }
    if word.IsSentinel(runtime.CheckStack(mut hr, 32768)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Maximum call stack size exceeded")
    }
    var b := array.NewRootedBuilder(t, 3)
    for k in 0..len {
        p := Poll(env, k)
        if word.IsSentinel(p) {
            return p
        }
        if k > 0 {
            r := b.Str(env, t.Load(&*env.vs, 1))
            if word.IsSentinel(r) {
                return r
            }
        }
        elem := ReadRootedElement(env, t, 0, k)
        if word.IsSentinel(elem) {
            return elem
        }
        if word.IsUndefinedOrNull(elem) {
            continue
        }
        t.Store(mut *env.vs, 2, elem)
        var s := word.Undefined
        if locale {
            atom := Atom(env, "toLocaleString") else {
                return word.Exc
            }
            f := runtime.GenericGetNamed(env, t.Load(&*env.vs, 2), atom)
            if word.IsSentinel(f) {
                return f
            }
            res := runtime.Call0(env, f, t.Load(&*env.vs, 2))
            if word.IsSentinel(res) {
                return res
            }
            s = if word.IsBigInt(res) { bigint.BigIntToStringWord(env, res, 10) } else { runtime.ToString(env, res) }
        } else {
            cur := t.Load(&*env.vs, 2)
            s = if word.IsBigInt(cur) { bigint.BigIntToStringWord(env, cur, 10) } else { runtime.ToString(env, cur) }
        }
        if word.IsSentinel(s) {
            return s
        }
        rs := b.Str(env, s)
        if word.IsSentinel(rs) {
            return rs
        }
    }
    return b.Finish(env)
}

JoinIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    w := ValidateTypedArray(env, runtime.ThisArg(&*env, fp), "%TypedArray%.prototype.join called on incompatible receiver") else {
        return word.Exc
    }
    len := TypedArrayLength(&w)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    sep_arg := runtime.Arg(&*env, fp, 0)
    sep := if word.IsUndefined(sep_arg) { array.AtomString(env, ",") } else { runtime.ToString(env, sep_arg) }
    if word.IsSentinel(sep) {
        return sep
    }
    t.Store(mut *env.vs, 1, sep)
    return JoinElementsIn(env, t, len, false)
}

// ECMA-262 23.2.3.18 %TypedArray%.prototype.join (sec-%typedarray%.prototype.join)
/// The native of `%TypedArray%.prototype.join(separator)`.
export TypedArrayProtoJoin(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, JoinCells, JoinIn)
}

ToLocaleStringIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    w := ValidateTypedArray(env, runtime.ThisArg(&*env, fp), "%TypedArray%.prototype.toLocaleString called on incompatible receiver") else {
        return word.Exc
    }
    len := TypedArrayLength(&w)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    sep := array.AtomString(env, ",")
    if word.IsSentinel(sep) {
        return sep
    }
    t.Store(mut *env.vs, 1, sep)
    return JoinElementsIn(env, t, len, true)
}

// ECMA-262 23.2.3.31 %TypedArray%.prototype.toLocaleString (sec-%typedarray%.prototype.tolocalestring)
/// The native of `%TypedArray%.prototype.toLocaleString([reserved1[, reserved2]])`.
export TypedArrayProtoToLocaleString(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, JoinCells, ToLocaleStringIn)
}

// ECMA-262 23.2.3.34 %TypedArray%.prototype.toString (sec-%typedarray%.prototype.tostring)
/// The native of `%TypedArray%.prototype.toString()` (`%Array.prototype.toString%`).
export TypedArrayProtoToString(env: mut runtime.Env, fp: u64): word.Value {
    return array.ArrayToString(env, fp)
}

// ---- sort & toSorted ----

const MaxSortItems: u64 = 0x1000_0000

AllocScratchArray(env: mut runtime.Env, t: &runtime.Temps, slot: u64, n: u32): bool {
    a := array.NewArray(env, 0)
    if word.IsSentinel(a) {
        return false
    }
    t.Store(mut *env.vs, slot, a)
    var h := runtime.HeapOf(mut *env.s)
    var sv := elements.NewLatticeStore(mut h, elements.KindHoleyAny, n, 0, 0) else {
        _ = runtime.InternalIn(env)
        return false
    }
    arr := word.RefIndex(t.Load(&*env.vs, slot))
    if !elements.SetStoreLength(&h, mut sv, n) || !elements.InstallStore(mut h, arr, &sv) || !elements.SetArrayLengthField(mut h, arr, n) {
        _ = runtime.InternalIn(env)
        return false
    }
    return true
}

ReadScratchAt(env: mut runtime.Env, t: &runtime.Temps, slot: u64, i: u32): word.Value {
    var h := runtime.HeapOf(mut *env.s)
    sv := elements.ReadStore(&h, word.RefIndex(t.Load(&*env.vs, slot)))
    return elements.ReadSlot(&h, &sv, i) else { word.Undefined }
}

WriteScratchSlot(env: mut runtime.Env, t: &runtime.Temps, slot: u64, i: u32, val_slot: u64): bool {
    var h := runtime.HeapOf(mut *env.s)
    sv := elements.ReadStore(&h, word.RefIndex(t.Load(&*env.vs, slot)))
    return elements.WriteSlot(mut h, &sv, i, t.Load(&*env.vs, val_slot), false)
}

CopyScratchAt(env: mut runtime.Env, t: &runtime.Temps, src_slot: u64, src_i: u32, dst_slot: u64, dst_i: u32, tmp_slot: u64): bool {
    t.Store(mut *env.vs, tmp_slot, ReadScratchAt(env, t, src_slot, src_i))
    return WriteScratchSlot(env, t, dst_slot, dst_i, tmp_slot)
}

Min32(a: u32, b: u32): u32 {
    return if a < b { a } else { b }
}

MergeTypedRuns(
    env: mut runtime.Env,
    fp: u64,
    t: &runtime.Temps,
    src_slot: u64,
    dst_slot: u64,
    cmp_a: u64,
    cmp_b: u64,
    lo: u32,
    mid: u32,
    hi: u32,
    compares: mut u64,
): word.Value {
    var l := lo
    var r := mid
    for dst_i in lo..hi {
        if l < mid && r < hi {
            *compares = *compares +% 1
            p := Poll(env, *compares)
            if word.IsSentinel(p) {
                return p
            }
            t.Store(mut *env.vs, cmp_a, ReadScratchAt(env, t, src_slot, l))
            t.Store(mut *env.vs, cmp_b, ReadScratchAt(env, t, src_slot, r))
            cmp := CompareTypedArrayElements(env, t.Load(&*env.vs, cmp_a), t.Load(&*env.vs, cmp_b), runtime.Arg(&*env, fp, 0)) else {
                return word.Exc
            }
            if cmp > 0 {
                if !CopyScratchAt(env, t, src_slot, r, dst_slot, dst_i, cmp_a) {
                    return runtime.InternalIn(env)
                }
                r = r +% 1
                continue
            }
        }
        if l < mid {
            if !CopyScratchAt(env, t, src_slot, l, dst_slot, dst_i, cmp_a) {
                return runtime.InternalIn(env)
            }
            l = l +% 1
        } else {
            if !CopyScratchAt(env, t, src_slot, r, dst_slot, dst_i, cmp_a) {
                return runtime.InternalIn(env)
            }
            r = r +% 1
        }
    }
    return word.True
}

struct SortResult {
    sentinel: word.Value
    slot: u64
}

SortTypedArrayElements(
    env: mut runtime.Env,
    fp: u64,
    t: &runtime.Temps,
    ta_slot: u64,
    s1_slot: u64,
    s2_slot: u64,
    cmp_a: u64,
    cmp_b: u64,
    len: u64,
): SortResult {
    if len > MaxSortItems {
        return SortResult(sentinel: runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "TypedArray too large to sort"), slot: 0)
    }
    n := Trunc[u32](len)
    if !AllocScratchArray(env, t, s1_slot, n) || !AllocScratchArray(env, t, s2_slot, n) {
        return SortResult(sentinel: word.Exc, slot: 0)
    }
    for k in 0..len {
        p := Poll(env, k)
        if word.IsSentinel(p) {
            return SortResult(sentinel: p, slot: 0)
        }
        v := ReadRootedElement(env, t, ta_slot, k)
        if word.IsSentinel(v) {
            return SortResult(sentinel: v, slot: 0)
        }
        t.Store(mut *env.vs, cmp_a, v)
        if !WriteScratchSlot(env, t, s1_slot, Trunc[u32](k), cmp_a) {
            return SortResult(sentinel: runtime.InternalIn(env), slot: 0)
        }
    }
    var src := s1_slot
    var dst := s2_slot
    var compares: u64 = 0
    var width: u32 = 1
    for width < n {
        var lo: u32 = 0
        for lo < n {
            mid := Min32(lo +% width, n)
            hi := Min32(mid +% width, n)
            mr := MergeTypedRuns(env, fp, t, src, dst, cmp_a, cmp_b, lo, mid, hi, mut compares)
            if word.IsSentinel(mr) {
                return SortResult(sentinel: mr, slot: 0)
            }
            lo = hi
        }
        tmp := src
        src = dst
        dst = tmp
        width = if width > n / 2 { n } else { width *% 2 }
    }
    return SortResult(sentinel: word.Undefined, slot: src)
}

SortIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. If comparefn is not undefined and IsCallable(comparefn) is false, throw TypeError.
    cmp := runtime.Arg(&*env, fp, 0)
    if !word.IsUndefined(cmp) && !IsCallable(&*env, cmp) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "TypedArray.prototype.sort comparator must be callable")
    }
    // 2-4. ValidateTypedArray -> len.
    w := ValidateTypedArray(env, runtime.ThisArg(&*env, fp), "%TypedArray%.prototype.sort called on incompatible receiver") else {
        return word.Exc
    }
    len := TypedArrayLength(&w)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    if len <= 1 {
        return t.Load(&*env.vs, 0)
    }
    if word.IsUndefined(runtime.Arg(&*env, fp, 0)) {
        if fast := SortHeapView(&*env, &w, &w) {
            return if fast == word.True { t.Load(&*env.vs, 0) } else if fast == word.Term { word.Term } else { runtime.InternalIn(env) }
        }
    }
    sorted := SortTypedArrayElements(env, fp, t, 0, 1, 2, 3, 4, len)
    if word.IsSentinel(sorted.sentinel) {
        return sorted.sentinel
    }
    for k in 0..len {
        p := Poll(env, k)
        if word.IsSentinel(p) {
            return p
        }
        v := ReadScratchAt(env, t, sorted.slot, Trunc[u32](k))
        if !TypedArraySetElement(env, t, 0, k, v) {
            return word.Exc
        }
    }
    return t.Load(&*env.vs, 0)
}

// ECMA-262 23.2.3.29 %TypedArray%.prototype.sort (sec-%typedarray%.prototype.sort)
/// The native of `%TypedArray%.prototype.sort(comparefn)`.
export TypedArrayProtoSort(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, 5, SortIn)
}

ToSortedIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. If comparefn is not undefined and IsCallable(comparefn) is false, throw TypeError.
    cmp := runtime.Arg(&*env, fp, 0)
    if !word.IsUndefined(cmp) && !IsCallable(&*env, cmp) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "TypedArray.prototype.toSorted comparator must be callable")
    }
    // 2-4. ValidateTypedArray -> len.
    w := ValidateTypedArray(env, runtime.ThisArg(&*env, fp), "%TypedArray%.prototype.toSorted called on incompatible receiver") else {
        return word.Exc
    }
    len := TypedArrayLength(&w)
    kind := w.kind
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    if len > MaxSortItems {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "TypedArray too large to sort")
    }
    // Create the destination before sorting. Both witnesses must be rebuilt
    // after allocation, even when no comparator can run script.
    if word.IsSentinel(TypedArrayCreateSameType(env, t, 3, 4, 5, 6, kind, len)) {
        return word.Exc
    }
    if len == 0 {
        return t.Load(&*env.vs, 3)
    }
    if word.IsUndefined(runtime.Arg(&*env, fp, 0)) {
        src := MakeTypedArrayWithBufferWitnessRecord(&*env, word.RefIndex(t.Load(&*env.vs, 0)), kind)
        dst := MakeTypedArrayWithBufferWitnessRecord(&*env, word.RefIndex(t.Load(&*env.vs, 3)), kind)
        if fast := SortHeapView(&*env, &src, &dst) {
            return if fast == word.True { t.Load(&*env.vs, 3) } else if fast == word.Term { word.Term } else { runtime.InternalIn(env) }
        }
    }
    sorted := SortTypedArrayElements(env, fp, t, 0, 1, 2, 7, 8, len)
    if word.IsSentinel(sorted.sentinel) {
        return sorted.sentinel
    }
    for k in 0..len {
        p := Poll(env, k)
        if word.IsSentinel(p) {
            return p
        }
        v := ReadScratchAt(env, t, sorted.slot, Trunc[u32](k))
        if !TypedArraySetElement(env, t, 3, k, v) {
            return word.Exc
        }
    }
    return t.Load(&*env.vs, 3)
}

// ECMA-262 23.2.3.33 %TypedArray%.prototype.toSorted (sec-%typedarray%.prototype.tosorted)
/// The native of `%TypedArray%.prototype.toSorted(comparefn)`.
export TypedArrayProtoToSorted(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, 9, ToSortedIn)
}
