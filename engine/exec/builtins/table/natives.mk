// Why: Intrinsics shared across families or lacking their own family module still require distinct native function entrypoints.
//
// What: ThrowTypeErrorNative, ArrayValuesNative, ArrayKeysNative, and ArrayEntriesNative.
//
// How: Implements %ThrowTypeError% and delegates Array iterator methods to typedarray.CreateArrayIterator.

import builtins.typedarray
import oct_heap.word
import runtime

// ECMA-262 10.2.4.1 %ThrowTypeError% (sec-%throwtypeerror%)
/// %ThrowTypeError%: 1. Throw a TypeError exception.
export ThrowTypeErrorNative(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "'caller', 'callee', and 'arguments' properties may not be accessed")
}

ArrayValuesBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // ECMA-262 23.1.3.38 Array.prototype.values (sec-array.prototype.values)
    // 1. Let O be ? ToObject(this value).
    o := runtime.ToObject(env, runtime.ThisArg(&*env, fp))
    if word.IsSentinel(o) {
        return o
    }
    t.Store(mut *env.vs, 0, o)
    // 2. Return CreateArrayIterator(O, value).
    return typedarray.CreateArrayIterator(env, t, 0, typedarray.IterKindValues)
}

/// %Array.prototype.values% and %Array.prototype%[@@iterator] (ECMA-262 23.1.3.38).
export ArrayValuesNative(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, 1, ArrayValuesBody)
}

ArrayKeysBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // ECMA-262 23.1.3.18 Array.prototype.keys (sec-array.prototype.keys)
    o := runtime.ToObject(env, runtime.ThisArg(&*env, fp))
    if word.IsSentinel(o) {
        return o
    }
    t.Store(mut *env.vs, 0, o)
    return typedarray.CreateArrayIterator(env, t, 0, typedarray.IterKindKeys)
}

/// %Array.prototype.keys% (ECMA-262 23.1.3.18).
export ArrayKeysNative(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, 1, ArrayKeysBody)
}

ArrayEntriesBody(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // ECMA-262 23.1.3.6 Array.prototype.entries (sec-array.prototype.entries)
    o := runtime.ToObject(env, runtime.ThisArg(&*env, fp))
    if word.IsSentinel(o) {
        return o
    }
    t.Store(mut *env.vs, 0, o)
    return typedarray.CreateArrayIterator(env, t, 0, typedarray.IterKindEntries)
}

/// %Array.prototype.entries% (ECMA-262 23.1.3.6).
export ArrayEntriesNative(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, 1, ArrayEntriesBody)
}
