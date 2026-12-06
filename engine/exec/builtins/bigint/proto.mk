// Why: Implements `%BigInt.prototype%` methods (`toString`, `toLocaleString`, `valueOf`) and `ThisBigIntValue`.
// What: `ThisBigIntValue`, `ToStringNative`, `ToLocaleStringNative`, `ValueOfNative`.
// How: Unboxes primitive or boxed `[[BigIntData]]` receivers, roots BigInt heap cells in `runtime.Temps` across radix coercion, and validates radix in `[2, 36]`.

import builtins.object
import oct_heap.word
import oct_object.cell
import runtime

// ECMA-262 21.2.3.4.1 ThisBigIntValue (sec-thisbigintvalue)
/// The BigInt value `v` is or wraps, or a sentinel with a TypeError pending.
export ThisBigIntValue(env: mut runtime.Env, v: word.Value): word.Value {
    // 1. If value is a BigInt, return value.
    if word.IsBigInt(v) {
        return v
    }
    // 2. If value is an Object and value has a [[BigIntData]] internal slot, then a. Let n be value.[[BigIntData]].
    // b. Assert: n is a BigInt. c. Return n.
    if word.IsObject(v) {
        if d := object.PrimitiveData(env, word.RefIndex(v), cell.InstanceBigIntWrapper) {
            if word.IsBigInt(d) {
                return d
            }
        }
    }
    // 3. Throw a TypeError exception.
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "BigInt.prototype method called on an incompatible receiver")
}

/// Validates optional `radix` for `BigInt.prototype.toString`, returning `2..36` or `none` with a RangeError pending.
RadixOf(env: mut runtime.Env, radix: word.Value): ?i32 {
    if word.IsUndefined(radix) {
        return some(10)
    }
    r := runtime.ToIntegerOrInfinity(env, radix) else {
        return none
    }
    if r < 2.0 || r > 36.0 {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "toString() radix must be between 2 and 36")
        return none
    }
    return some(Cast[i32](r))
}

/// Rooted body of `BigInt.prototype.toString` when `radix` is present: keeps `x` in temporary 0 across
/// `ToIntegerOrInfinity(radix)`.
ToStringRooted(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    x := ThisBigIntValue(env, runtime.ThisArg(&*env, fp))
    if word.IsSentinel(x) {
        return x
    }
    t.Store(mut *env.vs, 0, x)
    r := RadixOf(env, runtime.Arg(&*env, fp, 0)) else {
        return word.Exc
    }
    return BigIntToStringWord(env, t.Load(&*env.vs, 0), r)
}

// ECMA-262 21.2.3.3 BigInt.prototype.toString (sec-bigint.prototype.tostring)
/// The native of `BigInt.prototype.toString([radix])`: formats `this` BigInt in radix `2..36` (default 10).
export ToStringNative(env: mut runtime.Env, fp: u64): word.Value {
    // 1-2. Fast path when radix is undefined: no user-visible conversion can collect before BigIntToStringWord.
    if word.IsUndefined(runtime.Arg(&*env, fp, 0)) {
        x := ThisBigIntValue(env, runtime.ThisArg(&*env, fp))
        if word.IsSentinel(x) {
            return x
        }
        return BigIntToStringWord(env, x, 10)
    }
    // 3-5. Root `x` in temporary 0 across ToIntegerOrInfinity(radix).
    return runtime.WithTemps(env, fp, 1, 1, ToStringRooted)
}

// ECMA-262 21.2.3.2 BigInt.prototype.toLocaleString (sec-bigint.prototype.tolocalestring)
/// The native of `BigInt.prototype.toLocaleString([reserved1[, reserved2]])`: without ECMA-402 / Intl, formats as
/// decimal `toString()` (ignoring reserved arguments).
export ToLocaleStringNative(env: mut runtime.Env, fp: u64): word.Value {
    x := ThisBigIntValue(env, runtime.ThisArg(&*env, fp))
    if word.IsSentinel(x) {
        return x
    }
    return BigIntToStringWord(env, x, 10)
}

// ECMA-262 21.2.3.4 BigInt.prototype.valueOf (sec-bigint.prototype.valueof)
/// The native of `BigInt.prototype.valueOf`: 1. Return ? ThisBigIntValue(this value).
export ValueOfNative(env: mut runtime.Env, fp: u64): word.Value {
    return ThisBigIntValue(env, runtime.ThisArg(&*env, fp))
}
