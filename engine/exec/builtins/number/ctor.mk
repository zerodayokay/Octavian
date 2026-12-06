// Why: Implement the `Number` and `Boolean` constructors, `Number.*` static predicates, `ThisNumberValue`/`ThisBooleanValue`, and `Boolean.prototype.toString`/`valueOf` (ECMA-262 20.3, 21.1).
// What: `NumberNative`, `IsFinite`, `IsInteger`, `IsNaN`, `IsSafeInteger`, `ThisNumberValue`, `BooleanNative`, `ThisBooleanValue`, `BooleanToString`, `IsFiniteNative`, `IsIntegerNative`, `IsNaNNative`, `IsSafeIntegerNative`, `BooleanToStringNative`, `BooleanValueOfNative`, and `BigIntToF64`.
// How: Performs exact round-to-nearest-even `BigInt` to `f64` conversion and re-reads `NewTarget` from the native frame after `ToNumeric` so moving GC never leaves a stale target.

import builtins.object
import oct_heap.word
import oct_object.bigint
import oct_object.cell
import oct_object.value
import runtime
import std.math

/// 2^53 - 1, Number.MAX_SAFE_INTEGER (21.1.2.6).
const MaxSafeInteger: f64 = 9007199254740991.0

/// Converts BigInt cell `bi` to IEEE 754 binary64 with roundTiesToEven (`ECMA-262 21.1.1.1` step 1.b: 𝔽(ℝ(prim))).
BigIntToF64(env: &runtime.Env, bi: word.Value): f64 {
    bc := bigint.Cells(c: env.s.c, bt: &*env.s.bt)
    idx := word.RefIndex(bi)
    nlimbs := bc.LimbCount(idx)
    if nlimbs == 0 {
        return 0.0
    }
    neg := bc.IsNegative(idx)
    sign_bit: u64 = if neg { 0x8000_0000_0000_0000 } else { 0 }
    // A normalized limb count > 16 has bit_len >= 1025 > 1024, overflowing f64 directly to +/-Infinity.
    if nlimbs > 16 {
        return f64.FromBits(sign_bit | 0x7FF0_0000_0000_0000)
    }
    top := nlimbs - 1
    top_limb := bc.Limb(idx, nlimbs, top)
    top_bits := 64 - math.LeadingZeros64(top_limb)
    bit_len := Cast[int](top) * 64 + top_bits
    if bit_len <= 53 {
        f := Cast[f64](bc.Limb(idx, nlimbs, 0))
        return if neg { -f } else { f }
    }
    // Gather top 54 bits across at most the top two limbs plus sticky bit over remaining lower bits.
    var top54: u64 = 0
    var sticky: u64 = 0
    var low_limb_end: u64 = 0
    if top_bits >= 54 {
        drop := top_bits - 54
        top54 = top_limb >> drop
        if drop > 0 && (top_limb & ((u64(1) << drop) - 1)) != 0 {
            sticky = 1
        }
        low_limb_end = top
    } else {
        prev_limb := bc.Limb(idx, nlimbs, top - 1)
        need_from_prev := 54 - top_bits
        rem_in_prev := 64 - need_from_prev
        top54 = (top_limb << need_from_prev) | (prev_limb >> rem_in_prev)
        if rem_in_prev > 0 && (prev_limb & ((u64(1) << rem_in_prev) - 1)) != 0 {
            sticky = 1
        }
        low_limb_end = top - 1
    }
    var k: u64 = 0
    for k < low_limb_end {
        if bc.Limb(idx, nlimbs, k) != 0 {
            sticky = 1
            break
        }
        k = k +% 1
    }
    var mant := top54 >> 1
    round_bit := top54 & 1
    var exp := bit_len - 1
    if round_bit == 1 && (sticky == 1 || (mant & 1) == 1) {
        mant += 1
        if mant == (u64(1) << 53) {
            mant = mant >> 1
            exp += 1
        }
    }
    if exp > 1023 {
        return f64.FromBits(sign_bit | 0x7FF0_0000_0000_0000)
    }
    return f64.FromBits(sign_bit | (Trunc[u64](exp + 1023) << 52) | (mant & 0x000F_FFFF_FFFF_FFFF))
}

// ECMA-262 21.1.1.1 Number (sec-number-constructor-number-value)
/// The native of Number: Number(value) over the frame at `fp`, a Number, a Number object, or a sentinel.
export NumberNative(env: mut runtime.Env, fp: u64): word.Value {
    // 1. If value is present, then a. Let prim be ? ToNumeric(value). b. If prim is a BigInt, let n be
    // 𝔽(ℝ(prim)). c. Otherwise, let n be prim. 2. Else, let n be +0𝔽.
    var n := word.BoxInt32(0)
    if runtime.ArgCount(&*env, fp) > 0 {
        n = runtime.ToNumeric(env, runtime.Arg(&*env, fp, 0))
        if word.IsSentinel(n) {
            return n
        }
        if word.IsBigInt(n) {
            n = value.FromNumber(BigIntToF64(&*env, n))
        }
    }
    // 3. If NewTarget is undefined, return n.
    if word.IsUndefined(runtime.NewTargetArg(&*env, fp)) {
        return n
    }
    // 4. Let O be ? OrdinaryCreateFromConstructor(NewTarget, "%Number.prototype%", « [[NumberData]] »).
    // 5. Set O.[[NumberData]] to n. 6. Return O.
    return object.WrapperFromConstructor(env, runtime.NewTargetArg(&*env, fp), n)
}

/// The Number of word `v` when it is a Number, else none (the statics' step 1).
NumberOf(v: word.Value): ?f64 {
    if !word.IsNumber(v) {
        return none
    }
    return some(value.NumberValue(v))
}

// ECMA-262 21.1.2.2 Number.isFinite (sec-number.isfinite)
/// True when `v` is a finite Number.
export IsFinite(v: word.Value): bool {
    // 1. If number is not a Number, return false. 2. If number is not finite, return false. 3. Return true.
    n := NumberOf(v) else {
        return false
    }
    return math.IsFinite(n)
}

// ECMA-262 21.1.2.3 Number.isInteger (sec-number.isinteger)
/// IsIntegralNumber(v).
export IsInteger(v: word.Value): bool {
    // 1. Return IsIntegralNumber(number): a finite Number whose truncation is itself.
    n := NumberOf(v) else {
        return false
    }
    return math.IsFinite(n) && math.RoundToZero(n) == n
}

// ECMA-262 21.1.2.4 Number.isNaN (sec-number.isnan)
/// True when `v` is NaN (no conversion).
export IsNaN(v: word.Value): bool {
    // 1. If number is not a Number, return false. 2. If number is NaN, return true. 3. Otherwise, return false.
    n := NumberOf(v) else {
        return false
    }
    return math.IsNan(n)
}

// ECMA-262 21.1.2.5 Number.isSafeInteger (sec-number.issafeinteger)
/// True when `v` is an integral Number of magnitude at most 2^53 - 1.
export IsSafeInteger(v: word.Value): bool {
    // 1. If IsIntegralNumber(number) is true, then a. If abs(ℝ(number)) ≤ 2^53 - 1, return true. 2. Return false.
    return IsInteger(v) && math.Abs(value.NumberValue(v)) <= MaxSafeInteger
}

// ECMA-262 21.1.3.7.1 ThisNumberValue (sec-thisnumbervalue)
/// The Number `v` is or wraps, or none with a TypeError pending.
export ThisNumberValue(env: mut runtime.Env, v: word.Value): ?f64 {
    // 1. If value is a Number, return value.
    if n := NumberOf(v) {
        return some(n)
    }
    // 2. If value is an Object and value has a [[NumberData]] internal slot, then a. Let n be value.[[NumberData]].
    // b. Assert: n is a Number. c. Return n.
    if word.IsObject(v) {
        if d := object.PrimitiveData(env, word.RefIndex(v), cell.InstanceNumberWrapper) {
            if n := NumberOf(d) {
                return some(n)
            }
        }
    }
    // 3. Throw a TypeError exception.
    _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Number.prototype method called on an incompatible receiver")
    return none
}

// ECMA-262 20.3.1.1 Boolean (sec-boolean-constructor-boolean-value)
/// The native of Boolean: Boolean(value) over the frame at `fp`, a Boolean, a Boolean object, or a sentinel.
export BooleanNative(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let b be ToBoolean(value). 2. If NewTarget is undefined, return b.
    b := runtime.ToBoolean(env, runtime.Arg(&*env, fp, 0))
    if word.IsUndefined(runtime.NewTargetArg(&*env, fp)) {
        return b
    }
    // 3. Let O be ? OrdinaryCreateFromConstructor(NewTarget, "%Boolean.prototype%", « [[BooleanData]] »).
    // 4. Set O.[[BooleanData]] to b. 5. Return O.
    return object.WrapperFromConstructor(env, runtime.NewTargetArg(&*env, fp), b)
}

// ECMA-262 20.3.3.3.1 ThisBooleanValue (sec-thisbooleanvalue)
/// The Boolean `v` is or wraps, or a sentinel (a TypeError).
export ThisBooleanValue(env: mut runtime.Env, v: word.Value): word.Value {
    // 1. If value is a Boolean, return value.
    if word.IsBoolean(v) {
        return v
    }
    // 2. If value is an Object and value has a [[BooleanData]] internal slot, then a. Let b be value.[[BooleanData]].
    // b. Assert: b is a Boolean. c. Return b.
    if word.IsObject(v) {
        if d := object.PrimitiveData(env, word.RefIndex(v), cell.InstanceBooleanWrapper) {
            if word.IsBoolean(d) {
                return d
            }
        }
    }
    // 3. Throw a TypeError exception.
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Boolean.prototype method called on an incompatible receiver")
}

// ECMA-262 20.3.3.2 Boolean.prototype.toString (sec-boolean.prototype.tostring)
/// "true" or "false" for this's Boolean, or a sentinel.
export BooleanToString(env: mut runtime.Env, this: word.Value): word.Value {
    // 1. Let b be ? ThisBooleanValue(this value). 2. If b is true, return "true"; else return "false".
    b := ThisBooleanValue(env, this)
    if word.IsSentinel(b) {
        return b
    }
    return word.EncodeStringUnchecked(if b == word.True { env.names.true_ } else { env.names.false_ })
}

/// The native of Number.isFinite.
export IsFiniteNative(env: mut runtime.Env, fp: u64): word.Value {
    return word.BoxBool(IsFinite(runtime.Arg(&*env, fp, 0)))
}

/// The native of Number.isInteger.
export IsIntegerNative(env: mut runtime.Env, fp: u64): word.Value {
    return word.BoxBool(IsInteger(runtime.Arg(&*env, fp, 0)))
}

/// The native of Number.isNaN.
export IsNaNNative(env: mut runtime.Env, fp: u64): word.Value {
    return word.BoxBool(IsNaN(runtime.Arg(&*env, fp, 0)))
}

/// The native of Number.isSafeInteger.
export IsSafeIntegerNative(env: mut runtime.Env, fp: u64): word.Value {
    return word.BoxBool(IsSafeInteger(runtime.Arg(&*env, fp, 0)))
}

/// The native of Boolean.prototype.toString.
export BooleanToStringNative(env: mut runtime.Env, fp: u64): word.Value {
    return BooleanToString(env, runtime.ThisArg(&*env, fp))
}

// ECMA-262 20.3.3.3 Boolean.prototype.valueOf (sec-boolean.prototype.valueof)
/// The native of Boolean.prototype.valueOf: 1. Return ? ThisBooleanValue(this value).
export BooleanValueOfNative(env: mut runtime.Env, fp: u64): word.Value {
    return ThisBooleanValue(env, runtime.ThisArg(&*env, fp))
}
