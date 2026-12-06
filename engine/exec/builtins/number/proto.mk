// Why: Implement `%Number.prototype%` formatting and unboxing methods (`valueOf`, `toString`, `toLocaleString`, `toFixed`, `toExponential`, `toPrecision`) per ECMA-262 21.1.3.
// What: `ValueOfNative`, `ToStringNative`, `ToFixedNative`, `ToExponentialNative`, and `ToPrecisionNative` (plus `NumberToString`, `ToFixed`, `ToExponential`, `ToPrecision`).
// How: Reads `this` and arguments from frame cells across `ToIntegerOrInfinity`, formats radix-10 numbers on the stack, and delegates general layouts to `oct_base.num` in a sub-arena of `env.scratch`.

import builtins.object
import oct_base.num
import oct_heap.word
import oct_object.value
import runtime
import std.math

/// An integer argument clamped into i32 for `oct_base.num`, which range-checks it: an infinity or a value past
/// either end stays out of every range the layouts accept, so their RangeError is the specification's.
Clamp(f: f64): i32 {
    return if f > 1000.0 { 1000 } else if f < -1000.0 { -1000 } else { Cast[i32](f) }
}

/// ThisNumberValue(this value) of the frame at `fp`: x, or none with a TypeError pending. Taking the frame, not the
/// word, keeps `this` in its cell (no unrooted raw word in the caller).
ThisNumber(env: mut runtime.Env, fp: u64): ?f64 {
    return ThisNumberValue(env, runtime.ThisArg(&*env, fp))
}

/// True when argument `i` of the frame at `fp` is present (not undefined).
ArgGiven(env: &runtime.Env, fp: u64, i: u32): bool {
    return !word.IsUndefined(runtime.Arg(env, fp, i))
}

/// A layout's failure: a RangeError for its NumRangeError, an internal error out of memory.
LayoutError(env: mut runtime.Env, err: num.NumError): word.Value {
    return match err {
        num.NumRangeError { runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "argument out of range") }
        _ { runtime.InternalIn(env) }
    }
}

// ECMA-262 21.1.3.6 Number.prototype.toString (sec-number.prototype.tostring)
/// The String of this's Number in radix argument 0 of the frame at `fp`, or a sentinel.
NumberToString(env: mut runtime.Env, a: &Arena, fp: u64): word.Value {
    // 1. Let x be ? ThisNumberValue(this value).
    x := ThisNumber(env, fp) else {
        return word.Exc
    }
    // 2. If radix is undefined, let radixMV be 10. 3. Else, let radixMV be ? ToIntegerOrInfinity(radix).
    // 4. If radixMV is not in the inclusive interval from 2 to 36, throw a RangeError exception.
    r := RadixOf(env, runtime.Arg(&*env, fp, 0)) else {
        return word.Exc
    }
    // 5. Return Number::toString(x, radixMV).
    if r == 10 {
        return Decimal(env, x)
    }
    s := num.NumberToRadixString(a, x, r) else err {
        return LayoutError(env, err)
    }
    return object.NewString(env, s.AsBytes())
}

/// Number::toString(x, 10): the shortest digits laid out in a stack buffer (no arena).
Decimal(env: mut runtime.Env, x: f64): word.Value {
    var buf: [num.NumberStringCap]u8 = [0; num.NumberStringCap]
    n := num.NumberToStringInto(mut buf, x)
    return object.NewString(env, buf[0..n])
}

/// toString's steps 2 to 4: the radix, or none with a sentinel pending (a RangeError out of 2 to 36).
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

// ECMA-262 21.1.3.3 Number.prototype.toFixed (sec-number.prototype.tofixed)
/// this's Number in fixed-point notation (fractionDigits: argument 0 of the frame at `fp`), or a sentinel.
ToFixed(env: mut runtime.Env, a: &Arena, fp: u64): word.Value {
    // 1. Let x be ? ThisNumberValue(this value). 2. Let f be ? ToIntegerOrInfinity(fractionDigits).
    x := ThisNumber(env, fp) else {
        return word.Exc
    }
    f := runtime.ToIntegerOrInfinity(env, runtime.Arg(&*env, fp, 0)) else {
        return word.Exc
    }
    // 3. Assert: if fractionDigits is undefined, f is 0. 4. If f is not finite, throw a RangeError. 5. If f < 0 or
    // f > 100, throw a RangeError. 6. If x is not finite, return Number::toString(x, 10). 7-12. The layout.
    if !math.IsFinite(f) || f < 0.0 || f > 100.0 {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "toFixed() digits argument must be between 0 and 100")
    }
    if !math.IsFinite(x) {
        return Decimal(env, x)
    }
    s := num.ToFixed(a, x, Clamp(f)) else err {
        return LayoutError(env, err)
    }
    return object.NewString(env, s.AsBytes())
}

// ECMA-262 21.1.3.2 Number.prototype.toExponential (sec-number.prototype.toexponential)
/// this's Number in exponential notation (fractionDigits: argument 0 of the frame at `fp`), or a sentinel.
ToExponential(env: mut runtime.Env, a: &Arena, fp: u64): word.Value {
    // 1. Let x be ? ThisNumberValue(this value). 2. Let f be ? ToIntegerOrInfinity(fractionDigits).
    x := ThisNumber(env, fp) else {
        return word.Exc
    }
    has_digits := ArgGiven(&*env, fp, 0)
    f := runtime.ToIntegerOrInfinity(env, runtime.Arg(&*env, fp, 0)) else {
        return word.Exc
    }
    // 3. Assert. 4. If x is not finite, return Number::toString(x, 10). 5. If f < 0 or f > 100, throw a RangeError.
    // 6-14. The layout (oct_base.num checks in this order).
    s := num.ToExponential(a, x, Clamp(f), has_digits) else err {
        return LayoutError(env, err)
    }
    return object.NewString(env, s.AsBytes())
}

// ECMA-262 21.1.3.5 Number.prototype.toPrecision (sec-number.prototype.toprecision)
/// this's Number with `precision` (argument 0 of the frame at `fp`) significant digits, or a sentinel.
ToPrecision(env: mut runtime.Env, a: &Arena, fp: u64): word.Value {
    // 1. Let x be ? ThisNumberValue(this value). 2. If precision is undefined, return ! ToString(x).
    x := ThisNumber(env, fp) else {
        return word.Exc
    }
    if word.IsUndefined(runtime.Arg(&*env, fp, 0)) {
        return Decimal(env, x)
    }
    // 3. Let p be ? ToIntegerOrInfinity(precision). 4. If x is not finite, return Number::toString(x, 10).
    // 5. If p < 1 or p > 100, throw a RangeError. 6-13. The layout (oct_base.num checks in this order).
    p := runtime.ToIntegerOrInfinity(env, runtime.Arg(&*env, fp, 0)) else {
        return word.Exc
    }
    s := num.ToPrecision(a, x, Clamp(p), true) else err {
        return LayoutError(env, err)
    }
    return object.NewString(env, s.AsBytes())
}

// ECMA-262 21.1.3.7 Number.prototype.valueOf (sec-number.prototype.valueof)
/// The native of Number.prototype.valueOf: 1. Return ? ThisNumberValue(this value).
export ValueOfNative(env: mut runtime.Env, fp: u64): word.Value {
    x := ThisNumber(env, fp) else {
        return word.Exc
    }
    return value.FromNumber(x)
}

/// The native of Number.prototype.toString and, before ECMA-402 Intl support, Number.prototype.toLocaleString (21.1.3.4: an
/// implementation without ECMA-402 answers as toString). Radix 10 formats on the stack; another radix's digits take
/// a scratch arena.
export ToStringNative(env: mut runtime.Env, fp: u64): word.Value {
    if word.IsUndefined(runtime.Arg(&*env, fp, 0)) {
        x := ThisNumber(env, fp) else {
            return word.Exc
        }
        return Decimal(env, x)
    }
    // Uses a fresh sub-arena per call until std.Arena supports mark and release.
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    return NumberToString(env, &sc, fp)
}

/// The native of Number.prototype.toFixed (21.1.3.3).
export ToFixedNative(env: mut runtime.Env, fp: u64): word.Value {
    // Uses a fresh sub-arena per call until std.Arena supports mark and release.
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    return ToFixed(env, &sc, fp)
}

/// The native of Number.prototype.toExponential (21.1.3.2).
export ToExponentialNative(env: mut runtime.Env, fp: u64): word.Value {
    // Uses a fresh sub-arena per call until std.Arena supports mark and release.
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    return ToExponential(env, &sc, fp)
}

/// The native of Number.prototype.toPrecision (21.1.3.5).
export ToPrecisionNative(env: mut runtime.Env, fp: u64): word.Value {
    // Uses a fresh sub-arena per call until std.Arena supports mark and release.
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    return ToPrecision(env, &sc, fp)
}
