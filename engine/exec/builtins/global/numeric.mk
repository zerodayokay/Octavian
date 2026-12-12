// Why: Implement the ECMAScript global numeric functions (`isNaN`, `isFinite`, `parseFloat`, `parseInt`).
// What: `IsNaN`, `IsFinite`, `ParseFloat`, `ParseInt`, `IsNaNNative`, `IsFiniteNative`, `ParseFloatNative`, and `ParseIntNative`.
// How: Coerces arguments with `object.ToNumber` or `runtime.ToString` while rooting live values across calls that may trigger GC, then delegates parsing to `oct_base.num` over the WTF-8 scalar prefix before any lone surrogate.

import oct_base.bits
import builtins.object
import oct_base.num
import oct_heap.word
import oct_object.value
import runtime
import std.math

// ECMA-262 19.2.3 isNaN (sec-isnan-number)
/// isNaN(number): true or false, or a sentinel when ToNumber throws.
export IsNaN(env: mut runtime.Env, number: word.Value): word.Value {
    // 1. Let num be ? ToNumber(number).
    n := object.ToNumber(env, number) else {
        return word.Exc
    }
    // 2. If num is NaN, return true. 3. Otherwise, return false.
    return word.BoxBool(math.IsNan(n))
}

// ECMA-262 19.2.2 isFinite (sec-isfinite-number)
/// isFinite(number): true or false, or a sentinel when ToNumber throws.
export IsFinite(env: mut runtime.Env, number: word.Value): word.Value {
    // 1. Let num be ? ToNumber(number).
    n := object.ToNumber(env, number) else {
        return word.Exc
    }
    // 2. If num is not finite, return false. 3. Otherwise, return true.
    return word.BoxBool(math.IsFinite(n))
}

// ECMA-262 19.2.4 parseFloat (sec-parsefloat-string)
/// parseFloat(string): a Number, or a sentinel when ToString throws.
export ParseFloat(env: mut runtime.Env, string: word.Value): word.Value {
    // 1. Let inputString be ? ToString(string).
    s := runtime.ToString(env, string)
    if word.IsSentinel(s) {
        return s
    }
    r_s := object.ValueRoot.Push(env.root_scope, s)
    defer r_s.Pop()
    span := object.FlatSpanOf(env, word.RefIndex(r_s.Load())) else {
        return word.Exc
    }
    cl := env.s.Cells()
    b := cl.SpanBytes(span) else { return runtime.InternalIn(env) }
    // 2-7. Trim, take the longest StrDecimalLiteral prefix, and convert it (`oct_base.num`); the scan stops at a
    // lone surrogate, so only the prefix before one is read.
    return value.FromNumber(num.ParseFloatPrefix(object.ScalarPrefix(b)))
}

// ECMA-262 19.2.5 parseInt (sec-parseint-string-radix)
/// parseInt(string, radix): a Number, or a sentinel when ToString or ToInt32 throws.
export ParseInt(env: mut runtime.Env, string: word.Value, radix: word.Value): word.Value {
    // Root `radix` across ToString(string) and `inputString` across ToNumber(radix) (moving-GC safe).
    r_radix := object.ValueRoot.Push(env.root_scope, radix)
    defer r_radix.Pop()
    // 1. Let inputString be ? ToString(string).
    s := runtime.ToString(env, string)
    if word.IsSentinel(s) {
        return s
    }
    r_s := object.ValueRoot.Push(env.root_scope, s)
    defer r_s.Pop()
    // 6. Let R be ℝ(? ToInt32(radix)): converted before the string is read, since ToNumber may call script.
    radix_v := r_radix.Load()
    r := object.ToNumber(env, radix_v) else {
        return word.Exc
    }
    span := object.FlatSpanOf(env, word.RefIndex(r_s.Load())) else {
        return word.Exc
    }
    cl := env.s.Cells()
    b := cl.SpanBytes(span) else { return runtime.InternalIn(env) }
    // 2-5 and 7-16. Trim, the sign, the radix rules and the exact conversion (`oct_base.num`).
    return value.FromNumber(num.ParseInt(object.ScalarPrefix(b), bits.ToInt32(r)))
}

/// The native of isNaN.
export IsNaNNative(env: mut runtime.Env, fp: u64): word.Value {
    return IsNaN(env, runtime.Arg(&*env, fp, 0))
}

/// The native of isFinite.
export IsFiniteNative(env: mut runtime.Env, fp: u64): word.Value {
    return IsFinite(env, runtime.Arg(&*env, fp, 0))
}

/// The native of parseFloat.
export ParseFloatNative(env: mut runtime.Env, fp: u64): word.Value {
    return ParseFloat(env, runtime.Arg(&*env, fp, 0))
}

/// The native of parseInt.
export ParseIntNative(env: mut runtime.Env, fp: u64): word.Value {
    return ParseInt(env, runtime.Arg(&*env, fp, 0), runtime.Arg(&*env, fp, 1))
}
