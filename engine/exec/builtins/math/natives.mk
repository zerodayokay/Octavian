// Why: Expose every ECMAScript `Math` function as a `runtime.NativeFn` wrapper with spec-ordered argument coercion and error propagation.
// What: All 37 `Math*` native functions (`MathAbs` through `MathTrunc`) plus frame-coercion helpers.
// How: Coerces arguments via `runtime.ToNumber` or `object.Uint32Of` in spec order, reuses frame cells or `env.scratch` for n-ary inputs, polls interrupts in `MathSumPrecise`, and delegates math to `std.math` or `builtins.math` cores.

import oct_base.bits
import oct_heap.stack
import oct_heap.word
import oct_object.value
import runtime
import std.math

/// Step 1 of every one-argument Math function, "Let n be ? ToNumber(x)", then `f(n)` as a Number.
ApplyUnary(env: mut runtime.Env, fp: u64, f: fn(f64): f64): word.Value {
    n := runtime.ToNumber(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(n) {
        return n
    }
    return value.FromNumber(f(value.NumberValue(n)))
}

/// Steps 1 and 2 of a two-argument Math function, "Let a be ? ToNumber(x). Let b be ? ToNumber(y)", in that order,
/// then `f(a, b)` as a Number.
ApplyBinary(env: mut runtime.Env, fp: u64, f: fn(f64, f64): f64): word.Value {
    a := runtime.ToNumber(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(a) {
        return a
    }
    av := value.NumberValue(a)
    b := runtime.ToNumber(env, runtime.Arg(&*env, fp, 1))
    if word.IsSentinel(b) {
        return b
    }
    return value.FromNumber(f(av, value.NumberValue(b)))
}

/// The n-ary functions' first loop, "For each element arg of args, append ? ToNumber(arg) to coerced": every argument
/// is coerced, in order, before any is used, and its Number written back over its frame cell, which is this call's
/// own storage, so the later loop reads Numbers with no second list. Returns the argument count, or a sentinel.
CoerceArgs(env: mut runtime.Env, fp: u64): ?word.Value {
    argc := runtime.ArgCount(&*env, fp)
    for i in 0..argc {
        n := runtime.ToNumber(env, runtime.Arg(&*env, fp, i))
        if word.IsSentinel(n) {
            return some(n)
        }
        env.vs.WriteFrameCell(fp, stack.CellArgsBase +% u64(i), n)
    }
    return none
}

/// Argument `i` of a frame CoerceArgs has run over, as an f64.
CoercedArg(env: &runtime.Env, fp: u64, i: u32): f64 {
    return value.NumberValue(runtime.Arg(env, fp, i))
}

// ECMA-262 21.3.2.1 Math.abs (sec-math.abs)
/// Math.abs as a native function: 1. Let n be ? ToNumber(x). 2-4. NaN, -0 to +0, -inf to +inf, else abs(n):
/// std.math.Abs.
export MathAbs(env: mut runtime.Env, fp: u64): word.Value {
    return ApplyUnary(env, fp, math.Abs)
}

// ECMA-262 21.3.2.2 Math.acos (sec-math.acos)
/// Math.acos as a native function: 1. Let n be ? ToNumber(x). 2-4. std.math.Acos's rows.
export MathAcos(env: mut runtime.Env, fp: u64): word.Value {
    return ApplyUnary(env, fp, math.Acos)
}

// ECMA-262 21.3.2.3 Math.acosh (sec-math.acosh)
/// Math.acosh as a native function: 1. Let n be ? ToNumber(x). 2-4. std.math.Acosh's rows.
export MathAcosh(env: mut runtime.Env, fp: u64): word.Value {
    return ApplyUnary(env, fp, math.Acosh)
}

// ECMA-262 21.3.2.4 Math.asin (sec-math.asin)
/// Math.asin as a native function: 1. Let n be ? ToNumber(x). 2-4. std.math.Asin's rows.
export MathAsin(env: mut runtime.Env, fp: u64): word.Value {
    return ApplyUnary(env, fp, math.Asin)
}

// ECMA-262 21.3.2.5 Math.asinh (sec-math.asinh)
/// Math.asinh as a native function: 1. Let n be ? ToNumber(x). 2-3. std.math.Asinh's rows.
export MathAsinh(env: mut runtime.Env, fp: u64): word.Value {
    return ApplyUnary(env, fp, math.Asinh)
}

// ECMA-262 21.3.2.6 Math.atan (sec-math.atan)
/// Math.atan as a native function: 1. Let n be ? ToNumber(x). 2-5. std.math.Atan's rows.
export MathAtan(env: mut runtime.Env, fp: u64): word.Value {
    return ApplyUnary(env, fp, math.Atan)
}

// ECMA-262 21.3.2.7 Math.atanh (sec-math.atanh)
/// Math.atanh as a native function: 1. Let n be ? ToNumber(x). 2-6. std.math.Atanh's rows.
export MathAtanh(env: mut runtime.Env, fp: u64): word.Value {
    return ApplyUnary(env, fp, math.Atanh)
}

// ECMA-262 21.3.2.8 Math.atan2 (sec-math.atan2)
/// Math.atan2 as a native function: 1. Let ny be ? ToNumber(y). 2. Let nx be ? ToNumber(x). 3-16. std.math.Atan2's
/// rows.
export MathAtan2(env: mut runtime.Env, fp: u64): word.Value {
    return ApplyBinary(env, fp, math.Atan2)
}

// ECMA-262 21.3.2.9 Math.cbrt (sec-math.cbrt)
/// Math.cbrt as a native function: 1. Let n be ? ToNumber(x). 2-3. std.math.Cbrt's rows.
export MathCbrt(env: mut runtime.Env, fp: u64): word.Value {
    return ApplyUnary(env, fp, math.Cbrt)
}

// ECMA-262 21.3.2.10 Math.ceil (sec-math.ceil)
/// Math.ceil as a native function: 1. Let n be ? ToNumber(x). 2-5. std.math.Ceil (exact).
export MathCeil(env: mut runtime.Env, fp: u64): word.Value {
    return ApplyUnary(env, fp, math.Ceil)
}

// ECMA-262 21.3.2.11 Math.clz32 (sec-math.clz32)
/// Math.clz32 as a native function over the frame at `fp`: its result, or a sentinel with `cx.pending` set.
export MathClz32(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let n be ? ToUint32(x).
    n := runtime.ToNumber(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(n) {
        return n
    }
    // 2-3. The leading zero bits of n's 32-bit representation.
    return value.FromNumber(Clz32(bits.ToUint32(value.NumberValue(n))))
}

// ECMA-262 21.3.2.12 Math.cos (sec-math.cos)
/// Math.cos as a native function: 1. Let n be ? ToNumber(x). 2-4. std.math.Cos's rows.
export MathCos(env: mut runtime.Env, fp: u64): word.Value {
    return ApplyUnary(env, fp, math.Cos)
}

// ECMA-262 21.3.2.13 Math.cosh (sec-math.cosh)
/// Math.cosh as a native function: 1. Let n be ? ToNumber(x). 2-5. std.math.Cosh's rows.
export MathCosh(env: mut runtime.Env, fp: u64): word.Value {
    return ApplyUnary(env, fp, math.Cosh)
}

// ECMA-262 21.3.2.14 Math.exp (sec-math.exp)
/// Math.exp as a native function: 1. Let n be ? ToNumber(x). 2-5. std.math.Exp's rows.
export MathExp(env: mut runtime.Env, fp: u64): word.Value {
    return ApplyUnary(env, fp, math.Exp)
}

// ECMA-262 21.3.2.15 Math.expm1 (sec-math.expm1)
/// Math.expm1 as a native function: 1. Let n be ? ToNumber(x). 2-4. std.math.Expm1's rows.
export MathExpm1(env: mut runtime.Env, fp: u64): word.Value {
    return ApplyUnary(env, fp, math.Expm1)
}

// ECMA-262 21.3.2.16 Math.floor (sec-math.floor)
/// Math.floor as a native function: 1. Let n be ? ToNumber(x). 2-5. std.math.Floor (exact).
export MathFloor(env: mut runtime.Env, fp: u64): word.Value {
    return ApplyUnary(env, fp, math.Floor)
}

// ECMA-262 21.3.2.18 Math.f16round (sec-math.f16round)
/// Math.f16round as a native function: 1. Let n be ? ToNumber(x). 2-6. F16round.
export MathF16round(env: mut runtime.Env, fp: u64): word.Value {
    return ApplyUnary(env, fp, F16round)
}

// ECMA-262 21.3.2.17 Math.fround (sec-math.fround)
/// Math.fround as a native function: 1. Let n be ? ToNumber(x). 2-5. Fround.
export MathFround(env: mut runtime.Env, fp: u64): word.Value {
    return ApplyUnary(env, fp, Fround)
}

/// The most arguments Math.hypot coerces into its stack buffer before spilling to `env.scratch.Sub()`.
const HypotMaxArgs: u32 = 256

// ECMA-262 21.3.2.19 Math.hypot (sec-math.hypot)
/// Math.hypot as a native function over the frame at `fp`: its result, or a sentinel with `cx.pending` set.
export MathHypot(env: mut runtime.Env, fp: u64): word.Value {
    argc := runtime.ArgCount(&*env, fp)
    // 1. Let coerced be a new empty List. 2. For each element arg of args, append ? ToNumber(arg) to coerced.
    if thrown := CoerceArgs(env, fp) {
        return thrown
    }
    if argc <= HypotMaxArgs {
        var coerced: [HypotMaxArgs]f64 = [0.0; HypotMaxArgs]
        for i in 0..argc {
            coerced[Cast[int](i)] = CoercedArg(&*env, fp, i)
        }
        // 3-7. Hypot.
        return value.FromNumber(Hypot(coerced[0..Cast[int](argc)]))
    }
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    var coerced := sc.Slice[f64](Cast[int](argc)) else {
        return runtime.InternalIn(env)
    }
    for i in 0..argc {
        coerced[Cast[int](i)] = CoercedArg(&*env, fp, i)
    }
    return value.FromNumber(Hypot(coerced[..]))
}

// ECMA-262 21.3.2.20 Math.imul (sec-math.imul)
/// Math.imul as a native function over the frame at `fp`: its result, or a sentinel with `cx.pending` set.
export MathImul(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let a be ℝ(? ToUint32(x)).
    a := runtime.ToNumber(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(a) {
        return a
    }
    au := bits.ToUint32(value.NumberValue(a))
    // 2. Let b be ℝ(? ToUint32(y)).
    b := runtime.ToNumber(env, runtime.Arg(&*env, fp, 1))
    if word.IsSentinel(b) {
        return b
    }
    // 3-5. The product modulo 2^32 read as a signed 32-bit integer.
    return value.FromNumber(Imul(au, bits.ToUint32(value.NumberValue(b))))
}

// ECMA-262 21.3.2.21 Math.log (sec-math.log)
/// Math.log as a native function: 1. Let n be ? ToNumber(x). 2-5. std.math.Log's rows.
export MathLog(env: mut runtime.Env, fp: u64): word.Value {
    return ApplyUnary(env, fp, math.Log)
}

// ECMA-262 21.3.2.22 Math.log1p (sec-math.log1p)
/// Math.log1p as a native function: 1. Let n be ? ToNumber(x). 2-5. std.math.Log1p's rows.
export MathLog1p(env: mut runtime.Env, fp: u64): word.Value {
    return ApplyUnary(env, fp, math.Log1p)
}

// ECMA-262 21.3.2.23 Math.log10 (sec-math.log10)
/// Math.log10 as a native function: 1. Let n be ? ToNumber(x). 2-5. std.math.Log10's rows.
export MathLog10(env: mut runtime.Env, fp: u64): word.Value {
    return ApplyUnary(env, fp, math.Log10)
}

// ECMA-262 21.3.2.24 Math.log2 (sec-math.log2)
/// Math.log2 as a native function: 1. Let n be ? ToNumber(x). 2-5. std.math.Log2's rows.
export MathLog2(env: mut runtime.Env, fp: u64): word.Value {
    return ApplyUnary(env, fp, math.Log2)
}

// ECMA-262 21.3.2.25 Math.max (sec-math.max)
/// Math.max as a native function over the frame at `fp`: its result, or a sentinel with `cx.pending` set.
export MathMax(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let coerced be a new empty List. 2. For each element arg of args, append ? ToNumber(arg) to coerced.
    if thrown := CoerceArgs(env, fp) {
        return thrown
    }
    // 3. Let highest be -inf. 4. For each element number of coerced: Max's steps 4.a to 4.c.
    var highest := -math.Inf
    for i in 0..runtime.ArgCount(&*env, fp) {
        highest = Max(highest, CoercedArg(&*env, fp, i))
    }
    // 5. Return highest.
    return value.FromNumber(highest)
}

// ECMA-262 21.3.2.26 Math.min (sec-math.min)
/// Math.min as a native function over the frame at `fp`: its result, or a sentinel with `cx.pending` set.
export MathMin(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let coerced be a new empty List. 2. For each element arg of args, append ? ToNumber(arg) to coerced.
    if thrown := CoerceArgs(env, fp) {
        return thrown
    }
    // 3. Let lowest be +inf. 4. For each element number of coerced: Min's steps 4.a to 4.c.
    var lowest := math.Inf
    for i in 0..runtime.ArgCount(&*env, fp) {
        lowest = Min(lowest, CoercedArg(&*env, fp, i))
    }
    // 5. Return lowest.
    return value.FromNumber(lowest)
}

// ECMA-262 21.3.2.27 Math.pow (sec-math.pow)
/// Math.pow as a native function: 1. Set base to ? ToNumber(base). 2. Set exponent to ? ToNumber(exponent). 3. Return
/// Number::exponentiate(base, exponent): Pow.
export MathPow(env: mut runtime.Env, fp: u64): word.Value {
    return ApplyBinary(env, fp, Pow)
}

// ECMA-262 21.3.2.28 Math.random (sec-math.random)
/// Math.random as a native function over the frame at `fp`: its result, or a sentinel with `cx.pending` set.
export MathRandom(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    // 1. Return a Number value with positive sign, greater than or equal to +0 but strictly less than 1: RandomState's
    // next value from the realm's seeded xorshift128+ state.
    return value.FromNumber(env.random_state.Next())
}

// ECMA-262 21.3.2.29 Math.round (sec-math.round)
/// Math.round as a native function: 1. Let n be ? ToNumber(x). 2-5. Round.
export MathRound(env: mut runtime.Env, fp: u64): word.Value {
    return ApplyUnary(env, fp, Round)
}

// ECMA-262 21.3.2.30 Math.sign (sec-math.sign)
/// Math.sign as a native function: 1. Let n be ? ToNumber(x). 2-4. Sign.
export MathSign(env: mut runtime.Env, fp: u64): word.Value {
    return ApplyUnary(env, fp, Sign)
}

// ECMA-262 21.3.2.31 Math.sin (sec-math.sin)
/// Math.sin as a native function: 1. Let n be ? ToNumber(x). 2-4. std.math.Sin's rows.
export MathSin(env: mut runtime.Env, fp: u64): word.Value {
    return ApplyUnary(env, fp, math.Sin)
}

// ECMA-262 21.3.2.32 Math.sinh (sec-math.sinh)
/// Math.sinh as a native function: 1. Let n be ? ToNumber(x). 2-3. std.math.Sinh's rows.
export MathSinh(env: mut runtime.Env, fp: u64): word.Value {
    return ApplyUnary(env, fp, math.Sinh)
}

// ECMA-262 21.3.2.33 Math.sqrt (sec-math.sqrt)
/// Math.sqrt as a native function: 1. Let n be ? ToNumber(x). 2-4. std.math.Sqrt (exact).
export MathSqrt(env: mut runtime.Env, fp: u64): word.Value {
    return ApplyUnary(env, fp, math.Sqrt)
}

/// Temporaries for Math.sumPrecise iterator protocol (obj, iter, next, val, scratch/err, ret).
const SpObj: u64 = 0
const SpIter: u64 = 1
const SpNext: u64 = 2
const SpVal: u64 = 3
const SpScratch: u64 = 4
const SpRet: u64 = 5
const SpCells: u64 = 6

/// Max items accepted by Math.sumPrecise (2^53 - 1, ECMA-262 21.3.2.35 step 7.b.i).
const SumPreciseMaxCount: u64 = 9_007_199_254_740_991

// ECMA-262 21.3.2.34 Math.sumPrecise (sec-math.sumprecise)
/// Math.sumPrecise as a native function over the frame at `fp`: its result, or a sentinel with `cx.pending` set.
export MathSumPrecise(env: mut runtime.Env, fp: u64): word.Value {
    items := runtime.Arg(&*env, fp, 0)
    // 1. Perform ? RequireObjectCoercible(items).
    if word.IsUndefinedOrNull(items) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Math.sumPrecise called on null or undefined")
    }
    return runtime.WithTemps(env, fp, 1, SpCells, SumPreciseIn)
}

SumPreciseIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, SpObj, runtime.Arg(&*env, fp, 0))
    // 2. Let iteratorRecord be ? GetIterator(items, sync).
    gi := runtime.GetIterator(env, t, SpObj, SpIter, SpNext, SpScratch)
    if word.IsSentinel(gi) {
        return gi
    }
    // 3-6. Initialize accumulator (state = minus-zero, count = 0).
    var acc := SumPrecise.New()
    var count: u64 = 0
    // 7. Repeat:
    for {
        // Poll termination every 4,096 items.
        if (count & 4095) == 0 && runtime.TermPending(&*env) {
            return word.Term
        }
        // a. Let next be ? IteratorStepValue(iteratorRecord). If next is done, break.
        step := runtime.IteratorStepValue(env, t, SpIter, SpNext, SpVal, SpScratch)
        if step == runtime.IterStep.Term {
            return word.Term
        }
        if step == runtime.IterStep.Throw {
            return word.Exc
        }
        if step == runtime.IterStep.Done {
            break
        }
        // b.i. If count >= 2^53 - 1, throw RangeError and close iterator.
        if count >= SumPreciseMaxCount {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Math.sumPrecise exceeded maximum item count")
            return runtime.IteratorClose(env, t, SpIter, SpScratch, SpRet, true, word.Undefined)
        }
        // b.ii. If next is not a Number, throw TypeError and close iterator.
        v := t.Load(&*env.vs, SpVal)
        if !word.IsNumber(v) {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Math.sumPrecise requires all elements to be Numbers")
            return runtime.IteratorClose(env, t, SpIter, SpScratch, SpRet, true, word.Undefined)
        }
        // b.iii-v. Accumulate exact sum and increment count.
        acc.Add(value.NumberValue(v))
        count = count +% 1
    }
    // 8-12. Return rounded exact sum.
    return value.FromNumber(acc.Result())
}

// ECMA-262 21.3.2.35 Math.tan (sec-math.tan)
/// Math.tan as a native function: 1. Let n be ? ToNumber(x). 2-4. std.math.Tan's rows.
export MathTan(env: mut runtime.Env, fp: u64): word.Value {
    return ApplyUnary(env, fp, math.Tan)
}

// ECMA-262 21.3.2.36 Math.tanh (sec-math.tanh)
/// Math.tanh as a native function: 1. Let n be ? ToNumber(x). 2-5. std.math.Tanh's rows.
export MathTanh(env: mut runtime.Env, fp: u64): word.Value {
    return ApplyUnary(env, fp, math.Tanh)
}

// ECMA-262 21.3.2.37 Math.trunc (sec-math.trunc)
/// Math.trunc as a native function: 1. Let n be ? ToNumber(x). 2-4. std.math.RoundToZero (exact).
export MathTrunc(env: mut runtime.Env, fp: u64): word.Value {
    return ApplyUnary(env, fp, math.RoundToZero)
}
