// Why: Implement the ECMAScript `Math` numerical cores that `std.math` lacks or defines with different edge-case rules.
// What: `Pow`, `Round`, `Fround`, `F16round`, `Sign`, `Max`, `Min`, `Clz32`, `Imul`, and `IntegerOrInfinity`.
// How: Pure, allocation-free O(1) operations matching ECMAScript NaN, `-0`, tie-breaking, and IEEE-754 binary16/binary32 rounding semantics.

import oct_base.bits
import std.math

// The f64 nearest 2^128 - 2^103, the midpoint between the largest f32 and 2^128: a value
// at or above it in magnitude rounds to an f32 infinity under roundTiesToEven, since the
// largest f32's significand is odd.
const F32OverflowBits: u64 = 0x47EF_FFFF_F000_0000

// 2^52: every f64 at or above it in magnitude is integral.
const TwoPow52: f64 = 4503599627370496.0

/// Pow is Number::exponentiate, which Math.pow and `**` share: std's Pow with the two
/// rows where ECMAScript keeps its historical NaN (a NaN exponent, and a base of +-1 with
/// an infinite exponent). O(1); allocates nothing.
// ECMA-262 6.1.6.1.3 Number::exponentiate (sec-numeric-types-number-exponentiate)
export Pow(base: f64, exponent: f64): f64 {
    // 1. If exponent is NaN, return NaN (IEEE 754 gives 1 for a base of 1).
    if math.IsNan(exponent) {
        return math.Nan
    }
    // 9.b and 10.b. abs(base) = 1 with an infinite exponent is NaN, where IEEE gives 1.
    if math.IsInf(exponent) && math.Abs(base) == 1.0 {
        return math.Nan
    }
    // 2 to 7, 9.a, 9.c, 10.a, 10.c, 12 and 13. std's Pow follows IEEE 754-2019 pow on these
    // rows: an exponent of +-0 gives 1, a NaN base gives NaN, the infinite and zero bases
    // give the signs the steps list, and a negative base with a non-integral exponent NaN.
    return math.Pow(base, exponent)
}

/// Round is Math.round on a Number: the nearest integral Number, a tie going toward +inf,
/// with the -0 rules of steps 3 and 4 (`std.math.Round` rounds ties away from zero).
/// Exact. O(1); allocates nothing.
// ECMA-262 21.3.2.29 Math.round (sec-math.round)
export Round(n: f64): f64 {
    // 2. If n is not finite or is integral, return n (this keeps -0).
    if !math.IsFinite(n) || math.Abs(n) >= TwoPow52 {
        return n
    }
    floor := math.Floor(n)
    if floor == n {
        return n
    }
    // 3. If 0 < n < 0.5, return +0.
    if n > 0.0 && n < 0.5 {
        return 0.0
    }
    // 4. If -0.5 <= n < 0, return -0.
    if n < 0.0 && n >= -0.5 {
        return -0.0
    }
    // 5. The integral Number closest to n, a tie toward +inf. With abs(n) >= 0.5 and
    // abs(n) < 2^52, n - floor(n) is exact, so the tie test is exact (no n + 0.5 rounding).
    return if n - floor >= 0.5 { floor + 1.0 } else { floor }
}

/// Fround is Math.fround on a Number: n rounded to binary32 with roundTiesToEven, then
/// widened. A finite n that rounds to an f32 infinity gives the infinity, where Cast[f32]
/// would panic. Exact. O(1); allocates nothing.
// ECMA-262 21.3.2.17 Math.fround (sec-math.fround)
export Fround(n: f64): f64 {
    // 2. If n is NaN, return NaN.
    if math.IsNan(n) {
        return math.Nan
    }
    // 3. If n is +-0 or +-inf, return n.
    if n == 0.0 || math.IsInf(n) {
        return n
    }
    // 4. A magnitude at or above the midpoint past the largest f32 rounds to an infinity.
    // Cast[f32] panics on overflow where fround must return an infinity, and std.math's Narrow helper is private.
    if math.Abs(n) >= f64.FromBits(F32OverflowBits) {
        return math.CopySign(math.Inf, n)
    }
    // 4 and 5. Below the midpoint Cast[f32] rounds to nearest-even without panicking, and
    // the widening is exact.
    return f64(Cast[f32](n))
}

/// F16round is Math.f16round on a Number: n rounded directly from binary64 to IEEE 754 binary16
/// with roundTiesToEven (zero double-rounding), then widened back to binary64. Exact. O(1); no allocation.
// ECMA-262 21.3.2.18 Math.f16round (sec-math.f16round)
export F16round(n: f64): f64 {
    // 2. If n is NaN, return NaN.
    if math.IsNan(n) {
        return math.Nan
    }
    // 3. If n is +0, -0, +inf, or -inf, return n.
    if n == 0.0 || math.IsInf(n) {
        return n
    }
    // 4. Convert n directly from binary64 bits to binary16 using roundTiesToEven.
    b := n.Bits()
    sign16 := Trunc[u16]((b >> 48) & 0x8000)
    exp := Cast[int]((b >> 52) & 0x7FF)
    mant := b & 0x000F_FFFF_FFFF_FFFF
    var h: u16 = sign16
    if exp != 0 {
        unbiased := exp - 1023
        if unbiased > 15 {
            h = sign16 | 0x7C00
        } else if unbiased >= -14 {
            sig53 := (u64(1) << 52) | mant
            half_bit := u64(1) << 41
            rem := sig53 & ((u64(1) << 42) -% 1)
            var q := sig53 >> 42
            if rem > half_bit || (rem == half_bit && (q & 1) != 0) {
                q = q +% 1
            }
            var out_exp := unbiased + 15
            if q == 2048 {
                q = 1024
                out_exp += 1
            }
            if out_exp >= 31 {
                h = sign16 | 0x7C00
            } else {
                h = sign16 | (Trunc[u16](out_exp) << 10) | Trunc[u16](q & 0x3FF)
            }
        } else if unbiased >= -25 {
            // Subnormal or underflow boundary: unbiased in [-25, -15].
            sig53 := (u64(1) << 52) | mant
            shift := 28 - unbiased
            var rounded := sig53 >> shift
            mask := (u64(1) << shift) -% 1
            rem_sub := sig53 & mask
            half_sub := u64(1) << (shift - 1)
            if rem_sub > half_sub || (rem_sub == half_sub && (rounded & 1) != 0) {
                rounded = rounded +% 1
            }
            h = sign16 | Trunc[u16](rounded)
        }
    }
    // 5. Widen binary16 `h` back to binary64 exactly.
    sign64 := u64((h >> 15) & 1) << 63
    exp16 := u64((h >> 10) & 0x1F)
    mant16 := u64(h & 0x3FF)
    if exp16 == 0 {
        if mant16 == 0 {
            return f64.FromBits(sign64)
        }
        var m := mant16
        var e: u64 = 1009
        for (m & 0x400) == 0 {
            m = m << 1
            e = e -% 1
        }
        return f64.FromBits(sign64 | (e << 52) | ((m & 0x3FF) << 42))
    }
    if exp16 == 31 {
        return f64.FromBits(sign64 | 0x7FF0_0000_0000_0000)
    }
    return f64.FromBits(sign64 | ((exp16 +% 1008) << 52) | (mant16 << 42))
}

/// Sign is Math.sign on a Number. O(1); allocates nothing.
// ECMA-262 21.3.2.30 Math.sign (sec-math.sign)
export Sign(n: f64): f64 {
    // 2. If n is NaN, +0 or -0, return n.
    if math.IsNan(n) || n == 0.0 {
        return n
    }
    // 3. If n < -0, return -1.
    if n < 0.0 {
        return -1.0
    }
    // 4. Return 1.
    return 1.0
}

/// Max is one step of Math.max's loop: the greater of the running highest and the next
/// number, NaN if either is NaN, +0 above -0. Math.max folds it from -inf over its
/// coerced arguments. O(1); allocates nothing.
// ECMA-262 21.3.2.25 Math.max (sec-math.max)
export Max(highest: f64, number: f64): f64 {
    // 4.a. If number is NaN, return NaN (a NaN highest came from an earlier step's return).
    if math.IsNan(number) || math.IsNan(highest) {
        return math.Nan
    }
    // 4.b. If number is +0 and highest is -0, set highest to +0.
    if number == 0.0 && highest == 0.0 {
        return if number.Bits() == 0 { number } else { highest }
    }
    // 4.c. If number > highest, set highest to number.
    return if number > highest { number } else { highest }
}

/// Min is one step of Math.min's loop: the lesser of the running lowest and the next
/// number, NaN if either is NaN, -0 below +0. Math.min folds it from +inf. O(1);
/// allocates nothing.
// ECMA-262 21.3.2.26 Math.min (sec-math.min)
export Min(lowest: f64, number: f64): f64 {
    // 4.a. If number is NaN, return NaN.
    if math.IsNan(number) || math.IsNan(lowest) {
        return math.Nan
    }
    // 4.b. If number is -0 and lowest is +0, set lowest to -0.
    if number == 0.0 && lowest == 0.0 {
        return if number.Bits() != 0 { number } else { lowest }
    }
    // 4.c. If number < lowest, set lowest to number.
    return if number < lowest { number } else { lowest }
}

/// Clz32 is Math.clz32 after ToUint32: the count of leading zero bits of n. O(1).
// ECMA-262 21.3.2.11 Math.clz32 (sec-math.clz32)
export Clz32(n: u32): f64 {
    // 2 and 3. The leading zero bits of the 32-bit representation, as a Number.
    return Cast[f64](math.LeadingZeros32(n))
}

/// Imul is Math.imul after ToUint32 on both arguments: the product modulo 2^32 as a
/// signed 32-bit integer. O(1).
// ECMA-262 21.3.2.20 Math.imul (sec-math.imul)
export Imul(a: u32, b: u32): f64 {
    // 3. (a x b) modulo 2^32: the wrapping product is that residue by definition.
    product := a *% b
    // 4 and 5. A product at or above 2^31 is product - 2^32: the two's-complement reading.
    return f64(bits.U32AsI32(product))
}

// ECMA-262 7.1.5 ToIntegerOrInfinity (sec-tointegerorinfinity)
/// IntegerOrInfinity is ToIntegerOrInfinity's steps 2 to 5 over an f64 (its ToNumber done): NaN and ±0 give +0, ±∞ stay, others truncate toward zero.
export IntegerOrInfinity(d: f64): f64 {
    if math.IsNan(d) || d == 0.0 {
        return 0.0
    }
    t := math.RoundToZero(d)
    // truncate(-0.5) is -0: the spec's mathematical value is 0, so +0.
    return if t == 0.0 { 0.0 } else { t }
}
