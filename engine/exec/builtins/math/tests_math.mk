// Why: Unit-test the pure `f64` `Math` cores and provide `Same`, `Nan`, and `Inf` helpers for sibling math test files.
// What: `Same`, `Nan`, `Inf`, and seven `test` blocks covering `Layer()`, `Pow`, `Round`, `Fround`, `Sign`/`Max`/`Min`/`Clz32`/`Imul`, `Hypot`, and `F16round`.
// How: Compares IEEE-754 bit patterns via `Same` so `+0`, `-0`, and `NaN` values are distinguished exactly.

import std.math

// Same reports bit-for-bit equality, so +0 and -0 differ and every NaN is one value. It and
// Nan and Inf serve every test file of the module.
Same(a: f64, b: f64): bool {
    if a != a {
        return b != b
    }
    return a.Bits() == b.Bits()
}

const Nan: f64 = 0.0 / 0.0
const Inf: f64 = 1.0 / 0.0

test "math layer witness" {
    Assert(Layer() > 0)
}

test "Pow keeps ECMAScript's NaN rows and IEEE's others (6.1.6.1.3)" {
    // Step 1: a NaN exponent is NaN, even for a base of 1.
    Assert(Same(Pow(1.0, Nan), Nan))
    Assert(Same(Pow(2.0, Nan), Nan))
    // Step 2: a zero exponent is 1, even for a NaN base.
    Assert(Same(Pow(Nan, 0.0), 1.0))
    Assert(Same(Pow(Nan, -0.0), 1.0))
    // Step 3: a NaN base with a nonzero exponent.
    Assert(Same(Pow(Nan, 1.0), Nan))
    // Steps 4 and 5: infinite bases.
    Assert(Same(Pow(Inf, 0.5), Inf))
    Assert(Same(Pow(Inf, -0.5), 0.0))
    Assert(Same(Pow(-Inf, 3.0), -Inf))
    Assert(Same(Pow(-Inf, 2.0), Inf))
    Assert(Same(Pow(-Inf, -3.0), -0.0))
    Assert(Same(Pow(-Inf, -2.0), 0.0))
    // Steps 6 and 7: zero bases.
    Assert(Same(Pow(0.0, 2.0), 0.0))
    Assert(Same(Pow(0.0, -2.0), Inf))
    Assert(Same(Pow(-0.0, 3.0), -0.0))
    Assert(Same(Pow(-0.0, 2.0), 0.0))
    Assert(Same(Pow(-0.0, -3.0), -Inf))
    Assert(Same(Pow(-0.0, -2.0), Inf))
    // Steps 9 and 10: infinite exponents, NaN at abs(base) = 1 where IEEE gives 1.
    Assert(Same(Pow(1.0, Inf), Nan))
    Assert(Same(Pow(-1.0, Inf), Nan))
    Assert(Same(Pow(1.0, -Inf), Nan))
    Assert(Same(Pow(-1.0, -Inf), Nan))
    Assert(Same(Pow(2.0, Inf), Inf))
    Assert(Same(Pow(0.5, Inf), 0.0))
    Assert(Same(Pow(2.0, -Inf), 0.0))
    Assert(Same(Pow(0.5, -Inf), Inf))
    // Step 12: a negative base with a non-integral exponent.
    Assert(Same(Pow(-8.0, 1.0 / 3.0), Nan))
    // Step 13: the approximation, exact here.
    Assert(Same(Pow(2.0, 10.0), 1024.0))
    Assert(Same(Pow(-2.0, 3.0), -8.0))
}

test "Round ties toward +inf with the -0 rules (21.3.2.29)" {
    Assert(Same(Round(3.5), 4.0))
    Assert(Same(Round(-3.5), -3.0))
    Assert(Same(Round(2.5), 3.0))
    Assert(Same(Round(-2.5), -2.0))
    Assert(Same(Round(2.4), 2.0))
    Assert(Same(Round(-2.6), -3.0))
    // The largest double below 0.5: floor(x + 0.5) would give 1.
    Assert(Same(Round(0.49999999999999994), 0.0))
    Assert(Same(Round(-0.49999999999999994), -0.0))
    // Steps 3 and 4.
    Assert(Same(Round(0.25), 0.0))
    Assert(Same(Round(5e-324), 0.0))
    Assert(Same(Round(-0.5), -0.0))
    Assert(Same(Round(-0.25), -0.0))
    Assert(Same(Round(-5e-324), -0.0))
    Assert(Same(Round(0.5), 1.0))
    Assert(Same(Round(-0.5000000000000001), -1.0))
    // Step 2: integral and non-finite values are themselves.
    Assert(Same(Round(0.0), 0.0))
    Assert(Same(Round(-0.0), -0.0))
    Assert(Same(Round(Inf), Inf))
    Assert(Same(Round(-Inf), -Inf))
    Assert(Same(Round(Nan), Nan))
    Assert(Same(Round(4503599627370495.5), 4503599627370496.0))
    Assert(Same(Round(-4503599627370495.5), -4503599627370495.0))
    Assert(Same(Round(4503599627370497.0), 4503599627370497.0))
    Assert(Same(Round(9007199254740993.0), 9007199254740992.0))
    Assert(Same(Round(1.7976931348623157e308), 1.7976931348623157e308))
}

test "Fround rounds to binary32 and saturates to infinity at the midpoint (21.3.2.17)" {
    Assert(Same(Fround(Nan), Nan))
    Assert(Same(Fround(0.0), 0.0))
    Assert(Same(Fround(-0.0), -0.0))
    Assert(Same(Fround(Inf), Inf))
    Assert(Same(Fround(-Inf), -Inf))
    Assert(Same(Fround(1.5), 1.5))
    Assert(Same(Fround(0.1), 0.10000000149011612))
    Assert(Same(Fround(-0.1), -0.10000000149011612))
    // The largest f32, and the midpoint above it (2^128 - 2^103), which rounds to even: up.
    max_f32 := f64.FromBits(0x47EF_FFFF_E000_0000)
    midpoint := f64.FromBits(0x47EF_FFFF_F000_0000)
    below_midpoint := f64.FromBits(0x47EF_FFFF_EFFF_FFFF)
    Assert(Same(Fround(max_f32), max_f32))
    Assert(Same(Fround(below_midpoint), max_f32))
    Assert(Same(Fround(midpoint), Inf))
    Assert(Same(Fround(-midpoint), -Inf))
    Assert(Same(Fround(-below_midpoint), -max_f32))
    Assert(Same(Fround(1.7976931348623157e308), Inf))
    // Subnormal f32s, and below half the least of them.
    least_f32 := f64.FromBits(0x36A0_0000_0000_0000)
    Assert(Same(Fround(least_f32), least_f32))
    Assert(Same(Fround(least_f32 / 2.0), 0.0))
    Assert(Same(Fround(-least_f32 / 2.0), -0.0))
    Assert(Same(Fround(least_f32 * 0.75), least_f32))
    Assert(Same(Fround(5e-324), 0.0))
}

test "Sign, Max, Min, Clz32, Imul follow their steps" {
    Assert(Same(Sign(Nan), Nan))
    Assert(Same(Sign(0.0), 0.0))
    Assert(Same(Sign(-0.0), -0.0))
    Assert(Same(Sign(-5e-324), -1.0))
    Assert(Same(Sign(Inf), 1.0))
    Assert(Same(Sign(-Inf), -1.0))

    Assert(Same(Max(-Inf, -0.0), -0.0))
    Assert(Same(Max(-0.0, 0.0), 0.0))
    Assert(Same(Max(0.0, -0.0), 0.0))
    Assert(Same(Max(1.0, Nan), Nan))
    Assert(Same(Max(Nan, 1.0), Nan))
    Assert(Same(Max(1.0, 2.0), 2.0))
    Assert(Same(Max(2.0, Inf), Inf))
    Assert(Same(Min(Inf, 0.0), 0.0))
    Assert(Same(Min(0.0, -0.0), -0.0))
    Assert(Same(Min(-0.0, 0.0), -0.0))
    Assert(Same(Min(1.0, Nan), Nan))
    Assert(Same(Min(-Inf, 1.0), -Inf))

    Assert(Same(Clz32(0), 32.0))
    Assert(Same(Clz32(1), 31.0))
    Assert(Same(Clz32(0x8000_0000), 0.0))
    Assert(Same(Imul(2, 4), 8.0))
    Assert(Same(Imul(0xFFFF_FFFF, 5), -5.0))
    Assert(Same(Imul(0xFFFF_FFFE, 5), -10.0))
    Assert(Same(Imul(0x7FFF_FFFF, 2), -2.0))
    Assert(Same(Imul(0x8000_0000, 0x8000_0000), 0.0))
}

test "Hypot: infinity beats NaN, zeros give +0, scaling avoids overflow (21.3.2.19)" {
    empty: [0]f64 = []
    Assert(Same(Hypot(empty[0..0]), 0.0))
    a: [3]f64 = [Nan, Inf, 1.0]
    Assert(Same(Hypot(a[0..3]), Inf))
    b: [3]f64 = [Nan, -Inf, Nan]
    Assert(Same(Hypot(b[0..3]), Inf))
    c: [2]f64 = [Nan, 0.0]
    Assert(Same(Hypot(c[0..2]), Nan))
    d: [3]f64 = [-0.0, -0.0, 0.0]
    Assert(Same(Hypot(d[0..3]), 0.0))
    e: [1]f64 = [-3.0]
    Assert(Same(Hypot(e[0..1]), 3.0))
    f: [2]f64 = [3.0, 4.0]
    Assert(Same(Hypot(f[0..2]), 5.0))
    g: [3]f64 = [2.0, 3.0, 6.0]
    Assert(Same(Hypot(g[0..3]), 7.0))
    // Squares that overflow and underflow naively.
    h: [3]f64 = [1e300, 1e300, 1e300]
    Assert(math.Abs(Hypot(h[0..3]) - 1.7320508075688772e300) <= 1e285)
    i: [3]f64 = [3e-300, 4e-300, 0.0]
    Assert(math.Abs(Hypot(i[0..3]) - 5e-300) <= 1e-315)
    j: [4]f64 = [1.0, 1.0, 1.0, 1.0]
    Assert(Same(Hypot(j[0..4]), 2.0))
    // A hundred squares of 1e-16 vanish from an uncompensated sum beside 1 (it gives exactly
    // 1); the compensated one keeps them: sqrt(1 + 1e-14), whose correct rounding (Python,
    // exact rational sum and a 60-digit root) is 0x3FF0_0000_0000_0017, within 2 ulp.
    var k: [101]f64 = [1e-8; 101]
    k[0] = 1.0
    Assert(math.Abs(Hypot(k[0..101]) - f64.FromBits(0x3FF0_0000_0000_0017)) <= 4.440892098500626e-16)
}

test "O07A Math.f16round exact IEEE-754 binary16 rounding (normals, subnormals, ties-to-even, overflow)" {
    Assert(Same(F16round(0.0), 0.0))
    Assert(Same(F16round(-0.0), -0.0))
    Assert(Same(F16round(Inf), Inf))
    Assert(Same(F16round(-Inf), -Inf))
    Assert(Same(F16round(Nan), Nan))
    Assert(Same(F16round(1.0), 1.0))
    Assert(Same(F16round(1.337), 1.3369140625))
    // Ties to even: 1 + 2^-11 rounds to 1 (even LSB=0), 1 + 2^-10 + 2^-11 rounds to 1 + 2^-9
    Assert(Same(F16round(1.0 + 1.0 / 2048.0), 1.0))
    Assert(Same(F16round(1.0 + 3.0 / 2048.0), 1.0 + 1.0 / 512.0))
    // Smallest positive binary16 subnormal is 2^-24; half of it (2^-25) ties to even (0), above rounds to 2^-24
    Assert(Same(F16round(f64.FromBits(0x3E70_0000_0000_0000)), f64.FromBits(0x3E70_0000_0000_0000)))
    Assert(Same(F16round(f64.FromBits(0x3E60_0000_0000_0000)), 0.0))
    Assert(Same(F16round(f64.FromBits(0x3E60_0000_0000_0001)), f64.FromBits(0x3E70_0000_0000_0000)))
    Assert(Same(F16round(-f64.FromBits(0x3E60_0000_0000_0000)), -0.0))
    // Max finite binary16 is 65504; 65519.999 rounds to 65504, 65520 ties to even -> Infinity
    Assert(Same(F16round(65504.0), 65504.0))
    Assert(Same(F16round(65519.5), 65504.0))
    Assert(Same(F16round(65520.0), Inf))
    Assert(Same(F16round(-65520.0), -Inf))
}
