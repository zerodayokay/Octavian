// Why: Verify that `std.math` functions used directly by `Math` natives match all ECMAScript 21.3.2 edge-case rows.
// What: `Unary` helper and five `test` blocks covering basic, trigonometric, `atan2`, exponential/logarithmic, and hyperbolic `std.math` edge cases.
// How: Runs bit-exact `Same` checks over every spec boundary row (`NaN`, `+-0`, `+-Inf`, and domain limits).

import std.math

// Unary applies f to each input of a row and checks the bits of each expected result.
Unary(f: fn(f64): f64, inputs: []f64, expected: []f64): bool {
    for i in 0..inputs.Len() {
        if !Same(f(inputs[i]), expected[i]) {
            return false
        }
    }
    return true
}

test "std edge rows: abs, floor, ceil, trunc, sqrt, cbrt" {
    i: [5]f64 = [Nan, 0.0, -0.0, Inf, -Inf]
    Assert(Unary(math.Abs, i[0..5], [Nan, 0.0, 0.0, Inf, Inf][0..5]))
    Assert(Unary(math.Floor, i[0..5], [Nan, 0.0, -0.0, Inf, -Inf][0..5]))
    Assert(Unary(math.Ceil, i[0..5], [Nan, 0.0, -0.0, Inf, -Inf][0..5]))
    Assert(Unary(math.RoundToZero, i[0..5], [Nan, 0.0, -0.0, Inf, -Inf][0..5]))
    Assert(Unary(math.Cbrt, i[0..5], [Nan, 0.0, -0.0, Inf, -Inf][0..5]))
    Assert(Unary(math.Sqrt, i[0..5], [Nan, 0.0, -0.0, Inf, Nan][0..5]))
    // Ceil of (-1, 0) is -0; trunc of (-1, 0) is -0; floor of (0, 1) is +0.
    Assert(Same(math.Ceil(-0.5), -0.0))
    Assert(Same(math.RoundToZero(-0.5), -0.0))
    Assert(Same(math.Floor(0.5), 0.0))
    Assert(Same(math.Sqrt(-1.0), Nan))
    Assert(Same(math.Cbrt(-8.0), -2.0))
}

test "std edge rows: sin, cos, tan, asin, acos, atan" {
    i: [5]f64 = [Nan, 0.0, -0.0, Inf, -Inf]
    Assert(Unary(math.Sin, i[0..5], [Nan, 0.0, -0.0, Nan, Nan][0..5]))
    Assert(Unary(math.Cos, i[0..5], [Nan, 1.0, 1.0, Nan, Nan][0..5]))
    Assert(Unary(math.Tan, i[0..5], [Nan, 0.0, -0.0, Nan, Nan][0..5]))
    Assert(Unary(math.Asin, i[0..3], [Nan, 0.0, -0.0][0..3]))
    Assert(Unary(math.Atan, i[0..5], [Nan, 0.0, -0.0, math.Pi / 2.0, -math.Pi / 2.0][0..5]))
    Assert(Same(math.Asin(1.5), Nan))
    Assert(Same(math.Asin(-1.5), Nan))
    Assert(Same(math.Acos(Nan), Nan))
    Assert(Same(math.Acos(1.5), Nan))
    Assert(Same(math.Acos(-1.5), Nan))
    Assert(Same(math.Acos(1.0), 0.0))
}

test "std edge rows: atan2 (21.3.2.8)" {
    // Steps 1 to 3: NaN in either argument.
    Assert(Same(math.Atan2(Nan, 1.0), Nan))
    Assert(Same(math.Atan2(1.0, Nan), Nan))
    // Step 4: y is +inf.
    Assert(Same(math.Atan2(Inf, Inf), math.Pi / 4.0))
    Assert(Same(math.Atan2(Inf, -Inf), 3.0 * math.Pi / 4.0))
    Assert(Same(math.Atan2(Inf, 1.0), math.Pi / 2.0))
    // Step 5: y is -inf.
    Assert(Same(math.Atan2(-Inf, Inf), -math.Pi / 4.0))
    Assert(Same(math.Atan2(-Inf, -Inf), -3.0 * math.Pi / 4.0))
    Assert(Same(math.Atan2(-Inf, 1.0), -math.Pi / 2.0))
    // Step 6: y is +0.
    Assert(Same(math.Atan2(0.0, 1.0), 0.0))
    Assert(Same(math.Atan2(0.0, 0.0), 0.0))
    Assert(Same(math.Atan2(0.0, -0.0), math.Pi))
    Assert(Same(math.Atan2(0.0, -1.0), math.Pi))
    // Step 7: y is -0.
    Assert(Same(math.Atan2(-0.0, 1.0), -0.0))
    Assert(Same(math.Atan2(-0.0, 0.0), -0.0))
    Assert(Same(math.Atan2(-0.0, -0.0), -math.Pi))
    Assert(Same(math.Atan2(-0.0, -1.0), -math.Pi))
    // Steps 9 to 11: x infinite or zero with y finite and nonzero.
    Assert(Same(math.Atan2(1.0, Inf), 0.0))
    Assert(Same(math.Atan2(-1.0, Inf), -0.0))
    Assert(Same(math.Atan2(1.0, -Inf), math.Pi))
    Assert(Same(math.Atan2(-1.0, -Inf), -math.Pi))
    Assert(Same(math.Atan2(1.0, 0.0), math.Pi / 2.0))
    Assert(Same(math.Atan2(-1.0, -0.0), -math.Pi / 2.0))
}

test "std edge rows: exp, expm1, log, log1p, log2, log10" {
    i: [5]f64 = [Nan, 0.0, -0.0, Inf, -Inf]
    Assert(Unary(math.Exp, i[0..5], [Nan, 1.0, 1.0, Inf, 0.0][0..5]))
    Assert(Unary(math.Expm1, i[0..5], [Nan, 0.0, -0.0, Inf, -1.0][0..5]))
    Assert(Unary(math.Log, i[0..5], [Nan, -Inf, -Inf, Inf, Nan][0..5]))
    Assert(Unary(math.Log2, i[0..5], [Nan, -Inf, -Inf, Inf, Nan][0..5]))
    Assert(Unary(math.Log10, i[0..5], [Nan, -Inf, -Inf, Inf, Nan][0..5]))
    Assert(Unary(math.Log1p, i[0..5], [Nan, 0.0, -0.0, Inf, Nan][0..5]))
    Assert(Same(math.Log(1.0), 0.0))
    Assert(Same(math.Log2(1.0), 0.0))
    Assert(Same(math.Log10(1.0), 0.0))
    Assert(Same(math.Log(-1.0), Nan))
    Assert(Same(math.Log2(-1.0), Nan))
    Assert(Same(math.Log10(-1.0), Nan))
    Assert(Same(math.Log1p(-1.0), -Inf))
    Assert(Same(math.Log1p(-2.0), Nan))
    Assert(Same(math.Log2(8.0), 3.0))
    Assert(Same(math.Log10(1000.0), 3.0))
}

test "std edge rows: sinh, cosh, tanh, asinh, acosh, atanh" {
    i: [5]f64 = [Nan, 0.0, -0.0, Inf, -Inf]
    Assert(Unary(math.Sinh, i[0..5], [Nan, 0.0, -0.0, Inf, -Inf][0..5]))
    Assert(Unary(math.Cosh, i[0..5], [Nan, 1.0, 1.0, Inf, Inf][0..5]))
    Assert(Unary(math.Tanh, i[0..5], [Nan, 0.0, -0.0, 1.0, -1.0][0..5]))
    Assert(Unary(math.Asinh, i[0..5], [Nan, 0.0, -0.0, Inf, -Inf][0..5]))
    Assert(Unary(math.Atanh, i[0..3], [Nan, 0.0, -0.0][0..3]))
    Assert(Same(math.Atanh(1.0), Inf))
    Assert(Same(math.Atanh(-1.0), -Inf))
    Assert(Same(math.Atanh(1.5), Nan))
    Assert(Same(math.Atanh(-1.5), Nan))
    Assert(Same(math.Acosh(Nan), Nan))
    Assert(Same(math.Acosh(1.0), 0.0))
    Assert(Same(math.Acosh(0.5), Nan))
    Assert(Same(math.Acosh(-Inf), Nan))
    Assert(Same(math.Acosh(Inf), Inf))
}
