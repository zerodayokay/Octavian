// Why: Implement `Math.hypot` over an arbitrary-length slice of coerced `f64` values with overflow- and underflow-safe scaling.
// What: `Hypot` and private `ScaledRootSumSquares`.
// How: Returns `+Inf` before `NaN` when any argument is infinite, `+0` for all zeros, delegates 2-arg calls to `std.math.Hypot`, and uses Kahan-compensated scaling by the largest magnitude for n-ary inputs.

import std.math

/// Hypot is Math.hypot over its coerced arguments (`std.math.Hypot` handles two arguments;
/// n-ary calls scale directly). An infinity wins over a NaN, all zeros give +0, and the sum of
/// squares is scaled by the largest magnitude, so no square overflows or underflows to
/// zero; two arguments go to std's Hypot, which is correctly scaled already. O(n), two
/// passes; allocates nothing.
// ECMA-262 21.3.2.19 Math.hypot (sec-math.hypot)
export Hypot(coerced: []f64): f64 {
    // 3. If any number is +-inf, return +inf (before the NaN test: inf beats NaN).
    // 4 and 5. Track NaN and the largest magnitude in the same pass.
    var largest := 0.0
    var saw_nan := false
    for number in coerced {
        if math.IsInf(number) {
            return math.Inf
        }
        if math.IsNan(number) {
            saw_nan = true
        } else if math.Abs(number) > largest {
            largest = math.Abs(number)
        }
    }
    // 5.a. If any number is NaN, return NaN.
    if saw_nan {
        return math.Nan
    }
    // 6. If every number is +-0, return +0.
    if largest == 0.0 {
        return 0.0
    }
    // 7. The implementation-approximated root of the sum of squares.
    // std.math.Hypot takes two arguments; the n-ary scaled sum is computed directly here.
    if coerced.Len() == 2 {
        return math.Hypot(coerced[0], coerced[1])
    }
    return ScaledRootSumSquares(coerced, largest)
}

// ScaledRootSumSquares is largest x sqrt(sum((x / largest)^2)), the sum compensated
// (Kahan), so every term lies in [0, 1] and the result neither overflows nor loses the
// small terms. largest is the greatest magnitude, nonzero and finite.
ScaledRootSumSquares(coerced: []f64, largest: f64): f64 {
    var sum := 0.0
    var compensation := 0.0
    for number in coerced {
        scaled := number / largest
        term := scaled * scaled - compensation
        next := sum + term
        compensation = (next - sum) - term
        sum = next
    }
    return math.Sqrt(sum) * largest
}
