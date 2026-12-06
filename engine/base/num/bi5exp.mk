// Why: Models ECMA-262 `toExponential` and `toPrecision` formatting rules as an independent oracle for `FuzzNumconv`.
// What: `ModelIsPowerOfTen`, `ModelPowerOfTenNearest`, `ModelReadExponential`, `ModelCheckToExponential`, and `ModelCheckToPrecision`.
// How: Rebuilds expected decimal/exponential layouts over `bi5fmt.mk` and `bi5model.mk` helpers and checks ties-to-away rounding plus power-of-ten exponent boundary rules.

import std.big

// Whether the digits n are "1" and zeros: a result of 10^f * 10^q, which also has a rival on the
// finer grid one exponent lower.
ModelIsPowerOfTen(n: str): bool {
    if n.Byte(0) != 0x31 {
        return false
    }
    for i in 1..n.Len() {
        if n.Byte(i) != 0x30 {
            return false
        }
    }
    return true
}

// Whether 10^f * 10^q is at least as near to mag as the largest f + 1 digits one exponent lower,
// (10^(f + 1) - 1) * 10^(q - 1), a tie going to the larger value: (2 * 10^(f + 1) - 1) * 10^(q - 1)
// <= 2 * mag (21.1.3.2 step 11.a.i and 21.1.3.5 step 11.a choose e as well as n).
ModelPowerOfTenNearest(a: &Arena, f: int, q: int, mag: f64): OutOfMemory!bool {
    sp := ModelSplit(mag)
    top := try ModelPow(a, 10, f + 1)
    two_top := try top.Shl(a, 1)
    one := try big.FromI64(a, 1)
    lo := try two_top.Sub(a, &one)
    pw := try ModelPow(a, 10, ModelAbs(q - 1))
    return (try ModelCmp(a, &lo, &pw, q - 1, Cast[i64](sp.m), sp.e + 1)) <= 0
}

// The exponential output's digits n (int then frac) and exponent e, when out has the exponential
// layout of a non-zero value with sign neg; none otherwise.
ModelReadExponential(a: &Arena, out: str, neg: bool): OutOfMemory!?(n: str, e: int) from a {
    o := ModelSplitOut(out) else { return none }
    if o.neg != neg || o.int_digits.Len() != 1 || o.int_digits.Byte(0) == 0x30 {
        return none
    }
    n := try ModelConcat(a, o.int_digits, o.frac_digits)
    var t := Text.New(a)
    if neg {
        try t.Push("-")
    }
    try ModelPushExponential(a, mut t, n, o.exp)
    if t.Str() != out {
        return none
    }
    return some((n: n, e: o.exp))
}

// ECMA-262 21.1.3.2 Number.prototype.toExponential (sec-number.prototype.toexponential) for a
// finite x: whether out is its result, with f in 0..100 when has_arg, else for
// an undefined fractionDigits.
ModelCheckToExponential(a: &Arena, x: f64, f: int, has_arg: bool, out: str): OutOfMemory!bool {
    var sc := try a.Sub()
    defer sc.Free()
    // 10. x = 0: f + 1 zeros and exponent 0; -0 is not below zero (step 9), so it gets no sign.
    if x == 0.0 {
        var t := Text.New(&sc)
        digits := if has_arg { f + 1 } else { 1 }
        try ModelPushZeros(mut t, digits)
        z := t.Done()
        var w := Text.New(&sc)
        try ModelPushExponential(&sc, mut w, z, 0)
        return w.Str() == out
    }
    r_opt := try ModelReadExponential(&sc, out, x < 0.0)
    r := r_opt else { return false }
    mag := ModelMag(x)
    if !has_arg {
        // 11.b. Undefined fractionDigits: the fewest digits n * 10^(e - ff) that round to x.
        return try ModelCheckShortest(&sc, r.n, r.e - (r.n.Len() - 1), mag)
    }
    // 11.a.i. f + 1 digits, n * 10^(e - f) nearest x with ties to the larger n.
    if r.n.Len() != f + 1 {
        return false
    }
    if ModelIsPowerOfTen(r.n) && !(try ModelPowerOfTenNearest(&sc, f, r.e - f, mag)) {
        return false
    }
    n := try ModelParseBig(&sc, r.n, 10)
    return try ModelTiesUp(&sc, &n, r.e - f, mag)
}

// ECMA-262 21.1.3.5 Number.prototype.toPrecision (sec-number.prototype.toprecision) for a finite
// x and p in 1..100: whether out is its result.
ModelCheckToPrecision(a: &Arena, x: f64, p: int, out: str): OutOfMemory!bool {
    var sc := try a.Sub()
    defer sc.Free()
    var t := Text.New(&sc)
    // 10. x = 0: m is p zeros and e is 0; -0 gets no sign (step 9).
    if x == 0.0 {
        try t.Push("0")
        if p > 1 {
            try t.Push(".")
            try ModelPushZeros(mut t, p - 1)
        }
        return t.Str() == out
    }
    // 11.a-b. n has p digits and n * 10^(e - p + 1) is nearest x, ties to the larger n: read n
    // and e back from out, whatever its layout.
    o := ModelSplitOut(out) else { return false }
    if o.neg != (x < 0.0) {
        return false
    }
    n := ModelStripLeading(try ModelConcat(&sc, o.int_digits, o.frac_digits))
    if n.Len() != p {
        return false
    }
    e := o.exp - o.frac_digits.Len() + p - 1
    // 9. A negative x gets "-".
    if o.neg {
        try t.Push("-")
    }
    if e < -6 || e >= p {
        // 11.c. Exponential layout.
        try ModelPushExponential(&sc, mut t, n, e)
    } else if e == p - 1 {
        // 12. All p digits.
        try t.Push(n)
    } else if e >= 0 {
        // 13. e + 1 digits, ".", the remaining p - (e + 1).
        try t.Push(n[0..e + 1])
        try t.Push(".")
        try t.Push(n[e + 1..p])
    } else {
        // 14. "0.", -(e + 1) zeros, the p digits.
        try t.Push("0.")
        try ModelPushZeros(mut t, -(e + 1))
        try t.Push(n)
    }
    if t.Str() != out {
        return false
    }
    mag := ModelMag(x)
    if ModelIsPowerOfTen(n) && !(try ModelPowerOfTenNearest(&sc, p - 1, e - p + 1, mag)) {
        return false
    }
    nv := try ModelParseBig(&sc, n, 10)
    return try ModelTiesUp(&sc, &nv, e - p + 1, mag)
}
