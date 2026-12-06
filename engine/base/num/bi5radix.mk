// Why: Models ECMA-262 radix 2..36 `Number::toString` (excluding base 10) independently for `FuzzNumconv`.
// What: `ModelSplitRadix`, `ModelLowerDigits`, and `ModelCheckRadix`.
// How: Checks exact integer part `I <= |x| < I + 1` and verifies that the fraction is the shortest and nearest representation in base `r` that rounds back to `x`.

import std.big

// The integer and fraction digits of a radix output with sign neg: lowercase digits of radix r,
// no leading zero but a lone "0", a fraction without trailing zero; none otherwise.
ModelSplitRadix(out: str, neg: bool, r: int): ?(int_digits: str, frac_digits: str) {
    b := out.AsBytes()
    n := b.Len()
    var i := 0
    if neg {
        if n == 0 || b[0] != 0x2D {
            return none
        }
        i = 1
    }
    lo := i
    for i < n && b[i] != 0x2E {
        i += 1
    }
    int_digits := out[lo..i]
    var frac_digits := ""
    if i < n {
        frac_digits = out[i + 1..n]
        if frac_digits.Len() == 0 || frac_digits.Byte(frac_digits.Len() - 1) == 0x30 {
            return none
        }
    }
    if !ModelLowerDigits(int_digits, r) || (frac_digits.Len() > 0 && !ModelLowerDigits(frac_digits, r)) {
        return none
    }
    if int_digits.Len() > 1 && int_digits.Byte(0) == 0x30 {
        return none
    }
    return some((int_digits: int_digits, frac_digits: frac_digits))
}

// Whether s is one or more lowercase digits of radix r.
ModelLowerDigits(s: str, r: int): bool {
    if s.Len() == 0 {
        return false
    }
    for i in 0..s.Len() {
        c := s.Byte(i)
        if (c >= 0x41 && c <= 0x5A) || ModelDigit(c) >= r {
            return false
        }
    }
    return true
}

// Whether out is Number::toString(x, r) for a finite non-zero x and r in 2..36, r != 10.
ModelCheckRadix(a: &Arena, x: f64, r: int, out: str): OutOfMemory!bool {
    var sc := try a.Sub()
    defer sc.Free()
    // 3. A negative x is "-" and the string of -x.
    parts := ModelSplitRadix(out, x < 0.0, r) else { return false }
    mag := ModelMag(x)
    sp := ModelSplit(mag)
    m := Cast[i64](sp.m)
    // OCT: the integer part is exact, I <= |x| < I + 1 (instead of trailing zeros from step 5's
    // fewest digits for |x| >= 2^53 in a
    // radix that is not a power of two.
    one := try big.FromI64(&sc, 1)
    iv := try ModelParseBig(&sc, parts.int_digits, r)
    iv1 := try iv.Add(&sc, &one)
    if (try ModelCmp(&sc, &iv, &one, 0, m, sp.e)) > 0 || (try ModelCmp(&sc, &iv1, &one, 0, m, sp.e)) <= 0 {
        return false
    }
    // 5. All digits read as N / r^L, L fraction digits, round back to x.
    l := parts.frac_digits.Len()
    all := try ModelConcat(&sc, parts.int_digits, parts.frac_digits)
    nv := try ModelParseBig(&sc, all, r)
    pw := try ModelPow(&sc, r, l)
    if !(try ModelRoundsTo(&sc, &nv, &pw, -l, mag)) {
        return false
    }
    // 5. The fraction is the shortest: neither neighbour with L - 1 fraction digits rounds to x.
    if l == 0 {
        return true
    }
    if try ModelShorterRounds(&sc, all, r, 1 - l, mag) {
        return false
    }
    // OCT: the nearest of the shortest fractions, as the note's alternative step 5 recommends;
    // the normative step leaves the last digit open. An exact tie
    // is accepted either way: the note picks the even s, fmt.mk the even last digit, which differ
    // in an odd radix.
    return try ModelNearest(&sc, &nv, &pw, -l, mag, false)
}
