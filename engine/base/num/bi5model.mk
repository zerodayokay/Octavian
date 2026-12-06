// Why: Provides an independent `std.big` big-decimal oracle for fuzz-testing `oct_base.num` conversions without sharing implementation code.
// What: `ModelDec`, `ModelSplit`, `ModelMag`, `ModelParseBig`, `ModelPow`, `ModelRoundsTo`, `ModelInInterval`, `ModelNearest`, and `ModelCheckDec`.
// How: Splits finite `f64` values into exact `m * 2^e` integers and checks candidate digit strings against exact dyadic rounding intervals and midpoints using `std.big.Int`.

import std.big
import std.math

// A parsed exponent stops growing past this; far exponents are decided by magnitude alone.
const ModelExpCap = 1_000_000_000

// The implicit bit of a normal double's significand.
const ModelHidden: u64 = 0x0010_0000_0000_0000

// A decimal value digits * 10^q: digits has no leading zero and is "" for zero.
plain view struct ModelDec {
    neg: bool
    inf: bool
    digits: str
    q: int
}

// |x| as m * 2^e exactly, for a finite non-zero x: m < 2^53, and e = -1074 for a subnormal.
ModelSplit(x: f64): (m: u64, e: int) {
    bits := x.Bits() & 0x7FFF_FFFF_FFFF_FFFF
    raw := Trunc[int](bits >> 52)
    frac := bits & 0x000F_FFFF_FFFF_FFFF
    if raw == 0 {
        return (m: frac, e: -1074)
    }
    return (m: frac | ModelHidden, e: raw - 1075)
}

// |x|, -0 and NaN included.
ModelMag(x: f64): f64 {
    return f64.FromBits(x.Bits() & 0x7FFF_FFFF_FFFF_FFFF)
}

// Whether got is a number (not NaN) whose sign bit is set exactly when neg is.
ModelSignOk(got: f64, neg: bool): bool {
    return got == got && ((got.Bits() >> 63) == 1) == neg
}

ModelAbs(v: int): int {
    return if v < 0 { -v } else { v }
}

// The digit value of c ('0'-'9', 'a'-'z', 'A'-'Z'), or 36 when c is no digit.
ModelDigit(c: u8): int {
    if c >= 0x30 && c <= 0x39 {
        return int(c) - 0x30
    }
    if c >= 0x61 && c <= 0x7A {
        return int(c) - 0x61 + 10
    }
    if c >= 0x41 && c <= 0x5A {
        return int(c) - 0x41 + 10
    }
    return 36
}

ModelIsDec(c: u8): bool {
    return c >= 0x30 && c <= 0x39
}

// Whether s is one or more digits of radix r.
ModelAllDigits(s: str, r: int): bool {
    if s.Len() == 0 {
        return false
    }
    for i in 0..s.Len() {
        if ModelDigit(s.Byte(i)) >= r {
            return false
        }
    }
    return true
}

// The integer that the digits s spell in radix r. Callers validate s with ModelAllDigits.
ModelParseBig(a: &Arena, s: str, r: int): OutOfMemory!big.Int from a {
    v := big.Parse(a, s, r, s.Len()) else e {
        match e {
            OutOfMemory { fail OutOfMemory }
            _ {
                // INVARIANT numconv-model: callers pass one or more digits valid in radix r, at most s.Len() of them
                Panic("numconv model: big.Parse rejected validated digits")
            }
        }
    }
    return v
}

// r^k by squaring, k >= 0.
ModelPow(a: &Arena, r: int, k: int): OutOfMemory!big.Int from a {
    var result := try big.FromI64(a, 1)
    var base := try big.FromI64(a, i64(r))
    var e := k
    for e > 0 {
        if (e & 1) == 1 {
            result = try result.Mul(a, &base)
        }
        e = e >> 1
        if e > 0 {
            base = try base.Mul(a, &base)
        }
    }
    return result
}

// The sign of l - r * 2^t.
ModelCmpShift(a: &Arena, l: &big.Int, r: &big.Int, t: int): OutOfMemory!int {
    if t >= 0 {
        rs := try r.Shl(a, t)
        return l.Cmp(&rs)
    }
    ls := try l.Shl(a, -t)
    return ls.Cmp(r)
}

// The sign of n * b^p - m * 2^t, where pw = b^|p| (unread when p = 0): exact, by
// cross-multiplying.
ModelCmp(a: &Arena, n: &big.Int, pw: &big.Int, p: int, m: i64, t: int): OutOfMemory!int {
    mb := try big.FromI64(a, m)
    if p > 0 {
        l := try n.Mul(a, pw)
        return try ModelCmpShift(a, &l, &mb, t)
    }
    if p == 0 {
        return try ModelCmpShift(a, n, &mb, t)
    }
    r := try mb.Mul(a, pw)
    return try ModelCmpShift(a, n, &r, t)
}

// Whether n * b^p (pw = b^|p|) lies in the rounding interval of the finite non-zero magnitude y:
// the values that round to y, half to even (ECMA-262 6.1.6.1, "the Number value for").
ModelRoundsTo(a: &Arena, n: &big.Int, pw: &big.Int, p: int, y: f64): OutOfMemory!bool {
    if p > 0 {
        // An integer value: scale it once, not once per bound.
        v := try n.Mul(a, pw)
        return try ModelInInterval(a, &v, pw, 0, y)
    }
    return try ModelInInterval(a, n, pw, p, y)
}

// ModelRoundsTo's two bounds.
ModelInInterval(a: &Arena, n: &big.Int, pw: &big.Int, p: int, y: f64): OutOfMemory!bool {
    sp := ModelSplit(y)
    // The gap below a power of two is half the gap above, except at the smallest normal.
    var lo_m := 2 * sp.m - 1
    var lo_t := sp.e - 1
    if sp.m == ModelHidden && sp.e > -1074 {
        lo_m = 4 * sp.m - 1
        lo_t = sp.e - 2
    }
    c_lo := try ModelCmp(a, n, pw, p, Cast[i64](lo_m), lo_t)
    c_hi := try ModelCmp(a, n, pw, p, Cast[i64](2 * sp.m + 1), sp.e - 1)
    // A midpoint rounds to the even significand, so the interval is closed exactly when m is even.
    if (sp.m & 1) == 0 {
        return c_lo >= 0 && c_hi <= 0
    }
    return c_lo > 0 && c_hi < 0
}

// The signs of the two midpoints around n * b^q against the finite non-zero magnitude mag:
// lo of (2n - 1) * b^q - 2 * mag, hi of (2n + 1) * b^q - 2 * mag; pw = b^|q|.
ModelMidpoints(a: &Arena, n: &big.Int, pw: &big.Int, q: int, mag: f64): OutOfMemory!(lo: int, hi: int) {
    sp := ModelSplit(mag)
    m := Cast[i64](sp.m)
    one := try big.FromI64(a, 1)
    two_n := try n.Shl(a, 1)
    lo := try two_n.Sub(a, &one)
    hi := try two_n.Add(a, &one)
    return (lo: try ModelCmp(a, &lo, pw, q, m, sp.e + 1), hi: try ModelCmp(a, &hi, pw, q, m, sp.e + 1))
}

// Whether n * b^q (pw = b^|q|) is the nearest to the finite non-zero magnitude mag of the forms
// of its length that round to mag: neither n + 1 nor n - 1 is nearer and still rounds to it. A
// neighbour exactly as near beats n only when ties_even and n is odd.
ModelNearest(a: &Arena, n: &big.Int, pw: &big.Int, q: int, mag: f64, ties_even: bool): OutOfMemory!bool {
    mid := try ModelMidpoints(a, n, pw, q, mag)
    tie_loses := ties_even && n.Bit(0)
    one := try big.FromI64(a, 1)
    if mid.hi < 0 || (mid.hi == 0 && tie_loses) {
        up := try n.Add(a, &one)
        if try ModelRoundsTo(a, &up, pw, q, mag) {
            return false
        }
    }
    if mid.lo > 0 || (mid.lo == 0 && tie_loses) {
        down := try n.Sub(a, &one)
        if try ModelRoundsTo(a, &down, pw, q, mag) {
            return false
        }
    }
    return true
}

// Whether the magnitude mag is the Number value for n * b^p, n > 0: zero at or below 2^-1075,
// an infinity from (2^54 - 1) * 2^970 (the midpoint above the largest double, odd, so it rounds up).
ModelCheckRounded(a: &Arena, n: &big.Int, b: int, p: int, mag: f64): OutOfMemory!bool {
    pw := try ModelPow(a, b, ModelAbs(p))
    if mag == 0.0 {
        return (try ModelCmp(a, n, &pw, p, 1, -1075)) <= 0
    }
    if math.IsInf(mag) {
        return (try ModelCmp(a, n, &pw, p, (i64(1) << 54) - 1, 970)) >= 0
    }
    return try ModelRoundsTo(a, n, &pw, p, mag)
}

// Whether got is the Number value for the signed value (neg ? -1 : 1) * n * b^p, zeros signed.
ModelCheckSigned(a: &Arena, n: &big.Int, b: int, p: int, neg: bool, got: f64): OutOfMemory!bool {
    if !ModelSignOk(got, neg) {
        return false
    }
    if n.Sign() == 0 {
        return got == 0.0
    }
    return try ModelCheckRounded(a, n, b, p, ModelMag(got))
}

// Whether got is the Number value for the decimal d.
// OCT: correctly rounded at every length, where
// RoundMVResult (sec-roundmvresult) lets an implementation cut the digits after the 20th
// significant one or raise the 20th.
ModelCheckDec(a: &Arena, d: &ModelDec, got: f64): OutOfMemory!bool {
    if d.inf {
        inf := if d.neg { -math.Inf } else { math.Inf }
        return got.Bits() == inf.Bits()
    }
    dn := d.digits.Len()
    // A non-zero value lies in [10^(dn - 1 + q), 10^(dn + q)): far exponents are decided without
    // big powers, at or past 10^309 an infinity and at or below 10^-324 a zero.
    if dn > 0 && dn - 1 + d.q >= 309 {
        return ModelSignOk(got, d.neg) && math.IsInf(got)
    }
    if dn > 0 && dn + d.q <= -324 {
        return ModelSignOk(got, d.neg) && got == 0.0
    }
    var s := try a.Sub()
    defer s.Free()
    n := if dn == 0 { try big.FromI64(&s, 0) } else { try ModelParseBig(&s, d.digits, 10) }
    return try ModelCheckSigned(&s, &n, 10, d.q, d.neg, got)
}
