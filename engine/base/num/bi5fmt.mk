// Why: Models ECMA-262 decimal `Number::toString` and `toFixed` formatting rules as an independent oracle for `FuzzNumconv`.
// What: `ModelOut`, `ModelSplitOut`, `ModelLayoutToString`, `ModelCheckShortest`, `ModelTiesUp`, `ModelCheckToString`, and `ModelCheckToFixed`.
// How: Parses formatted output back into `(int_digits, frac_digits, exp)`, checks byte-for-byte specification layout, and verifies shortest/nearest rounding against `bi5model.mk` bounds.

import std.big
import std.math

// A finite double prints with a decimal exponent in -324..308. An output exponent past this bound
// is wrong for every double, and rejecting it before any power of ten keeps the model's work
// bounded whatever a broken conversion prints.
const ModelOutExpMax = 400

// A decimal output split as [-] int [. frac] [e (+|-) exp].
plain view struct ModelOut {
    neg: bool
    int_digits: str
    frac_digits: str
    exp: int
}

// Splits a decimal output; none when it is not [-] digits [. digits] [e (+|-) digits] with an
// exponent of at most ModelOutExpMax in magnitude.
ModelSplitOut(s: str): ?ModelOut {
    b := s.AsBytes()
    n := b.Len()
    var i := 0
    neg := n > 0 && b[0] == 0x2D
    if neg {
        i = 1
    }
    int_lo := i
    for i < n && ModelIsDec(b[i]) {
        i += 1
    }
    if i == int_lo {
        return none
    }
    int_hi := i
    var frac_lo := i
    var frac_hi := i
    if i < n && b[i] == 0x2E {
        frac_lo = i + 1
        i += 1
        for i < n && ModelIsDec(b[i]) {
            i += 1
        }
        frac_hi = i
        if frac_hi == frac_lo {
            return none
        }
    }
    e := ModelScanExponent(b, i)
    if e.end != n || ModelAbs(e.exp) > ModelOutExpMax {
        return none
    }
    return some(ModelOut(neg: neg, int_digits: s[int_lo..int_hi], frac_digits: s[frac_lo..frac_hi], exp: e.exp))
}

// x ++ y in a.
ModelConcat(a: &Arena, x: str, y: str): OutOfMemory!str from a {
    var t := Text.New(a)
    try t.Push(x)
    try t.Push(y)
    return t.Done()
}

// Pushes count '0's.
ModelPushZeros(t: mut Text, count: int): OutOfMemory!void {
    for _ in 0..count {
        try t.Push("0")
    }
}

// Pushes "e", the sign and |e| (ECMA-262 6.1.6.1.20 steps 9-12).
ModelPushExp(a: &Arena, t: mut Text, e: int): OutOfMemory!void {
    try t.Push(if e < 0 { "e-" } else { "e+" })
    try t.Push(try a.Fmt("{v}", (v: ModelAbs(e))))
}

// Pushes the exponential layout of the digits n and exponent e: the first digit, "." and the rest
// when there is more than one digit, then the exponent (ECMA-262 6.1.6.1.20 steps 9-12, 21.1.3.2
// steps 12-15, 21.1.3.5 step 11.c).
ModelPushExponential(a: &Arena, t: mut Text, n: str, e: int): OutOfMemory!void {
    try t.Push(n[0..1])
    if n.Len() > 1 {
        try t.Push(".")
        try t.Push(n[1..n.Len()])
    }
    try ModelPushExp(a, t, e)
}

// s without leading zeros, "" for zero.
ModelStripLeading(s: str): str from s {
    var i := 0
    for i < s.Len() && s.Byte(i) == 0x30 {
        i += 1
    }
    return s[i..s.Len()]
}

// Number::toString's layout of s * 10^(n - k), k = s.Len() (ECMA-262 6.1.6.1.20 steps 6-12).
ModelLayoutToString(a: &Arena, neg: bool, s: str, n: int): OutOfMemory!str from a {
    k := s.Len()
    var t := Text.New(a)
    if neg {
        try t.Push("-")
    }
    if k <= n && n <= 21 {
        // 6.a. The k digits of s followed by n - k zeros.
        try t.Push(s)
        try ModelPushZeros(mut t, n - k)
    } else if 0 < n && n <= 21 {
        // 6.b. The first n digits, ".", the remaining k - n digits.
        try t.Push(s[0..n])
        try t.Push(".")
        try t.Push(s[n..k])
    } else if -6 < n && n <= 0 {
        // 6.c-d. "0.", -n zeros, the k digits.
        try t.Push("0.")
        try ModelPushZeros(mut t, -n)
        try t.Push(s)
    } else {
        // 9-12. The first digit, "." and the rest when k > 1, then the exponent n - 1.
        try ModelPushExponential(a, mut t, s, n - 1)
    }
    return t.Done()
}

// Whether a form one digit shorter than digits * r^(p - 1), that is digits[0..k - 1] * r^p or the
// next multiple of r^p, rounds to mag; digits has k >= 2 digits. Every shorter form that rounds to
// mag puts one of these two inside mag's rounding interval, which holds digits * r^(p - 1) (and
// when digits ends in a zero, the first is digits' own value).
ModelShorterRounds(a: &Arena, digits: str, r: int, p: int, mag: f64): OutOfMemory!bool {
    t := try ModelParseBig(a, digits[0..digits.Len() - 1], r)
    pw := try ModelPow(a, r, ModelAbs(p))
    if try ModelRoundsTo(a, &t, &pw, p, mag) {
        return true
    }
    one := try big.FromI64(a, 1)
    t1 := try t.Add(a, &one)
    return try ModelRoundsTo(a, &t1, &pw, p, mag)
}

// Whether s * 10^q (s decimal digits without a leading zero) is the shortest form of the finite
// non-zero magnitude mag: it rounds to mag, no form with fewer digits does (so s has no trailing
// zero), and no other form of s's length is nearer (ECMA-262 6.1.6.1.20 step 5, 21.1.3.2 step
// 11.b.i).
ModelCheckShortest(a: &Arena, s: str, q: int, mag: f64): OutOfMemory!bool {
    sv := try ModelParseBig(a, s, 10)
    pw := try ModelPow(a, 10, ModelAbs(q))
    if !(try ModelRoundsTo(a, &sv, &pw, q, mag)) {
        return false
    }
    if s.Len() > 1 && (try ModelShorterRounds(a, s, 10, q + 1, mag)) {
        return false
    }
    // OCT: the nearest of the shortest forms, ties to the even s: the specification's recommended
    // alternative of step 5, which math.ShortestDigits gives; the
    // normative step leaves the last digit open.
    return try ModelNearest(a, &sv, &pw, q, mag, true)
}

// Whether n * 10^q is mag rounded to the 10^q grid, a tie going to the larger n:
// (2n - 1) * 10^q <= 2 * mag < (2n + 1) * 10^q (ECMA-262 21.1.3.2 step 11.a.i, 21.1.3.3 step
// 11.a, 21.1.3.5 step 11.a).
ModelTiesUp(a: &Arena, n: &big.Int, q: int, mag: f64): OutOfMemory!bool {
    pw := try ModelPow(a, 10, ModelAbs(q))
    mid := try ModelMidpoints(a, n, &pw, q, mag)
    return mid.lo <= 0 && mid.hi > 0
}

// The non-finite and zero results that every conversion shares (ECMA-262 6.1.6.1.20 steps 1-4).
ModelSpecialString(x: f64): ?str {
    if x != x {
        return some("NaN")
    }
    if x == 0.0 {
        return some("0")
    }
    if math.IsInf(x) {
        return some(if x < 0.0 { "-Infinity" } else { "Infinity" })
    }
    return none
}

// ECMA-262 6.1.6.1.20 Number::toString (x, 10) (sec-numeric-types-number-tostring):
// model: whether out is its result for x.
ModelCheckToString(a: &Arena, x: f64, out: str): OutOfMemory!bool {
    // 1-4. NaN, zeros, infinities; a negative x is "-" and the string of -x.
    if sp := ModelSpecialString(x) {
        return out == sp
    }
    var sc := try a.Sub()
    defer sc.Free()
    o := ModelSplitOut(out) else { return false }
    if o.neg != (x < 0.0) {
        return false
    }
    // 5. Read k, n and s back from out: s is its digits without the zeros at either end.
    all := ModelStripLeading(try ModelConcat(&sc, o.int_digits, o.frac_digits))
    var k := all.Len()
    for k > 0 && all.Byte(k - 1) == 0x30 {
        k -= 1
    }
    if k == 0 {
        return false
    }
    s := all[0..k]
    q := o.exp - o.frac_digits.Len() + (all.Len() - k)
    // 6-12. The layout of s and n = q + k must be out itself.
    if (try ModelLayoutToString(&sc, o.neg, s, q + k)) != out {
        return false
    }
    return try ModelCheckShortest(&sc, s, q, ModelMag(x))
}

// ECMA-262 21.1.3.3 Number.prototype.toFixed (sec-number.prototype.tofixed) for a finite x and
// f in 0..100: whether out is its result; ts is Number::toString(x).
ModelCheckToFixed(a: &Arena, x: f64, f: int, out: str, ts: str): OutOfMemory!bool {
    mag := ModelMag(x)
    // 10. x >= 10^21 is ToString(x), its sign included.
    if mag >= 1e21 {
        return out == ts
    }
    var sc := try a.Sub()
    defer sc.Free()
    o := ModelSplitOut(out) else { return false }
    if o.frac_digits.Len() != f {
        return false
    }
    // 11.a. n is out's digits read as one integer, n / 10^f nearest x with ties up.
    n_digits := try ModelConcat(&sc, o.int_digits, o.frac_digits)
    // 11.b-c. m is n's digits, "0" for zero; with f != 0 it gets zeros in front to f + 1 digits
    // and a point before its last f digits.
    var m := ModelStripLeading(n_digits)
    if m.Len() == 0 {
        m = "0"
    }
    var t := Text.New(&sc)
    // 9. A negative x (not -0) gets "-".
    if x < 0.0 {
        try t.Push("-")
    }
    if f == 0 {
        try t.Push(m)
    } else {
        k := m.Len()
        if k <= f {
            // 11.c.ii. Padded to f + 1 digits, the part before the point is the single "0".
            try t.Push("0.")
            try ModelPushZeros(mut t, f - k)
            try t.Push(m)
        } else {
            try t.Push(m[0..k - f])
            try t.Push(".")
            try t.Push(m[k - f..k])
        }
    }
    if t.Str() != out {
        return false
    }
    n := try ModelParseBig(&sc, n_digits, 10)
    return try ModelTiesUp(&sc, &n, -f, mag)
}
