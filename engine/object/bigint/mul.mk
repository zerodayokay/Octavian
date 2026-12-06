// Why: large BigInt products need subquadratic algorithms without heap allocation during recursion.
// What: MulScratchLimbs and Mul for arbitrary-length magnitude multiplication.
// How: dispatches by the shorter operand's limb count across schoolbook, Karatsuba, and Toom-3 thresholds in tuning, slicing pieces when one operand is at least twice as long and reusing caller scratch.

import tuning

// Multiplication of magnitudes: schoolbook below `tuning.BigIntKaratsubaLimbs` limbs in
// the shorter operand, Karatsuba below `tuning.BigIntToom3Limbs`, Toom-3 above; an operand at least twice the other's
// length is cut into pieces of the shorter one's length. Every level takes its buffers from the caller's scratch and
// hands the rest down, so nothing allocates.
//
// Scratch bound: with U(n) the limbs a product whose longer operand has n limbs needs, the levels below use, besides
// their recursive call (whose longer operand has at most the stated limbs):
//   Karatsuba, h = ceil(n / 2): 6h + 1 (|a0 - a1|, |b1 - b0|, their product, z0 + z2 and its carry); calls at h.
//   Toom-3, k = ceil(n / 3): 6(k + 2) for the evaluations and 3(2k + 2) for the three middle products; calls at k + 1.
//   Pieces, for a shorter operand of m <= n / 2 limbs: 2m for a piece's product; calls at m.
// U(n) = 8n + 64 holds for each by induction: 7n + 72, 6.7n + 104 (n >= 256) and 5n + 64 are all at most 8n + 64 at
// the sizes each is used.

/// Scratch limbs `Mul` needs for operands of `n` and `m` limbs (the bound above): none for the schoolbook product,
/// 2m + U(m) when the longer is cut into pieces of the shorter's length, else U of the longer.
export MulScratchLimbs(n: int, m: int): int {
    longer := if n > m { n } else { m }
    shorter := if n > m { m } else { n }
    if shorter < tuning.BigIntKaratsubaLimbs {
        return 0
    }
    if longer >= 2 * shorter {
        return 10 * shorter + 64
    }
    return 8 * longer + 64
}

/// `r = a * b` for magnitudes of any lengths (leading zero limbs allowed), `r.Len() == a.Len() + b.Len()`; `r` aliases
/// neither operand nor `scratch`, which holds `MulScratchLimbs` of the longer length.
export Mul(r: mut []u64, a: []u64, b: []u64, scratch: mut []u64) {
    if a.Len() < b.Len() {
        Mul(r, b, a, scratch)
        return
    }
    n := a.Len()
    m := b.Len()
    if m == 0 {
        r.Fill(0)
        return
    }
    if m < tuning.BigIntKaratsubaLimbs {
        Schoolbook(r, a, b)
        return
    }
    if n >= 2 * m {
        MulPieces(r, a, b, scratch)
        return
    }
    if m >= tuning.BigIntToom3Limbs && m > 2 * ((n + 2) / 3) {
        Toom3(r, a, b, scratch)
        return
    }
    Karatsuba(r, a, b, scratch)
}

/// Schoolbook product, one addmul_1 pass over the longer `a` per limb of `b` (`1 <= b.Len() <= a.Len()`).
Schoolbook(r: mut []u64, a: []u64, b: []u64) {
    n := a.Len()
    r[n] = Mul1(mut r[0..n], a, b[0])
    for i in 1..b.Len() {
        r[i + n] = AddMul1(mut r[i..i + n], a, b[i])
    }
}

/// `a * b` for `a.Len() >= 2 * b.Len()`: each piece of `a` of `b`'s length times `b`, added in at its offset.
MulPieces(r: mut []u64, a: []u64, b: []u64, scratch: mut []u64) {
    n := a.Len()
    m := b.Len()
    (left: t, right: rest) := scratch.SplitAt(2 * m)
    r.Fill(0)
    var i := 0
    for i < n {
        c := if n - i < m { n - i } else { m }
        Mul(mut t[0..c + m], a[i..i + c], b, rest)
        _ = AddTo(mut r[i..n + m], t[0..c + m])
        i += c
    }
}

/// Karatsuba's product for `ceil(n / 2) <= b.Len() <= a.Len() = n`, subtractive form: with `a = a1 x + a0` and
/// `b = b1 x + b0` at `x = 2^(64h)`, `a0 b1 + a1 b0 = z0 + z2 + (a0 - a1)(b1 - b0)`, so the middle term needs one
/// product of two h-limb differences and no carries out of them.
Karatsuba(r: mut []u64, a: []u64, b: []u64, scratch: mut []u64) {
    n := a.Len()
    m := b.Len()
    h := (n + 1) / 2
    (left: t, right: s1) := scratch.SplitAt(h)
    (left: u, right: s2) := s1.SplitAt(h)
    (left: p, right: s3) := s2.SplitAt(2 * h)
    (left: w, right: rest) := s3.SplitAt(2 * h + 1)
    // t = |a0 - a1| and u = |b1 - b0|, with their signs.
    a_neg := AbsDiff(t, a[0..h], a[h..n])
    b_neg := AbsDiff(u, b[h..m], b[0..h])
    // z0 = a0 b0 and z2 = a1 b1 tile r; p = t u.
    Mul(mut r[0..2 * h], a[0..h], b[0..h], rest)
    Mul(mut r[2 * h..n + m], a[h..n], b[h..m], rest)
    Mul(p, t[..], u[..], rest)
    // w = z0 + z2 + sign * p, the middle coefficient, never negative.
    w[2 * h] = AddMag(mut w[0..2 * h], r[0..2 * h], r[2 * h..n + m])
    if a_neg == b_neg {
        _ = AddTo(w, p[..])
    } else {
        _ = SubFrom(w, p[..])
    }
    AddClipped(mut r[h..n + m], w[..])
}

/// `r += x` where `x` may be longer than `r`: its limbs past `r` are zero (the sum fits `r`), so only `r`'s part is
/// added.
AddClipped(r: mut []u64, x: []u64) {
    l := if x.Len() < r.Len() { x.Len() } else { r.Len() }
    _ = AddTo(r, x[0..l])
}

/// Toom-3 for `2 * ceil(n / 3) < b.Len() <= a.Len() = n`: both operands in three pieces of `k = ceil(n / 3)` limbs,
/// evaluated at 0, 1, -1, -2 and infinity, multiplied there, and interpolated by Bodrato's sequence. The values at 1,
/// -1 and -2 and the interpolation run in `2k + 2`-limb two's complement, whose spare limb holds every intermediate's
/// sign, so no step tracks one apart.
Toom3(r: mut []u64, a: []u64, b: []u64, scratch: mut []u64) {
    n := a.Len()
    m := b.Len()
    k := (n + 2) / 3
    e := k + 2
    l := 2 * k + 2
    (left: ea, right: s1) := scratch.SplitAt(3 * e)
    (left: eb, right: s2) := s1.SplitAt(3 * e)
    (left: prods, right: rest) := s2.SplitAt(3 * l)
    // Evaluate both operands at 1, -1 and -2 (each value e limbs).
    ToomEvaluate(ea, a[0..k], a[k..2 * k], a[2 * k..n], e)
    ToomEvaluate(eb, b[0..k], b[k..2 * k], b[2 * k..m], e)
    // r(0) and r(inf) go straight into r; the gap between them is zeroed for the recomposition.
    Mul(mut r[0..2 * k], a[0..k], b[0..k], rest)
    Mul(mut r[4 * k..n + m], a[2 * k..n], b[2 * k..m], rest)
    (mut r[2 * k..4 * k]).Fill(0)
    // r(1), r(-1), r(-2): products of the magnitudes (k + 1 limbs each), negated back when the signs differ.
    for i in 0..3 {
        ToomPointProduct(mut prods[i * l..(i + 1) * l], mut ea[i * e..(i + 1) * e], mut eb[i * e..(i + 1) * e], k, rest)
    }
    ToomInterpolate(r, prods, k, l, n + m)
}

/// The values of `x0 + x1 t + x2 t^2` at t = 1, -1 and -2 into `out`'s three e-limb parts, in two's complement.
ToomEvaluate(out: mut []u64, x0: []u64, x1: []u64, x2: []u64, e: int) {
    (left: p1, right: s1) := out.SplitAt(e)
    (left: pm1, right: pm2) := s1.SplitAt(e)
    // p1 = x0 + x2 + x1; pm1 = x0 + x2 - x1.
    p1.Fill(0)
    (mut p1[0..x0.Len()]).CopyFrom(x0)
    _ = AddTo(p1, x2)
    pm1.CopyFrom(p1[..])
    _ = AddTo(p1, x1)
    _ = SubFrom(pm1, x1)
    // pm2 = (pm1 + x2) * 2 - x0.
    pm2.CopyFrom(pm1[..])
    _ = AddTo(pm2, x2)
    TcDouble(pm2)
    _ = SubFrom(pm2, x0)
}

/// `prod = pa * pb` for two e-limb two's complement values, into `prod` (2k + 2 limbs) in two's complement: their
/// magnitudes fit k + 1 limbs (|value| < 7 * 2^(64k)).
ToomPointProduct(prod: mut []u64, pa: mut []u64, pb: mut []u64, k: int, scratch: mut []u64) {
    na := TcAbs(pa)
    nb := TcAbs(pb)
    Mul(prod, pa[0..k + 1], pb[0..k + 1], scratch)
    if na != nb {
        TcNeg(prod)
    }
}

/// Bodrato's interpolation over `prods` = r(1), r(-1), r(-2) (each l limbs), with r(0) at `r[0..2k]` and r(inf) at
/// `r[4k..len]`, then the recomposition: the coefficients of t, t^2 and t^3 added in at k, 2k and 3k limbs.
ToomInterpolate(r: mut []u64, prods: mut []u64, k: int, l: int, len: int) {
    (left: r1, right: s1) := prods.SplitAt(l)
    (left: rm1, right: rm2) := s1.SplitAt(l)
    r0 := r[0..2 * k]
    rinf := r[4 * k..len]
    // r3 = (r(-2) - r(1)) / 3, exact.
    _ = SubFrom(rm2, r1[..])
    TcDiv3(rm2)
    // r1 = (r(1) - r(-1)) / 2.
    _ = SubFrom(r1, rm1[..])
    TcSar1(r1)
    // r2 = r(-1) - r(0).
    _ = SubFrom(rm1, r0)
    // r3 = (r2 - r3) / 2 + 2 r(inf).
    _ = SubFrom(rm2, rm1[..])
    TcNeg(rm2)
    TcSar1(rm2)
    _ = AddTo(rm2, rinf)
    _ = AddTo(rm2, rinf)
    // r2 = r2 + r1 - r(inf).
    _ = AddTo(rm1, r1[..])
    _ = SubFrom(rm1, rinf)
    // r1 = r1 - r3.
    _ = SubFrom(r1, rm2[..])
    // Each coefficient is now its true value, never negative: add r1, r2 and r3 in.
    AddClipped(mut r[k..len], r1[..])
    AddClipped(mut r[2 * k..len], rm1[..])
    AddClipped(mut r[3 * k..len], rm2[..])
}

// Two's complement helpers over a fixed width (the slice's), modulo 2^(64 * width).

/// True when `x` is negative: its top bit is set.
TcIsNeg(x: []u64): bool {
    return (x[x.Len() - 1] >> 63) != 0
}

/// `x = -x`.
TcNeg(x: mut []u64) {
    for i in 0..x.Len() {
        x[i] = ~x[i]
    }
    _ = AddLimb(x, 1)
}

/// `x = |x|`; true when `x` was negative.
TcAbs(x: mut []u64): bool {
    if TcIsNeg(x[..]) {
        TcNeg(x)
        return true
    }
    return false
}

/// `x = x * 2` in place.
TcDouble(x: mut []u64) {
    var carry: u64 = 0
    for i in 0..x.Len() {
        w := x[i]
        x[i] = (w << 1) | carry
        carry = w >> 63
    }
}

/// `x = x / 2`, rounding toward negative infinity (an arithmetic shift).
TcSar1(x: mut []u64) {
    neg := TcIsNeg(x[..])
    ShrInPlace(x, 1)
    if neg {
        x[x.Len() - 1] = x[x.Len() - 1] | (u64(1) << 63)
    }
}

/// `x = x / 3` for an `x` divisible by 3: on the magnitude, then the sign back.
TcDiv3(x: mut []u64) {
    neg := TcAbs(x)
    // A nonzero divisor: DivRem1 cannot fail.
    _ = DivRem1(x, 3) else { 0 }
    if neg {
        TcNeg(x)
    }
}
