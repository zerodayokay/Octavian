// Why: BigInt multiplication, division, and cell operations share allocation-free multi-limb arithmetic loops.
// What: NormLen, CmpN, Cmp, AddMag, SubMag, AddTo, SubFrom, AddLimb, SubLimb, Mul1, AddMul1, SubMul1, DivRem1, ShlInto, ShrInPlace, and AbsDiff.
// How: operates on little-endian u64 limb slices in a single pass with carry, borrow, or remainder in a register; callers pre-size slices and ensure no destination aliases a source unless in-place.

import oct_platform.wide
import std.math

// Magnitude limb kernels: little-endian 64-bit limbs in slices, each kernel one pass over its
// operands with the carry, borrow or remainder in a register. They allocate nothing and take no heap; the algorithms
// (mul.mk, div.mk) and the cell operations (ops.mk) build on them. A destination never aliases a source unless the
// kernel says it works in place. Lengths are the callers' (internal invariants, never input): every slice below is cut
// to its operand's length first, so the loops run over one bound.

/// The length of `x` without its leading zero limbs: a normalized magnitude's length (BG1).
export NormLen(x: []u64): int {
    var n := x.Len()
    for n > 0 && x[n - 1] == 0 {
        n -= 1
    }
    return n
}

/// Compares `x` and `y`, of one length, as numbers: -1, 0 or 1.
export CmpN(x: []u64, y: []u64): int {
    var i := x.Len()
    ys := y[0..i]
    for i > 0 {
        i -= 1
        if x[i] != ys[i] {
            return if x[i] < ys[i] { -1 } else { 1 }
        }
    }
    return 0
}

/// Compares `x` and `y`, of any lengths and possibly with leading zero limbs, as numbers: -1, 0 or 1.
export Cmp(x: []u64, y: []u64): int {
    nx := NormLen(x)
    ny := NormLen(y)
    if nx != ny {
        return if nx < ny { -1 } else { 1 }
    }
    return CmpN(x[0..nx], y[0..nx])
}

/// `r = x + y` with `r.Len() == x.Len() >= y.Len()`; returns the carry out (0 or 1).
export AddMag(r: mut []u64, x: []u64, y: []u64): u64 {
    n := y.Len()
    xs := x[0..r.Len()]
    var c: u64 = 0
    for i in 0..n {
        t := math.AddCarry(xs[i], y[i], c)
        r[i] = t.sum
        c = t.carry
    }
    for i in n..xs.Len() {
        t := math.AddCarry(xs[i], 0, c)
        r[i] = t.sum
        c = t.carry
    }
    return c
}

/// `r = x - y` with `r.Len() == x.Len() >= y.Len()`; returns the borrow out (0 or 1).
export SubMag(r: mut []u64, x: []u64, y: []u64): u64 {
    n := y.Len()
    xs := x[0..r.Len()]
    var b: u64 = 0
    for i in 0..n {
        t := math.SubBorrow(xs[i], y[i], b)
        r[i] = t.diff
        b = t.borrow
    }
    for i in n..xs.Len() {
        t := math.SubBorrow(xs[i], 0, b)
        r[i] = t.diff
        b = t.borrow
    }
    return b
}

/// `r += x` in place with `r.Len() >= x.Len()`, the carry run through the rest of `r`; returns the carry out.
export AddTo(r: mut []u64, x: []u64): u64 {
    n := x.Len()
    var c: u64 = 0
    for i in 0..n {
        t := math.AddCarry(r[i], x[i], c)
        r[i] = t.sum
        c = t.carry
    }
    return AddLimb(mut r[n..r.Len()], c)
}

/// `r -= x` in place with `r.Len() >= x.Len()`, the borrow run through the rest of `r`; returns the borrow out.
export SubFrom(r: mut []u64, x: []u64): u64 {
    n := x.Len()
    var b: u64 = 0
    for i in 0..n {
        t := math.SubBorrow(r[i], x[i], b)
        r[i] = t.diff
        b = t.borrow
    }
    return SubLimb(mut r[n..r.Len()], b)
}

/// `r += k` in place for one limb `k`; returns the carry out. Stops at the first limb that takes no carry.
export AddLimb(r: mut []u64, k: u64): u64 {
    var c := k
    for i in 0..r.Len() {
        if c == 0 {
            return 0
        }
        t := math.AddCarry(r[i], c, 0)
        r[i] = t.sum
        c = t.carry
    }
    return c
}

/// `r -= k` in place for one limb `k`; returns the borrow out. Stops at the first limb that lends nothing.
export SubLimb(r: mut []u64, k: u64): u64 {
    var b := k
    for i in 0..r.Len() {
        if b == 0 {
            return 0
        }
        t := math.SubBorrow(r[i], b, 0)
        r[i] = t.diff
        b = t.borrow
    }
    return b
}

/// mul_1: `r = a * k` with `r.Len() == a.Len()`; returns the high limb. The high word of each product is at most
/// 2^64 - 2, so adding the carry flag to it cannot wrap.
export Mul1(r: mut []u64, a: []u64, k: u64): u64 {
    src := a[0..r.Len()]
    var c: u64 = 0
    for i in 0..src.Len() {
        p := wide.MulWide(src[i], k)
        t := math.AddCarry(p.lo, c, 0)
        r[i] = t.sum
        c = p.hi +% t.carry
    }
    return c
}

/// addmul_1: `r += a * k` with `r.Len() == a.Len()`; returns the carry limb. `r[i] + a[i] * k + c` is at most
/// 2^128 - 1, so the high word and both carry flags sum without wrapping.
export AddMul1(r: mut []u64, a: []u64, k: u64): u64 {
    src := a[0..r.Len()]
    var c: u64 = 0
    for i in 0..src.Len() {
        p := wide.MulWide(src[i], k)
        t := math.AddCarry(p.lo, r[i], 0)
        u := math.AddCarry(t.sum, c, 0)
        r[i] = u.sum
        c = p.hi +% t.carry +% u.carry
    }
    return c
}

/// submul_1: `r -= a * k` with `r.Len() == a.Len()`; returns the borrow limb, what `r` was short of the product.
/// `a[i] * k + c` is at most 2^128 - 2^64, so its high word and the borrow flag sum without wrapping.
export SubMul1(r: mut []u64, a: []u64, k: u64): u64 {
    src := a[0..r.Len()]
    var c: u64 = 0
    for i in 0..src.Len() {
        p := wide.MulWide(src[i], k)
        t := math.AddCarry(p.lo, c, 0)
        s := math.SubBorrow(r[i], t.sum, 0)
        r[i] = s.diff
        c = p.hi +% t.carry +% s.borrow
    }
    return c
}

/// divrem_1: `x = x / d` in place, most significant limb first; returns the remainder. Fails with the wide divide's
/// QuotientOverflow only for `d = 0` (the running remainder stays below `d`, so the high word is always below it).
export DivRem1(x: mut []u64, d: u64): wide.QuotientOverflow!u64 {
    var r: u64 = 0
    var i := x.Len()
    for i > 0 {
        i -= 1
        qr := try wide.DivWide(r, x[i], d)
        x[i] = qr.q
        r = qr.r
    }
    return r
}

/// `r = a << s` for `0 <= s < 64` with `r.Len() == a.Len()`; returns the bits shifted out of the top limb.
export ShlInto(r: mut []u64, a: []u64, s: int): u64 {
    src := a[0..r.Len()]
    if s == 0 {
        r.CopyFrom(src)
        return 0
    }
    back := 64 - s
    var carry: u64 = 0
    for i in 0..src.Len() {
        w := src[i]
        r[i] = (w << s) | carry
        carry = w >> back
    }
    return carry
}

/// `x >>= s` in place for `0 <= s < 64`, zeros entering at the top.
export ShrInPlace(x: mut []u64, s: int) {
    if s == 0 || x.Len() == 0 {
        return
    }
    back := 64 - s
    last := x.Len() - 1
    for i in 0..last {
        x[i] = (x[i] >> s) | (x[i + 1] << back)
    }
    x[last] = x[last] >> s
}

/// `r = |x - y|` for magnitudes of any lengths up to `r.Len()`, the rest of `r` zeroed; true when `x < y`.
export AbsDiff(r: mut []u64, x: []u64, y: []u64): bool {
    nx := NormLen(x)
    ny := NormLen(y)
    neg := Cmp(x[0..nx], y[0..ny]) < 0
    big := if neg { y[0..ny] } else { x[0..nx] }
    small := if neg { x[0..nx] } else { y[0..ny] }
    nb := big.Len()
    _ = SubMag(mut r[0..nb], big, small)
    (mut r[nb..r.Len()]).Fill(0)
    return neg
}
