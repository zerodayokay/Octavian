// Why: arbitrary-precision BigInt division and remainder need both a small basecase and a subquadratic algorithm for large operands.
// What: DivScratchLimbs and DivMod for magnitude quotient and remainder.
// How: uses Knuth's algorithm D below tuning.BigIntBurnikelZieglerLimbs divisor limbs and Burnikel-Ziegler recursive division above, working in place on caller scratch without heap allocation.

import oct_platform.wide
import std.math
import tuning

// Division of magnitudes: Knuth's algorithm D (TAOCP vol. 2, 4.3.1) below
// `tuning.BigIntBurnikelZieglerLimbs` divisor limbs, Burnikel and Ziegler's recursive division above (the form of
// Brent and Zimmermann, Modern Computer Arithmetic, algorithm 1.9, RecursiveDivRem). Both work in place on the
// shifted dividend, which ends as the remainder, and take every buffer from the caller's scratch.
//
// The shared contract of the in-place steps below: `u` holds n + m limbs, `v` n limbs with its top bit set, `q` m
// limbs. The step writes the low m limbs of floor(u / v) to `q`, leaves the remainder in `u[0..n]` with `u[n..]`
// zero, and returns the quotient's limb at m (`u < 2^(64(n + m))` and `v >= 2^(64n - 1)` bound it by 1).

/// Scratch limbs `DivMod` needs for an `n`-limb dividend and an `m`-limb divisor (n >= m): none for one divisor limb;
/// else the shifted operands and, for the recursive division, one partial product of a quotient piece (c <= the
/// quotient's length and the divisor's) with its multiplication's scratch.
export DivScratchLimbs(n: int, m: int): int {
    if m <= 1 {
        return 0
    }
    c := if n - m + 1 < m { n - m + 1 } else { m }
    return n + 1 + m + (c + 1) + MulScratchLimbs(c, c)
}

/// `q = a / b` and `r = a mod b` for magnitudes, truncated: `b` normalized and nonzero, `a.Len() >= b.Len()`,
/// `q.Len() == a.Len() - b.Len() + 1`, `r.Len() == b.Len()`; `scratch` holds `DivScratchLimbs(a.Len(), b.Len())`.
export DivMod(q: mut []u64, r: mut []u64, a: []u64, b: []u64, scratch: mut []u64) {
    n := b.Len()
    la := a.Len()
    if n == 1 {
        q.CopyFrom(a)
        // b's one limb is nonzero, so the divide cannot fail.
        r[0] = DivRem1(q, b[0]) else { 0 }
        return
    }
    // D1: normalize, so the divisor's top bit is set; the dividend gains a limb for the bits shifted out.
    s := math.LeadingZeros64(b[n - 1])
    (left: vn, right: s1) := scratch.SplitAt(n)
    (left: un, right: rest) := s1.SplitAt(la + 1)
    _ = ShlInto(vn, b, s)
    un[la] = ShlInto(mut un[0..la], a, s)
    // The quotient's limb at m is 0: un's top limb holds fewer than s bits, and vn's top limb is at least 2^63.
    _ = DivQuotient(q, un, vn[..], rest)
    // D8: unnormalize the remainder.
    r.CopyFrom(un[0..n])
    ShrInPlace(r, s)
}

/// The in-place division of the contract above: Knuth's algorithm D for a short divisor, else Burnikel-Ziegler in
/// pieces of at most n quotient limbs, from the top (each piece's remainder heads the next piece's dividend).
DivQuotient(q: mut []u64, u: mut []u64, v: []u64, scratch: mut []u64): u64 {
    n := v.Len()
    m := q.Len()
    if n < tuning.BigIntBurnikelZieglerLimbs {
        return DivBasecase(q, u, v)
    }
    var top: u64 = 0
    var j := m
    for j > 0 {
        c := if j < n { j } else { n }
        piece := DivRecursive(mut q[j - c..j], mut u[j - c..j + n], v, scratch)
        top = top +% AddLimb(mut q[j..m], piece)
        j -= c
    }
    return top
}

/// `u[m..m + n] -= v` when it is not below `v`, which leaves `u < 2^(64m) v`; returns the quotient limb that took (0
/// or 1).
TopStep(w: mut []u64, v: []u64): u64 {
    if CmpN(w[..], v) < 0 {
        return 0
    }
    _ = SubFrom(w, v)
    return 1
}

/// Knuth's algorithm D (D2 to D7) under the contract, for n >= 2.
DivBasecase(q: mut []u64, u: mut []u64, v: []u64): u64 {
    n := v.Len()
    m := q.Len()
    top := TopStep(mut u[m..m + n], v)
    vtop := v[n - 1]
    vnext := v[n - 2]
    var j := m
    for j > 0 {
        j -= 1
        q[j] = KnuthStep(mut u[j..j + n + 1], v, vtop, vnext)
    }
    return top
}

/// One step of algorithm D on `w = u[j..j + n + 1]`, below `v * 2^64` (the contract's precondition, kept by every
/// step): returns the quotient limb and leaves the remainder in `w`.
KnuthStep(w: mut []u64, v: []u64, vtop: u64, vnext: u64): u64 {
    n := v.Len()
    uh := w[n]
    ul := w[n - 1]
    ul2 := w[n - 2]
    // D3: estimate qhat from the top two limbs over vtop. uh <= vtop since w < v * 2^64; at uh == vtop, qhat is the
    // largest limb and rhat = ul + vtop.
    var qhat: u64 = 0xFFFF_FFFF_FFFF_FFFF
    var rhat: u64 = 0
    var refine := true
    if uh < vtop {
        // uh < vtop, so the wide divide cannot refuse.
        qr := wide.DivWide(uh, ul, vtop) else { (q: qhat, r: 0) }
        qhat = qr.q
        rhat = qr.r
    } else {
        t := math.AddCarry(ul, vtop, 0)
        rhat = t.sum
        refine = t.carry == 0
    }
    // D3: while qhat * vnext > rhat * 2^64 + ul2, lower qhat (at most twice); stop once rhat passes 2^64.
    for refine {
        p := wide.MulWide(qhat, vnext)
        if p.hi < rhat || (p.hi == rhat && p.lo <= ul2) {
            break
        }
        qhat = qhat -% 1
        t := math.AddCarry(rhat, vtop, 0)
        rhat = t.sum
        refine = t.carry == 0
    }
    // D4: w -= qhat * v.
    borrow := SubMul1(mut w[0..n], v, qhat)
    s := math.SubBorrow(w[n], borrow, 0)
    w[n] = s.diff
    // D5, D6: qhat was one too large: add v back.
    if s.borrow != 0 {
        qhat = qhat -% 1
        w[n] = w[n] +% AddTo(mut w[0..n], v)
    }
    return qhat
}

/// Burnikel-Ziegler's recursive division under the contract, for m <= n: the top half of the quotient from the top
/// part of `u` over the top part of `v`, corrected by the low part of `v`, then the bottom half the same way.
DivRecursive(q: mut []u64, u: mut []u64, v: []u64, scratch: mut []u64): u64 {
    n := v.Len()
    m := q.Len()
    if n < tuning.BigIntBurnikelZieglerLimbs || m < 2 {
        return DivBasecase(q, u, v)
    }
    top := TopStep(mut u[m..m + n], v)
    k := m / 2
    // Steps 2 to 5: (Q1, R1) = u div 2^(128k) over v div 2^(64k), into q[k..m] and u[2k..n + k]; then
    // u[k..] -= Q1 * (v mod 2^(64k)), adding v back while that is negative.
    var hi := DivRecursive(mut q[k..m], mut u[2 * k..n + m], v[k..n], scratch)
    hi = DivCorrect(mut q[k..m], hi, mut u[k..n + m], v, k, scratch)
    // Steps 6 to 8: (Q0, R0) the same way from u[k..n + k], into q[0..k] and u[k..n].
    var lo := DivRecursive(mut q[0..k], mut u[k..n + k], v[k..n], scratch)
    lo = DivCorrect(mut q[0..k], lo, mut u[0..n + k], v, k, scratch)
    // Fold the halves' limbs above them in: lo is q[k]'s, hi the quotient's limb at m.
    return top +% hi +% AddLimb(mut q[k..m], lo)
}

/// The correction of RecursiveDivRem's steps 4 and 5 (and 7 and 8): `w -= Q * (v mod 2^(64k)) * 2^0` where
/// `Q = qtop * 2^(64 q.Len()) + q` is the partial quotient just found, then, while `w` is negative, `Q -= 1` and
/// `w += v`. Returns Q's top limb. `w` holds the partial remainder followed by the dividend limbs below it.
DivCorrect(q: mut []u64, qtop: u64, w: mut []u64, v: []u64, k: int, scratch: mut []u64): u64 {
    lq := q.Len()
    (left: t, right: rest) := scratch.SplitAt(lq + k + 1)
    // t = Q * v0, with Q's top limb folded in at lq.
    Mul(mut t[0..lq + k], q[..], v[0..k], rest)
    t[lq + k] = 0
    if qtop != 0 {
        _ = AddTo(mut t[lq..lq + k + 1], v[0..k])
    }
    var neg := SubFrom(w, t[..])
    var top := qtop
    for neg != 0 {
        top = top -% SubLimb(q, 1)
        neg = neg -% AddTo(w, v)
    }
    return top
}
