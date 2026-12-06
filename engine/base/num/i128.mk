// Why: Provides overflow-checked signed 128-bit integer arithmetic that returns typed errors instead of panicking.
// What: `I128Overflow`, `I128DivByZero`, `I128DivError`, `I128`, constants `I128Zero`..`I128Max`, conversions, comparisons, and checked/floored `Add`, `Sub`, `Mul`, `DivRem`, `Div`, `Rem`, `DivRemFloor`, `DivFloor`, and `ModFloor` (`*I64`/`*U64` variants).
// How: Stores `(hi: i64, lo: u64)` in two's complement and performs 128-bit multiplication and Knuth-style 2-by-1 / 2-by-2 unsigned magnitude division using `std.math` widening/double-word intrinsics.

import std.math

/// Error returned by I128 operations when the exact result overflows signed 128-bit range.
export error I128Overflow

/// Error returned by I128 division or remainder when the divisor is zero.
export error I128DivByZero

/// Error set for I128 division operations: division by zero or signed overflow (`I128Min / -1`).
export type I128DivError = I128DivByZero | I128Overflow

/// Minimum signed 64-bit integer (`-2^63`).
const I64Min: i64 = -0x7FFF_FFFF_FFFF_FFFF - 1

/// Maximum signed 64-bit integer (`2^63 - 1`).
const I64Max: i64 = 0x7FFF_FFFF_FFFF_FFFF

/// Sign bit mask of a 64-bit word (`2^63`).
const SignBitU64: u64 = 0x8000_0000_0000_0000

/// All-ones 64-bit word (`2^64 - 1`).
const MaxU64: u64 = 0xFFFF_FFFF_FFFF_FFFF

/// Largest power of ten below 2^64 (`10^19`), used for decimal formatting in `Format`.
const ChunkTen19: u64 = 10_000_000_000_000_000_000

/// Signed 128-bit two's-complement integer represented by a signed high word and an unsigned low word.
///
/// The represented mathematical value is `hi * 2^64 + lo`. All arithmetic checks for overflow and
/// division by zero and returns an error value rather than panicking.
export struct I128 {
    /// Signed high 64-bit word (carries the sign bit at bit 63).
    export hi: i64
    /// Unsigned low 64-bit word.
    export lo: u64
}

/// Signed 128-bit zero (`0`).
export const I128Zero: I128 = I128(hi: 0, lo: 0)

/// Signed 128-bit one (`1`).
export const I128One: I128 = I128(hi: 0, lo: 1)

/// Signed 128-bit negative one (`-1`).
export const I128NegOne: I128 = I128(hi: -1, lo: MaxU64)

/// Smallest signed 128-bit integer (`-2^127`).
export const I128Min: I128 = I128(hi: I64Min, lo: 0)

/// Largest signed 128-bit integer (`2^127 - 1`).
export const I128Max: I128 = I128(hi: I64Max, lo: MaxU64)

/// Constructs an `I128` directly from its two's-complement `(hi, lo)` words (`hi * 2^64 + lo`).
export I128.FromWords(hi: i64, lo: u64): I128 {
    return I128(hi: hi, lo: lo)
}

/// Converts a signed 64-bit integer to `I128` by sign extension.
export I128.FromI64(x: i64): I128 {
    return I128(hi: if x < 0 { -1 } else { 0 }, lo: Trunc[u64](x))
}

/// Converts an unsigned 64-bit integer to `I128` by zero extension.
export I128.FromU64(x: u64): I128 {
    return I128(hi: 0, lo: x)
}

/// Converts `self` to `i64`, returning `I128Overflow` if outside `[-2^63, 2^63 - 1]`.
export I128.ToI64(self): I128Overflow!i64 {
    if self.hi == 0 && self.lo <= Trunc[u64](I64Max) {
        return Trunc[i64](self.lo)
    }
    if self.hi == -1 && self.lo >= SignBitU64 {
        return Trunc[i64](self.lo)
    }
    fail I128Overflow
}

/// Converts `self` to `u64`, returning `I128Overflow` if negative or `>= 2^64`.
export I128.ToU64(self): I128Overflow!u64 {
    if self.hi != 0 {
        fail I128Overflow
    }
    return self.lo
}

/// Returns `true` iff `self == 0`.
export I128.IsZero(self): bool {
    return self.hi == 0 && self.lo == 0
}

/// Returns `true` iff `self < 0`.
export I128.IsNeg(self): bool {
    return self.hi < 0
}

/// Returns `true` iff `self > 0`.
export I128.IsPos(self): bool {
    return self.hi > 0 || (self.hi == 0 && self.lo > 0)
}

/// Returns `-1`, `0`, or `1` as `self` is negative, zero, or positive.
export I128.Sign(self): int {
    if self.hi < 0 {
        return -1
    }
    if self.hi == 0 && self.lo == 0 {
        return 0
    }
    return 1
}

/// Compares `self` and `other`, returning `-1`, `0`, or `1`.
export I128.Cmp(self, other: I128): int {
    if self.hi < other.hi {
        return -1
    }
    if self.hi > other.hi {
        return 1
    }
    if self.lo < other.lo {
        return -1
    }
    if self.lo > other.lo {
        return 1
    }
    return 0
}

impl Eq for I128 {
    /// Returns `true` iff both 128-bit values are equal.
    Eq(&self, other: &I128): bool {
        return self.hi == other.hi && self.lo == other.lo
    }
}

impl Ord for I128 {
    /// Returns `true` iff `self < other`.
    Less(&self, other: &I128): bool {
        return self.hi < other.hi || (self.hi == other.hi && self.lo < other.lo)
    }
}

impl Hash for I128 {
    /// Feeds the two 64-bit words into `h`.
    Hash(&self, h: mut Hasher) {
        h.U64(Trunc[u64](self.hi))
        h.U64(self.lo)
    }
}

// Decomposes x into (negative, |x|.hi, |x|.lo) in unsigned 128-bit magnitude, exact even for I128Min.
ToSignMag(x: I128): (neg: bool, hi: u64, lo: u64) {
    if x.hi >= 0 {
        return (neg: false, hi: Trunc[u64](x.hi), lo: x.lo)
    }
    lo := 0 -% x.lo
    borrow: u64 = if x.lo != 0 { 1 } else { 0 }
    hi := 0 -% Trunc[u64](x.hi) -% borrow
    return (neg: true, hi: hi, lo: lo)
}

// Encodes sign and unsigned 128-bit magnitude back into two's-complement I128, checking range.
FromSignMag(neg: bool, hi: u64, lo: u64): I128Overflow!I128 {
    if !neg {
        if hi > Trunc[u64](I64Max) {
            fail I128Overflow
        }
        return I128(hi: Trunc[i64](hi), lo: lo)
    }
    if hi > SignBitU64 || (hi == SignBitU64 && lo != 0) {
        fail I128Overflow
    }
    out_lo := 0 -% lo
    borrow: u64 = if lo != 0 { 1 } else { 0 }
    out_hi := Trunc[i64](0 -% hi -% borrow)
    return I128(hi: out_hi, lo: out_lo)
}

/// Negates `self`, returning `I128Overflow` for `I128Min` (`-2^127`).
export I128.Neg(self): I128Overflow!I128 {
    if self.hi == I64Min && self.lo == 0 {
        fail I128Overflow
    }
    lo := 0 -% self.lo
    borrow: u64 = if self.lo != 0 { 1 } else { 0 }
    hi := Trunc[i64](0 -% Trunc[u64](self.hi) -% borrow)
    return I128(hi: hi, lo: lo)
}

/// Returns the absolute value `|self|`, or `I128Overflow` for `I128Min`.
export I128.Abs(self): I128Overflow!I128 {
    if self.hi < 0 {
        return try self.Neg()
    }
    return self
}

/// Adds `self + rhs`, returning `I128Overflow` if the exact sum exceeds signed 128-bit range.
export I128.Add(self, rhs: I128): I128Overflow!I128 {
    lo_res := math.AddCarry(self.lo, rhs.lo, 0)
    hi_res := math.AddCarry(Trunc[u64](self.hi), Trunc[u64](rhs.hi), lo_res.carry)
    hi := Trunc[i64](hi_res.sum)
    // Opposite-signed high words (with carry in {0, 1}) remain in [-2^63, 2^63 - 1].
    // Same-signed high words overflow iff the result high word flips sign.
    if (self.hi >= 0 && rhs.hi >= 0 && hi < 0) || (self.hi < 0 && rhs.hi < 0 && hi >= 0) {
        fail I128Overflow
    }
    return I128(hi: hi, lo: lo_res.sum)
}

/// Subtracts `self - rhs`, returning `I128Overflow` if the exact difference exceeds signed 128-bit range.
export I128.Sub(self, rhs: I128): I128Overflow!I128 {
    lo_res := math.SubBorrow(self.lo, rhs.lo, 0)
    hi_res := math.SubBorrow(Trunc[u64](self.hi), Trunc[u64](rhs.hi), lo_res.borrow)
    hi := Trunc[i64](hi_res.diff)
    // Same-signed high words (with borrow in {0, 1}) remain in [-2^63, 2^63 - 1].
    // Opposite-signed high words overflow iff the result high word differs in sign from self.hi.
    if (self.hi >= 0 && rhs.hi < 0 && hi < 0) || (self.hi < 0 && rhs.hi >= 0 && hi >= 0) {
        fail I128Overflow
    }
    return I128(hi: hi, lo: lo_res.diff)
}

/// Adds a signed 64-bit integer `self + rhs`, returning `I128Overflow` on overflow.
export I128.AddI64(self, rhs: i64): I128Overflow!I128 {
    return try self.Add(I128.FromI64(rhs))
}

/// Subtracts a signed 64-bit integer `self - rhs`, returning `I128Overflow` on overflow.
export I128.SubI64(self, rhs: i64): I128Overflow!I128 {
    return try self.Sub(I128.FromI64(rhs))
}

// Multiplies two unsigned 128-bit magnitudes over math.MulWide, returning I128Overflow if >= 2^128.
MulMag128(ahi: u64, alo: u64, bhi: u64, blo: u64): I128Overflow!(hi: u64, lo: u64) {
    if ahi != 0 && bhi != 0 {
        fail I128Overflow
    }
    p0 := math.MulWide(alo, blo)
    p1 := math.MulWide(ahi, blo)
    if p1.hi != 0 {
        fail I128Overflow
    }
    p2 := math.MulWide(alo, bhi)
    if p2.hi != 0 {
        fail I128Overflow
    }
    s1 := math.AddCarry(p0.hi, p1.lo, 0)
    if s1.carry != 0 {
        fail I128Overflow
    }
    s2 := math.AddCarry(s1.sum, p2.lo, 0)
    if s2.carry != 0 {
        fail I128Overflow
    }
    return (hi: s2.sum, lo: p0.lo)
}

// Multiplies unsigned 128-bit magnitude (ahi, alo) by u64 b over math.MulWide.
MulMagU64(ahi: u64, alo: u64, b: u64): I128Overflow!(hi: u64, lo: u64) {
    p0 := math.MulWide(alo, b)
    p1 := math.MulWide(ahi, b)
    if p1.hi != 0 {
        fail I128Overflow
    }
    s := math.AddCarry(p0.hi, p1.lo, 0)
    if s.carry != 0 {
        fail I128Overflow
    }
    return (hi: s.sum, lo: p0.lo)
}

/// Multiplies `self * rhs`, returning `I128Overflow` if the exact product exceeds signed 128-bit range.
export I128.Mul(self, rhs: I128): I128Overflow!I128 {
    a := ToSignMag(self)
    b := ToSignMag(rhs)
    mag := try MulMag128(a.hi, a.lo, b.hi, b.lo)
    return try FromSignMag(a.neg != b.neg, mag.hi, mag.lo)
}

/// Multiplies `self * rhs` for a signed 64-bit integer `rhs`, returning `I128Overflow` on overflow.
export I128.MulI64(self, rhs: i64): I128Overflow!I128 {
    a := ToSignMag(self)
    bn := rhs < 0
    bu := if bn { 0 -% Trunc[u64](rhs) } else { Trunc[u64](rhs) }
    mag := try MulMagU64(a.hi, a.lo, bu)
    return try FromSignMag(a.neg != bn, mag.hi, mag.lo)
}

/// Multiplies `self * rhs` for an unsigned 64-bit integer `rhs`, returning `I128Overflow` on overflow.
export I128.MulU64(self, rhs: u64): I128Overflow!I128 {
    a := ToSignMag(self)
    mag := try MulMagU64(a.hi, a.lo, rhs)
    return try FromSignMag(a.neg, mag.hi, mag.lo)
}

// Divides unsigned 128-bit (ahi * 2^64 + alo) by u64 d over math.DivWide.
DivMag2By1(ahi: u64, alo: u64, d: u64): I128DivByZero!(qhi: u64, qlo: u64, r: u64) {
    if d == 0 {
        fail I128DivByZero
    }
    if ahi == 0 {
        return (qhi: 0, qlo: alo / d, r: alo % d)
    }
    var qhi: u64 = 0
    var rem := ahi
    if ahi >= d {
        qhi = ahi / d
        rem = ahi % d
    }
    // rem < d strictly, so math.DivWide cannot overflow.
    qr := math.DivWide(rem, alo, d)
    return (qhi: qhi, qlo: qr.q, r: qr.r)
}

// Divides unsigned 128-bit (ahi, alo) by unsigned 128-bit (dhi, dlo) using math.DivWide and math.MulWide.
DivMag2By2(ahi: u64, alo: u64, dhi: u64, dlo: u64): I128DivByZero!(qhi: u64, qlo: u64, rhi: u64, rlo: u64) {
    if dhi == 0 && dlo == 0 {
        fail I128DivByZero
    }
    if dhi == 0 {
        res := try DivMag2By1(ahi, alo, dlo)
        return (qhi: res.qhi, qlo: res.qlo, rhi: 0, rlo: res.r)
    }
    if ahi < dhi || (ahi == dhi && alo < dlo) {
        return (qhi: 0, qlo: 0, rhi: ahi, rlo: alo)
    }
    shift := math.LeadingZeros64(dhi)
    if shift == 0 {
        // d >= 2^127 and a < 2^128 with a >= d forces quotient = 1 and remainder = a - d.
        lo_res := math.SubBorrow(alo, dlo, 0)
        hi_res := math.SubBorrow(ahi, dhi, lo_res.borrow)
        return (qhi: 0, qlo: 1, rhi: hi_res.diff, rlo: lo_res.diff)
    }
    // 1 <= shift <= 63: normalize d so d1 >= 2^63; a2 = ahi >> (64 - shift) < 2^63 <= d1.
    rshift := 64 - shift
    d1 := (dhi << shift) | (dlo >> rshift)
    a2 := ahi >> rshift
    a1 := (ahi << shift) | (alo >> rshift)
    est := math.DivWide(a2, a1, d1)
    var q_est := est.q

    p_lo := math.MulWide(q_est, dlo)
    p_hi := math.MulWide(q_est, dhi)
    var prod0 := p_lo.lo
    sum1 := math.AddCarry(p_lo.hi, p_hi.lo, 0)
    var prod1 := sum1.sum
    var prod2 := p_hi.hi + sum1.carry

    // Knuth TAOCP 4.3.1 Theorem B: with d1 >= 2^63, q_true <= q_est <= q_true + 2.
    for prod2 > 0 || prod1 > ahi || (prod1 == ahi && prod0 > alo) {
        q_est -= 1
        sb0 := math.SubBorrow(prod0, dlo, 0)
        sb1 := math.SubBorrow(prod1, dhi, sb0.borrow)
        prod0 = sb0.diff
        prod1 = sb1.diff
        prod2 -= sb1.borrow
    }

    r_lo := math.SubBorrow(alo, prod0, 0)
    r_hi := math.SubBorrow(ahi, prod1, r_lo.borrow)
    return (qhi: 0, qlo: q_est, rhi: r_hi.diff, rlo: r_lo.diff)
}

/// Truncating division and remainder of `self / rhs`: `q` rounds toward zero and `self == q * rhs + r`.
/// Fails with `I128DivByZero` when `rhs == 0` and `I128Overflow` for `I128Min / -1`.
export I128.DivRem(self, rhs: I128): I128DivError!(q: I128, r: I128) {
    a := ToSignMag(self)
    b := ToSignMag(rhs)
    d := try DivMag2By2(a.hi, a.lo, b.hi, b.lo)
    q := try FromSignMag(a.neg != b.neg, d.qhi, d.qlo)
    r := try FromSignMag(a.neg, d.rhi, d.rlo)
    return (q: q, r: r)
}

/// Truncating quotient of `self / rhs` (rounded toward zero).
/// Fails with `I128DivByZero` when `rhs == 0` and `I128Overflow` for `I128Min / -1`.
export I128.Div(self, rhs: I128): I128DivError!I128 {
    return (try self.DivRem(rhs)).q
}

/// Truncating remainder of `self / rhs` (`self - trunc(self / rhs) * rhs`), with `self`'s sign or `0`.
/// Fails with `I128DivByZero` when `rhs == 0`; `I128Min.Rem(-1)` returns `0` without overflow.
export I128.Rem(self, rhs: I128): I128DivByZero!I128 {
    a := ToSignMag(self)
    b := ToSignMag(rhs)
    d := try DivMag2By2(a.hi, a.lo, b.hi, b.lo)
    // |r| < |rhs| <= 2^127: if a.neg is true, r fits in [-2^127 + 1, 0]; if false, [0, 2^127 - 1].
    if !a.neg {
        return I128(hi: Trunc[i64](d.rhi), lo: d.rlo)
    }
    out_lo := 0 -% d.rlo
    borrow: u64 = if d.rlo != 0 { 1 } else { 0 }
    out_hi := Trunc[i64](0 -% d.rhi -% borrow)
    return I128(hi: out_hi, lo: out_lo)
}

/// Truncating division and remainder of `self / rhs` for a signed 64-bit divisor `rhs`.
/// Fails with `I128DivByZero` when `rhs == 0` and `I128Overflow` for `I128Min / -1`.
export I128.DivRemI64(self, rhs: i64): I128DivError!(q: I128, r: i64) {
    if rhs == 0 {
        fail I128DivByZero
    }
    a := ToSignMag(self)
    bn := rhs < 0
    bu := if bn { 0 -% Trunc[u64](rhs) } else { Trunc[u64](rhs) }
    d := try DivMag2By1(a.hi, a.lo, bu)
    q := try FromSignMag(a.neg != bn, d.qhi, d.qlo)
    // d.r < bu <= 2^63, so |d.r| <= 2^63 - 1 and both +d.r and -d.r fit in i64.
    r := if a.neg { Trunc[i64](0 -% d.r) } else { Trunc[i64](d.r) }
    return (q: q, r: r)
}

/// Truncating quotient of `self / rhs` for a signed 64-bit divisor `rhs`.
/// Fails with `I128DivByZero` when `rhs == 0` and `I128Overflow` for `I128Min / -1`.
export I128.DivI64(self, rhs: i64): I128DivError!I128 {
    return (try self.DivRemI64(rhs)).q
}

/// Truncating remainder of `self / rhs` for a signed 64-bit divisor `rhs`, with `self`'s sign or `0`.
/// Fails with `I128DivByZero` when `rhs == 0`; `I128Min.RemI64(-1)` returns `0` without overflow.
export I128.RemI64(self, rhs: i64): I128DivByZero!i64 {
    if rhs == 0 {
        fail I128DivByZero
    }
    a := ToSignMag(self)
    bu := if rhs < 0 { 0 -% Trunc[u64](rhs) } else { Trunc[u64](rhs) }
    d := try DivMag2By1(a.hi, a.lo, bu)
    return if a.neg { Trunc[i64](0 -% d.r) } else { Trunc[i64](d.r) }
}

/// Floor division and remainder of `self / rhs`: `q = floor(self / rhs)` and `r = self - q * rhs`.
/// The remainder `r` is zero or shares `rhs`'s sign with `|r| < |rhs|`.
/// Fails with `I128DivByZero` when `rhs == 0` and `I128Overflow` for `I128Min / -1`.
export I128.DivRemFloor(self, rhs: I128): I128DivError!(q: I128, r: I128) {
    tr := try self.DivRem(rhs)
    if !tr.r.IsZero() && (tr.r.IsNeg() != rhs.IsNeg()) {
        qf := try tr.q.Sub(I128One)
        rf := try tr.r.Add(rhs)
        return (q: qf, r: rf)
    }
    return tr
}

/// Floor quotient `floor(self / rhs)`.
/// Fails with `I128DivByZero` when `rhs == 0` and `I128Overflow` for `I128Min / -1`.
export I128.DivFloor(self, rhs: I128): I128DivError!I128 {
    return (try self.DivRemFloor(rhs)).q
}

/// Floor modulo `self - floor(self / rhs) * rhs`: zero or shares `rhs`'s sign with `|r| < |rhs|`.
/// Fails with `I128DivByZero` when `rhs == 0`; `I128Min.ModFloor(-1)` returns `0` without overflow.
export I128.ModFloor(self, rhs: I128): I128DivByZero!I128 {
    rt := try self.Rem(rhs)
    if !rt.IsZero() && (rt.IsNeg() != rhs.IsNeg()) {
        // rt and rhs have opposite signs with |rt| < |rhs|, so |rt + rhs| < |rhs| <= 2^127.
        // Using wrapping 128-bit addition handles rhs == I128Min cleanly as well.
        lo_res := math.AddCarry(rt.lo, rhs.lo, 0)
        hi_res := math.AddCarry(Trunc[u64](rt.hi), Trunc[u64](rhs.hi), lo_res.carry)
        return I128(hi: Trunc[i64](hi_res.sum), lo: lo_res.sum)
    }
    return rt
}

/// Floor division and remainder of `self / rhs` for a signed 64-bit divisor `rhs`.
/// Fails with `I128DivByZero` when `rhs == 0` and `I128Overflow` for `I128Min / -1`.
export I128.DivRemFloorI64(self, rhs: i64): I128DivError!(q: I128, r: i64) {
    tr := try self.DivRemI64(rhs)
    if tr.r != 0 && ((tr.r < 0) != (rhs < 0)) {
        qf := try tr.q.Sub(I128One)
        return (q: qf, r: tr.r + rhs)
    }
    return tr
}

/// Floor quotient `floor(self / rhs)` for a signed 64-bit divisor `rhs`.
/// Fails with `I128DivByZero` when `rhs == 0` and `I128Overflow` for `I128Min / -1`.
export I128.DivFloorI64(self, rhs: i64): I128DivError!I128 {
    return (try self.DivRemFloorI64(rhs)).q
}

/// Floor modulo `self - floor(self / rhs) * rhs` for a signed 64-bit divisor `rhs`.
/// Fails with `I128DivByZero` when `rhs == 0`; `I128Min.ModFloorI64(-1)` returns `0` without overflow.
export I128.ModFloorI64(self, rhs: i64): I128DivByZero!i64 {
    rt := try self.RemI64(rhs)
    if rt != 0 && ((rt < 0) != (rhs < 0)) {
        return rt + rhs
    }
    return rt
}

impl Format for I128 {
    /// Formats `self` in signed base-10 decimal with zero allocation.
    Format(&self, w: mut Writer): WriteError!void {
        if self.hi == 0 && self.lo == 0 {
            try w.Str("0")
            return
        }
        mag := ToSignMag(*self)
        if mag.neg {
            try w.Str("-")
        }
        var ahi := mag.hi
        var alo := mag.lo
        var chunks: [3]u64 = [0; 3]
        var count := 0
        for ahi != 0 || alo != 0 {
            d := DivMag2By1(ahi, alo, ChunkTen19) else { break }
            chunks[count] = d.r
            count += 1
            ahi = d.qhi
            alo = d.qlo
        }
        top := chunks[count - 1]
        try Print(w, "{top}", (top))
        var i := count - 2
        for i >= 0 {
            c := chunks[i]
            try Print(w, "{c:019}", (c))
            i -= 1
        }
    }
}
