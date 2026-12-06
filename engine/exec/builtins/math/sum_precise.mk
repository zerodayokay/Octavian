// Why: Implement exact, allocation-free IEEE-754 summation for `Math.sumPrecise` (ECMA-262 21.3.2.34) with single-rounding output.
// What: `SumPrecise`, `SumPrecise.New`, `SumPrecise.Add`, and `SumPrecise.Result` (over internal `SumState`, `Propagate`, and `RoundSum`).
// How: Uses Radford Neal's 68-digit (`i64`) fixed-point superaccumulator in units of 2^-1074 with carry propagation every 2^30 additions, rounding the exact sum once to nearest-even.

import std.math

const DigitBits: int = 32
const Digits: int = 68
const DigitMask: i64 = 0xFFFF_FFFF

// Additions between carry passes. After a pass every digit but the top lies in [0, 2^32),
// and each addition moves a digit by less than 2^32, so 2^30 additions keep every digit
// below 2^62 in magnitude: no i64 overflow.
const AddsPerCarry: int = 1 << 30

const SignBit: u64 = 0x8000_0000_0000_0000
const FracMask: u64 = 0x000F_FFFF_FFFF_FFFF
const ImplicitBit: u64 = 0x0010_0000_0000_0000

// SumState is the specification's state of Math.sumPrecise's loop (step 3).
enum SumState {
    /// No value other than -0 has been added: the sum is -0.
    MinusZero
    /// At least one finite value other than -0 has been added, and no infinity or NaN.
    Finite
    /// +inf has been added, and no -inf or NaN.
    PlusInfinity
    /// -inf has been added, and no +inf or NaN.
    MinusInfinity
    /// A NaN, or both infinities, have been added.
    NotANumber
}

/// SumPrecise accumulates Math.sumPrecise's values one at a time: the wiring's loop over
/// the iterator calls Add per value and Result at the end, so the iterator steps, the
/// TypeError and RangeError checks of step 7.b and interrupt polling every 4,096 values stay in
/// the native loop, between calls. 560 bytes, on the caller's stack; no
/// allocation.
export struct SumPrecise {
    // The loop's state (steps 3 and 7.b.iv).
    state: SumState
    digits: [Digits]i64
    adds_since_carry: int
}

/// New is the state before the loop: minus-zero, and a sum of 0 (steps 3 and 4).
export SumPrecise.New(): SumPrecise {
    return SumPrecise(state: SumState.MinusZero, digits: [0; Digits], adds_since_carry: 0)
}

/// Add takes one Number value of the iteration. Exact; O(1) amortised (a carry pass of 68
/// digits every 2^30 values); allocates nothing.
// ECMA-262 21.3.2.34 Math.sumPrecise (sec-math.sumprecise)
// Step 7.b.iv of the algorithm.
export SumPrecise.Add(mut self, n: f64) {
    // 7.b.iv. If state is not-a-number, nothing changes.
    if self.state == SumState.NotANumber {
        return
    }
    // 7.b.iv.1. If n is NaN, set state to not-a-number.
    if math.IsNan(n) {
        self.state = SumState.NotANumber
        return
    }
    // 7.b.iv.2. If n is +inf, state becomes not-a-number after -inf, else plus-infinity.
    // 7.b.iv.3. If n is -inf, state becomes not-a-number after +inf, else minus-infinity.
    if math.IsInf(n) {
        self.AddInfinity(n > 0.0)
        return
    }
    // 7.b.iv.4. If n is not -0 and state is minus-zero or finite, state becomes finite and
    // sum becomes sum + n.
    b := n.Bits()
    if b == SignBit {
        return
    }
    if self.state == SumState.MinusZero {
        self.state = SumState.Finite
    }
    if self.state == SumState.Finite {
        self.AddFinite(b)
    }
}

// AddInfinity applies steps 7.b.iv.2 and 7.b.iv.3 for an infinity of the given sign.
SumPrecise.AddInfinity(mut self, positive: bool) {
    opposite := if positive { SumState.MinusInfinity } else { SumState.PlusInfinity }
    self.state = if self.state == opposite {
        SumState.NotANumber
    } else if positive {
        SumState.PlusInfinity
    } else {
        SumState.MinusInfinity
    }
}

// AddFinite adds the finite double with bits b to the digits exactly: its significand
// shifted to its bit position, split over the three digits it spans.
SumPrecise.AddFinite(mut self, b: u64) {
    biased := Trunc[int]((b >> 52) & 0x7FF)
    frac := b & FracMask
    if biased == 0 && frac == 0 {
        return
    }
    // A normal double is (frac | 2^52) x 2^(biased - 1075), so its lowest significand bit
    // sits at position biased - 1 above 2^-1074; a subnormal is frac x 2^-1074, position 0.
    significand := if biased == 0 { frac } else { frac | ImplicitBit }
    position := if biased == 0 { 0 } else { biased - 1 }
    digit := position >> 5
    shift := position & 31
    // (significand << shift) >> 32 equals significand >> (32 - shift) for shift <= 32,
    // with no bit of the 85-bit product lost; 32 - shift is in 1..32, a legal u64 shift.
    low := Trunc[i64]((significand << shift) & 0xFFFF_FFFF)
    rest := significand >> (32 - shift)
    mid := Trunc[i64](rest & 0xFFFF_FFFF)
    high := Trunc[i64](rest >> 32)
    if b & SignBit != 0 {
        self.digits[digit] -= low
        self.digits[digit + 1] -= mid
        self.digits[digit + 2] -= high
    } else {
        self.digits[digit] += low
        self.digits[digit + 1] += mid
        self.digits[digit + 2] += high
    }
    self.adds_since_carry += 1
    if self.adds_since_carry == AddsPerCarry {
        self.Carry()
    }
}

// Carry is a carry pass over the accumulator: see Propagate.
SumPrecise.Carry(mut self) {
    Propagate(mut self.digits)
    self.adds_since_carry = 0
}

// Propagate moves every digit's excess into the next, leaving digits 0 to 66 in [0, 2^32)
// and the signed remainder in digit 67; the value is unchanged.
Propagate(digits: mut [Digits]i64) {
    for i in 0..Digits - 1 {
        // Arithmetic shift: floor division by 2^32, so a negative digit borrows.
        carry := digits[i] >> DigitBits
        digits[i] = digits[i] & DigitMask
        digits[i + 1] += carry
    }
}

/// Result is the loop's value (steps 8 to 12): NaN, an infinity, -0, or the exact sum
/// rounded to the nearest double, a tie to even, +inf or -inf past the largest finite
/// double, and +0 for an exact zero. O(68); allocates nothing; leaves the sum unchanged.
// ECMA-262 21.3.2.34 Math.sumPrecise (sec-math.sumprecise)
// Steps 8 to 12 of the algorithm.
export SumPrecise.Result(mut self): f64 {
    return match self.state {
        // 8. If state is not-a-number, return NaN.
        SumState.NotANumber { math.Nan }
        // 9. If state is plus-infinity, return +inf.
        SumState.PlusInfinity { math.Inf }
        // 10. If state is minus-infinity, return -inf.
        SumState.MinusInfinity { -math.Inf }
        // 11. If state is minus-zero, return -0.
        SumState.MinusZero { -0.0 }
        // 12. Return F(sum).
        SumState.Finite { self.RoundSum() }
    }
}

// RoundSum is F(sum) for the digits: the magnitude, its bit length, then the significand's
// 53 bits rounded to nearest-even on the bit below them and every bit under that.
SumPrecise.RoundSum(mut self): f64 {
    self.Carry()
    negative := self.digits[Digits - 1] < 0
    var magnitude := self.digits
    if negative {
        NegateDigits(mut magnitude)
    }
    sign := if negative { SignBit } else { 0 }
    // Anything in the top digit is at least 2^(32 x 67 - 1074), far past the largest double.
    if magnitude[Digits - 1] != 0 {
        return f64.FromBits(sign | math.Inf.Bits())
    }
    var top := Digits - 2
    for top >= 0 && magnitude[top] == 0 {
        top -= 1
    }
    // F(0) is +0, whatever the signs of the values were.
    if top < 0 {
        return 0.0
    }
    length := top * DigitBits + 64 - math.LeadingZeros64(Trunc[u64](magnitude[top]))
    // A magnitude below 2^53 units is its own encoding: a subnormal, or for exactly 53 bits
    // the least binade, whose exponent field 1 is the significand's bit 52.
    if length <= 53 {
        return f64.FromBits(sign | ReadBits(&magnitude, 0))
    }
    var shift := length - 53
    window := ReadBits(&magnitude, shift - 1)
    var significand := window >> 1
    if window & 1 != 0 && (significand & 1 != 0 || AnyBitBelow(&magnitude, shift - 1)) {
        significand += 1
        if significand == ImplicitBit << 1 {
            significand = ImplicitBit
            shift += 1
        }
    }
    // The biased exponent is shift + 1; 2047 and above is past the largest finite double.
    if shift + 1 >= 2047 {
        return f64.FromBits(sign | math.Inf.Bits())
    }
    // significand carries the implicit bit 2^52, which adds the 1 to the exponent field.
    return f64.FromBits(sign | ((Cast[u64](shift) << 52) + significand))
}

// NegateDigits turns a sum whose top digit is negative into its magnitude: every digit
// negated, then carried, leaves digits in [0, 2^32) and a non-negative top.
NegateDigits(digits: mut [Digits]i64) {
    for i in 0..Digits {
        digits[i] = -digits[i]
    }
    Propagate(digits)
}

// ReadBits is the 54 bits of the carried magnitude from bit position `from` up, in the low
// bits of a u64. Every digit is in [0, 2^32), and reads past digit 67 are zero.
ReadBits(digits: &[Digits]i64, from: int): u64 {
    digit := from >> 5
    shift := from & 31
    var window := Trunc[u64](digits[digit]) >> shift
    if digit + 1 < Digits {
        // 32 - shift is in 1..32; bits shifted past 64 are dropped, and not needed.
        window = window | (Trunc[u64](digits[digit + 1]) << (32 - shift))
    }
    if shift > 10 && digit + 2 < Digits {
        // The first two digits gave 64 - shift < 54 bits; 64 - shift is in 33..53.
        window = window | (Trunc[u64](digits[digit + 2]) << (64 - shift))
    }
    return window & 0x003F_FFFF_FFFF_FFFF
}

// AnyBitBelow reports whether any bit of the carried magnitude below position `at` is set:
// the sticky bit of the rounding.
AnyBitBelow(digits: &[Digits]i64, at: int): bool {
    digit := at >> 5
    shift := at & 31
    if shift != 0 && Trunc[u64](digits[digit]) & ((u64(1) << shift) - 1) != 0 {
        return true
    }
    for i in 0..digit {
        if digits[i] != 0 {
            return true
        }
    }
    return false
}
