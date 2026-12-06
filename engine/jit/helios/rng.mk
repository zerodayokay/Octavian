// Why: Range analysis and bounds-check elimination need a total, overflow-safe closed 64-bit signed integer interval domain.
// What: RangeInt32Min, RangeInt32Max, RangeUint32Max, Interval (Of, Empty, Const, Full, Int32, Uint32, ForRep, IsEmpty, Has, IsConst, Within, Same, Join, Meet, Widen, WrapTo, Add, Sub, Neg, Mul, Min, Max), RangeTracks, and RangeOnes.
// How: Uses Empty (lo > hi) as bottom, guards sums and products with std.math overflow intrinsics so bounds never panic on overflow, and widens to representation bounds on demand.

import helios_ir
import std.math

/// The least int32.
export const RangeInt32Min: i64 = -2147483648
/// The greatest int32.
export const RangeInt32Max: i64 = 2147483647
/// The greatest uint32: an array length's bound ([0, 2^32 - 1]).
export const RangeUint32Max: i64 = 4294967295

/// A closed interval of 64-bit signed integers; empty when lo > hi.
export struct Interval {
    /// The least value.
    export lo: i64
    /// The greatest value.
    export hi: i64
}

/// The interval [lo, hi] (empty when lo > hi).
export Interval.Of(lo: i64, hi: i64): Interval {
    return Interval(lo: lo, hi: hi)
}

/// The empty interval: no value (bottom).
export Interval.Empty(): Interval {
    return Interval(lo: 1, hi: 0)
}

/// The one value `v`.
export Interval.Const(v: i64): Interval {
    return Interval(lo: v, hi: v)
}

/// Every i64.
export Interval.Full(): Interval {
    return Interval(lo: -9223372036854775807 - 1, hi: 9223372036854775807)
}

/// Every int32.
export Interval.Int32(): Interval {
    return Interval(lo: RangeInt32Min, hi: RangeInt32Max)
}

/// Every uint32.
export Interval.Uint32(): Interval {
    return Interval(lo: 0, hi: RangeUint32Max)
}

/// The bound of representation `rep`: int32, uint32 and cage indexes their ranges, a bit 0 or 1, and everything
/// else (`Word64`, and the representations range analysis does not follow) every i64.
export Interval.ForRep(rep: helios_ir.Rep): Interval {
    return match rep {
        .Int32 { Interval.Int32() }
        .Uint32 | .Index32 { Interval.Uint32() }
        .Bit { Interval(lo: 0, hi: 1) }
        _ { Interval.Full() }
    }
}

/// True for the representations range analysis follows: their values are integers.
export RangeTracks(rep: helios_ir.Rep): bool {
    return match rep {
        .Int32 | .Uint32 | .Index32 | .Bit | .Word64 { true }
        _ { false }
    }
}

/// True when `self` holds no value.
export Interval.IsEmpty(self): bool {
    return self.lo > self.hi
}

/// True when `self` holds `v`.
export Interval.Has(self, v: i64): bool {
    return self.lo <= v && v <= self.hi
}

/// True when `self` is one value.
export Interval.IsConst(self): bool {
    return self.lo == self.hi
}

/// True when every value of `self` lies in `other` (the empty interval lies in every interval).
export Interval.Within(self, other: Interval): bool {
    return self.IsEmpty() || (other.lo <= self.lo && self.hi <= other.hi)
}

/// True when `self` and `other` are the same set.
export Interval.Same(self, other: Interval): bool {
    if self.IsEmpty() || other.IsEmpty() {
        return self.IsEmpty() && other.IsEmpty()
    }
    return self.lo == other.lo && self.hi == other.hi
}

/// The least interval holding both (the join).
export Interval.Join(self, other: Interval): Interval {
    if self.IsEmpty() {
        return other
    }
    if other.IsEmpty() {
        return self
    }
    lo := if self.lo < other.lo { self.lo } else { other.lo }
    hi := if self.hi > other.hi { self.hi } else { other.hi }
    return Interval(lo: lo, hi: hi)
}

/// The values in both (the meet).
export Interval.Meet(self, other: Interval): Interval {
    lo := if self.lo > other.lo { self.lo } else { other.lo }
    hi := if self.hi < other.hi { self.hi } else { other.hi }
    return Interval(lo: lo, hi: hi)
}

/// Widening: a bound of `next` that moved past `self`'s goes to `bound`'s (the type's bound), so a loop
/// phi's interval stops growing after one more step.
export Interval.Widen(self, next: Interval, bound: Interval): Interval {
    if self.IsEmpty() {
        return next
    }
    if next.IsEmpty() {
        return self
    }
    lo := if next.lo < self.lo { bound.lo } else { self.lo }
    hi := if next.hi > self.hi { bound.hi } else { self.hi }
    return Interval(lo: lo, hi: hi)
}

/// `self` when it lies in `bound`, else `bound`: the result of an op that wraps modulo the type when it leaves it.
export Interval.WrapTo(self, bound: Interval): Interval {
    if self.Within(bound) {
        return self
    }
    return bound
}

/// The exact sum interval; the full range when a bound leaves i64.
export Interval.Add(self, other: Interval): Interval {
    if self.IsEmpty() || other.IsEmpty() {
        return Interval.Empty()
    }
    lo := math.AddOverflow[i64](self.lo, other.lo)
    hi := math.AddOverflow[i64](self.hi, other.hi)
    if lo.overflow || hi.overflow {
        return Interval.Full()
    }
    return Interval(lo: lo.value, hi: hi.value)
}

/// The exact difference interval; the full range when a bound leaves i64.
export Interval.Sub(self, other: Interval): Interval {
    if self.IsEmpty() || other.IsEmpty() {
        return Interval.Empty()
    }
    lo := math.SubOverflow[i64](self.lo, other.hi)
    hi := math.SubOverflow[i64](self.hi, other.lo)
    if lo.overflow || hi.overflow {
        return Interval.Full()
    }
    return Interval(lo: lo.value, hi: hi.value)
}

/// The exact negation; the full range when a bound leaves i64.
export Interval.Neg(self): Interval {
    return Interval.Const(0).Sub(self)
}

/// The exact product interval (the least and greatest of the four corner products); the full range when one leaves
/// i64.
export Interval.Mul(self, other: Interval): Interval {
    if self.IsEmpty() || other.IsEmpty() {
        return Interval.Empty()
    }
    var lo: i64 = 0
    var hi: i64 = 0
    for k in 0..4 {
        x := if k < 2 { self.lo } else { self.hi }
        y := if (k & 1) == 0 { other.lo } else { other.hi }
        p := math.MulOverflow[i64](x, y)
        if p.overflow {
            return Interval.Full()
        }
        if k == 0 || p.value < lo {
            lo = p.value
        }
        if k == 0 || p.value > hi {
            hi = p.value
        }
    }
    return Interval(lo: lo, hi: hi)
}

/// The least of two values, interval-wise (signed `min`).
export Interval.Min(self, other: Interval): Interval {
    if self.IsEmpty() || other.IsEmpty() {
        return Interval.Empty()
    }
    lo := if self.lo < other.lo { self.lo } else { other.lo }
    hi := if self.hi < other.hi { self.hi } else { other.hi }
    return Interval(lo: lo, hi: hi)
}

/// The greatest of two values, interval-wise (signed `max`).
export Interval.Max(self, other: Interval): Interval {
    if self.IsEmpty() || other.IsEmpty() {
        return Interval.Empty()
    }
    lo := if self.lo > other.lo { self.lo } else { other.lo }
    hi := if self.hi > other.hi { self.hi } else { other.hi }
    return Interval(lo: lo, hi: hi)
}

/// The least all-ones mask (2^k - 1) holding non-negative `v`: the bound of an `or` or `xor` of values up to `v`.
export RangeOnes(v: i64): i64 {
    if v <= 0 {
        return 0
    }
    // v > 0, so it has at least one leading zero and the mask fits an i64.
    lz := math.LeadingZeros64(Trunc[u64](v))
    ones: u64 = 0xFFFF_FFFF_FFFF_FFFF
    return Trunc[i64](ones >> Trunc[u64](lz))
}
