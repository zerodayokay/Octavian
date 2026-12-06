// Why: Provides 128-bit widening multiplication and overflow-checked 128-by-64 division for BigInt limb arithmetic without `unsafe` or input-triggered panics.
// What: `QuotientOverflow`, `MulWide`, `DivWide`, and `Layer`.
// How: Delegates to `std.math.MulWide` and `std.math.DivWide` after an explicit `hi >= d` check so untrusted operands return `QuotientOverflow` instead of panicking.

import oct_base.bits
import std.math

/// DivWide's divisor is not above the dividend's high word (hi >= d, so
/// d = 0 included): the quotient would not fit a u64.
export error QuotientOverflow

/// MulWide is the full 128-bit product a * b as its high and low words.
/// O(1); allocates nothing; never panics.
export MulWide(a: u64, b: u64): (hi: u64, lo: u64) {
    return math.MulWide(a, b)
}

/// DivWide divides the 128-bit value hi * 2^64 + lo by d: the quotient q
/// and the remainder r < d. Fails with QuotientOverflow when hi >= d, d = 0
/// included, before dividing. O(1); allocates nothing; never panics.
export DivWide(hi: u64, lo: u64, d: u64): QuotientOverflow!(q: u64, r: u64) {
    if hi >= d {
        fail QuotientOverflow
    }
    return math.DivWide(hi, lo, d)
}

/// Layer witnesses the member's layer for the workspace's dependency checks.
export Layer(): int {
    return 1 + bits.Layer()
}
