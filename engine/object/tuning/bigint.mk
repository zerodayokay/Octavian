// Why: BigInt size limits and algorithm crossover thresholds belong in one central tuning file.
// What: BigIntMaxLimbs, BigIntKaratsubaLimbs, BigIntToom3Limbs, and BigIntBurnikelZieglerLimbs.
// How: defines the 2^24-limb capacity ceiling and limb-count thresholds used by bigint.ops, bigint.mul, and bigint.div.

/// BG2: the most limbs a BigInt has, 2^24 (2^30 bits, a target). A result past it is a RangeError before allocating.
export const BigIntMaxLimbs: u64 = 1 << 24

/// Multiplication uses schoolbook while the shorter operand has fewer limbs than this.
export const BigIntKaratsubaLimbs: int = 32

/// Multiplication uses Toom-3 from this many limbs in the shorter operand, Karatsuba below.
export const BigIntToom3Limbs: int = 256

/// Division uses Burnikel-Ziegler's recursive division from this many divisor limbs, Knuth's algorithm D
/// below (a target).
export const BigIntBurnikelZieglerLimbs: int = 512
