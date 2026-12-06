// Why: Provides low-level bit manipulation, endian I/O, checked arithmetic, and cage-offset primitives without `unsafe`.
// What: `Layer`, cage constants (`GranuleShift`..`C8AddressBound`), word/LE helpers (`High32`, `ReadU64LE`, `WriteU64LE`), alignment/bitfield/shift helpers, `Checked*`/`Saturating*`/`Wrap*` math, `ToInt32`/`ClampF64*`, and cage-bound checks (`CageOffset`, `WithinC8Bound`, `MaskIndex`).
// How: Uses pure safe arithmetic and `std.math`, paired with ghost specification predicates (`Opt*Ok`) and `ensures` postconditions.

import std.math

/// Layer witness for workspace dependency checks.
export Layer(): int
    // INVARIANT bits-prop: Layer always returns base layer 1
    ensures result == 1
{
    return 1
}

/// Granule shift (log2 of 8-byte cage granule size).
export const GranuleShift: u64 = 3

/// Cage granule size in bytes.
export const GranuleSize: u64 = 8

/// Exclusive upper bound of a 32-bit cage index (2^32).
export const CageIndexBound: u64 = 0x1_0000_0000

/// Usable object-cage size in bytes (32 GiB = 2^35).
export const CageUsableBytes: u64 = 0x8_0000_0000

/// Object-cage high guard size in bytes (33 GiB).
export const CageGuardBytes: u64 = 0x8_4000_0000

/// Total object-cage reservation size in bytes (65 GiB).
export const CageTotalBytes: u64 = 0x10_4000_0000

/// Maximum trusted field offset bound in bytes (2^20 = 1 MiB).
export const MaxFieldOffset: u64 = 0x10_0000

/// Elements-store header size in bytes.
export const ElemHeaderBytes: u64 = 24

/// Maximum element slot stride in bytes.
export const MaxElemWidth: u64 = 8

/// Maximum element access width in bytes.
export const MaxElemAccessWidth: u64 = 8

/// Upper bound on any address offset computed from a cage word (2^36 + 2^20).
export const C8AddressBound: u64 = 0x10_0010_0000

// Contract helper: verifies AlignUpU64 optional postcondition without Must().
OptAlignUpU64Ok(v: u64, align: u64, r: ?u64): bool {
    if !IsPowerOfTwo(align) {
        return r.IsNone()
    }
    if x := r {
        return x >= v && (x & (align -% 1)) == 0 && (x -% v) < align
    }
    return v > (0xFFFF_FFFF_FFFF_FFFF -% (align -% 1))
}

// Contract helper: verifies AlignDownU64 optional postcondition without Must().
OptAlignDownU64Ok(v: u64, align: u64, r: ?u64): bool {
    if !IsPowerOfTwo(align) {
        return r.IsNone()
    }
    if x := r {
        return x <= v && (x & (align -% 1)) == 0 && (v -% x) < align
    }
    return false
}

// Contract helper: verifies NextPowerOfTwoU64 optional postcondition without Must().
OptNextPow2U64Ok(v: u64, r: ?u64): bool {
    if x := r {
        return IsPowerOfTwo(x) && x >= v && (v <= 1 || (x >> 1) < v)
    }
    return v > 0x8000_0000_0000_0000
}

// Contract helper: verifies AlignUpU32 optional postcondition without Must().
OptAlignUpU32Ok(v: u32, align: u32, r: ?u32): bool {
    if !IsPowerOfTwoU32(align) {
        return r.IsNone()
    }
    if x := r {
        return x >= v && (x & (align -% 1)) == 0 && (x -% v) < align
    }
    return v > (0xFFFF_FFFF -% (align -% 1))
}

// Contract helper: verifies AlignDownU32 optional postcondition without Must().
OptAlignDownU32Ok(v: u32, align: u32, r: ?u32): bool {
    if !IsPowerOfTwoU32(align) {
        return r.IsNone()
    }
    if x := r {
        return x <= v && (x & (align -% 1)) == 0 && (v -% x) < align
    }
    return false
}

// Contract helper: verifies NextPowerOfTwoU32 optional postcondition without Must().
OptNextPow2U32Ok(v: u32, r: ?u32): bool {
    if x := r {
        return IsPowerOfTwoU32(x) && x >= v && (v <= 1 || (x >> 1) < v)
    }
    return v > 0x8000_0000
}

// Contract helper: verifies CheckedAddU64 postcondition without Must().
OptAddU64Ok(a: u64, b: u64, r: ?u64): bool {
    res := math.AddOverflow[u64](a, b)
    if x := r {
        return !res.overflow && x == res.value
    }
    return res.overflow
}

// Contract helper: verifies CheckedSubU64 postcondition without Must().
OptSubU64Ok(a: u64, b: u64, r: ?u64): bool {
    res := math.SubOverflow[u64](a, b)
    if x := r {
        return !res.overflow && x == res.value
    }
    return res.overflow
}

// Contract helper: verifies CheckedMulU64 postcondition without Must().
OptMulU64Ok(a: u64, b: u64, r: ?u64): bool {
    res := math.MulOverflow[u64](a, b)
    if x := r {
        return !res.overflow && x == res.value
    }
    return res.overflow
}

// Contract helper: verifies CheckedAddU32 postcondition without Must().
OptAddU32Ok(a: u32, b: u32, r: ?u32): bool {
    res := math.AddOverflow[u32](a, b)
    if x := r {
        return !res.overflow && x == res.value
    }
    return res.overflow
}

// Contract helper: verifies CheckedSubU32 postcondition without Must().
OptSubU32Ok(a: u32, b: u32, r: ?u32): bool {
    res := math.SubOverflow[u32](a, b)
    if x := r {
        return !res.overflow && x == res.value
    }
    return res.overflow
}

// Contract helper: verifies CheckedMulU32 postcondition without Must().
OptMulU32Ok(a: u32, b: u32, r: ?u32): bool {
    res := math.MulOverflow[u32](a, b)
    if x := r {
        return !res.overflow && x == res.value
    }
    return res.overflow
}

// Contract helper: verifies CheckedAddI32 postcondition without Must().
OptAddI32Ok(a: i32, b: i32, r: ?i32): bool {
    res := math.AddOverflow[i32](a, b)
    if x := r {
        return !res.overflow && x == res.value
    }
    return res.overflow
}

// Contract helper: verifies CheckedSubI32 postcondition without Must().
OptSubI32Ok(a: i32, b: i32, r: ?i32): bool {
    res := math.SubOverflow[i32](a, b)
    if x := r {
        return !res.overflow && x == res.value
    }
    return res.overflow
}

// Contract helper: verifies CheckedMulI32 postcondition without Must().
OptMulI32Ok(a: i32, b: i32, r: ?i32): bool {
    res := math.MulOverflow[i32](a, b)
    if x := r {
        return !res.overflow && x == res.value
    }
    return res.overflow
}

// Contract helper: verifies CheckedAddI64 postcondition without Must().
OptAddI64Ok(a: i64, b: i64, r: ?i64): bool {
    res := math.AddOverflow[i64](a, b)
    if x := r {
        return !res.overflow && x == res.value
    }
    return res.overflow
}

// Contract helper: verifies CheckedSubI64 postcondition without Must().
OptSubI64Ok(a: i64, b: i64, r: ?i64): bool {
    res := math.SubOverflow[i64](a, b)
    if x := r {
        return !res.overflow && x == res.value
    }
    return res.overflow
}

// Contract helper: verifies CheckedMulI64 postcondition without Must().
OptMulI64Ok(a: i64, b: i64, r: ?i64): bool {
    res := math.MulOverflow[i64](a, b)
    if x := r {
        return !res.overflow && x == res.value
    }
    return res.overflow
}

/// Returns the high 32 bits of a 64-bit word.
export High32(w: u64): u32
    // INVARIANT bits-prop: High32 extracts bits 63..32
    ensures u64(result) == (w >> 32)
{
    return Trunc[u32](w >> 32)
}

/// Returns the low 32 bits of a 64-bit word.
export Low32(w: u64): u32
    // INVARIANT bits-prop: Low32 extracts bits 31..0
    ensures u64(result) == (w & 0xFFFF_FFFF)
{
    return Trunc[u32](w)
}

/// Returns the high 16 bits of a 64-bit word.
export High16(w: u64): u16
    // INVARIANT bits-prop: High16 extracts bits 63..48
    ensures u64(result) == (w >> 48)
{
    return Trunc[u16](w >> 48)
}

/// Packs two 32-bit halves into a 64-bit word.
export PackU64(hi: u32, lo: u32): u64
    // INVARIANT bits-prop: PackU64 round-trips High32 and Low32
    ensures High32(result) == hi && Low32(result) == lo
{
    return (u64(hi) << 32) | u64(lo)
}

/// Builds a NaN-boxed tagged word with tag in bits 63..48, zero in bits 47..32,
/// and payload in bits 31..0.
export TagWord(tag: u16, payload: u32): u64
    // INVARIANT bits-prop: TagWord places tag in high 16 bits, zeroes bits 47..32, and payload in low 32 bits
    ensures High16(result) == tag && ((result >> 32) & 0xFFFF) == 0 && Low32(result) == payload
{
    return (u64(tag) << 48) | u64(payload)
}

/// Reinterprets a signed 32-bit integer as its two's-complement u32 bit pattern.
export I32Bits(n: i32): u32
    // INVARIANT bits-prop: I32Bits preserves two's-complement 32-bit pattern
    ensures Trunc[i32](result) == n
{
    return Trunc[u32](n)
}

/// Reinterprets a 32-bit bit pattern as a two's-complement signed i32.
export U32AsI32(u: u32): i32
    // INVARIANT bits-prop: U32AsI32 preserves two's-complement 32-bit pattern
    ensures Trunc[u32](result) == u
{
    return Trunc[i32](u)
}

/// Reads a little-endian u64 at byte offset off from b, or returns none if out of bounds.
export ReadU64LE(b: []u8, off: int): ?u64
    // INVARIANT bits-prop: ReadU64LE returns none iff the 8-byte slice at off is out of bounds
    ensures (off < 0 || b.Len() < 8 || off > b.Len() - 8) == result.IsNone()
{
    if off < 0 || b.Len() < 8 || off > b.Len() - 8 {
        return none
    }
    var w: u64 = 0
    for i in 0..8 {
        w = w | (u64(b[off + i]) << (Trunc[u64](i) * 8))
    }
    return some(w)
}

/// Reads a little-endian u32 at byte offset off from b, or returns none if out of bounds.
export ReadU32LE(b: []u8, off: int): ?u32
    // INVARIANT bits-prop: ReadU32LE returns none iff the 4-byte slice at off is out of bounds
    ensures (off < 0 || b.Len() < 4 || off > b.Len() - 4) == result.IsNone()
{
    if off < 0 || b.Len() < 4 || off > b.Len() - 4 {
        return none
    }
    var w: u32 = 0
    for i in 0..4 {
        w = w | (u32(b[off + i]) << (Trunc[u32](i) * 8))
    }
    return some(w)
}

/// Writes a little-endian u64 at byte offset off into b, returning false if out of bounds.
export WriteU64LE(b: mut []u8, off: int, w: u64): bool
    // INVARIANT bits-prop: WriteU64LE returns true iff the 8-byte range at off is in bounds
    ensures result == (off >= 0 && b.Len() >= 8 && off <= b.Len() - 8)
{
    if off < 0 || b.Len() < 8 || off > b.Len() - 8 {
        return false
    }
    for i in 0..8 {
        b[off + i] = Trunc[u8](w >> (Trunc[u64](i) * 8))
    }
    return true
}

/// Writes a little-endian u32 at byte offset off into b, returning false if out of bounds.
export WriteU32LE(b: mut []u8, off: int, w: u32): bool
    // INVARIANT bits-prop: WriteU32LE returns true iff the 4-byte range at off is in bounds
    ensures result == (off >= 0 && b.Len() >= 4 && off <= b.Len() - 4)
{
    if off < 0 || b.Len() < 4 || off > b.Len() - 4 {
        return false
    }
    for i in 0..4 {
        b[off + i] = Trunc[u8](w >> (Trunc[u32](i) * 8))
    }
    return true
}

/// Returns true iff v is a non-zero power of two.
export IsPowerOfTwo(v: u64): bool
    // INVARIANT bits-prop: IsPowerOfTwo characterizes non-zero powers of two
    ensures result == (v != 0 && (v & (v -% 1)) == 0)
{
    return v != 0 && (v & (v -% 1)) == 0
}

/// Returns true iff 32-bit v is a non-zero power of two.
export IsPowerOfTwoU32(v: u32): bool
    // INVARIANT bits-prop: IsPowerOfTwoU32 characterizes non-zero 32-bit powers of two
    ensures result == (v != 0 && (v & (v -% 1)) == 0)
{
    return v != 0 && (v & (v -% 1)) == 0
}

/// Returns true iff v is aligned to power-of-two align (false if align is not a power of two).
export IsAlignedU64(v: u64, align: u64): bool
    // INVARIANT bits-prop: IsAlignedU64 holds iff align is a power of two and v is a multiple of align
    ensures result == (IsPowerOfTwo(align) && (v & (align -% 1)) == 0)
{
    if !IsPowerOfTwo(align) {
        return false
    }
    return (v & (align -% 1)) == 0
}

/// Returns true iff 32-bit v is aligned to power-of-two align (false if align is not a power of two).
export IsAlignedU32(v: u32, align: u32): bool
    // INVARIANT bits-prop: IsAlignedU32 holds iff align is a power of two and v is a multiple of align
    ensures result == (IsPowerOfTwoU32(align) && (v & (align -% 1)) == 0)
{
    if !IsPowerOfTwoU32(align) {
        return false
    }
    return (v & (align -% 1)) == 0
}

/// Rounds v up to a multiple of power-of-two align, or returns none on invalid align or overflow.
export AlignUpU64(v: u64, align: u64): ?u64
    // INVARIANT bits-prop: AlignUpU64 aligns up within u64 or returns none on invalid align or overflow
    ensures OptAlignUpU64Ok(v, align, result)
{
    if !IsPowerOfTwo(align) {
        return none
    }
    mask := align -% 1
    if v > (0xFFFF_FFFF_FFFF_FFFF -% mask) {
        return none
    }
    return some((v +% mask) & (0xFFFF_FFFF_FFFF_FFFF ^ mask))
}

/// Rounds v down to a multiple of power-of-two align, or returns none if align is not a power of two.
export AlignDownU64(v: u64, align: u64): ?u64
    // INVARIANT bits-prop: AlignDownU64 aligns down to a multiple of align or returns none on invalid align
    ensures OptAlignDownU64Ok(v, align, result)
{
    if !IsPowerOfTwo(align) {
        return none
    }
    mask := align -% 1
    return some(v & (0xFFFF_FFFF_FFFF_FFFF ^ mask))
}

/// Rounds 32-bit v up to a multiple of power-of-two align, or returns none on invalid align or overflow.
export AlignUpU32(v: u32, align: u32): ?u32
    // INVARIANT bits-prop: AlignUpU32 aligns up within u32 or returns none on invalid align or overflow
    ensures OptAlignUpU32Ok(v, align, result)
{
    if !IsPowerOfTwoU32(align) {
        return none
    }
    mask := align -% 1
    if v > (0xFFFF_FFFF -% mask) {
        return none
    }
    return some((v +% mask) & (0xFFFF_FFFF ^ mask))
}

/// Rounds 32-bit v down to a multiple of power-of-two align, or returns none if align is not a power of two.
export AlignDownU32(v: u32, align: u32): ?u32
    // INVARIANT bits-prop: AlignDownU32 aligns down to a multiple of align or returns none on invalid align
    ensures OptAlignDownU32Ok(v, align, result)
{
    if !IsPowerOfTwoU32(align) {
        return none
    }
    mask := align -% 1
    return some(v & (0xFFFF_FFFF ^ mask))
}

/// Returns the smallest power of two >= v (1 for v == 0), or none if it would exceed u64.
export NextPowerOfTwoU64(v: u64): ?u64
    // INVARIANT bits-prop: NextPowerOfTwoU64 yields the minimal u64 power of two >= v or none on overflow
    ensures OptNextPow2U64Ok(v, result)
{
    if v <= 1 {
        return some(1)
    }
    if v > 0x8000_0000_0000_0000 {
        return none
    }
    var p: u64 = 1
    for p < v {
        p = p << 1
    }
    return some(p)
}

/// Returns the smallest power of two >= v (1 for v == 0), or none if it would exceed u32.
export NextPowerOfTwoU32(v: u32): ?u32
    // INVARIANT bits-prop: NextPowerOfTwoU32 yields the minimal u32 power of two >= v or none on overflow
    ensures OptNextPow2U32Ok(v, result)
{
    if v <= 1 {
        return some(1)
    }
    if v > 0x8000_0000 {
        return none
    }
    var p: u32 = 1
    for p < v {
        p = p << 1
    }
    return some(p)
}

/// Returns a 64-bit mask with the lowest n bits set (0 for n <= 0, all ones for n >= 64).
export LowBitsMask(n: int): u64
    // INVARIANT bits-prop: LowBitsMask clamps bit count to [0, 64]
    ensures (n <= 0 && result == 0) || (n >= 64 && result == 0xFFFF_FFFF_FFFF_FFFF) || (n > 0 && n < 64 && result == ((u64(1) << n) -% 1))
{
    if n <= 0 {
        return 0
    }
    if n >= 64 {
        return 0xFFFF_FFFF_FFFF_FFFF
    }
    return (u64(1) << n) -% 1
}

/// Returns a 32-bit mask with the lowest n bits set (0 for n <= 0, all ones for n >= 32).
export LowBitsMask32(n: int): u32
    // INVARIANT bits-prop: LowBitsMask32 clamps bit count to [0, 32]
    ensures (n <= 0 && result == 0) || (n >= 32 && result == 0xFFFF_FFFF) || (n > 0 && n < 32 && result == ((u32(1) << n) -% 1))
{
    if n <= 0 {
        return 0
    }
    if n >= 32 {
        return 0xFFFF_FFFF
    }
    return (u32(1) << n) -% 1
}

/// Extracts width bits starting at bit index lo from w; returns 0 if lo or width is out of range.
export BitRange(w: u64, lo: int, width: int): u64
    // INVARIANT bits-prop: BitRange never shifts out of range and returns 0 on invalid bounds
    ensures (lo < 0 || lo >= 64 || width <= 0) && result == 0 || (lo >= 0 && lo < 64 && width > 0 && result == ((w >> lo) & LowBitsMask(if width > 64 - lo { 64 - lo } else { width })))
{
    if lo < 0 || lo >= 64 || width <= 0 {
        return 0
    }
    avail := 64 - lo
    eff := if width > avail { avail } else { width }
    return (w >> lo) & LowBitsMask(eff)
}

/// Replaces width bits starting at bit index lo in w with the low bits of val; no-op if out of range.
export SetBitRange(w: u64, lo: int, width: int, val: u64): u64
    // INVARIANT bits-prop: SetBitRange leaves w unchanged when out of range and updates the target slice otherwise
    ensures (lo < 0 || lo >= 64 || width <= 0) && result == w || (lo >= 0 && lo < 64 && width > 0 && BitRange(result, lo, width) == (val & LowBitsMask(if width > 64 - lo { 64 - lo } else { width })))
{
    if lo < 0 || lo >= 64 || width <= 0 {
        return w
    }
    avail := 64 - lo
    eff := if width > avail { avail } else { width }
    mask := LowBitsMask(eff) << lo
    return (w & (0xFFFF_FFFF_FFFF_FFFF ^ mask)) | ((val & LowBitsMask(eff)) << lo)
}

/// Returns true iff bit at index [0..63] is set in w; false for out-of-range bit indices.
export TestBit(w: u64, bit: int): bool
    // INVARIANT bits-prop: TestBit returns false out of range and tests bit position in [0, 64)
    ensures (bit < 0 || bit >= 64) && !result || (bit >= 0 && bit < 64 && result == (((w >> bit) & 1) != 0))
{
    if bit < 0 || bit >= 64 {
        return false
    }
    return ((w >> bit) & 1) != 0
}

/// Sets bit at index [0..63] in w; returns w unchanged for out-of-range bit indices.
export SetBit(w: u64, bit: int): u64
    // INVARIANT bits-prop: SetBit sets the target bit when in [0, 64) and leaves w unchanged otherwise
    ensures (bit < 0 || bit >= 64) && result == w || (bit >= 0 && bit < 64 && TestBit(result, bit))
{
    if bit < 0 || bit >= 64 {
        return w
    }
    return w | (u64(1) << bit)
}

/// Clears bit at index [0..63] in w; returns w unchanged for out-of-range bit indices.
export ClearBit(w: u64, bit: int): u64
    // INVARIANT bits-prop: ClearBit clears the target bit when in [0, 64) and leaves w unchanged otherwise
    ensures (bit < 0 || bit >= 64) && result == w || (bit >= 0 && bit < 64 && !TestBit(result, bit))
{
    if bit < 0 || bit >= 64 {
        return w
    }
    return w & (0xFFFF_FFFF_FFFF_FFFF ^ (u64(1) << bit))
}

/// Safe logical left shift for u64: returns 0 when shift >= 64.
export SafeShlU64(v: u64, shift: u32): u64
    // INVARIANT bits-prop: SafeShlU64 returns 0 for shifts >= 64
    ensures (shift >= 64 && result == 0) || (shift < 64 && result == (v << shift))
{
    if shift >= 64 {
        return 0
    }
    return v << shift
}

/// Safe logical right shift for u64: returns 0 when shift >= 64.
export SafeShrU64(v: u64, shift: u32): u64
    // INVARIANT bits-prop: SafeShrU64 returns 0 for shifts >= 64
    ensures (shift >= 64 && result == 0) || (shift < 64 && result == (v >> shift))
{
    if shift >= 64 {
        return 0
    }
    return v >> shift
}

/// Safe arithmetic right shift for i64: sign-extends (-1 or 0) when shift >= 64.
export SafeSarI64(v: i64, shift: u32): i64
    // INVARIANT bits-prop: SafeSarI64 preserves sign on shifts >= 64
    ensures (shift >= 64 && ((v < 0 && result == -1) || (v >= 0 && result == 0))) || (shift < 64 && result == (v >> shift))
{
    if shift >= 64 {
        return if v < 0 { -1 } else { 0 }
    }
    return v >> shift
}

/// Safe logical left shift for u32: returns 0 when shift >= 32.
export SafeShlU32(v: u32, shift: u32): u32
    // INVARIANT bits-prop: SafeShlU32 returns 0 for shifts >= 32
    ensures (shift >= 32 && result == 0) || (shift < 32 && result == (v << shift))
{
    if shift >= 32 {
        return 0
    }
    return v << shift
}

/// Safe logical right shift for u32: returns 0 when shift >= 32.
export SafeShrU32(v: u32, shift: u32): u32
    // INVARIANT bits-prop: SafeShrU32 returns 0 for shifts >= 32
    ensures (shift >= 32 && result == 0) || (shift < 32 && result == (v >> shift))
{
    if shift >= 32 {
        return 0
    }
    return v >> shift
}

/// Safe arithmetic right shift for i32: sign-extends (-1 or 0) when shift >= 32.
export SafeSarI32(v: i32, shift: u32): i32
    // INVARIANT bits-prop: SafeSarI32 preserves sign on shifts >= 32
    ensures (shift >= 32 && ((v < 0 && result == -1) || (v >= 0 && result == 0))) || (shift < 32 && result == (v >> shift))
{
    if shift >= 32 {
        return if v < 0 { -1 } else { 0 }
    }
    return v >> shift
}

/// Masked 32-bit left shift (shift & 31, matching ECMAScript << shift count semantics).
export ShlU32Masked(v: u32, shift: u32): u32
    // INVARIANT bits-prop: ShlU32Masked masks shift count to 5 bits
    ensures result == (v << (shift & 31))
{
    return v << (shift & 31)
}

/// Masked 32-bit logical right shift (shift & 31, matching ECMAScript >>> shift count semantics).
export ShrU32Masked(v: u32, shift: u32): u32
    // INVARIANT bits-prop: ShrU32Masked masks shift count to 5 bits
    ensures result == (v >> (shift & 31))
{
    return v >> (shift & 31)
}

/// Masked 32-bit arithmetic right shift (shift & 31, matching ECMAScript >> shift count semantics).
export SarI32Masked(v: i32, shift: u32): i32
    // INVARIANT bits-prop: SarI32Masked masks shift count to 5 bits
    ensures result == (v >> (shift & 31))
{
    return v >> (shift & 31)
}

/// Checked u64 addition over math.AddOverflow, returning none on overflow.
export CheckedAddU64(a: u64, b: u64): ?u64
    // INVARIANT bits-prop: CheckedAddU64 matches math.AddOverflow[u64]
    ensures OptAddU64Ok(a, b, result)
{
    r := math.AddOverflow[u64](a, b)
    if r.overflow {
        return none
    }
    return some(r.value)
}

/// Checked u64 subtraction over math.SubOverflow, returning none on borrow.
export CheckedSubU64(a: u64, b: u64): ?u64
    // INVARIANT bits-prop: CheckedSubU64 matches math.SubOverflow[u64]
    ensures OptSubU64Ok(a, b, result)
{
    r := math.SubOverflow[u64](a, b)
    if r.overflow {
        return none
    }
    return some(r.value)
}

/// Checked u64 multiplication over math.MulOverflow, returning none on overflow.
export CheckedMulU64(a: u64, b: u64): ?u64
    // INVARIANT bits-prop: CheckedMulU64 matches math.MulOverflow[u64]
    ensures OptMulU64Ok(a, b, result)
{
    r := math.MulOverflow[u64](a, b)
    if r.overflow {
        return none
    }
    return some(r.value)
}

/// Checked u32 addition over math.AddOverflow, returning none on overflow.
export CheckedAddU32(a: u32, b: u32): ?u32
    // INVARIANT bits-prop: CheckedAddU32 matches math.AddOverflow[u32]
    ensures OptAddU32Ok(a, b, result)
{
    r := math.AddOverflow[u32](a, b)
    if r.overflow {
        return none
    }
    return some(r.value)
}

/// Checked u32 subtraction over math.SubOverflow, returning none on borrow.
export CheckedSubU32(a: u32, b: u32): ?u32
    // INVARIANT bits-prop: CheckedSubU32 matches math.SubOverflow[u32]
    ensures OptSubU32Ok(a, b, result)
{
    r := math.SubOverflow[u32](a, b)
    if r.overflow {
        return none
    }
    return some(r.value)
}

/// Checked u32 multiplication over math.MulOverflow, returning none on overflow.
export CheckedMulU32(a: u32, b: u32): ?u32
    // INVARIANT bits-prop: CheckedMulU32 matches math.MulOverflow[u32]
    ensures OptMulU32Ok(a, b, result)
{
    r := math.MulOverflow[u32](a, b)
    if r.overflow {
        return none
    }
    return some(r.value)
}

/// Checked i32 addition over math.AddOverflow, returning none on overflow.
export CheckedAddI32(a: i32, b: i32): ?i32
    // INVARIANT bits-prop: CheckedAddI32 matches math.AddOverflow[i32]
    ensures OptAddI32Ok(a, b, result)
{
    r := math.AddOverflow[i32](a, b)
    if r.overflow {
        return none
    }
    return some(r.value)
}

/// Checked i32 subtraction over math.SubOverflow, returning none on overflow.
export CheckedSubI32(a: i32, b: i32): ?i32
    // INVARIANT bits-prop: CheckedSubI32 matches math.SubOverflow[i32]
    ensures OptSubI32Ok(a, b, result)
{
    r := math.SubOverflow[i32](a, b)
    if r.overflow {
        return none
    }
    return some(r.value)
}

/// Checked i32 multiplication over math.MulOverflow, returning none on overflow.
export CheckedMulI32(a: i32, b: i32): ?i32
    // INVARIANT bits-prop: CheckedMulI32 matches math.MulOverflow[i32]
    ensures OptMulI32Ok(a, b, result)
{
    r := math.MulOverflow[i32](a, b)
    if r.overflow {
        return none
    }
    return some(r.value)
}

/// Checked i64 addition over math.AddOverflow, returning none on overflow.
export CheckedAddI64(a: i64, b: i64): ?i64
    // INVARIANT bits-prop: CheckedAddI64 matches math.AddOverflow[i64]
    ensures OptAddI64Ok(a, b, result)
{
    r := math.AddOverflow[i64](a, b)
    if r.overflow {
        return none
    }
    return some(r.value)
}

/// Checked i64 subtraction over math.SubOverflow, returning none on overflow.
export CheckedSubI64(a: i64, b: i64): ?i64
    // INVARIANT bits-prop: CheckedSubI64 matches math.SubOverflow[i64]
    ensures OptSubI64Ok(a, b, result)
{
    r := math.SubOverflow[i64](a, b)
    if r.overflow {
        return none
    }
    return some(r.value)
}

/// Checked i64 multiplication over math.MulOverflow, returning none on overflow.
export CheckedMulI64(a: i64, b: i64): ?i64
    // INVARIANT bits-prop: CheckedMulI64 matches math.MulOverflow[i64]
    ensures OptMulI64Ok(a, b, result)
{
    r := math.MulOverflow[i64](a, b)
    if r.overflow {
        return none
    }
    return some(r.value)
}

/// Saturating u64 addition over math.AddOverflow.
export SaturatingAddU64(a: u64, b: u64): u64
    // INVARIANT bits-prop: SaturatingAddU64 returns sum or u64 max on overflow
    ensures result >= a && result >= b
{
    r := math.AddOverflow[u64](a, b)
    if r.overflow {
        return 0xFFFF_FFFF_FFFF_FFFF
    }
    return r.value
}

/// Saturating u64 subtraction over math.SubOverflow.
export SaturatingSubU64(a: u64, b: u64): u64
    // INVARIANT bits-prop: SaturatingSubU64 returns difference or 0 on underflow
    ensures result <= a
{
    r := math.SubOverflow[u64](a, b)
    if r.overflow {
        return 0
    }
    return r.value
}

/// Saturating u32 addition over math.AddOverflow.
export SaturatingAddU32(a: u32, b: u32): u32
    // INVARIANT bits-prop: SaturatingAddU32 returns sum or u32 max on overflow
    ensures result >= a && result >= b
{
    r := math.AddOverflow[u32](a, b)
    if r.overflow {
        return 0xFFFF_FFFF
    }
    return r.value
}

/// Saturating u32 subtraction over math.SubOverflow.
export SaturatingSubU32(a: u32, b: u32): u32
    // INVARIANT bits-prop: SaturatingSubU32 returns difference or 0 on underflow
    ensures result <= a
{
    r := math.SubOverflow[u32](a, b)
    if r.overflow {
        return 0
    }
    return r.value
}

/// Wrapping 32-bit signed addition (ECMA-262 32-bit modular arithmetic).
export WrapAddI32(a: i32, b: i32): i32
    // INVARIANT bits-prop: WrapAddI32 is two's-complement wrapping addition
    ensures result == (a +% b)
{
    return a +% b
}

/// Wrapping 32-bit signed subtraction (ECMA-262 32-bit modular arithmetic).
export WrapSubI32(a: i32, b: i32): i32
    // INVARIANT bits-prop: WrapSubI32 is two's-complement wrapping subtraction
    ensures result == (a -% b)
{
    return a -% b
}

/// Wrapping 32-bit signed multiplication (ECMA-262 Math.imul / modular arithmetic).
export WrapMulI32(a: i32, b: i32): i32
    // INVARIANT bits-prop: WrapMulI32 is two's-complement wrapping multiplication
    ensures result == (a *% b)
{
    return a *% b
}

/// ECMA-262 ToInt32 via math.WrapI32 intrinsic.
// ECMA-262 7.1.6 ToInt32 (sec-toint32)
export ToInt32(x: f64): i32
    // INVARIANT bits-prop: ToInt32 delegates directly to math.WrapI32
    ensures result == math.WrapI32(x)
{
    return math.WrapI32(x)
}

/// ECMA-262 ToUint32 via math.WrapU32 intrinsic.
// ECMA-262 7.1.7 ToUint32 (sec-touint32)
export ToUint32(x: f64): u32
    // INVARIANT bits-prop: ToUint32 delegates directly to math.WrapU32
    ensures result == math.WrapU32(x)
{
    return math.WrapU32(x)
}

/// Saturating f64 to i32 truncation via math.CastSat.
export ClampF64ToI32(x: f64): i32
    // INVARIANT bits-prop: ClampF64ToI32 delegates directly to math.CastSat[i32]
    ensures result == math.CastSat[i32](x)
{
    return math.CastSat[i32](x)
}

/// Saturating f64 to u32 truncation via math.CastSat.
export ClampF64ToU32(x: f64): u32
    // INVARIANT bits-prop: ClampF64ToU32 delegates directly to math.CastSat[u32]
    ensures result == math.CastSat[u32](x)
{
    return math.CastSat[u32](x)
}

/// Saturating f64 to i64 truncation via math.CastSat.
export ClampF64ToI64(x: f64): i64
    // INVARIANT bits-prop: ClampF64ToI64 delegates directly to math.CastSat[i64]
    ensures result == math.CastSat[i64](x)
{
    return math.CastSat[i64](x)
}

/// Saturating f64 to u64 truncation via math.CastSat.
export ClampF64ToU64(x: f64): u64
    // INVARIANT bits-prop: ClampF64ToU64 delegates directly to math.CastSat[u64]
    ensures result == math.CastSat[u64](x)
{
    return math.CastSat[u64](x)
}

/// Computes the byte offset `index * 8` in u64 without overflow.
export CageOffset(index: u32): u64
    // INVARIANT bits-prop: CageOffset shifts 32-bit index by 3 and stays below CageUsableBytes
    ensures result == (u64(index) << GranuleShift) && result < CageUsableBytes
{
    return u64(index) << GranuleShift
}

/// Computes a trusted instance layout field offset in u64 (header + slots + internal fields).
export FieldOffsetBound(header_bytes: u32, slot_count: u32, internal_fields: u32): u64
    // INVARIANT bits-prop: FieldOffsetBound uses u64 arithmetic and never wraps below header_bytes
    ensures result >= u64(header_bytes)
{
    return u64(header_bytes) +% (u64(slot_count) *% 8) +% (u64(internal_fields) *% 8)
}

/// Computes the element byte offset `24 + ((start + i) mod 2^32) * width + access_width` in u64.
export ElemOffset(start: u32, i: u32, width: u32, access_width: u32): u64
    // INVARIANT bits-prop: ElemOffset computes wrapping u64 byte offset bounded below by ElemHeaderBytes
    ensures result >= ElemHeaderBytes
{
    slot := u64(start +% i)
    return ElemHeaderBytes +% (slot *% u64(width)) +% u64(access_width)
}

/// Computes `index * 8 + offset` in wrapping u64 for address-bound checks.
export C8AddressOffset(index: u32, offset: u64): u64
    // INVARIANT bits-prop: C8AddressOffset adds shifted cage index and offset in wrapping u64
    ensures result == ((u64(index) << GranuleShift) +% offset)
{
    return (u64(index) << GranuleShift) +% offset
}

/// Returns true iff an address offset from cage_base falls strictly below `2^36 + 2^20`
/// and strictly inside the 65 GiB cage reservation.
export WithinC8Bound(offset: u64): bool
    // INVARIANT bits-prop: WithinC8Bound enforces strict upper bound below C8AddressBound and CageTotalBytes
    ensures result == (offset < C8AddressBound && offset < CageTotalBytes)
{
    return offset < C8AddressBound && offset < CageTotalBytes
}

/// Usable-cage membership check: `(addr - cage_base) >> 35 == 0` (unsigned wrapping subtraction).
export InUsableCageOffset(addr: u64, cage_base: u64): bool
    // INVARIANT bits-prop: InUsableCageOffset checks unsigned wrapping offset < 2^35
    ensures result == (((addr -% cage_base) >> 35) == 0)
{
    return ((addr -% cage_base) >> 35) == 0
}

/// Masks a 32-bit table index to a power-of-two committed length.
export MaskIndex(index: u32, committed_pow2: u32): u32
    // INVARIANT bits-prop: MaskIndex returns 0 when committed_pow2 is 0 and masks index otherwise
    ensures (committed_pow2 == 0 && result == 0) || (committed_pow2 > 0 && result == (index & (committed_pow2 -% 1)))
{
    if committed_pow2 == 0 {
        return 0
    }
    return index & (committed_pow2 -% 1)
}
