// Decimal digits of integers from compile-time tables. The digits of 0..1023 and the hundred two-digit
// pairs "00".."99" are computed by the compiler into static data (`EvalArena()`, a `const` initializer), so formatting
// an integer reads one table entry per two digits instead of dividing once per digit, and a small non-negative
// integer is one table read.

/// How many small integers `SmallIntDigits` holds: 0 to `SmallIntCount - 1`.
export const SmallIntCount: u32 = 1024

/// The ASCII decimal digits of each `v` in 0..`SmallIntCount`, packed little-endian into one word (the first digit in
/// the low byte, unused high bytes zero): 1024 has four digits, so four bytes hold every entry.
export const SmallIntDigits: []u32 = BuildSmallIntDigits(EvalArena()).Must() fuel 4_000_000

/// The hundred two-digit pairs "00".."99", each packed little-endian (the tens digit in the low byte).
const DigitPairs: []u16 = BuildDigitPairs(EvalArena()).Must() fuel 1_000_000

/// Bytes `DecimalWords` holds: a sign and the ten digits of an int32's magnitude fit with room to spare.
export const DecimalWordsCap: int = 16

const DecAsciiZero: u8 = 0x30
const DecAsciiMinus: u8 = 0x2D
const DecBase: u32 = 10
const DecPairBase: u32 = 100
const DecBase64: u64 = 10
const DecPairBase64: u64 = 100
const DecBitsPerByte: u32 = 8
const DecTwoDigits: int = 2
/// Shifts that move packed digits up by one byte, by one pair, past seven bytes, and a word's width.
const DecByteShift: u64 = 8
const DecPairShift: u64 = 16
const DecTopByteShift: u64 = 56
const DecWordBits: u64 = 64
/// The digits of an int32 magnitude's tail below its leading digits (10^8).
const DecTailDigits: int = 8
/// The digit counts' thresholds: 10^1 .. 10^9 (a u32's largest power of ten).
const DecPow1: u32 = 10
const DecPow2: u32 = 100
const DecPow3: u32 = 1_000
const DecPow4: u32 = 10_000
const DecPow5: u32 = 100_000
const DecPow6: u32 = 1_000_000
const DecPow7: u32 = 10_000_000
const DecPow8: u32 = 100_000_000
const DecPow9: u32 = 1_000_000_000
/// 10^9 as a u64: the split point of `DecimalLen64`.
const DecPow9Wide: u64 = 1_000_000_000
/// Digits of a magnitude below 10^9.
const DecDigitsPow9: int = 9

/// The ASCII digits of an integer, packed little-endian into two words (`lo` holds bytes 0..8, `hi` bytes 8..16; unused
/// bytes zero), and their count.
export struct DecimalWords {
    export lo: u64
    export hi: u64
    export len: int
}

// The digits of `v` (below `SmallIntCount`), packed little-endian: the compile-time builder of `SmallIntDigits`.
PackSmallDigits(v: u32): u32 {
    n := DecimalLen32(v)
    var packed: u32 = 0
    var x := v
    var i := n - 1
    for i >= 0 {
        packed = packed | (u32(DecAsciiZero + Trunc[u8](x % DecBase)) << (Cast[u32](i) * DecBitsPerByte))
        x = x / DecBase
        i -= 1
    }
    return packed
}

BuildSmallIntDigits(a: &Arena): OutOfMemory![]u32 from a {
    t := try a.Slice[u32](Cast[int](SmallIntCount))
    for v in 0..Cast[int](SmallIntCount) {
        t[v] = PackSmallDigits(Cast[u32](v))
    }
    return t[..]
}

BuildDigitPairs(a: &Arena): OutOfMemory![]u16 from a {
    t := try a.Slice[u16](Cast[int](DecPairBase))
    for v in 0..Cast[int](DecPairBase) {
        tens := DecAsciiZero + Trunc[u8](Cast[u32](v) / DecBase)
        ones := DecAsciiZero + Trunc[u8](Cast[u32](v) % DecBase)
        t[v] = u16(tens) | (u16(ones) << u16(DecBitsPerByte))
    }
    return t[..]
}

/// The number of decimal digits of `v` (1 to 10).
export DecimalLen32(v: u32): int {
    if v < DecPow1 {
        return 1
    }
    if v < DecPow2 {
        return 2
    }
    if v < DecPow3 {
        return 3
    }
    if v < DecPow4 {
        return 4
    }
    if v < DecPow5 {
        return 5
    }
    if v < DecPow6 {
        return 6
    }
    if v < DecPow7 {
        return 7
    }
    if v < DecPow8 {
        return 8
    }
    if v < DecPow9 {
        return 9
    }
    return 10
}

/// The number of decimal digits of `v` (1 to 20).
export DecimalLen64(v: u64): int {
    if v < DecPow9Wide {
        return DecimalLen32(Trunc[u32](v))
    }
    var n := DecDigitsPow9
    var x := v / DecPow9Wide
    for x != 0 {
        n += 1
        x = x / DecBase64
    }
    return n
}

/// The number of digits `SmallIntDigits[v]` holds, for `v` below `SmallIntCount`.
export SmallIntLen(v: u32): int {
    return DecimalLen32(v)
}

/// Writes the decimal digits of `v` into `out[end - DecimalLen64(v)..end]`, two digits per table read; the caller sized
/// `out` from `DecimalLen64`.
export WriteDecimalDigits(out: mut []u8, end: int, v: u64) {
    var pos := end
    var x := v
    for x >= DecPairBase64 {
        q := x / DecPairBase64
        p := DigitPairs[Cast[int](x - q * DecPairBase64)]
        pos -= DecTwoDigits
        out[pos] = Trunc[u8](p)
        out[pos + 1] = Trunc[u8](p >> u16(DecBitsPerByte))
        x = q
    }
    if x >= DecBase64 {
        p := DigitPairs[Cast[int](x)]
        pos -= DecTwoDigits
        out[pos] = Trunc[u8](p)
        out[pos + 1] = Trunc[u8](p >> u16(DecBitsPerByte))
        return
    }
    pos -= 1
    out[pos] = DecAsciiZero + Trunc[u8](x)
}

// The `n` decimal digits of `v` (`n` = `DecimalLen32(v)` <= 8, or 8 for a zero-padded tail), packed little-endian into
// one word, the first digit in the low byte: each table pair read from the low end shifts the digits so far up, so the
// most significant pair ends in the low bytes with no byte buffer.
DecPack8(v: u32, n: int): u64 {
    var acc: u64 = 0
    var x := v
    var k := n
    for k >= DecTwoDigits {
        q := x / DecPairBase
        acc = (acc << DecPairShift) | u64(DigitPairs[Cast[int](x - q * DecPairBase)])
        x = q
        k -= DecTwoDigits
    }
    if k == 1 {
        acc = (acc << DecByteShift) | u64(DecAsciiZero + Trunc[u8](x))
    }
    return acc
}

/// Number::toString of an int32 (ECMA-262 6.1.6.1.20 for an integral value: its decimal digits, `-` first when
/// negative; -0 is not an int32 here), packed little-endian. A value in 0..`SmallIntCount` is one table read; any other
/// is at most eleven bytes: a magnitude below 10^8 packs into one word, a larger one splits into its leading one or two
/// digits and an eight-digit tail.
export Int32Decimal(v: i32): DecimalWords {
    if v >= 0 && Cast[u32](v) < SmallIntCount {
        u := Cast[u32](v)
        return DecimalWords(lo: u64(SmallIntDigits[Cast[int](u)]), hi: 0, len: SmallIntLen(u))
    }
    wide := i64(v)
    neg := wide < 0
    mag := Trunc[u32](Cast[u64](if neg { -wide } else { wide }))
    sign := if neg { 1 } else { 0 }
    minus: u64 = if neg { u64(DecAsciiMinus) } else { 0 }
    if mag < DecPow8 {
        d := DecimalLen32(mag)
        w := DecPack8(mag, d)
        if !neg {
            return DecimalWords(lo: w, hi: 0, len: d)
        }
        // The sign in byte 0 pushes the digits one byte up; an eighth digit spills into `hi`.
        return DecimalWords(lo: minus | (w << DecByteShift), hi: w >> DecTopByteShift, len: d + 1)
    }
    lead := mag / DecPow8
    tail := mag - lead * DecPow8
    lead_n := if lead < DecPow1 { 1 } else { DecTwoDigits }
    prefix_n := sign + lead_n
    prefix := minus | (DecPack8(lead, lead_n) << (Cast[u64](sign) * DecByteShift))
    tail_w := DecPack8(tail, DecTailDigits)
    // 1 <= prefix_n <= 3, so both shifts lie in 8..56.
    shift := Cast[u64](prefix_n) * DecByteShift
    return DecimalWords(lo: prefix | (tail_w << shift), hi: tail_w >> (DecWordBits - shift), len: prefix_n + DecTailDigits)
}
