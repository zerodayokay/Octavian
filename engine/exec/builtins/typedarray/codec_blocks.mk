// Why: Byte transport often spends most of a request in a single large, contiguous run.
// What: Vectorize full ASCII blocks and leave partial writes and errors to the scalar decoder.
// How: Stop before any block containing an invalid character, whitespace or padding. The
// destination is private scratch, so only the reported bytes will reach the caller.

import std.simd

const DigitCount: u8 = 10
const HexLetterCount: u8 = 6
const AlphabetLetters: u8 = 26
const AsciiCaseBit: u8 = b'a' ^ b'A'
const HexLetterOffset: u8 = b'a' - b'0' - DigitCount
const HighSextet: u8 = 62
const LowSextet: u8 = 63
const PairSextets: int = 12
const PairSextetMask: u32 = (1 << PairSextets) - 1

HexAscii(digits: simd.Vec[u8, 16]): simd.Vec[u8, 16] {
    decimal := digits +% simd.Vec[u8, 16].Splat(b'0')
    letter := decimal +% simd.Vec[u8, 16].Splat(HexLetterOffset)
    return (digits < simd.Vec[u8, 16].Splat(DigitCount)).Select(decimal, letter)
}

EncodeHexBlocks(dst: mut []u8, src: []u8): int {
    var i := 0
    for src.Len() - i >= CodecBlock {
        b := simd.Vec[u8, 16].FromSlice(src, i)
        hi := HexAscii(b >> 4)
        lo := HexAscii(b & simd.Vec[u8, 16].Splat(NibbleMask))
        // Interleave high and low digits in source byte order.
        hi.Shuffle(lo, [0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23]).CopyTo(dst, i * 2)
        hi.Shuffle(lo, [8, 24, 9, 25, 10, 26, 11, 27, 12, 28, 13, 29, 14, 30, 15, 31]).CopyTo(dst, i * 2 + CodecBlock)
        i += CodecBlock
    }
    return i
}

DecodeHexBlocks(dst: mut []u8, src: []u8): int {
    var o := 0
    for src.Len() - o * 2 >= CodecBlock && dst.Len() - o >= CodecBlock / 2 {
        b := simd.Vec[u8, 16].FromSlice(src, o * 2)
        d := b -% simd.Vec[u8, 16].Splat(b'0')
        a := (b | simd.Vec[u8, 16].Splat(AsciiCaseBit)) -% simd.Vec[u8, 16].Splat(b'a')
        digit := d < simd.Vec[u8, 16].Splat(DigitCount)
        if !(digit | (a < simd.Vec[u8, 16].Splat(HexLetterCount))).All() { break }
        v := digit.Select(d, a +% simd.Vec[u8, 16].Splat(DigitCount))
        // On the engine's little-endian targets the high digit occupies the low byte.
        pairs := v.Reinterpret[u16, 8]()
        ((pairs << 4) | (pairs >> 8)).Trunc[u8]().CopyTo(dst, o)
        o += CodecBlock / 2
    }
    return o
}

DecodeBase64Blocks(dst: mut []u8, src: []u8, url: bool): (read: int, wrote: int) {
    more := simd.Vec[u8, 16].Splat(if url { b'-' } else { b'+' })
    last := simd.Vec[u8, 16].Splat(if url { b'_' } else { b'/' })
    letters := simd.Vec[u8, 16].Splat(AlphabetLetters)
    var i := 0
    var o := 0
    for src.Len() - i >= CodecBlock && dst.Len() - o >= CodecBlock {
        b := simd.Vec[u8, 16].FromSlice(src, i)
        upper := b -% simd.Vec[u8, 16].Splat(b'A')
        lower := b -% simd.Vec[u8, 16].Splat(b'a')
        digit := b -% simd.Vec[u8, 16].Splat(b'0')
        number := digit < simd.Vec[u8, 16].Splat(DigitCount)
        if !((upper < letters) | (lower < letters) | number | (b == more) | (b == last)).All() { break }
        special := (b == more).Select(simd.Vec[u8, 16].Splat(HighSextet), simd.Vec[u8, 16].Splat(LowSextet))
        tail := number.Select(digit +% simd.Vec[u8, 16].Splat(AlphabetLetters * 2), special)
        sextets := (upper < letters).Select(upper, (lower < letters).Select(lower +% letters, tail))
        // Group four sextets into 24 bits. The shuffle reverses each little-endian
        // triple. The last four scratch bytes are outside the committed prefix.
        pairs := sextets.Reinterpret[u16, 8]()
        joined := (((pairs & simd.Vec[u16, 8].Splat(u16(SextetMask))) << 6) | (pairs >> 8)).Reinterpret[u32, 4]()
        groups := (((joined & simd.Vec[u32, 4].Splat(PairSextetMask)) << PairSextets) | (joined >> 16)).Reinterpret[u8, 16]()
        groups.Shuffle(groups, [2, 1, 0, 6, 5, 4, 10, 9, 8, 14, 13, 12, 0, 0, 0, 0]).CopyTo(dst, o)
        i += CodecBlock
        o += CodecBlock / Base64Quantum * Base64Group
    }
    return (read: i, wrote: o)
}
