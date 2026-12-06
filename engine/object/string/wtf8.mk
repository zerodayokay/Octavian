// Why: string construction, indexing, and array-index detection depend on safe bounds-checked WTF-8 scanning and SIMD-accelerated unit counting.
// What: Summary, SeqLen, Summarize, Valid, EndsWithHigh, StartsWithLow, JoinPair, SplitPair, Pos, Advance, UnitAt, PackCrumb, UnpackCrumb, CrumbWalk, CrumbChunk, and ArrayIndexOf.
// How: uses a single scalar pass below 16 bytes and std.simd UTF-8/ASCII scans above, never reading past the slice end and encoding surrogate-pair offsets in Pos/crumbs.

import std.simd
import tuning

// Kernels over WTF-8 bytes. They read only inside the slice they are given, so
// a string that ends at the last byte of a block never faults its decommitted neighbour (T9's no-over-read rule):
// std's vector kernels are safe code whose loads are bounds-checked `FromSlice`s inside `[0, n)`, a tail being the
// last vector's bytes (`std/simd/scan.mk:69, 171`, `std/simd/utf8.mk:49, 169`@634b9d2d), and the scalar loops here
// are bounds-checked.

// Below this many bytes each of std's vector kernels runs its scalar form (16 bytes is their narrowest vector:
// `std/simd/scan.mk:47, 138`, `std/simd/utf8.mk:92`@634b9d2d), so `Summarize` makes one scalar pass instead of their
// two. Measured threshold (16 bytes): non-ASCII runs of 8 to 15 bytes are faster in one scalar pass,
// whereas from 16 bytes onward the SIMD scans win.
// the kernels were about as fast or faster.
const SummarizeVectorMin: int = 16

/// What a constructor records about a run of bytes: its UTF-16 length and the all-ASCII and valid-UTF-8 flags.
export struct Summary {
    export units: u64
    export ascii: bool
    export utf8: bool
}

/// The length of the WTF-8 sequence a lead byte starts.
export SeqLen(lead: u8): u64 {
    if lead < 0x80 {
        return 1
    }
    if lead < 0xE0 {
        return 2
    }
    if lead < 0xF0 {
        return 3
    }
    return 4
}

/// Summarizes canonical WTF-8 bytes: an all-ASCII run is counted by std's vector test; a short one by one scalar
/// pass (`SummarizeScalar`); a longer one by std's vector kernels, which count the UTF-16 units
/// (`simd.Utf16LenBytes`, exact on WTF-8: `std/simd/scan.mk:91-99@634b9d2d`) and test for UTF-8 (`simd.ValidUtf8`,
/// `std/simd/utf8.mk:30-35@634b9d2d`), which canonical WTF-8 is exactly when it holds no surrogate's three-byte form
/// (ED A0..BF).
export Summarize(b: []u8): Summary {
    if simd.IsAscii(b) {
        return Summary(units: Cast[u64](b.Len()), ascii: true, utf8: true)
    }
    if b.Len() < SummarizeVectorMin {
        return SummarizeScalar(b)
    }
    return Summary(units: Cast[u64](simd.Utf16LenBytes(b)), ascii: false, utf8: simd.ValidUtf8(b))
}

/// `Summarize` of canonical WTF-8 bytes that are not all ASCII, in one pass: one unit per byte that does not continue
/// a sequence and one more per four-byte lead; not UTF-8 once a surrogate's form (ED A0..BF) is seen.
SummarizeScalar(b: []u8): Summary {
    n := b.Len()
    var units: u64 = 0
    var utf8 := true
    for i in 0..n {
        x := b[i]
        if (x & 0xC0) != 0x80 {
            units = units +% 1
        }
        if x >= 0xF0 {
            units = units +% 1
        } else if x == 0xED && i + 1 < n && b[i + 1] >= 0xA0 {
            utf8 = false
        }
    }
    return Summary(units: units, ascii: false, utf8: utf8)
}

/// T9: canonical WTF-8, as `simd.ValidWtf8` checks it (it refuses a high surrogate's encoding followed at once by a
/// low one's, T5).
export Valid(b: []u8): bool {
    return simd.ValidWtf8(b)
}

/// True when the last three bytes of `b` encode a lone high surrogate (ED A0..AF xx).
export EndsWithHigh(b: []u8): bool {
    n := b.Len()
    return n >= 3 && b[n - 3] == 0xED && (b[n - 2] & 0xF0) == 0xA0
}

/// True when the first three bytes of `b` encode a lone low surrogate (ED B0..BF xx).
export StartsWithLow(b: []u8): bool {
    return b.Len() >= 3 && b[0] == 0xED && (b[1] & 0xF0) == 0xB0
}

/// The surrogate a three-byte surrogate sequence encodes.
SurrogateOf(b0: u8, b1: u8, b2: u8): u32 {
    return 0xD000 | ((u32(b1) & 0x3F) << 6) | (u32(b2) & 0x3F)
}

/// T5: writes the four-byte form of the pair whose halves are the three-byte sequences `hi` and `lo` into `out`.
export JoinPair(hi: []u8, lo: []u8, out: mut []u8) {
    h := SurrogateOf(hi[0], hi[1], hi[2])
    l := SurrogateOf(lo[0], lo[1], lo[2])
    cp := 0x10000 +% ((h -% 0xD800) << 10) +% (l -% 0xDC00)
    out[0] = Trunc[u8](0xF0 | (cp >> 18))
    out[1] = Trunc[u8](0x80 | ((cp >> 12) & 0x3F))
    out[2] = Trunc[u8](0x80 | ((cp >> 6) & 0x3F))
    out[3] = Trunc[u8](0x80 | (cp & 0x3F))
}

/// T11: writes one half of the pair whose four-byte form is `four` as a lone surrogate's three bytes: the high half
/// when `high`, else the low half.
export SplitPair(four: []u8, high: bool, out: mut []u8) {
    cp := ((u32(four[0]) & 0x07) << 18) | ((u32(four[1]) & 0x3F) << 12) | ((u32(four[2]) & 0x3F) << 6) | (u32(four[3]) & 0x3F)
    v := cp -% 0x10000
    s: u32 = if high { 0xD800 | (v >> 10) } else { 0xDC00 | (v & 0x3FF) }
    out[0] = 0xED
    out[1] = Trunc[u8](0x80 | ((s >> 6) & 0x3F))
    out[2] = Trunc[u8](0x80 | (s & 0x3F))
}

/// A position in a WTF-8 string: the byte offset of the sequence holding a UTF-16 unit, and whether the unit is the
/// second (low) half of a four-byte sequence's pair (T13's odd bit).
export struct Pos {
    export byte: u64
    export odd: bool
}

/// Steps from `p` over `n` UTF-16 units of `b`, where `p.byte` indexes `b`. Stops early, at the end of `b`, when a
/// sequence would run past it; the caller sizes `b` so that never happens for a canonical string (T13's scan reads at
/// most 63 units, 252 bytes, past a breadcrumb).
export Advance(b: []u8, p: Pos, n: u64): Pos {
    var byte := p.byte
    var odd := p.odd
    var left := n
    len := Cast[u64](b.Len())
    for left > 0 && byte < len {
        lead := b[Cast[int](byte)]
        if odd {
            byte = byte +% 4
            odd = false
        } else if lead >= 0xF0 {
            odd = true
        } else {
            byte = byte +% SeqLen(lead)
        }
        left = left -% 1
    }
    return Pos(byte: byte, odd: odd)
}

/// The UTF-16 unit at `p` in `b`, or none when its sequence does not fit in `b`.
export UnitAt(b: []u8, p: Pos): ?u16 {
    i := Cast[int](p.byte)
    if p.byte >= Cast[u64](b.Len()) {
        return none
    }
    lead := b[i]
    k := Cast[int](SeqLen(lead))
    if i + k > b.Len() {
        return none
    }
    if k == 1 {
        return some(u16(lead))
    }
    if k == 2 {
        return some(Trunc[u16](((u32(lead) & 0x1F) << 6) | (u32(b[i + 1]) & 0x3F)))
    }
    if k == 3 {
        return some(Trunc[u16](((u32(lead) & 0x0F) << 12) | ((u32(b[i + 1]) & 0x3F) << 6) | (u32(b[i + 2]) & 0x3F)))
    }
    cp := ((u32(lead) & 0x07) << 18) | ((u32(b[i + 1]) & 0x3F) << 12) | ((u32(b[i + 2]) & 0x3F) << 6) | (u32(b[i + 3]) & 0x3F)
    v := cp -% 0x10000
    if p.odd {
        return some(Trunc[u16](0xDC00 | (v & 0x3FF)))
    }
    return some(Trunc[u16](0xD800 | (v >> 10)))
}

/// A breadcrumb (T13): the byte offset of the sequence holding the unit, with bit 31 set when the unit is a pair's
/// second half.
export PackCrumb(p: Pos): u32 {
    if p.odd {
        return Trunc[u32](p.byte) | (1 << 31)
    }
    return Trunc[u32](p.byte)
}

/// The position a breadcrumb records.
export UnpackCrumb(c: u32): Pos {
    return Pos(byte: u64(c & 0x7FFF_FFFF), odd: (c >> 31) != 0)
}

/// State of a breadcrumb build that reads the string in chunks: the next unit's index and its position relative to
/// the start of the string.
export struct CrumbWalk {
    export unit: u64
    export at: Pos
}

/// Records T13's breadcrumbs for the whole sequences of `chunk`, whose first byte is the string's byte `base`: each
/// unit whose index is a multiple of `tuning.CrumbStride` writes `out[(unit >> tuning.CrumbShift) - slot_base]`.
/// Returns the bytes consumed, the sequences that fit, so the caller's next chunk starts at a sequence boundary.
export CrumbChunk(chunk: []u8, base: u64, w: mut CrumbWalk, out: mut []u32, slot_base: u64): u64 {
    var i: u64 = w.at.byte -% base
    n := Cast[u64](chunk.Len())
    for i < n {
        lead := chunk[Cast[int](i)]
        k := SeqLen(lead)
        if i +% k > n {
            break
        }
        units: u64 = if k == 4 { 2 } else { 1 }
        var u: u64 = 0
        for u < units {
            if (w.unit & (tuning.CrumbStride -% 1)) == 0 {
                slot := (w.unit >> tuning.CrumbShift) -% slot_base
                if slot < Cast[u64](out.Len()) {
                    out[Cast[int](slot)] = PackCrumb(Pos(byte: base +% i, odd: u == 1))
                }
            }
            w.unit = w.unit +% 1
            u = u +% 1
        }
        i = i +% k
    }
    w.at = Pos(byte: base +% i, odd: false)
    return i
}

/// The integer a string names when it is an array index: the canonical decimal form of an
/// integer in [0, 2^32 - 2], so no sign, no leading zero except "0" itself, at most ten digits.
export ArrayIndexOf(b: []u8): ?u32 {
    n := b.Len()
    if n == 0 || n > 10 || (b[0] == 0x30 && n > 1) {
        return none
    }
    var v: u64 = 0
    for i in 0..n {
        d := b[i]
        if d < 0x30 || d > 0x39 {
            return none
        }
        v = v *% 10 +% u64(d - 0x30)
    }
    if v > 0xFFFF_FFFE {
        return none
    }
    return some(Trunc[u32](v))
}
