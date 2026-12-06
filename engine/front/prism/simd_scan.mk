// Why: Provides 16-byte and 32-byte SIMD byte-class classification and forward token scanning alongside scalar reference implementations.
// What: `BlockMasks`, `ScanStopKind`, `ClassifyBlockFn`, `ScanNextFn`, `ClassifyBlock16`, `ClassifyBlock32`, `SelectClassifier`, `ClassifyBlockScalar`, `ScanNext16`, `ScanNext32`, `ScanNextScalar`, and `SelectScanner`.
// How: Uses two-nibble lookup tables over `simd.Vec[u8, N]` (`N == 16` or `32`) with tail-safe bounds masking and `simd.Dispatch` runtime selection.

import std.math
import std.simd

/// Character-class bitmasks for one SIMD block (up to 32 bytes).
/// Bit `j` in each mask is `1` iff byte `j` of the block belongs to that class.
export struct BlockMasks {
    /// Identifier bytes: `A-Z`, `a-z`, `0-9`, `$`, `_`.
    export ident: u32
    /// Horizontal ASCII whitespace: space (`0x20`), `\t` (`0x09`), `\v` (`0x0B`), `\f` (`0x0C`).
    export space: u32
    /// ASCII line terminators: `\n` (`0x0A`), `\r` (`0x0D`).
    export lt: u32
    /// String and template delimiters: `"`, `'`, `` ` ``.
    export quotes: u32
    /// Backslash `\`.
    export bslash: u32
    /// Forward slash `/`.
    export slash: u32
    /// Asterisk `*`.
    export star: u32
    /// Dollar sign `$`.
    export dollar: u32
    /// Braces `{` and `}`.
    export brace: u32
    /// Non-ASCII bytes `>= 0x80`.
    export high: u32
}

/// Stop-condition selector for SIMD lexer scans.
export enum ScanStopKind {
    /// First byte not in `ident` (`A-Z`, `a-z`, `0-9`, `$`, `_`).
    StopNonIdent
    /// First byte not in `space` (` `, `\t`, `\v`, `\f`).
    StopNonSpace
    /// First `"`, `\`, `\n`, `\r`, or byte `>= 0x80` (for U+2028/U+2029 and non-ASCII tracking).
    StopStringDouble
    /// First `'`, `\`, `\n`, `\r`, or byte `>= 0x80` (for U+2028/U+2029 and non-ASCII tracking).
    StopStringSingle
    /// First `` ` ``, `\`, `$`, `\n`, `\r`, or byte `>= 0x80` (for U+2028/U+2029 and non-ASCII tracking).
    StopTemplate
    /// First `*`, `\n`, `\r`, or byte `>= 0x80` (for U+2028/U+2029).
    StopBlockComment
    /// First `\n`, `\r`, or byte `>= 0x80` (for U+2028/U+2029).
    StopLineComment
}

/// Function pointer type for dispatched SIMD block classification.
export type ClassifyBlockFn = fn([]u8, int): BlockMasks

/// Function pointer type for dispatched SIMD forward scanning.
export type ScanNextFn = fn([]u8, int, ScanStopKind): int

// Nibble table 1 (bits: 0=lt, 1=space_ctl, 2=space_20, 3=dq/sq, 4=dollar, 5=star, 6=slash, 7=high).
// Every bit is an exact Cartesian rectangle (LoSet x HiSet) with zero false positives over 0..255.
const T1LoArr: [16]u8 = [
    0x84, // 0: ' ' (0x20), high
    0x80, // 1: high
    0x88, // 2: '"' (0x22), high
    0x80, // 3: high
    0x90, // 4: '$' (0x24), high
    0x80, // 5: high
    0x80, // 6: high
    0x88, // 7: '\'' (0x27), high
    0x80, // 8: high
    0x82, // 9: '\t' (0x09), high
    0xA1, // A: '\n' (0x0A), '*' (0x2A), high
    0x82, // B: '\v' (0x0B), high
    0x82, // C: '\f' (0x0C), high
    0x81, // D: '\r' (0x0D), high
    0x80, // E: high
    0xC0, // F: '/' (0x2F), high
]

const T1HiArr: [16]u8 = [
    0x03, // 0x0_: lt, space_ctl
    0x00, // 0x1_
    0x7C, // 0x2_: space_20, dq/sq, dollar, star, slash
    0x00, // 0x3_
    0x00, // 0x4_
    0x00, // 0x5_
    0x00, // 0x6_
    0x00, // 0x7_
    0x80, // 0x8_
    0x80, // 0x9_
    0x80, // 0xA_
    0x80, // 0xB_
    0x80, // 0xC_
    0x80, // 0xD_
    0x80, // 0xE_
    0x80, // 0xF_
]

// Nibble table 2 (bits: 0=backtick, 1=bslash, 2=brace, 3='_', 4=0-9, 5=A-O/a-o, 6=P-Z/p-z, 7=dollar).
// Every bit is an exact Cartesian rectangle (LoSet x HiSet) with zero false positives over 0..255.
const T2LoArr: [16]u8 = [
    0x51, // 0: '`', '0', 'P'/'p'
    0x70, // 1: '1', 'A'/'a', 'Q'/'q'
    0x70, // 2: '2', 'B'/'b', 'R'/'r'
    0x70, // 3: '3', 'C'/'c', 'S'/'s'
    0xF0, // 4: '$', '4', 'D'/'d', 'T'/'t'
    0x70, // 5: '5', 'E'/'e', 'U'/'u'
    0x70, // 6: '6', 'F'/'f', 'V'/'v'
    0x70, // 7: '7', 'G'/'g', 'W'/'w'
    0x70, // 8: '8', 'H'/'h', 'X'/'x'
    0x70, // 9: '9', 'I'/'i', 'Y'/'y'
    0x60, // A: 'J'/'j', 'Z'/'z'
    0x24, // B: '{', 'K'/'k'
    0x22, // C: '\\', 'L'/'l'
    0x24, // D: '}', 'M'/'m'
    0x20, // E: 'N'/'n'
    0x28, // F: '_', 'O'/'o'
]

const T2HiArr: [16]u8 = [
    0x00, // 0x0_
    0x00, // 0x1_
    0x80, // 0x2_: '$'
    0x10, // 0x3_: '0'..'9'
    0x20, // 0x4_: 'A'..'O'
    0x4A, // 0x5_: 'P'..'Z', '\\', '_'
    0x21, // 0x6_: '`', 'a'..'o'
    0x44, // 0x7_: 'p'..'z', '{', '}'
    0x00, // 0x8_
    0x00, // 0x9_
    0x00, // 0xA_
    0x00, // 0xB_
    0x00, // 0xC_
    0x00, // 0xD_
    0x00, // 0xE_
    0x00, // 0xF_
]

// Evaluates nibble table 1 and table 2 over N lanes (N == 16 or N == 32).
ClassifyLanesN[const N: int](v: simd.Vec[u8, N]): (c1: simd.Vec[u8, N], c2: simd.Vec[u8, N])
    // INVARIANT prism-simd-w1: instantiated only with N == 16 or N == 32
    requires N == 2 || N == 4 || N == 8 || N == 16 || N == 32 || N == 64
    // INVARIANT prism-simd-w2: instantiated only with N == 16 or N == 32
    requires N == 16 || N == 32 || N == 64 {
    lo := v & simd.Vec[u8, N].Splat(0x0F)
    hi := v >> 4
    t1lo := simd.Vec[u8, 16].FromArray(T1LoArr)
    t1hi := simd.Vec[u8, 16].FromArray(T1HiArr)
    t2lo := simd.Vec[u8, 16].FromArray(T2LoArr)
    t2hi := simd.Vec[u8, 16].FromArray(T2HiArr)
    c1 := simd.Lookup16[N](lo, t1lo) & simd.Lookup16[N](hi, t1hi)
    c2 := simd.Lookup16[N](lo, t2lo) & simd.Lookup16[N](hi, t2hi)
    return (c1: c1, c2: c2)
}

MaskFromVec[const N: int](v: simd.Vec[u8, N], bit_mask: u8, valid_bits: u64): u32
    // INVARIANT prism-simd-w3: instantiated only with N == 16 or N == 32
    requires N == 2 || N == 4 || N == 8 || N == 16 || N == 32 || N == 64 {
    zero := simd.Vec[u8, N].Zero()
    bits := ((v & simd.Vec[u8, N].Splat(bit_mask)) != zero).Bits() & valid_bits
    return Trunc[u32](bits)
}

ClassifyBlockN[const N: int](src: []u8, offset: int): BlockMasks
    // INVARIANT prism-simd-w4: instantiated only with N == 16 or N == 32
    requires N == 2 || N == 4 || N == 8 || N == 16 || N == 32 || N == 64
    // INVARIANT prism-simd-w5: instantiated only with N == 16 or N == 32
    requires N == 16 || N == 32 {
    n := src.Len()
    if offset < 0 || offset >= n {
        return BlockMasks(ident: 0, space: 0, lt: 0, quotes: 0, bslash: 0, slash: 0, star: 0, dollar: 0, brace: 0, high: 0)
    }
    rem := n - offset
    var valid_bits: u64 = if rem >= N {
        if N == 32 { 0xFFFF_FFFF } else { 0xFFFF }
    } else {
        (u64(1) << rem) - 1
    }
    v := if rem >= N {
        simd.Vec[u8, N].FromSlice(src, offset)
    } else {
        // FromSliceOr never reads past src.Len().
        simd.Vec[u8, N].FromSliceOr(src, offset, simd.Vec[u8, N].Zero())
    }
    cls := ClassifyLanesN[N](v)
    zero := simd.Vec[u8, N].Zero()
    q_bits := (((cls.c1 & simd.Vec[u8, N].Splat(0x08)) | (cls.c2 & simd.Vec[u8, N].Splat(0x01))) != zero).Bits() & valid_bits
    return BlockMasks(
        ident: MaskFromVec[N](cls.c2, 0xF8, valid_bits),
        space: MaskFromVec[N](cls.c1, 0x06, valid_bits),
        lt: MaskFromVec[N](cls.c1, 0x01, valid_bits),
        quotes: Trunc[u32](q_bits),
        bslash: MaskFromVec[N](cls.c2, 0x02, valid_bits),
        slash: MaskFromVec[N](cls.c1, 0x40, valid_bits),
        star: MaskFromVec[N](cls.c1, 0x20, valid_bits),
        dollar: MaskFromVec[N](cls.c1, 0x10, valid_bits),
        brace: MaskFromVec[N](cls.c2, 0x04, valid_bits),
        high: MaskFromVec[N](cls.c1, 0x80, valid_bits),
    )
}

/// Classifies up to 16 bytes at `src[offset..]` into `BlockMasks` (tail-safe at slice end).
export ClassifyBlock16(src: []u8, offset: int): BlockMasks {
    return ClassifyBlockN[16](src, offset)
}

/// Classifies up to 32 bytes at `src[offset..]` into `BlockMasks` (tail-safe at slice end).
export ClassifyBlock32(src: []u8, offset: int): BlockMasks {
    return ClassifyBlockN[32](src, offset)
}

/// Selects the CPU-appropriate block classifier using `simd.Dispatch`.
export SelectClassifier(): ClassifyBlockFn {
    choices: [1]simd.Choice[ClassifyBlockFn] = [
        simd.Choice[ClassifyBlockFn](needs: simd.CpuFeatures.Of("avx2"), f: ClassifyBlock32),
    ]
    return simd.Dispatch[ClassifyBlockFn](choices[..], ClassifyBlock16)
}

// Scalar reference byte classification (reference oracle).
ClassifyByteScalar(b: u8): BlockMasks {
    var m := BlockMasks(ident: 0, space: 0, lt: 0, quotes: 0, bslash: 0, slash: 0, star: 0, dollar: 0, brace: 0, high: 0)
    if (b >= 0x41 && b <= 0x5A) || (b >= 0x61 && b <= 0x7A) || (b >= 0x30 && b <= 0x39) || b == 0x24 || b == 0x5F {
        m.ident = 1
    }
    if b == 0x20 || b == 0x09 || b == 0x0B || b == 0x0C {
        m.space = 1
    }
    if b == 0x0A || b == 0x0D {
        m.lt = 1
    }
    if b == 0x22 || b == 0x27 || b == 0x60 {
        m.quotes = 1
    }
    if b == 0x5C {
        m.bslash = 1
    }
    if b == 0x2F {
        m.slash = 1
    }
    if b == 0x2A {
        m.star = 1
    }
    if b == 0x24 {
        m.dollar = 1
    }
    if b == 0x7B || b == 0x7D {
        m.brace = 1
    }
    if b >= 0x80 {
        m.high = 1
    }
    return m
}

/// Scalar reference block classifier across up to `width` bytes (16 or 32) for differential testing.
export ClassifyBlockScalar(src: []u8, offset: int, width: int): BlockMasks {
    var out := BlockMasks(ident: 0, space: 0, lt: 0, quotes: 0, bslash: 0, slash: 0, star: 0, dollar: 0, brace: 0, high: 0)
    n := src.Len()
    if offset < 0 || offset >= n {
        return out
    }
    lim := if width > 32 { 32 } else { width }
    var j := 0
    for j < lim && offset + j < n {
        cm := ClassifyByteScalar(src[offset + j])
        bit := u32(1) << j
        if cm.ident != 0 {
            out.ident |= bit
        }
        if cm.space != 0 {
            out.space |= bit
        }
        if cm.lt != 0 {
            out.lt |= bit
        }
        if cm.quotes != 0 {
            out.quotes |= bit
        }
        if cm.bslash != 0 {
            out.bslash |= bit
        }
        if cm.slash != 0 {
            out.slash |= bit
        }
        if cm.star != 0 {
            out.star |= bit
        }
        if cm.dollar != 0 {
            out.dollar |= bit
        }
        if cm.brace != 0 {
            out.brace |= bit
        }
        if cm.high != 0 {
            out.high |= bit
        }
        j += 1
    }
    return out
}

StopMaskForVec[const N: int](v: simd.Vec[u8, N], kind: ScanStopKind, valid_bits: u64): u64
    // INVARIANT prism-simd-w6: instantiated only with N == 16 or N == 32
    requires N == 2 || N == 4 || N == 8 || N == 16 || N == 32 || N == 64
    // INVARIANT prism-simd-w7: instantiated only with N == 16 or N == 32
    requires N == 16 || N == 32 {
    cls := ClassifyLanesN[N](v)
    zero := simd.Vec[u8, N].Zero()
    raw_bits: u64 = match kind {
        .StopNonIdent { ((cls.c2 & simd.Vec[u8, N].Splat(0xF8)) == zero).Bits() }
        .StopNonSpace { ((cls.c1 & simd.Vec[u8, N].Splat(0x06)) == zero).Bits() }
        .StopStringDouble {
            ((v == simd.Vec[u8, N].Splat(0x22)) | ((cls.c1 & simd.Vec[u8, N].Splat(0x81)) != zero) | ((cls.c2 & simd.Vec[u8, N].Splat(0x02)) != zero)).Bits()
        }
        .StopStringSingle {
            ((v == simd.Vec[u8, N].Splat(0x27)) | ((cls.c1 & simd.Vec[u8, N].Splat(0x81)) != zero) | ((cls.c2 & simd.Vec[u8, N].Splat(0x02)) != zero)).Bits()
        }
        .StopTemplate {
            (((cls.c1 & simd.Vec[u8, N].Splat(0x91)) | (cls.c2 & simd.Vec[u8, N].Splat(0x03))) != zero).Bits()
        }
        .StopBlockComment {
            ((cls.c1 & simd.Vec[u8, N].Splat(0xA1)) != zero).Bits()
        }
        .StopLineComment {
            ((cls.c1 & simd.Vec[u8, N].Splat(0x81)) != zero).Bits()
        }
    }
    return raw_bits & valid_bits
}

ScanNextN[const N: int](src: []u8, offset: int, kind: ScanStopKind): int
    // INVARIANT prism-simd-w8: instantiated only with N == 16 or N == 32
    requires N == 2 || N == 4 || N == 8 || N == 16 || N == 32 || N == 64
    // INVARIANT prism-simd-w9: instantiated only with N == 16 or N == 32
    requires N == 16 || N == 32 {
    n := src.Len()
    if offset < 0 {
        return 0
    }
    if offset >= n {
        return n
    }
    var i := offset
    full_mask: u64 = if N == 32 { 0xFFFF_FFFF } else { 0xFFFF }
    for i + N <= n {
        v := simd.Vec[u8, N].FromSlice(src, i)
        m := StopMaskForVec[N](v, kind, full_mask)
        if m != 0 {
            return i + math.TrailingZeros64(m)
        }
        i += N
    }
    if i < n {
        rem := n - i
        valid_bits := (u64(1) << rem) - 1
        // CS39: FromSliceOr reads only src[i..n] and zero-fills the remaining lanes.
        v := simd.Vec[u8, N].FromSliceOr(src, i, simd.Vec[u8, N].Zero())
        m := StopMaskForVec[N](v, kind, valid_bits)
        if m != 0 {
            return i + math.TrailingZeros64(m)
        }
    }
    return n
}

/// Scans `src[offset..]` in 16-byte SIMD vectors for the first byte matching `kind`.
export ScanNext16(src: []u8, offset: int, kind: ScanStopKind): int {
    return ScanNextN[16](src, offset, kind)
}

/// Scans `src[offset..]` in 32-byte SIMD vectors for the first byte matching `kind`.
export ScanNext32(src: []u8, offset: int, kind: ScanStopKind): int {
    return ScanNextN[32](src, offset, kind)
}

/// Scalar reference forward scanner for differential verification against SIMD paths.
export ScanNextScalar(src: []u8, offset: int, kind: ScanStopKind): int {
    n := src.Len()
    if offset < 0 {
        return 0
    }
    var i := offset
    for i < n {
        b := src[i]
        stop := match kind {
            .StopNonIdent {
                !((b >= 0x41 && b <= 0x5A) || (b >= 0x61 && b <= 0x7A) || (b >= 0x30 && b <= 0x39) || b == 0x24 || b == 0x5F)
            }
            .StopNonSpace {
                !(b == 0x20 || b == 0x09 || b == 0x0B || b == 0x0C)
            }
            .StopStringDouble {
                b == 0x22 || b == 0x5C || b == 0x0A || b == 0x0D || b >= 0x80
            }
            .StopStringSingle {
                b == 0x27 || b == 0x5C || b == 0x0A || b == 0x0D || b >= 0x80
            }
            .StopTemplate {
                b == 0x60 || b == 0x5C || b == 0x24 || b == 0x0A || b == 0x0D || b >= 0x80
            }
            .StopBlockComment {
                b == 0x2A || b == 0x0A || b == 0x0D || b >= 0x80
            }
            .StopLineComment {
                b == 0x0A || b == 0x0D || b >= 0x80
            }
        }
        if stop {
            return i
        }
        i += 1
    }
    return n
}

/// Selects the CPU-appropriate SIMD scanner using `simd.Dispatch` (`avx2` 32-lane vs 16-lane baseline).
export SelectScanner(): ScanNextFn {
    choices: [1]simd.Choice[ScanNextFn] = [
        simd.Choice[ScanNextFn](needs: simd.CpuFeatures.Of("avx2"), f: ScanNext32),
    ]
    return simd.Dispatch[ScanNextFn](choices[..], ScanNext16)
}
