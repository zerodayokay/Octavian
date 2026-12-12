// Why: Scan JSON whitespace, strings, and numbers at SIMD speed using std.simd vector operations.
// What: Vectorized ASCII string, escape, whitespace, and numeric token scanners for JSON.parse.
// How: Uses 16-byte SIMD lanes to skip unescaped ASCII runs and whitespace in bulk before scalar fallback on escapes or non-ASCII.

import builtins.array
import oct_base.num
import oct_heap.word
import oct_object.string
import oct_object.value
import runtime
import std.simd

// Low-level SIMD scanning, parser-local key intern cache, escaped string decoding, and direct integer/number parsing
// for `JSON.parse` (ECMA-262 25.5.2, ECMA-404). All scanners read directly from the immutable contiguous input copy
// `buf: []u8` in the parser's scratch sub-arena (zero 4 KB window refills, zero byte-by-byte `Peek()` calls).

/// Direct-mapped parser-local key cache capacity (256 entries * 20 bytes ~= 5 KiB, fits in L1 cache).
const KeyCacheSize: int = 256
const KeyCacheMask: u32 = 255

/// One cached JSON object property key mapped from a slice of `Parser.buf` to its pinned atom (01 T14).
struct KeyCacheEntry {
    hash: u32
    off: u32
    len: u32
    atom: u32
    is_index: bool
}

/// An interned JSON key and whether it is a PR1 array-index atom (`FlagArrayIndex`).
struct KeyInfo {
    atom: u32
    is_index: bool
}

/// Result of SIMD scanning a plain string body starting right after the opening `"`.
struct StringScan {
    end: int
    ascii: bool
    kind: u8
}

const ScanQuote: u8 = 0
const ScanEscape: u8 = 1
const ScanBad: u8 = 2

/// Result of decoding an escaped JSON string into a scratch `List[u8]`.
struct EscapedScan {
    end: int
    ascii: bool
    ok: bool
    oom: bool
}

/// Result of parsing a JSON number token directly from `buf`.
struct NumberScan {
    v: word.Value
    next_pos: int
    ok: bool
}

/// Fast non-cryptographic 32-bit hash for JSON object keys (zero loops for length >= 4; exact equality checked on hit).
HashKeyFast(b: []u8): u32 {
    n := b.Len()
    var h: u32 = 0x811C_9DC5 ^ Trunc[u32](Cast[u64](n))
    if n >= 4 {
        w0 := u32(b[0]) | (u32(b[1]) << 8) | (u32(b[2]) << 16) | (u32(b[3]) << 24)
        w1 := u32(b[n - 4]) | (u32(b[n - 3]) << 8) | (u32(b[n - 2]) << 16) | (u32(b[n - 1]) << 24)
        h = (h ^ w0) *% 0x0100_0193
        h = (h ^ w1) *% 0x0100_0193
        if n > 8 {
            mid := n >> 1
            wm := u32(b[mid - 2]) | (u32(b[mid - 1]) << 8) | (u32(b[mid]) << 16) | (u32(b[mid + 1]) << 24)
            h = (h ^ wm) *% 0x0100_0193
        }
        return h ^ (h >> 16)
    }
    for i in 0..n {
        h = (h ^ u32(b[i])) *% 0x0100_0193
    }
    return h ^ (h >> 16)
}

/// Fast inline byte equality for equal-length slices `a` and `b` (`a.Len() == b.Len()`), avoiding cross-package
/// `simd.Equal` calls under `--lto=off`: direct scalar loads for short keys (< 16 bytes) and 16-lane SIMD for longer keys.
BytesEqFast(a: []u8, b: []u8): bool {
    n := a.Len()
    if n <= 8 {
        if n >= 4 {
            if a[0] != b[0] || a[1] != b[1] || a[2] != b[2] || a[3] != b[3] {
                return false
            }
            return a[n - 4] == b[n - 4] && a[n - 3] == b[n - 3] && a[n - 2] == b[n - 2] && a[n - 1] == b[n - 1]
        }
        var i := 0
        for i < n {
            if a[i] != b[i] {
                return false
            }
            i += 1
        }
        return true
    }
    if n < 16 {
        va0 := simd.Vec[u8, 8].FromSlice(a, 0)
        vb0 := simd.Vec[u8, 8].FromSlice(b, 0)
        if !(va0 == vb0).All() {
            return false
        }
        va1 := simd.Vec[u8, 8].FromSlice(a, n - 8)
        vb1 := simd.Vec[u8, 8].FromSlice(b, n - 8)
        return (va1 == vb1).All()
    }
    var i := 0
    for i + 16 <= n {
        va := simd.Vec[u8, 16].FromSlice(a, i)
        vb := simd.Vec[u8, 16].FromSlice(b, i)
        if !(va == vb).All() {
            return false
        }
        i += 16
    }
    if i < n {
        va := simd.Vec[u8, 16].FromSlice(a, n - 16)
        vb := simd.Vec[u8, 16].FromSlice(b, n - 16)
        return (va == vb).All()
    }
    return true
}

/// Lock-free, non-allocating probe of the parser-local key cache for `buf[start..end]`.
LookupKeyCached(cache: []KeyCacheEntry, buf: []u8, start: int, end: int, hash: u32): ?KeyInfo {
    klen := end - start
    slot := Cast[int](hash & KeyCacheMask)
    e := cache[slot]
    if e.atom != 0 && e.hash == hash && Cast[int](e.len) == klen {
        off := Cast[int](e.off)
        if BytesEqFast(buf[off..off + klen], buf[start..end]) {
            return some(KeyInfo(atom: e.atom, is_index: e.is_index))
        }
    }
    return none
}

/// Interns `buf[start..end]` via the parser-local key cache, falling back to `env.s.InternBytes` only on miss.
InternKeyCached(env: mut runtime.Env, cache: mut []KeyCacheEntry, buf: []u8, start: int, end: int): ?KeyInfo {
    klen := end - start
    h := HashKeyFast(buf[start..end])
    if hit := LookupKeyCached(cache[..], buf, start, end, h) {
        return some(hit)
    }
    atom := env.s.InternBytes(env.atoms, buf[start..end]) else err {
        _ = array.StringFault(env, err)
        return none
    }
    is_idx := (env.s.Cells().Flags(atom) & string.FlagArrayIndex) != 0
    if Cast[u64](start) <= 0xFFFF_FFFF && Cast[u64](klen) <= 0xFFFF_FFFF {
        slot := Cast[int](h & KeyCacheMask)
        cache[slot] = KeyCacheEntry(
            hash: h,
            off: Trunc[u32](Cast[u64](start)),
            len: Trunc[u32](Cast[u64](klen)),
            atom: atom,
            is_index: is_idx,
        )
    }
    return some(KeyInfo(atom: atom, is_index: is_idx))
}

/// Skips JSON whitespace (`0x20`, `0x09`, `0x0A`, `0x0D`): 1-branch fast path for compact JSON, 16-lane SIMD for runs.
SkipWsFast(buf: []u8, pos0: int): int {
    n := buf.Len()
    var pos := pos0
    if pos < n && buf[pos] > 0x20 {
        return pos
    }
    for pos < n {
        c := buf[pos]
        if c != 0x20 && c != 0x09 && c != 0x0A && c != 0x0D {
            return pos
        }
        pos += 1
        if pos < n && buf[pos] > 0x20 {
            return pos
        }
        if pos - pos0 >= 4 && pos + 16 <= n {
            v20 := simd.Vec[u8, 16].Splat(0x20)
            v09 := simd.Vec[u8, 16].Splat(0x09)
            v0a := simd.Vec[u8, 16].Splat(0x0A)
            v0d := simd.Vec[u8, 16].Splat(0x0D)
            for pos + 16 <= n {
                v := simd.Vec[u8, 16].FromSlice(buf, pos)
                is_ws := (v == v20) | (v == v09) | (v == v0a) | (v == v0d)
                if hit := (!is_ws).FirstSet() {
                    return pos + hit
                }
                pos += 16
            }
        }
    }
    return pos
}

/// Scans a JSON string body starting at `start` using 16-lane `std.simd` vectors for `"`, `\`, `< 0x20` (and tracks
/// whether all scanned bytes are pure ASCII `< 0x80` when `!input_ascii`).
ScanPlainString(buf: []u8, start: int, input_ascii: bool): StringScan {
    n := buf.Len()
    var i := start
    var is_ascii := input_ascii
    if i + 16 <= n {
        vquot := simd.Vec[u8, 16].Splat(0x22)
        vbs := simd.Vec[u8, 16].Splat(0x5C)
        v20 := simd.Vec[u8, 16].Splat(0x20)
        if input_ascii {
            for i + 16 <= n {
                v := simd.Vec[u8, 16].FromSlice(buf, i)
                m := (v == vquot) | (v == vbs) | (v < v20)
                if hit := m.FirstSet() {
                    at := i + hit
                    c := buf[at]
                    k := if c == 0x22 { ScanQuote } else if c == 0x5C { ScanEscape } else { ScanBad }
                    return StringScan(end: at, ascii: true, kind: k)
                }
                i += 16
            }
        } else {
            is_ascii = true
            v80 := simd.Vec[u8, 16].Splat(0x80)
            for i + 16 <= n {
                v := simd.Vec[u8, 16].FromSlice(buf, i)
                m := (v == vquot) | (v == vbs) | (v < v20)
                if hit := m.FirstSet() {
                    if is_ascii && hit > 0 {
                        hi_bits := (v >= v80).Bits() & ((u64(1) << hit) -% 1)
                        if hi_bits != 0 {
                            is_ascii = false
                        }
                    }
                    at := i + hit
                    c := buf[at]
                    k := if c == 0x22 { ScanQuote } else if c == 0x5C { ScanEscape } else { ScanBad }
                    return StringScan(end: at, ascii: is_ascii, kind: k)
                }
                if is_ascii && (v >= v80).Any() {
                    is_ascii = false
                }
                i += 16
            }
        }
    } else if !input_ascii {
        is_ascii = true
    }
    for i < n {
        c := buf[i]
        if c == 0x22 {
            return StringScan(end: i, ascii: is_ascii, kind: ScanQuote)
        }
        if c == 0x5C {
            return StringScan(end: i, ascii: is_ascii, kind: ScanEscape)
        }
        if c < 0x20 {
            return StringScan(end: i, ascii: is_ascii, kind: ScanBad)
        }
        if c >= 0x80 {
            is_ascii = false
        }
        i += 1
    }
    return StringScan(end: n, ascii: is_ascii, kind: ScanBad)
}

/// Appends canonical WTF-8 bytes `chunk` to `out`, rejoining a trailing lone high surrogate in `out` with a leading
/// lone low surrogate in `chunk` (01 T5, e.g. `\ud800` followed by a literal lone low surrogate).
AppendWtf8Chunk(out: mut List[u8], chunk: []u8): OutOfMemory!void {
    if chunk.Len() == 0 {
        return
    }
    var rest := chunk
    n := out.Len()
    if n >= 3 && string.StartsWithLow(rest) {
        cur := out.Items()
        if string.EndsWithHigh(cur[n - 3..n]) {
            var four: [4]u8 = [0; 4]
            string.JoinPair(cur[n - 3..n], rest[0..3], mut four[0..4])
            out.Truncate(n - 3)
            try out.Extend(four[0..4])
            rest = rest[3..rest.Len()]
        }
    }
    if rest.Len() > 0 {
        try out.Extend(rest)
    }
}

/// Appends UTF-16 code unit `u` as canonical WTF-8 into `out`, rejoining a low surrogate with a preceding high one (T5).
AppendEscapedUnit(out: mut List[u8], u: u32): OutOfMemory!void {
    if u < 0x80 {
        try out.Push(Trunc[u8](u))
        return
    }
    if u < 0x800 {
        pair := [Trunc[u8](0xC0 | (u >> 6)), Trunc[u8](0x80 | (u & 0x3F))]
        try out.Extend(pair[0..2])
        return
    }
    if u >= 0xDC00 && u <= 0xDFFF {
        n := out.Len()
        if n >= 3 {
            cur := out.Items()
            if string.EndsWithHigh(cur[n - 3..n]) {
                lo := [u8(0xED), Trunc[u8](0x80 | ((u >> 6) & 0x3F)), Trunc[u8](0x80 | (u & 0x3F))]
                var four: [4]u8 = [0; 4]
                string.JoinPair(cur[n - 3..n], lo[0..3], mut four[0..4])
                out.Truncate(n - 3)
                try out.Extend(four[0..4])
                return
            }
        }
    }
    tri := [Trunc[u8](0xE0 | (u >> 12)), Trunc[u8](0x80 | ((u >> 6) & 0x3F)), Trunc[u8](0x80 | (u & 0x3F))]
    try out.Extend(tri[0..3])
}

/// Hexadecimal digit value of `c`, or none.
HexDigit(c: u8): ?u32 {
    if c >= 0x30 && c <= 0x39 {
        return some(u32(c - 0x30))
    }
    if c >= 0x61 && c <= 0x66 {
        return some(u32(c - 0x61) + 10)
    }
    if c >= 0x41 && c <= 0x46 {
        return some(u32(c - 0x41) + 10)
    }
    return none
}

/// Decodes a JSON string with escapes starting at `start` (first escape at `esc_at`) into reusable scratch `out`.
DecodeEscapedString(
    buf: []u8,
    start: int,
    esc_at: int,
    prefix_ascii: bool,
    input_ascii: bool,
    out: mut List[u8],
): EscapedScan {
    out.Clear()
    n := buf.Len()
    var ascii := prefix_ascii
    if esc_at > start {
        out.Extend(buf[start..esc_at]) else {
            return EscapedScan(end: esc_at, ascii: false, ok: false, oom: true)
        }
    }
    var i := esc_at
    for i < n {
        c := buf[i]
        if c == 0x5C {
            i += 1
            if i >= n {
                return EscapedScan(end: i, ascii: false, ok: false, oom: false)
            }
            ec := buf[i]
            i += 1
            var u: u32 = 0x10000
            if ec == 0x22 {
                u = 0x22
            } else if ec == 0x5C {
                u = 0x5C
            } else if ec == 0x2F {
                u = 0x2F
            } else if ec == 0x62 {
                u = 0x08
            } else if ec == 0x66 {
                u = 0x0C
            } else if ec == 0x6E {
                u = 0x0A
            } else if ec == 0x72 {
                u = 0x0D
            } else if ec == 0x74 {
                u = 0x09
            } else if ec == 0x75 {
                if i + 4 > n {
                    return EscapedScan(end: n, ascii: false, ok: false, oom: false)
                }
                d0 := HexDigit(buf[i]) else {
                    return EscapedScan(end: i, ascii: false, ok: false, oom: false)
                }
                d1 := HexDigit(buf[i + 1]) else {
                    return EscapedScan(end: i + 1, ascii: false, ok: false, oom: false)
                }
                d2 := HexDigit(buf[i + 2]) else {
                    return EscapedScan(end: i + 2, ascii: false, ok: false, oom: false)
                }
                d3 := HexDigit(buf[i + 3]) else {
                    return EscapedScan(end: i + 3, ascii: false, ok: false, oom: false)
                }
                u = (d0 << 12) | (d1 << 8) | (d2 << 4) | d3
                i += 4
            }
            if u > 0xFFFF {
                return EscapedScan(end: i - 1, ascii: false, ok: false, oom: false)
            }
            if u >= 0x80 {
                ascii = false
            }
            AppendEscapedUnit(out, u) else {
                return EscapedScan(end: i, ascii: false, ok: false, oom: true)
            }
            continue
        }
        if c == 0x22 {
            return EscapedScan(end: i + 1, ascii: ascii, ok: true, oom: false)
        }
        if c < 0x20 {
            return EscapedScan(end: i, ascii: false, ok: false, oom: false)
        }
        // Bulk-scan the next unescaped segment with SIMD.
        seg := ScanPlainString(buf, i, input_ascii)
        if !seg.ascii {
            ascii = false
        }
        if seg.end > i {
            AppendWtf8Chunk(out, buf[i..seg.end]) else {
                return EscapedScan(end: seg.end, ascii: false, ok: false, oom: true)
            }
        }
        if seg.kind == ScanQuote {
            return EscapedScan(end: seg.end + 1, ascii: ascii, ok: true, oom: false)
        }
        if seg.kind == ScanBad {
            return EscapedScan(end: seg.end, ascii: false, ok: false, oom: false)
        }
        i = seg.end
    }
    return EscapedScan(end: n, ascii: false, ok: false, oom: false)
}

/// Every integer with this many decimal digits and its power-of-ten scale fit exactly in binary64.
const ExactDecimalDigits: int = 15

/// ECMA-404 section 8, number. Accumulate short integers and fractions while scanning.
/// Exponents and longer significands go through StringToNumber with the entire original token.
ScanNumberFast(buf: []u8, pos0: int): NumberScan {
    n := buf.Len()
    var pos := pos0
    neg := pos < n && buf[pos] == 0x2D
    if neg {
        pos += 1
    }
    if pos >= n {
        return NumberScan(v: word.Undefined, next_pos: pos, ok: false)
    }
    first := buf[pos]
    if first < 0x30 || first > 0x39 {
        return NumberScan(v: word.Undefined, next_pos: pos, ok: false)
    }
    var acc := i64(first - 0x30)
    start := pos
    pos += 1
    if first == 0x30 {
        if pos < n && buf[pos] >= 0x30 && buf[pos] <= 0x39 {
            return NumberScan(v: word.Undefined, next_pos: pos, ok: false)
        }
        if pos >= n || (buf[pos] != 0x2E && buf[pos] != 0x65 && buf[pos] != 0x45) {
            v := if neg { word.Box(-0.0) } else { u64(word.TagInt32) << 48 }
            return NumberScan(v: v, next_pos: pos, ok: true)
        }
    } else {
        for pos < n {
            d := buf[pos]
            if d < 0x30 || d > 0x39 {
                break
            }
            // Wrapped accumulators are discarded for tokens longer than ExactDecimalDigits.
            acc = acc *% 10 +% i64(d - 0x30)
            pos += 1
        }
        if pos >= n || (buf[pos] != 0x2E && buf[pos] != 0x65 && buf[pos] != 0x45) {
            digits := pos - start
            if digits <= 9 {
                n32 := if neg { Trunc[i32](-acc) } else { Trunc[i32](acc) }
                v := (u64(word.TagInt32) << 48) | u64(Trunc[u32](n32))
                return NumberScan(v: v, next_pos: pos, ok: true)
            }
            if digits <= ExactDecimalDigits {
                v := value.FromNumber(Cast[f64](if neg { -acc } else { acc }))
                return NumberScan(v: v, next_pos: pos, ok: true)
            }
            t := str.From(buf[pos0..pos]) else { "" }
            return NumberScan(v: value.FromNumber(num.StringToNumber(t)), next_pos: pos, ok: true)
        }
    }
    // frac: `.` then one or more digits.
    if pos < n && buf[pos] == 0x2E {
        pos += 1
        before := pos
        var scale: i64 = 1
        for pos < n && buf[pos] >= 0x30 && buf[pos] <= 0x39 {
            acc = acc *% 10 +% i64(buf[pos] - 0x30)
            scale = scale *% 10
            pos += 1
        }
        if pos == before {
            return NumberScan(v: word.Undefined, next_pos: pos, ok: false)
        }
        // Exclude the decimal point from the digit count. Exact operands require just one rounding
        // operation, the division itself. Apply the sign afterwards to preserve negative zero.
        if pos - start - 1 <= ExactDecimalDigits && (pos == n || (buf[pos] != 0x65 && buf[pos] != 0x45)) {
            d := Cast[f64](acc) / Cast[f64](scale)
            v := value.FromNumber(if neg { -d } else { d })
            return NumberScan(v: v, next_pos: pos, ok: true)
        }
    }
    // exp: `e` or `E`, optional `+`/`-`, then one or more digits.
    if pos < n && (buf[pos] == 0x65 || buf[pos] == 0x45) {
        pos += 1
        if pos < n && (buf[pos] == 0x2B || buf[pos] == 0x2D) {
            pos += 1
        }
        before := pos
        for pos < n && buf[pos] >= 0x30 && buf[pos] <= 0x39 {
            pos += 1
        }
        if pos == before {
            return NumberScan(v: word.Undefined, next_pos: pos, ok: false)
        }
    }
    // All bytes in `buf[pos0..pos]` are ASCII digits, `-`, `+`, `.`, `e`, `E`, so always valid UTF-8 `str`.
    t := str.From(buf[pos0..pos]) else { "" }
    return NumberScan(v: value.FromNumber(num.StringToNumber(t)), next_pos: pos, ok: true)
}
