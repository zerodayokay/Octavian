// Why: JSON output must escape control bytes and preserve UTF-16 code units, including lone surrogates.
// What: JsonBuf, QuoteJSONString helpers and numeric output routines.
// How: Keep short responses inline, grow in scratch storage, and scan clean string runs with SIMD.

import builtins.array
import oct_base.num
import oct_heap.cage
import oct_heap.halo
import oct_heap.trusted
import oct_heap.word
import oct_object.string
import runtime
import std.math
import std.simd

// QuoteJSONString (ECMA-262 25.5.4.3) and arena-backed direct-slice JSON output buffer (`JsonBuf`): runs of bytes that
// need no escape are scanned with 16-lane `std.simd` vectors and bulk-copied directly into `JsonBuf.buf` (zero
// cross-package `List[u8]` call overhead), converting once at the end via `NewFlatTrustedAscii` / `NewFlatTrustedWtf8`.
// Flat ASCII strings <= 8 bytes are read via one 32-byte `CellReader` + single 64-bit load (`r.Value(24)`). Ropes are
// walked leaf by leaf in place without flattening, rejoining any surrogate pair split across leaf boundaries.

/// Lowercase hexadecimal digits (UnicodeEscape step 3: lowercase).
const Hex: str = "0123456789abcdef"

/// Two-digit decimal lookup table for fast base-10 integer formatting (100 pairs = 200 bytes).
const DigitPairs: str = "00010203040506070809101112131415161718192021222324252627282930313233343536373839404142434445464748495051525354555657585960616263646566676869707172737475767778798081828384858687888990919293949596979899"

/// 64-bit SWAR masks for one-word JSON escape detection over pure ASCII strings (`<= 8` bytes).
const SwarLo8: u64 = 0x0101_0101_0101_0101
const SwarHi8: u64 = 0x8080_8080_8080_8080
const SwarSp8: u64 = 0x2020_2020_2020_2020
const SwarQt8: u64 = 0x2222_2222_2222_2222
const SwarBs8: u64 = 0x5C5C_5C5C_5C5C_5C5C
const SwarAt8: u64 = 0x4040_4040_4040_4040

/// Small responses fit in this caller-owned buffer without allocating any output bytes in scratch.
const InlineOutputBytes: int = 512

/// Growable byte buffer with direct mutable slice access. Growth uses the arena even if the initial slice is inline.
view struct JsonBuf {
    buf: mut []u8
    len: int
    a: &Arena
    ascii: bool
    grew: bool
}

/// Use the caller's buffer for small values and as the fallback if the larger size estimate cannot be reserved.
NewOutputBuf(a: &Arena, inline_buf: mut []u8, estimate: int): JsonBuf from a, inline_buf {
    if estimate > inline_buf.Len() {
        return NewJsonBuf(a, estimate) else {
            JsonBuf(buf: inline_buf, len: 0, a: a, ascii: true, grew: false)
        }
    }
    return JsonBuf(buf: inline_buf, len: 0, a: a, ascii: true, grew: false)
}

/// Wraps a caller-provided mutable byte slice as a `JsonBuf` without allocating in `a` unless growth is needed.
NewSliceBuf(a: &Arena, slice: mut []u8): JsonBuf from a, slice {
    return JsonBuf(buf: slice, len: 0, a: a, ascii: true, grew: false)
}

/// Creates a new `JsonBuf` backed by arena `a` with initial capacity `init_cap`.
NewJsonBuf(a: &Arena, init_cap: int): OutOfMemory!JsonBuf from a {
    b := try a.Slice[u8](init_cap)
    return JsonBuf(buf: b, len: 0, a: a, ascii: true, grew: false)
}

/// Current byte length.
JsonBuf.Len(&self): int {
    return self.len
}

/// Current written bytes as a shared slice.
JsonBuf.Slice(&self): []u8 from self {
    return self.buf[0..self.len]
}

/// Resets length to 0 while keeping backing capacity.
JsonBuf.Clear(mut self) {
    self.len = 0
}

/// Truncates length to `n` (`0 <= n <= self.len`).
JsonBuf.Truncate(mut self, n: int) {
    if n >= 0 && n < self.len {
        self.len = n
    }
}

/// Grows `self.buf` to hold at least `self.len + need` bytes.
JsonBuf.Grow(mut self, need: int): OutOfMemory!void {
    cur := self.buf.Len()
    if need > 0x7FFF_FFFF - self.len {
        fail OutOfMemory
    }
    want := self.len + need
    var next := if cur < 256 { 256 } else { cur * 2 }
    if next < want {
        next = want
    }
    nb := try self.a.Slice[u8](next)
    if self.len > 0 {
        (mut nb[0..self.len]).CopyFrom(self.buf[0..self.len])
    }
    self.buf = nb
    self.grew = true
}

/// Ensures at least `need` free bytes remain at the end of `self.buf`.
JsonBuf.Ensure(mut self, need: int): OutOfMemory!void {
    if need > self.buf.Len() - self.len {
        try self.Grow(need)
    }
}

/// Appends one ASCII byte.
JsonBuf.PushByte(mut self, b: u8): OutOfMemory!void {
    if self.len == self.buf.Len() {
        try self.Grow(1)
    }
    self.buf[self.len] = b
    self.len += 1
}

/// Appends raw ASCII bytes `bs` directly into `self.buf`.
JsonBuf.AppendAsciiBytes(mut self, bs: []u8): OutOfMemory!void {
    k := bs.Len()
    if k == 0 {
        return
    }
    if k > self.buf.Len() - self.len {
        try self.Grow(k)
    }
    (mut self.buf[self.len..self.len + k]).CopyFrom(bs)
    self.len += k
}

/// Appends ASCII string literal `s`.
JsonBuf.AppendAscii(mut self, s: str): OutOfMemory!void {
    try self.AppendAsciiBytes(s.AsBytes())
}

/// Appends `"true"` in 4 direct byte stores; caller must ensure >= 4 free bytes.
JsonBuf.AppendTrueUnchecked(mut self) {
    p := self.len
    self.buf[p] = 0x74
    self.buf[p + 1] = 0x72
    self.buf[p + 2] = 0x75
    self.buf[p + 3] = 0x65
    self.len = p + 4
}

/// Appends `"true"` in 4 direct byte stores.
JsonBuf.AppendTrue(mut self): OutOfMemory!void {
    if 4 > self.buf.Len() - self.len {
        try self.Grow(4)
    }
    self.AppendTrueUnchecked()
}

/// Appends `"false"` in 5 direct byte stores; caller must ensure >= 5 free bytes.
JsonBuf.AppendFalseUnchecked(mut self) {
    p := self.len
    self.buf[p] = 0x66
    self.buf[p + 1] = 0x61
    self.buf[p + 2] = 0x6C
    self.buf[p + 3] = 0x73
    self.buf[p + 4] = 0x65
    self.len = p + 5
}

/// Appends `"false"` in 5 direct byte stores.
JsonBuf.AppendFalse(mut self): OutOfMemory!void {
    if 5 > self.buf.Len() - self.len {
        try self.Grow(5)
    }
    self.AppendFalseUnchecked()
}

/// Appends `"null"` in 4 direct byte stores; caller must ensure >= 4 free bytes.
JsonBuf.AppendNullUnchecked(mut self) {
    p := self.len
    self.buf[p] = 0x6E
    self.buf[p + 1] = 0x75
    self.buf[p + 2] = 0x6C
    self.buf[p + 3] = 0x6C
    self.len = p + 4
}

/// Appends `"null"` in 4 direct byte stores.
JsonBuf.AppendNull(mut self): OutOfMemory!void {
    if 4 > self.buf.Len() - self.len {
        try self.Grow(4)
    }
    self.AppendNullUnchecked()
}

/// Appends canonical WTF-8 bytes `bs`, rejoining a lone high surrogate at the end of `self` with a lone low surrogate
/// at the start of `bs` (01 T5, e.g. repeated non-ASCII `space` gaps in `JSON.stringify`).
JsonBuf.AppendWtf8(mut self, bs: []u8): OutOfMemory!void {
    if bs.Len() == 0 {
        return
    }
    var rest := bs
    n := self.len
    if !self.ascii && n >= 3 && string.StartsWithLow(rest) {
        if string.EndsWithHigh(self.buf[n - 3..n]) {
            var four: [4]u8 = [0; 4]
            string.JoinPair(self.buf[n - 3..n], rest[0..3], mut four[0..4])
            self.len = n - 3
            try self.AppendAsciiBytes(four[0..4])
            rest = rest[3..rest.Len()]
        }
    }
    if rest.Len() > 0 {
        try self.AppendAsciiBytes(rest)
    }
}

/// Appends the raw bytes of JS string `idx` (used for `JSON.rawJSON` and `space` gap indentation) without flattening.
JsonBuf.AppendRawString(mut self, cl: string.Cells, idx: u32): OutOfMemory!void {
    s := cl.Resolve(idx)
    if (cl.Flags(s.idx) & string.FlagAscii) == 0 {
        self.ascii = false
    }
    if span := cl.SpanIn(s) {
        if raw := cl.SpanBytes(span) {
            try self.AppendWtf8(raw)
        }
        return
    }
    var leaves := string.NewLeaves(s.idx)
    for {
        span := leaves.Next(cl) else {
            break
        }
        if raw := cl.SpanBytes(span) {
            try self.AppendWtf8(raw)
        }
    }
}

/// Appends unsigned decimal `x0` directly into `self.buf` using a 2-digit table (zero stack buffer zeroing).
const MaxU32DecimalBytes: int = 10
const MaxI32DecimalBytes: int = 11

/// Appends unsigned 32-bit integer `x0`; caller must ensure >= 10 free bytes.
JsonBuf.AppendU32Unchecked(mut self, x0: u32) {
    p := self.len
    if x0 < 10 {
        self.buf[p] = 0x30 + Trunc[u8](x0)
        self.len = p + 1
        return
    }
    pairs := DigitPairs.AsBytes()
    if x0 < 100 {
        r := Cast[int](x0) * 2
        self.buf[p] = pairs[r]
        self.buf[p + 1] = pairs[r + 1]
        self.len = p + 2
        return
    }
    if x0 < 10000 {
        if x0 < 1000 {
            q := x0 / 100
            r := Cast[int](x0 -% q *% 100) * 2
            self.buf[p] = 0x30 + Trunc[u8](q)
            self.buf[p + 1] = pairs[r]
            self.buf[p + 2] = pairs[r + 1]
            self.len = p + 3
            return
        }
        q := x0 / 100
        r1 := Cast[int](q) * 2
        r0 := Cast[int](x0 -% q *% 100) * 2
        self.buf[p] = pairs[r1]
        self.buf[p + 1] = pairs[r1 + 1]
        self.buf[p + 2] = pairs[r0]
        self.buf[p + 3] = pairs[r0 + 1]
        self.len = p + 4
        return
    }
    if x0 < 100000 {
        // Common 5-digit range (10000..99999): 2 divisions, 5 direct stores!
        hi := x0 / 10000
        rem := x0 -% hi *% 10000
        q := rem / 100
        r1 := Cast[int](q) * 2
        r0 := Cast[int](rem -% q *% 100) * 2
        self.buf[p] = 0x30 + Trunc[u8](hi)
        self.buf[p + 1] = pairs[r1]
        self.buf[p + 2] = pairs[r1 + 1]
        self.buf[p + 3] = pairs[r0]
        self.buf[p + 4] = pairs[r0 + 1]
        self.len = p + 5
        return
    }
    n := num.DecimalLen32(x0)
    num.WriteDecimalDigits(mut self.buf[p..p + n], n, u64(x0))
    self.len = p + n
}

JsonBuf.AppendU32(mut self, x0: u32): OutOfMemory!void {
    if MaxU32DecimalBytes > self.buf.Len() - self.len {
        try self.Grow(MaxU32DecimalBytes)
    }
    self.AppendU32Unchecked(x0)
}

/// Appends signed 32-bit integer `n`; caller must ensure >= 11 free bytes.
JsonBuf.AppendInt32Unchecked(mut self, n: i32) {
    if n >= 0 {
        self.AppendU32Unchecked(Cast[u32](n))
        return
    }
    self.buf[self.len] = 0x2D
    self.len += 1
    self.AppendU32Unchecked(Cast[u32](0 - i64(n)))
}

/// Appends signed 32-bit integer `n` directly into `self.buf` (100% identical to ECMA-262 `Number::toString`).
JsonBuf.AppendInt32(mut self, n: i32): OutOfMemory!void {
    if MaxI32DecimalBytes > self.buf.Len() - self.len {
        try self.Grow(MaxI32DecimalBytes)
    }
    self.AppendInt32Unchecked(n)
}

/// Appends IEEE-754 double `n` per SerializeJSONProperty step 9 (`NaN` and infinities serialize as `"null"`).
JsonBuf.AppendDouble(mut self, n: f64): OutOfMemory!void {
    if math.IsNan(n) || math.IsInf(n) {
        try self.AppendNull()
        return
    }
    if num.NumberStringCap > self.buf.Len() - self.len {
        try self.Grow(num.NumberStringCap)
    }
    wrote := num.NumberToStringSlice(mut self.buf[self.len..self.len + num.NumberStringCap], n)
    self.len += wrote
}

/// Materializes the accumulated JSON output as one flat JS string via `NewFlatTrustedAscii` / `NewFlatTrustedWtf8`.
JsonBuf.Finish(&self, env: mut runtime.Env): word.Value {
    if self.len == 0 {
        return word.EncodeStringUnchecked(env.names.empty)
    }
    bs := self.buf[0..self.len]
    res := if self.ascii {
        s := env.s.NewFlatTrustedAscii(bs) else err {
            return array.StringFault(env, err)
        }
        word.EncodeStringUnchecked(s)
    } else {
        s := env.s.NewFlatTrustedWtf8(bs) else err {
            return array.StringFault(env, err)
        }
        word.EncodeStringUnchecked(s)
    }
    // Large flat string (> MediumMaxBytes): wake JIT/Ray safepoint polls when an old/large GC cycle is due or running.
    if Cast[u64](self.len) > halo.MediumMaxBytes -% string.OffData && env.s.nursery.Attached() && !halo.Flagged(&*env.s.agent_cx) {
        if env.cycle.Phase() != halo.PhaseIdle || env.cycle.DueWithLarge(&*env.s.old, some(&*env.s.large), env.s.agent_cx.stress) {
            env.s.agent_cx.collect_due = 1
        }
    }
    return res
}

/// The quoting state across rope leaves: a lone high surrogate that ended the last leaf, held back in case the next
/// leaf starts with its low half.
struct Quoter {
    carry: [3]u8
    has_carry: bool
}

// ECMA-262 25.5.4.4 UnicodeEscape (sec-unicodeescape)
/// Writes `\u` and the four lowercase hex digits of code unit `c` into `buf`.
AppendUnicodeEscape(buf: mut JsonBuf, c: u32): OutOfMemory!void {
    // 1. Let n be the numeric value of C. 2. Assert: n <= 0xFFFF. 3. Let hex be the String representation of n,
    // formatted as a lowercase hexadecimal number. 4. Return "\u" and hex padded to four digits with "0".
    if 6 > buf.buf.Len() - buf.len {
        try buf.Grow(6)
    }
    digits := Hex.AsBytes()
    p := buf.len
    buf.buf[p] = 0x5C
    buf.buf[p + 1] = 0x75
    buf.buf[p + 2] = digits[Cast[int]((c >> 12) & 15)]
    buf.buf[p + 3] = digits[Cast[int]((c >> 8) & 15)]
    buf.buf[p + 4] = digits[Cast[int]((c >> 4) & 15)]
    buf.buf[p + 5] = digits[Cast[int](c & 15)]
    buf.len = p + 6
}

/// The surrogate code unit of a three-byte surrogate sequence.
Surrogate(b0: u8, b1: u8, b2: u8): u32 {
    _ = b0
    return 0xD000 | ((u32(b1) & 0x3F) << 6) | (u32(b2) & 0x3F)
}

/// The escape of byte `c` below 0x20 or `"` or `\` (25.5.4.3 step 2.a's table), or none for the `\u00XX` form.
ShortEscape(c: u8): ?u8 {
    return match c {
        0x08 { some(u8(0x62)) }
        0x09 { some(u8(0x74)) }
        0x0A { some(u8(0x6E)) }
        0x0C { some(u8(0x66)) }
        0x0D { some(u8(0x72)) }
        0x22 { some(u8(0x22)) }
        0x5C { some(u8(0x5C)) }
        _ { none }
    }
}

/// Writes the JSON escape of ASCII byte `c` (`c < 0x20 || c == '"' || c == '\\'`).
AppendAsciiEscape(buf: mut JsonBuf, c: u8): OutOfMemory!void {
    if s := ShortEscape(c) {
        if 2 > buf.buf.Len() - buf.len {
            try buf.Grow(2)
        }
        p := buf.len
        buf.buf[p] = 0x5C
        buf.buf[p + 1] = s
        buf.len = p + 2
        return
    }
    try AppendUnicodeEscape(buf, u32(c))
}

/// Scans `raw[from..]` with 32/16-lane `std.simd` vectors and 64-bit SWAR for the first byte needing a JSON escape (`< 0x20`, `"`, `\`).
/// Returns `raw.Len` when no escape is needed. Valid for both ASCII and valid-UTF-8 strings (no lone surrogates).
ScanAsciiClean(raw: []u8, from: int): int {
    n := raw.Len()
    var i := from
    if i + 32 <= n {
        v32_20 := simd.Vec[u8, 32].Splat(0x20)
        v32_q := simd.Vec[u8, 32].Splat(0x22)
        v32_b := simd.Vec[u8, 32].Splat(0x5C)
        for i + 32 <= n {
            v := simd.Vec[u8, 32].FromSlice(raw, i)
            m := (v < v32_20) | (v == v32_q) | (v == v32_b)
            if hit := m.FirstSet() {
                return i + hit
            }
            i += 32
        }
    }
    if i + 16 <= n {
        v20 := simd.Vec[u8, 16].Splat(0x20)
        vquot := simd.Vec[u8, 16].Splat(0x22)
        vbs := simd.Vec[u8, 16].Splat(0x5C)
        for i + 16 <= n {
            v := simd.Vec[u8, 16].FromSlice(raw, i)
            m := (v < v20) | (v == vquot) | (v == vbs)
            if hit := m.FirstSet() {
                return i + hit
            }
            i += 16
        }
    }
    if i + 8 <= n {
        w := u64(raw[i]) |
            (u64(raw[i + 1]) << 8) |
            (u64(raw[i + 2]) << 16) |
            (u64(raw[i + 3]) << 24) |
            (u64(raw[i + 4]) << 32) |
            (u64(raw[i + 5]) << 40) |
            (u64(raw[i + 6]) << 48) |
            (u64(raw[i + 7]) << 56)
        xq := w ^ SwarQt8
        xb := w ^ SwarBs8
        if (((w -% SwarSp8) | ((xq -% SwarLo8) & ~xq) | ((xb -% SwarLo8) & ~xb)) & SwarHi8) == 0 {
            i += 8
        }
    }
    for i < n {
        c := raw[i]
        if c < 0x20 || c == 0x22 || c == 0x5C {
            return i
        }
        i += 1
    }
    return n
}

/// Scans canonical WTF-8 `raw[from..]` with 16-lane `std.simd` vectors for the first `< 0x20`, `"`, `\`, or `0xED`
/// (the only lead byte that can introduce a lone surrogate `ED A0..BF xx`).
ScanWtf8Clean(raw: []u8, from: int): int {
    n := raw.Len()
    var i := from
    if i + 16 <= n {
        v20 := simd.Vec[u8, 16].Splat(0x20)
        vquot := simd.Vec[u8, 16].Splat(0x22)
        vbs := simd.Vec[u8, 16].Splat(0x5C)
        ved := simd.Vec[u8, 16].Splat(0xED)
        for i + 16 <= n {
            v := simd.Vec[u8, 16].FromSlice(raw, i)
            m := (v < v20) | (v == vquot) | (v == vbs) | (v == ved)
            if hit := m.FirstSet() {
                return i + hit
            }
            i += 16
        }
    }
    for i < n {
        c := raw[i]
        if c < 0x20 || c == 0x22 || c == 0x5C || c == 0xED {
            return i
        }
        i += 1
    }
    return n
}

// ECMA-262 25.5.4.3 QuoteJSONString (sec-quotejsonstring), step 2 over ASCII or valid-UTF-8 bytes
/// Writes `raw` with JSON escapes into `buf`, bulk-copying clean runs scanned with SIMD.
QuoteAsciiRun(buf: mut JsonBuf, raw: []u8): OutOfMemory!void {
    n := raw.Len()
    first := ScanAsciiClean(raw, 0)
    if first == n {
        try buf.AppendAsciiBytes(raw)
        return
    }
    var run := 0
    var i := first
    for {
        if i > run {
            try buf.AppendAsciiBytes(raw[run..i])
        }
        try AppendAsciiEscape(buf, raw[i])
        i += 1
        run = i
        if i >= n {
            break
        }
        next := ScanAsciiClean(raw, i)
        if next == n {
            try buf.AppendAsciiBytes(raw[run..n])
            break
        }
        i = next
    }
}

// ECMA-262 25.5.4.3 QuoteJSONString (sec-quotejsonstring), step 2 over canonical WTF-8 bytes (may contain lone surrogates)
/// Writes canonical WTF-8 `raw` with JSON escapes (including `\udXXX` for lone surrogates) into `buf`.
QuoteWtf8Run(buf: mut JsonBuf, raw: []u8): OutOfMemory!void {
    n := raw.Len()
    var run := 0
    var i := 0
    for i < n {
        hit := ScanWtf8Clean(raw, i)
        if hit == n {
            if run < n {
                try buf.AppendAsciiBytes(raw[run..n])
            }
            return
        }
        c := raw[hit]
        if c == 0xED {
            if hit + 2 < n && raw[hit + 1] >= 0xA0 {
                if hit > run {
                    try buf.AppendAsciiBytes(raw[run..hit])
                }
                try AppendUnicodeEscape(buf, Surrogate(c, raw[hit + 1], raw[hit + 2]))
                i = hit + 3
                run = i
            } else {
                // Non-surrogate U+D000..U+D7FF (ED 80..9F xx): keep inside the bulk run.
                i = hit + 3
            }
            continue
        }
        if hit > run {
            try buf.AppendAsciiBytes(raw[run..hit])
        }
        try AppendAsciiEscape(buf, c)
        i = hit + 1
        run = i
    }
    if run < n {
        try buf.AppendAsciiBytes(raw[run..n])
    }
}

/// Quotes one rope leaf `p` (whole byte sequences), carrying any trailing lone high surrogate in `self`.
Quoter.Piece(mut self, buf: mut JsonBuf, p: []u8): OutOfMemory!void {
    var start := 0
    var end := p.Len()
    if self.has_carry {
        self.has_carry = false
        if string.StartsWithLow(p) {
            var four: [4]u8 = [0; 4]
            string.JoinPair(self.carry[0..3], p[0..3], mut four[0..4])
            try buf.AppendAsciiBytes(four[0..4])
            start = 3
        } else {
            try AppendUnicodeEscape(buf, Surrogate(self.carry[0], self.carry[1], self.carry[2]))
        }
    }
    if end - start >= 3 && string.EndsWithHigh(p[start..end]) {
        self.carry = [p[end - 3], p[end - 2], p[end - 1]]
        self.has_carry = true
        end -= 3
    }
    if start < end {
        try QuoteWtf8Run(buf, p[start..end])
    }
}

// ECMA-262 25.5.4.3 QuoteJSONString (sec-quotejsonstring)
const MaxQuoteThinHops: int = 3
const QuoteSwar1WordBuf: int = 10
const QuoteSwar2WordBuf: int = 18

/// Fast-path quoting of JS string cell `idx`: handles `FormFlat` (including via up to 2 `FormThin` links) ASCII
/// strings <= 16 bytes with SWAR + direct word stores, and `FormFlat` ASCII or valid-UTF-8 strings with `r.Resize`
/// + `ReaderBytes` (one HV4 check total) + SIMD scan; falls back to full `QuoteString` for slices/ropes/WTF-8.
QuoteStringFast(buf: mut JsonBuf, c: &cage.Cage, bt: &trusted.BlockTable, idx: u32): OutOfMemory!void {
    try QuoteStringFastWithRoom(buf, c, bt, idx, 0)
}

QuoteStringFastWithRoom(buf: mut JsonBuf, c: &cage.Cage, bt: &trusted.BlockTable, idx: u32, known_room: int): OutOfMemory!void {
    var cur := idx
    for _ in 0..MaxQuoteThinHops {
        r := bt.ReadCell(c, cur, string.FixedCellBytes) else {
            break
        }
        form := r.U32(0)
        if form == string.FormThin {
            cur = r.U32(string.OffRef)
            continue
        }
        flags := r.U8(4)
        is_ascii := (flags & string.FlagAscii) != 0
        if form == string.FormFlat && (is_ascii || (flags & string.FlagUtf8) != 0) {
            blen := r.U32(string.OffByteLen)
            if blen == 0 {
                if known_room < 2 && 2 > buf.buf.Len() - buf.len {
                    try buf.Grow(2)
                }
                p := buf.len
                buf.buf[p] = 0x22
                buf.buf[p + 1] = 0x22
                buf.len = p + 2
                return
            }
            if !is_ascii {
                buf.ascii = false
            }
            if is_ascii && blen <= 16 {
                if blen <= 8 {
                    w := r.Value(string.OffData)
                    // Pad unused upper bytes `blen..7` with 0x40 ('@') so zero-tail padding never false-triggers `< 0x20`.
                    wc := if blen < 8 {
                        mask := (u64(1) << (u64(blen) << 3)) -% 1
                        (w & mask) | (SwarAt8 & ~mask)
                    } else {
                        w
                    }
                    xq := wc ^ SwarQt8
                    xb := wc ^ SwarBs8
                    // 4-op 64-bit SWAR check: detects any byte `< 0x20`, `"` (0x22), or `\` (0x5C) in one word.
                    dirty := ((wc -% SwarSp8) | ((xq -% SwarLo8) & ~xq) | ((xb -% SwarLo8) & ~xb)) & SwarHi8
                    if dirty == 0 {
                        if known_room < QuoteSwar1WordBuf && QuoteSwar1WordBuf > buf.buf.Len() - buf.len {
                            try buf.Grow(QuoteSwar1WordBuf)
                        }
                        start := buf.len
                        buf.buf[start] = 0x22
                        buf.buf[start + 1] = Trunc[u8](w)
                        buf.buf[start + 2] = Trunc[u8](w >> 8)
                        buf.buf[start + 3] = Trunc[u8](w >> 16)
                        buf.buf[start + 4] = Trunc[u8](w >> 24)
                        buf.buf[start + 5] = Trunc[u8](w >> 32)
                        buf.buf[start + 6] = Trunc[u8](w >> 40)
                        buf.buf[start + 7] = Trunc[u8](w >> 48)
                        buf.buf[start + 8] = Trunc[u8](w >> 56)
                        buf.buf[start + 1 + Cast[int](blen)] = 0x22
                        buf.len = start + 2 + Cast[int](blen)
                        return
                    }
                } else if rs16 := r.Resize(string.FlatCellSize(u64(blen))) {
                    w0 := u64(rs16.U32(string.OffData)) | (u64(rs16.U32(string.OffData +% 4)) << 32)
                    w1 := u64(rs16.U32(string.OffData +% 8)) | (u64(rs16.U32(string.OffData +% 12)) << 32)
                    rem := blen -% 8
                    wc1 := if rem < 8 {
                        mask := (u64(1) << (u64(rem) << 3)) -% 1
                        (w1 & mask) | (SwarAt8 & ~mask)
                    } else {
                        w1
                    }
                    xq0 := w0 ^ SwarQt8
                    xb0 := w0 ^ SwarBs8
                    xq1 := wc1 ^ SwarQt8
                    xb1 := wc1 ^ SwarBs8
                    dirty := (((w0 -% SwarSp8) | ((xq0 -% SwarLo8) & ~xq0) | ((xb0 -% SwarLo8) & ~xb0))
                        | ((wc1 -% SwarSp8) | ((xq1 -% SwarLo8) & ~xq1) | ((xb1 -% SwarLo8) & ~xb1))) & SwarHi8
                    if dirty == 0 {
                        if known_room < QuoteSwar2WordBuf && QuoteSwar2WordBuf > buf.buf.Len() - buf.len {
                            try buf.Grow(QuoteSwar2WordBuf)
                        }
                        start := buf.len
                        buf.buf[start] = 0x22
                        buf.buf[start + 1] = Trunc[u8](w0)
                        buf.buf[start + 2] = Trunc[u8](w0 >> 8)
                        buf.buf[start + 3] = Trunc[u8](w0 >> 16)
                        buf.buf[start + 4] = Trunc[u8](w0 >> 24)
                        buf.buf[start + 5] = Trunc[u8](w0 >> 32)
                        buf.buf[start + 6] = Trunc[u8](w0 >> 40)
                        buf.buf[start + 7] = Trunc[u8](w0 >> 48)
                        buf.buf[start + 8] = Trunc[u8](w0 >> 56)
                        buf.buf[start + 9] = Trunc[u8](w1)
                        buf.buf[start + 10] = Trunc[u8](w1 >> 8)
                        buf.buf[start + 11] = Trunc[u8](w1 >> 16)
                        buf.buf[start + 12] = Trunc[u8](w1 >> 24)
                        buf.buf[start + 13] = Trunc[u8](w1 >> 32)
                        buf.buf[start + 14] = Trunc[u8](w1 >> 40)
                        buf.buf[start + 15] = Trunc[u8](w1 >> 48)
                        buf.buf[start + 16] = Trunc[u8](w1 >> 56)
                        buf.buf[start + 1 + Cast[int](blen)] = 0x22
                        buf.len = start + 2 + Cast[int](blen)
                        return
                    }
                }
            }
            n := u64(blen)
            sz := string.FlatCellSize(n)
            if rs := r.Resize(sz) {
                if raw := bt.ReaderBytes(&rs, string.OffData, n) {
                    first := ScanAsciiClean(raw, 0)
                    if first == raw.Len() {
                        need := raw.Len() + 2
                        if need > known_room && need > buf.buf.Len() - buf.len {
                            try buf.Grow(need)
                        }
                        p := buf.len
                        buf.buf[p] = 0x22
                        (mut buf.buf[p + 1..p + 1 + raw.Len()]).CopyFrom(raw)
                        buf.buf[p + 1 + raw.Len()] = 0x22
                        buf.len = p + need
                        return
                    }
                    try buf.PushByte(0x22)
                    try QuoteAsciiRun(buf, raw)
                    try buf.PushByte(0x22)
                    return
                }
            }
        }
        break
    }
    try QuoteString(buf, string.Cells(c: c, bt: bt), cur)
}

// ECMA-262 25.5.4.3 QuoteJSONString (sec-quotejsonstring)
/// Quotes JS string cell `idx` directly from cage memory into `buf` without flattening or allocating on the GC heap.
QuoteString(buf: mut JsonBuf, cl: string.Cells, idx: u32): OutOfMemory!void {
    // 1. Let product be the String value consisting solely of the code unit 0x0022 (QUOTATION MARK).
    try buf.PushByte(0x22)
    s := cl.Resolve(idx)
    if span := cl.SpanIn(s) {
        if raw := cl.SpanBytes(span) {
            flags := cl.Flags(s.idx)
            if (flags & string.FlagAscii) != 0 {
                try QuoteAsciiRun(buf, raw)
            } else if (flags & string.FlagUtf8) != 0 {
                buf.ascii = false
                try QuoteAsciiRun(buf, raw)
            } else {
                buf.ascii = false
                try QuoteWtf8Run(buf, raw)
            }
        }
        // 3. Set product to the string-concatenation of product and the code unit 0x0022.
        try buf.PushByte(0x22)
        return
    }
    // Rope string: walk leaves directly in place with lone-surrogate carry across leaf boundaries.
    if (cl.Flags(s.idx) & string.FlagAscii) == 0 {
        buf.ascii = false
    }
    var q := Quoter(carry: [0; 3], has_carry: false)
    var leaves := string.NewLeaves(s.idx)
    for {
        span := leaves.Next(cl) else {
            break
        }
        if raw := cl.SpanBytes(span) {
            try q.Piece(buf, raw)
        }
    }
    if q.has_carry {
        try AppendUnicodeEscape(buf, Surrogate(q.carry[0], q.carry[1], q.carry[2]))
    }
    try buf.PushByte(0x22)
}

/// Writes an object member key string `idx` quoted and followed by `":"` (or `": "` when `has_gap`).
QuoteKeyColon(buf: mut JsonBuf, cl: string.Cells, idx: u32, has_gap: bool): OutOfMemory!void {
    try QuoteStringFast(buf, cl.c, cl.bt, idx)
    if has_gap {
        if 2 > buf.buf.Len() - buf.len {
            try buf.Grow(2)
        }
        p := buf.len
        buf.buf[p] = 0x3A
        buf.buf[p + 1] = 0x20
        buf.len = p + 2
        return
    }
    try buf.PushByte(0x3A)
}

/// Writes an array-index object member key `k` as `"<k>":` (or `"<k>": ` when `has_gap`) without interning an atom.
QuoteIndexKeyColon(buf: mut JsonBuf, k: u32, has_gap: bool): OutOfMemory!void {
    try buf.PushByte(0x22)
    try buf.AppendU32(k)
    if has_gap {
        try buf.AppendAscii("\": ")
        return
    }
    if 2 > buf.buf.Len() - buf.len {
        try buf.Grow(2)
    }
    p := buf.len
    buf.buf[p] = 0x22
    buf.buf[p + 1] = 0x3A
    buf.len = p + 2
}
