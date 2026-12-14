// Why: Manages immutable WTF-8 source text records, UTF-16 conversion, 4 GiB length validation, and `O(log L)` UTF-16 line/column resolution.
// What: `MaxSourceBytes`, `ValidateSourceLen`, `DecodeWtf8At`, `DisplaySourceName`, `LineTerminatorLenAt`, `Utf16ColLen`, `Utf16ToWtf8`, `LineCol`, `LineEntry`, `LineTableBuilder`, `LineTable`, and `Source`.
// How: Strips the UTF-8 BOM of a file, tracks non-ASCII lines during lexing so ASCII lines compute columns in `O(1)` while non-ASCII lines count UTF-16 code units, and binary-searches `LineTable`.

import std.simd

/// Maximum source byte length addressable by `u32` offsets (< 4 GiB).
export const MaxSourceBytes: u64 = 0xFFFF_FFFF

/// Validates that `byte_len` fits within the 4 GiB source limit (`0xFFFF_FFFF` bytes).
/// Rejects sources >= 4 GiB with `SourceTooLarge` (mapped to RangeError, never panics per G1).
export ValidateSourceLen(byte_len: u64): SourceTooLarge!u32 {
    if byte_len > MaxSourceBytes {
        fail SourceTooLarge
    }
    return Trunc[u32](byte_len)
}

/// Decodes one WTF-8 scalar starting at `b[i]`, returning `(cp, byte_len, is_valid_utf8)`.
/// Handles lone surrogates (`0xD800..0xDFFF`) as 3-byte WTF-8 and never panics on malformed bytes (G1).
export DecodeWtf8At(b: []u8, i: int): (cp: u32, n: int, valid_utf8: bool) {
    len := b.Len()
    if i < 0 || i >= len {
        return (cp: 0, n: 0, valid_utf8: false)
    }
    lead := u32(b[i])
    if lead < 0x80 {
        return (cp: lead, n: 1, valid_utf8: true)
    }
    if lead >= 0xC2 && lead <= 0xDF && i + 1 < len {
        b1 := u32(b[i + 1])
        if (b1 & 0xC0) == 0x80 {
            return (cp: ((lead & 0x1F) << 6) | (b1 & 0x3F), n: 2, valid_utf8: true)
        }
    }
    if lead >= 0xE0 && lead <= 0xEF && i + 2 < len {
        b1 := u32(b[i + 1])
        b2 := u32(b[i + 2])
        if (b1 & 0xC0) == 0x80 && (b2 & 0xC0) == 0x80 {
            cp := ((lead & 0x0F) << 12) | ((b1 & 0x3F) << 6) | (b2 & 0x3F)
            if cp >= 0x800 {
                is_surr := cp >= 0xD800 && cp <= 0xDFFF
                return (cp: cp, n: 3, valid_utf8: !is_surr)
            }
        }
    }
    if lead >= 0xF0 && lead <= 0xF4 && i + 3 < len {
        b1 := u32(b[i + 1])
        b2 := u32(b[i + 2])
        b3 := u32(b[i + 3])
        if (b1 & 0xC0) == 0x80 && (b2 & 0xC0) == 0x80 && (b3 & 0xC0) == 0x80 {
            cp := ((lead & 0x07) << 18) | ((b1 & 0x3F) << 12) | ((b2 & 0x3F) << 6) | (b3 & 0x3F)
            if cp >= 0x10000 && cp <= 0x10FFFF {
                return (cp: cp, n: 4, valid_utf8: true)
            }
        }
    }
    return (cp: lead, n: 1, valid_utf8: false)
}

/// The label a source run shows for a source named `name` that is empty or holds a control or line break.
export const ScriptDisplayName: str = "<script>"

// Bytes below this are C0 controls; DEL is the other ASCII control; a byte from `NonAsciiByte` up may start a
// multi-byte line terminator (U+2028, U+2029).
const FirstPrintableByte: u8 = 0x20
const DelByte: u8 = 0x7F
const NonAsciiByte: u8 = 0x80

/// The name to show for a source named `name`: `name` itself, or `ScriptDisplayName` when it is empty or holds a C0
/// control, DEL or a line terminator. It keeps terminal controls and line breaks in host labels out of stack frames
/// and diagnostics. Names are metadata, never input to module resolution.
export DisplaySourceName(name: str): str from name {
    bytes := name.AsBytes()
    for i in 0..bytes.Len() {
        b := bytes[i]
        if b < FirstPrintableByte || b == DelByte || (b >= NonAsciiByte && LineTerminatorLenAt(bytes, i) != 0) {
            return ScriptDisplayName
        }
    }
    return if bytes.Len() == 0 { ScriptDisplayName } else { name }
}

/// Returns the byte length (1, 2, or 3) of an ECMA-262 LineTerminator at `b[i]`, or 0 if none.
/// Treats `<CR><LF>` as a single 2-byte line terminator (ECMA-262 12.3).
export LineTerminatorLenAt(b: []u8, i: int): int {
    n := b.Len()
    if i < 0 || i >= n {
        return 0
    }
    c := b[i]
    if c == 0x0A {
        return 1
    }
    if c == 0x0D {
        if i + 1 < n && b[i + 1] == 0x0A {
            return 2
        }
        return 1
    }
    if c == 0xE2 && i + 2 < n && b[i + 1] == 0x80 {
        c2 := b[i + 2]
        if c2 == 0xA8 || c2 == 0xA9 {
            return 3
        }
    }
    return 0
}

/// Counts UTF-16 code units in WTF-8 byte slice `bytes`.
/// ASCII slices skip decoding (`bytes.Len()`); BMP scalars and lone surrogates count 1, astral scalars count 2.
export Utf16ColLen(bytes: []u8): u32 {
    if simd.IsAscii(bytes) {
        return Trunc[u32](bytes.Len())
    }
    var units: u32 = 0
    var i := 0
    n := bytes.Len()
    for i < n {
        dec := DecodeWtf8At(bytes, i)
        if dec.cp >= 0x10000 {
            units += 2
        } else {
            units += 1
        }
        i += dec.n
    }
    return units
}

/// Converts UTF-16 code units from an embedder into canonical WTF-8 bytes in `a`.
/// Valid surrogate pairs become 4-byte UTF-8; unpaired surrogates stay 3-byte WTF-8 sequences.
export Utf16ToWtf8(a: &Arena, units: []u16): OutOfMemory![]u8 from a {
    var out := List[u8].New(a)
    n := units.Len()
    var i := 0
    for i < n {
        u := u32(units[i])
        if u < 0x80 {
            try out.Push(Trunc[u8](u))
            i += 1
        } else if u < 0x800 {
            try out.Push(Trunc[u8](0xC0 | (u >> 6)))
            try out.Push(Trunc[u8](0x80 | (u & 0x3F)))
            i += 1
        } else if u >= 0xD800 && u <= 0xDBFF && i + 1 < n {
            u2 := u32(units[i + 1])
            if u2 >= 0xDC00 && u2 <= 0xDFFF {
                cp := 0x10000 + ((u - 0xD800) << 10) + (u2 - 0xDC00)
                try out.Push(Trunc[u8](0xF0 | (cp >> 18)))
                try out.Push(Trunc[u8](0x80 | ((cp >> 12) & 0x3F)))
                try out.Push(Trunc[u8](0x80 | ((cp >> 6) & 0x3F)))
                try out.Push(Trunc[u8](0x80 | (cp & 0x3F)))
                i += 2
                continue
            }
            try out.Push(Trunc[u8](0xE0 | (u >> 12)))
            try out.Push(Trunc[u8](0x80 | ((u >> 6) & 0x3F)))
            try out.Push(Trunc[u8](0x80 | (u & 0x3F)))
            i += 1
        } else {
            try out.Push(Trunc[u8](0xE0 | (u >> 12)))
            try out.Push(Trunc[u8](0x80 | ((u >> 6) & 0x3F)))
            try out.Push(Trunc[u8](0x80 | (u & 0x3F)))
            i += 1
        }
    }
    return out.Done()[..]
}

/// 1-based and 0-based line/column position resolved from a byte offset (1-based and 0-based UTF-16 coordinates).
export struct LineCol {
    /// 1-based line number.
    export line: u32
    /// 1-based column in UTF-16 code units.
    export col: u32
    /// 0-based line index in the line table.
    export line0: u32
    /// 0-based column in UTF-16 code units from `line_start`.
    export col0: u32
    /// Byte offset of the start of this line in the source record.
    export line_start: u32
}

/// Metadata for a single line start recorded in `LineTable`.
export struct LineEntry {
    /// Byte offset of the first byte of the line.
    export start: u32
    /// True iff no byte >= 0x80 was seen on this line (allows O(1) column subtraction).
    export is_ascii: bool
}

/// Incremental builder used by the lexer to record line starts as line terminators are scanned.
export view struct LineTableBuilder {
    entries: List[LineEntry]
}

/// Creates a `LineTableBuilder` initialized with line 0 at byte offset 0.
export LineTableBuilder.New(a: &Arena): OutOfMemory!LineTableBuilder from a {
    var entries := List[LineEntry].New(a)
    try entries.Push(LineEntry(start: 0, is_ascii: true))
    return LineTableBuilder(entries: entries)
}

/// Marks the current (most recently started) line as containing non-ASCII bytes.
export LineTableBuilder.MarkNonAscii(mut self) {
    n := self.entries.Len()
    if n > 0 {
        self.entries.ItemsMut()[n - 1].is_ascii = false
    }
}

/// Appends a new line starting at `offset` if strictly greater than the previous line start.
export LineTableBuilder.AddLineStart(mut self, offset: u32): OutOfMemory!void {
    n := self.entries.Len()
    if n > 0 && offset <= self.entries.Items()[n - 1].start {
        return
    }
    try self.entries.Push(LineEntry(start: offset, is_ascii: true))
}

/// Finalizes the builder into an immutable `LineTable` allocated in `a`.
export LineTableBuilder.Finish(&self, a: &Arena): OutOfMemory!LineTable from a {
    items := self.entries.Items()
    out := try a.Slice[LineEntry](items.Len())
    for i in 0..items.Len() {
        out[i] = items[i]
    }
    return LineTable(entries: out[..])
}

/// Immutable UTF-16 line table supporting O(log L) line lookup and UTF-16 column calculation.
export struct LineTable {
    /// Sorted line-start entries (line 0 starts at byte 0).
    export entries: []LineEntry
}

/// Builds a `LineTable` by scanning `bytes` for ECMA-262 line terminators (`\n`, `\r`, `\r\n`, U+2028, U+2029).
export LineTable.FromBytes(a: &Arena, bytes: []u8): OutOfMemory!LineTable from a {
    var b := try LineTableBuilder.New(a)
    n := bytes.Len()
    var i := 0
    for i < n {
        c := bytes[i]
        if c < 0x80 {
            if c == 0x0A {
                i += 1
                try b.AddLineStart(Trunc[u32](i))
            } else if c == 0x0D {
                if i + 1 < n && bytes[i + 1] == 0x0A {
                    i += 2
                } else {
                    i += 1
                }
                try b.AddLineStart(Trunc[u32](i))
            } else {
                i += 1
            }
            continue
        }
        b.MarkNonAscii()
        if c == 0xE2 && i + 2 < n && bytes[i + 1] == 0x80 && (bytes[i + 2] == 0xA8 || bytes[i + 2] == 0xA9) {
            i += 3
            try b.AddLineStart(Trunc[u32](i))
            continue
        }
        i += 1
    }
    return try b.Finish(a)
}

/// Returns the number of lines in the table.
export LineTable.LineCount(&self): int {
    return self.entries.Len()
}

/// Resolves byte `offset` to a `LineCol` using binary search (`O(log L)`) and UTF-16 column counting.
/// Clamps out-of-bounds offsets safely without panicking (G1).
// Position resolution (UTF-16 line/column coordinates)
export LineTable.Lookup(&self, src_bytes: []u8, offset: u32): LineCol {
    count := self.entries.Len()
    if count == 0 {
        return LineCol(line: 1, col: 1, line0: 0, col0: 0, line_start: 0)
    }
    src_len := Trunc[u32](src_bytes.Len())
    clamped := if offset > src_len { src_len } else { offset }
    // Binary search for the rightmost entry with start <= clamped.
    var lo := 0
    var hi := count
    for lo + 1 < hi {
        mid := lo + (hi - lo) / 2
        if self.entries[mid].start <= clamped {
            lo = mid
        } else {
            hi = mid
        }
    }
    ent := self.entries[lo]
    eff_end := if clamped < ent.start { ent.start } else { clamped }
    col0 := if ent.is_ascii {
        eff_end - ent.start
    } else {
        Utf16ColLen(src_bytes[int(ent.start)..int(eff_end)])
    }
    line0 := Trunc[u32](lo)
    return LineCol(
        line: line0 + 1,
        col: col0 + 1,
        line0: line0,
        col0: col0,
        line_start: ent.start,
    )
}

/// Locate a single diagnostic without constructing a table for all
/// lines. The second byte of CRLF still belongs to the preceding line.
export SourcePosition(bytes: []u8, offset: u32): LineCol {
    end := if int(offset) > bytes.Len() { bytes.Len() } else { int(offset) }
    var start := 0
    var line: u32 = 0
    var i := 0
    for i < end {
        n := LineTerminatorLenAt(bytes, i)
        if n != 0 && i + n <= end {
            line += 1
            i += n
            start = i
        } else {
            i += 1
        }
    }
    col := Utf16ColLen(bytes[start..end])
    return LineCol(line: line + 1, col: col + 1, line0: line, col0: col, line_start: Trunc[u32](start))
}

/// Immutable source record retaining WTF-8 source bytes for a compiled script or module.
/// A leading UTF-8 BOM (0xEF 0xBB 0xBF) is stripped and excluded from byte positions.
export struct Source {
    /// Display name or URL of the source.
    export name: str
    /// Language / module kind.
    export kind: SourceKind
    /// Compilation goal.
    export goal: ParseGoal
    /// WTF-8 bytes used for offsets. Only files lose their leading BOM.
    export bytes: []u8
    /// Number of leading BOM bytes skipped (`0` or `3`).
    export bom_len: u32
}

/// Use the same BOM-relative byte coordinates for parsing, preserved
/// function text and every consumer of source maps.
export SourceContent(raw: []u8): []u8 from raw {
    if raw.Len() >= 3 && raw[0] == 0xEF && raw[1] == 0xBB && raw[2] == 0xBF {
        return raw[3..raw.Len()]
    }
    return raw
}

/// Creates an immutable `Source` record in `a` from raw UTF-8/WTF-8 bytes,
/// stripping a file's UTF-8 BOM and rejecting inputs >= 4 GiB. The
/// contents of an eval String are already decoded. Its initial U+FEFF
/// is whitespace and prevents a following #! from being at offset zero.
export Source.New(
    a: &Arena,
    name: str into a,
    raw_bytes: []u8,
    kind: SourceKind,
    goal: ParseGoal,
): SourceCreateError!Source from a {
    if raw_bytes.Len() < 0 {
        fail SourceTooLarge
    }
    _ = try ValidateSourceLen(Trunc[u64](raw_bytes.Len()))
    content := if goal == ParseGoal.EvalGoal { raw_bytes } else { SourceContent(raw_bytes) }
    bom_len := Trunc[u32](raw_bytes.Len() - content.Len())
    buf := try a.Slice[u8](content.Len())
    for i in 0..content.Len() {
        buf[i] = content[i]
    }
    return Source(
        name: name,
        kind: kind,
        goal: goal,
        bytes: buf[..],
        bom_len: bom_len,
    )
}

/// Convenience wrapper constructing a `Source` from an immutable `str`.
export Source.FromStr(
    a: &Arena,
    name: str into a,
    text: str,
    kind: SourceKind,
    goal: ParseGoal,
): SourceCreateError!Source from a {
    return try Source.New(a, name, text.AsBytes(), kind, goal)
}

/// Creates a `Source` record directly from UTF-16 code units, preserving lone surrogates in WTF-8.
export Source.FromUtf16(
    a: &Arena,
    name: str into a,
    units: []u16,
    kind: SourceKind,
    goal: ParseGoal,
): SourceCreateError!Source from a {
    wtf8 := try Utf16ToWtf8(a, units)
    return try Source.New(a, name, wtf8, kind, goal)
}

/// Returns the BOM-stripped byte length of the source as `u32`.
export Source.Len(&self): u32 {
    return Trunc[u32](self.bytes.Len())
}

/// Returns the byte slice `[start..end]` clamped safely to the source bounds (G1).
export Source.Slice(&self, start: u32, end: u32): []u8 from self {
    n := self.bytes.Len()
    s := if int(start) > n { n } else { int(start) }
    e := if int(end) > n { n } else { int(end) }
    if e < s {
        return self.bytes[s..s]
    }
    return self.bytes[s..e]
}
