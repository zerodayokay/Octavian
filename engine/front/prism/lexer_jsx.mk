// Why: Provides JSX-specific lexical scanners for `.tsx` attribute strings, child text, HTML character entities, and hyphenated identifiers.
// What: `DecodeJsxEntity`, `DecodeJsxEntities`, `Lexer.ScanJsxAttrString`, `Lexer.ScanJsxChildText`, `NormalizeJsxText`, `Lexer.SkipJsxTrivia`, and `Lexer.ScanJsxIdent`.
// How: Invoked only inside `.tsx` JSX elements/fragments so plain JS/TS lexing pays zero overhead, while keeping `LineTableBuilder` offsets exact.

import oct_base.unicode

// Decodes a JSX HTML character reference starting at `b[i]` (`&`), appending UTF-8 bytes to `out`
// and returning the byte offset after `;`. Returns `-1` if not a valid entity (caller emits raw `&`).
DecodeJsxEntity(b: []u8, start: int, out: mut List[u8]): OutOfMemory!int {
    n := b.Len()
    var end := start + 1
    for end < n && end - start <= 12 && b[end] != 0x3B && b[end] != 0x26 && b[end] != 0x3C && b[end] != 0x0A {
        end += 1
    }
    if end >= n || b[end] != 0x3B || end <= start + 1 {
        return -1
    }
    name := b[start + 1..end]
    if name[0] == 0x23 {
        // Numeric character reference: `&#123;` or `&#x1F;`
        var cp: u32 = 0
        if name.Len() >= 2 && (name[1] == 0x78 || name[1] == 0x58) {
            if name.Len() < 3 {
                return -1
            }
            for k in 2..name.Len() {
                if !IsHexByte(name[k]) {
                    return -1
                }
                cp = (cp << 4) | HexByteVal(name[k])
                if cp > 0x10FFFF {
                    return -1
                }
            }
        } else {
            if name.Len() < 2 {
                return -1
            }
            for k in 1..name.Len() {
                if !IsDecimalByte(name[k]) {
                    return -1
                }
                cp = cp * 10 + u32(name[k] - 0x30)
                if cp > 0x10FFFF {
                    return -1
                }
            }
        }
        try PushUtf8Bytes(out, cp)
        return end + 1
    }
    if JsxBytesEq(name, "amp") {
        try out.Push(0x26)
        return end + 1
    }
    if JsxBytesEq(name, "lt") {
        try out.Push(0x3C)
        return end + 1
    }
    if JsxBytesEq(name, "gt") {
        try out.Push(0x3E)
        return end + 1
    }
    if JsxBytesEq(name, "quot") {
        try out.Push(0x22)
        return end + 1
    }
    if JsxBytesEq(name, "apos") {
        try out.Push(0x27)
        return end + 1
    }
    if JsxBytesEq(name, "nbsp") {
        try out.Push(0xC2)
        try out.Push(0xA0)
        return end + 1
    }
    return -1
}

JsxBytesEq(b: []u8, s: str): bool {
    sb := s.AsBytes()
    if b.Len() != sb.Len() {
        return false
    }
    for i in 0..sb.Len() {
        if b[i] != sb[i] {
            return false
        }
    }
    return true
}

// Appends JSX raw bytes `raw` to `out` with HTML entities decoded.
DecodeJsxEntities(a: &Arena, raw: []u8): OutOfMemory![]u8 from a {
    var out := List[u8].New(a)
    var i := 0
    for i < raw.Len() {
        if raw[i] == 0x26 {
            next := try DecodeJsxEntity(raw, i, mut out)
            if next > i {
                i = next
                continue
            }
        }
        try out.Push(raw[i])
        i += 1
    }
    return out.Done()[..]
}

// Scans a JSX attribute string (`"..."` or `'...'`) starting at byte offset `start` (which points at the quote).
// JSX strings do not process JS `\` escapes and may span lines; HTML entities are decoded.
Lexer.ScanJsxAttrString(mut self, a: &Arena, start: int): LexResultError![]u8 from a {
    n := self.src.Len()
    if start >= n {
        fail LexError(kind: LexErrorKind.UnterminatedString, pos: Trunc[u32](start))
    }
    qbyte := self.src[start]
    self.pos = start + 1
    content_start := self.pos
    for self.pos < n {
        c := self.src[self.pos]
        if c == qbyte {
            raw := self.src[content_start..self.pos]
            self.pos += 1
            return try DecodeJsxEntities(a, raw)
        }
        if c == 0x0A || c == 0x0D {
            _ = try self.TryConsumeLineTerminator()
            continue
        }
        if c >= 0x80 {
            self.line_builder.MarkNonAscii()
            if try self.TryConsumeLineTerminator() {
                continue
            }
            dec := DecodeWtf8At(self.src, self.pos)
            self.pos += dec.n
            continue
        }
        self.pos += 1
    }
    fail LexError(kind: LexErrorKind.UnterminatedString, pos: Trunc[u32](start))
}

// Scans raw JSX child text from `self.pos` up to `<`, `{`, `}`, `>`, or EOF.
// Updates `LineTableBuilder` on every line terminator.
Lexer.ScanJsxChildText(mut self): LexResultError!(start: u32, end: u32, stop: u8) {
    n := self.src.Len()
    start := self.pos
    for self.pos < n {
        c := self.src[self.pos]
        if c == 0x3C || c == 0x7B || c == 0x7D || c == 0x3E {
            return (start: Trunc[u32](start), end: Trunc[u32](self.pos), stop: c)
        }
        if c == 0x0A || c == 0x0D {
            _ = try self.TryConsumeLineTerminator()
            continue
        }
        if c >= 0x80 {
            self.line_builder.MarkNonAscii()
            if try self.TryConsumeLineTerminator() {
                continue
            }
            dec := DecodeWtf8At(self.src, self.pos)
            self.pos += dec.n
            continue
        }
        self.pos += 1
    }
    return (start: Trunc[u32](start), end: Trunc[u32](self.pos), stop: 0)
}

// Normalizes JSX child text per the JSX specification (trim lines around newlines, drop blank lines,
// join non-empty lines with a single ASCII space, decode HTML entities). Returns empty slice if whitespace-only.
NormalizeJsxText(a: &Arena, raw: []u8): OutOfMemory![]u8 from a {
    if raw.Len() == 0 {
        return (try a.Slice[u8](0))[..]
    }
    var has_nl := false
    for c in raw {
        if c == 0x0A || c == 0x0D {
            has_nl = true
            break
        }
    }
    if !has_nl {
        return try DecodeJsxEntities(a, raw)
    }
    // Split into lines; trim leading spaces/tabs on lines after first, trailing spaces/tabs on lines before last.
    var line_starts := List[int].New(a)
    var line_ends := List[int].New(a)
    var i := 0
    var cur_start := 0
    for i < raw.Len() {
        if raw[i] == 0x0D {
            try line_starts.Push(cur_start)
            try line_ends.Push(i)
            if i + 1 < raw.Len() && raw[i + 1] == 0x0A {
                i += 2
            } else {
                i += 1
            }
            cur_start = i
            continue
        }
        if raw[i] == 0x0A {
            try line_starts.Push(cur_start)
            try line_ends.Push(i)
            i += 1
            cur_start = i
            continue
        }
        i += 1
    }
    try line_starts.Push(cur_start)
    try line_ends.Push(raw.Len())

    nlines := line_starts.Len()
    var buf := List[u8].New(a)
    var emitted := false
    for li in 0..nlines {
        var s := line_starts.Items()[li]
        var e := line_ends.Items()[li]
        if li > 0 {
            for s < e && (raw[s] == 0x20 || raw[s] == 0x09) {
                s += 1
            }
        }
        if li + 1 < nlines {
            for e > s && (raw[e - 1] == 0x20 || raw[e - 1] == 0x09) {
                e -= 1
            }
        }
        if s >= e {
            continue
        }
        if emitted {
            try buf.Push(0x20)
        }
        for k in s..e {
            try buf.Push(raw[k])
        }
        emitted = true
    }
    return try DecodeJsxEntities(a, buf.Items())
}

// Returns the byte at `self.pos`, or 0 at EOF.
Lexer.PeekByte(&self): u8 {
    if self.pos >= self.src.Len() {
        return 0
    }
    return self.src[self.pos]
}

// Skips whitespace and JS comments inside a JSX opening/closing tag, updating `line_builder`.
Lexer.SkipJsxTrivia(mut self): LexResultError!void {
    _ = try self.SkipTrivia(LexGoal.Div)
}

// Scans a JSXIdentifier starting at `self.pos` (allows ASCII `-` inside tag/attribute names).
Lexer.ScanJsxIdent(mut self): LexResultError!(start: u32, len: u32) {
    n := self.src.Len()
    if self.pos >= n {
        return (start: Trunc[u32](self.pos), len: 0)
    }
    start := self.pos
    b0 := self.src[self.pos]
    if IsAsciiIdentStart(b0) {
        self.pos += 1
    } else if b0 >= 0x80 {
        self.line_builder.MarkNonAscii()
        dec := DecodeWtf8At(self.src, self.pos)
        if !unicode.IsIdStart(dec.cp) {
            return (start: Trunc[u32](start), len: 0)
        }
        self.pos += dec.n
    } else {
        return (start: Trunc[u32](start), len: 0)
    }
    for self.pos < n {
        c := self.src[self.pos]
        if IsAsciiIdentContinue(c) || c == 0x2D {
            self.pos += 1
            continue
        }
        if c >= 0x80 {
            self.line_builder.MarkNonAscii()
            dec := DecodeWtf8At(self.src, self.pos)
            if unicode.IsIdContinue(dec.cp) || dec.cp == 0x200C || dec.cp == 0x200D {
                self.pos += dec.n
                continue
            }
        }
        break
    }
    return (start: Trunc[u32](start), len: Trunc[u32](self.pos - start))
}
