// Why: Implements low-level token scanning routines for trivia, comments, identifiers, numeric literals, strings, templates, and RegExp bodies.
// What: Internal `Lexer` scanning methods (`SkipTrivia`, `SkipLineComment`, `SkipBlockComment`, `LexIdent`, `LexNumber`, `LexString`, `LexTemplate`, `LexRegExp`) and character-class predicates.
// How: Dispatches fast ASCII identifier/trivia runs through `simd_scan` before falling back to scalar UTF-8/WTF-8 decoding and ECMA-262 / Annex B escape rules.

import oct_base.unicode

IsHexByte(c: u8): bool {
    return (c >= 0x30 && c <= 0x39) || (c >= 0x41 && c <= 0x46) || (c >= 0x61 && c <= 0x66)
}

HexByteVal(c: u8): u32 {
    if c >= 0x30 && c <= 0x39 {
        return u32(c - 0x30)
    }
    if c >= 0x41 && c <= 0x46 {
        return u32(c - 0x41 + 10)
    }
    return u32(c - 0x61 + 10)
}

IsDecimalByte(c: u8): bool {
    return c >= 0x30 && c <= 0x39
}

IsOctalByte(c: u8): bool {
    return c >= 0x30 && c <= 0x37
}

IsBinaryByte(c: u8): bool {
    return c == 0x30 || c == 0x31
}

IsAsciiIdentStart(c: u8): bool {
    return (c >= 0x41 && c <= 0x5A) || (c >= 0x61 && c <= 0x7A) || c == 0x24 || c == 0x5F
}

IsAsciiIdentContinue(c: u8): bool {
    return IsAsciiIdentStart(c) || IsDecimalByte(c)
}

// ECMA-262 12.2 WhiteSpace non-ASCII code points (ZWNBSP + Space_Separator Zs).
NonAsciiWhitespaceLen(b: []u8, i: int): int {
    n := b.Len()
    if i < 0 || i >= n {
        return 0
    }
    c0 := b[i]
    if c0 == 0xC2 && i + 1 < n && b[i + 1] == 0xA0 {
        return 2
    }
    if i + 2 >= n {
        return 0
    }
    c1 := b[i + 1]
    c2 := b[i + 2]
    if c0 == 0xE1 && c1 == 0x9A && c2 == 0x80 {
        return 3
    }
    if c0 == 0xE2 && c1 == 0x80 {
        if (c2 >= 0x80 && c2 <= 0x8A) || c2 == 0xAF {
            return 3
        }
        return 0
    }
    if c0 == 0xE2 && c1 == 0x81 && c2 == 0x9F {
        return 3
    }
    if c0 == 0xE3 && c1 == 0x80 && c2 == 0x80 {
        return 3
    }
    if c0 == 0xEF && c1 == 0xBB && c2 == 0xBF {
        return 3
    }
    return 0
}

// Advances past a single line terminator if present at `self.pos`, updating `LineTableBuilder`.
// Returns true iff a line terminator was consumed.
Lexer.TryConsumeLineTerminator(mut self): OutOfMemory!bool {
    lt := LineTerminatorLenAt(self.src, self.pos)
    if lt == 0 {
        return false
    }
    if lt == 3 {
        self.line_builder.MarkNonAscii()
    }
    self.pos += lt
    try self.line_builder.AddLineStart(Trunc[u32](self.pos))
    return true
}

// Scans a `//` or `<!--` or `-->` single-line comment (stop before LineTerminator or EOF) using SIMD.
Lexer.SkipLineComment(mut self) {
    n := self.src.Len()
    for self.pos < n {
        next := self.scan_fn(self.src, self.pos, ScanStopKind.StopLineComment)
        self.pos = next
        if self.pos >= n {
            return
        }
        c := self.src[self.pos]
        if c == 0x0A || c == 0x0D {
            return
        }
        // High byte >= 0x80: check for U+2028 or U+2029 (both start with 0xE2 0x80 A8/A9).
        self.line_builder.MarkNonAscii()
        if LineTerminatorLenAt(self.src, self.pos) > 0 {
            return
        }
        dec := DecodeWtf8At(self.src, self.pos)
        self.pos += dec.n
    }
}

// Scans a `/* ... */` multi-line comment using SIMD, recording all line starts inside it.
// Returns `newline_seen = true` if any LineTerminator occurred inside the comment.
Lexer.SkipBlockComment(mut self, start_pos: u32): LexResultError!bool {
    n := self.src.Len()
    var has_nl := false
    for self.pos < n {
        next := self.scan_fn(self.src, self.pos, ScanStopKind.StopBlockComment)
        self.pos = next
        if self.pos >= n {
            fail LexError(kind: LexErrorKind.UnterminatedComment, pos: start_pos)
        }
        c := self.src[self.pos]
        if c == 0x2A {
            // '*'
            if self.pos + 1 < n && self.src[self.pos + 1] == 0x2F {
                self.pos += 2
                return has_nl
            }
            self.pos += 1
            continue
        }
        if c == 0x0A || c == 0x0D {
            _ = try self.TryConsumeLineTerminator()
            has_nl = true
            continue
        }
        // High byte >= 0x80
        self.line_builder.MarkNonAscii()
        if try self.TryConsumeLineTerminator() {
            has_nl = true
            continue
        }
        dec := DecodeWtf8At(self.src, self.pos)
        self.pos += dec.n
    }
    fail LexError(kind: LexErrorKind.UnterminatedComment, pos: start_pos)
}

// Skips whitespace, line terminators, comments, hashbang (if HashbangOrRegExp at pos 0),
// and Annex B.1.3 HTML-like comments (in non-module scripts), returning `newline_before`.
Lexer.SkipTrivia(mut self, goal: LexGoal): LexResultError!bool {
    n := self.src.Len()
    var newline_before := false
    var at_line_start := self.pos == 0

    // ECMA-262 12.5 HashbangComment: only at byte 0 in HashbangOrRegExp goal.
    if !self.hashbang_checked {
        self.hashbang_checked = true
        let_hb := match goal {
            .HashbangOrRegExp { true }
            _ { false }
        }
        if let_hb && self.pos == 0 && n >= 2 && self.src[0] == 0x23 && self.src[1] == 0x21 {
            // '#!'
            self.pos = 2
            self.SkipLineComment()
        }
    }

    for self.pos < n {
        // SIMD fast skip over horizontal ASCII whitespace.
        ws_end := self.scan_fn(self.src, self.pos, ScanStopKind.StopNonSpace)
        self.pos = ws_end
        if self.pos >= n {
            break
        }
        c := self.src[self.pos]
        if c == 0x0A || c == 0x0D {
            _ = try self.TryConsumeLineTerminator()
            newline_before = true
            at_line_start = true
            continue
        }
        if c == 0x2F {
            // '/'
            if self.pos + 1 < n {
                c1 := self.src[self.pos + 1]
                if c1 == 0x2F {
                    // '//'
                    self.pos += 2
                    self.SkipLineComment()
                    continue
                }
                if c1 == 0x2A {
                    // '/*'
                    cstart := Trunc[u32](self.pos)
                    self.pos += 2
                    had_lt := try self.SkipBlockComment(cstart)
                    if had_lt {
                        newline_before = true
                        at_line_start = true
                    }
                    continue
                }
            }
            break
        }
        // Annex B.1.3 SingleLineHTMLOpenComment (`<!--`) in non-module scripts.
        if !self.is_module && c == 0x3C && self.pos + 3 < n &&
            self.src[self.pos + 1] == 0x21 && self.src[self.pos + 2] == 0x2D && self.src[self.pos + 3] == 0x2D {
            self.pos += 4
            self.SkipLineComment()
            continue
        }
        // Annex B.1.3 SingleLineHTMLCloseComment (`-->`) at line start in non-module scripts.
        if !self.is_module && at_line_start && c == 0x2D && self.pos + 2 < n &&
            self.src[self.pos + 1] == 0x2D && self.src[self.pos + 2] == 0x3E {
            self.pos += 3
            self.SkipLineComment()
            continue
        }
        if c >= 0x80 {
            self.line_builder.MarkNonAscii()
            if try self.TryConsumeLineTerminator() {
                newline_before = true
                at_line_start = true
                continue
            }
            wlen := NonAsciiWhitespaceLen(self.src, self.pos)
            if wlen > 0 {
                self.pos += wlen
                continue
            }
        }
        break
    }
    return newline_before
}

// Parses `\uHHHH` or `\u{H+}` at `self.pos` (pointing at `\`), returning the decoded scalar.
Lexer.ReadIdentUnicodeEscape(mut self): LexError!u32 {
    esc_pos := Trunc[u32](self.pos)
    n := self.src.Len()
    if self.pos + 1 >= n || self.src[self.pos + 1] != 0x75 {
        fail LexError(kind: LexErrorKind.InvalidUnicodeIdent, pos: esc_pos)
    }
    self.pos += 2
    if self.pos >= n {
        fail LexError(kind: LexErrorKind.InvalidUnicodeIdent, pos: esc_pos)
    }
    if self.src[self.pos] == 0x7B {
        // '\u{H+}'
        self.pos += 1
        var val: u32 = 0
        var digits := 0
        for self.pos < n {
            b := self.src[self.pos]
            if b == 0x7D {
                self.pos += 1
                if digits == 0 {
                    fail LexError(kind: LexErrorKind.InvalidUnicodeIdent, pos: esc_pos)
                }
                return val
            }
            if !IsHexByte(b) {
                fail LexError(kind: LexErrorKind.InvalidUnicodeIdent, pos: esc_pos)
            }
            digits += 1
            val = (val << 4) | HexByteVal(b)
            if val > 0x10FFFF {
                fail LexError(kind: LexErrorKind.InvalidUnicodeIdent, pos: esc_pos)
            }
            self.pos += 1
        }
        fail LexError(kind: LexErrorKind.InvalidUnicodeIdent, pos: esc_pos)
    }
    // '\uHHHH'
    if self.pos + 4 > n {
        fail LexError(kind: LexErrorKind.InvalidUnicodeIdent, pos: esc_pos)
    }
    var val: u32 = 0
    for k in 0..4 {
        b := self.src[self.pos + k]
        if !IsHexByte(b) {
            fail LexError(kind: LexErrorKind.InvalidUnicodeIdent, pos: esc_pos)
        }
        val = (val << 4) | HexByteVal(b)
    }
    self.pos += 4
    return val
}

IsIdentStartCp(cp: u32): bool {
    return cp == 0x24 || cp == 0x5F || (cp >= 0x41 && cp <= 0x5A) || (cp >= 0x61 && cp <= 0x7A) || unicode.IsIdStart(cp)
}

IsIdentContinueCp(cp: u32): bool {
    return cp == 0x24 || cp == 0x5F || (cp >= 0x41 && cp <= 0x5A) || (cp >= 0x61 && cp <= 0x7A) ||
        (cp >= 0x30 && cp <= 0x39) || unicode.IsIdContinue(cp)
}

// Scans an identifier tail starting at `self.pos` (`IdentifierStart` already consumed).
// Returns `has_escape = true` if any `\` UnicodeEscapeSequence was seen.
Lexer.ScanIdentTail(mut self, init_escape: bool): LexError!bool {
    n := self.src.Len()
    var has_escape := init_escape
    for self.pos < n {
        next := self.scan_fn(self.src, self.pos, ScanStopKind.StopNonIdent)
        self.pos = next
        if self.pos >= n {
            break
        }
        c := self.src[self.pos]
        if c == 0x5C {
            // '\'
            epos := Trunc[u32](self.pos)
            cp := try self.ReadIdentUnicodeEscape()
            if !IsIdentContinueCp(cp) {
                fail LexError(kind: LexErrorKind.InvalidUnicodeIdent, pos: epos)
            }
            has_escape = true
            continue
        }
        if c >= 0x80 {
            self.line_builder.MarkNonAscii()
            epos := Trunc[u32](self.pos)
            dec := DecodeWtf8At(self.src, self.pos)
            if !dec.valid_utf8 || !IsIdentContinueCp(dec.cp) {
                if !dec.valid_utf8 && dec.cp >= 0xD800 && dec.cp <= 0xDFFF {
                    fail LexError(kind: LexErrorKind.InvalidUnicodeIdent, pos: epos)
                }
                break
            }
            self.pos += dec.n
            continue
        }
        break
    }
    return has_escape
}

// Lexes an IdentifierName or Keyword starting at `start_pos`.
Lexer.LexIdent(mut self, start_pos: u32, newline_before: bool, is_private: bool): LexError!Token {
    n := self.src.Len()
    var has_escape := false
    var non_ascii := false
    if self.pos >= n {
        fail LexError(kind: LexErrorKind.InvalidPrivateIdent, pos: start_pos)
    }
    c0 := self.src[self.pos]
    if IsAsciiIdentStart(c0) {
        self.pos += 1
    } else if c0 == 0x5C {
        epos := Trunc[u32](self.pos)
        cp := try self.ReadIdentUnicodeEscape()
        if !IsIdentStartCp(cp) {
            fail LexError(kind: LexErrorKind.InvalidUnicodeIdent, pos: epos)
        }
        has_escape = true
    } else if c0 >= 0x80 {
        self.line_builder.MarkNonAscii()
        non_ascii = true
        epos := Trunc[u32](self.pos)
        dec := DecodeWtf8At(self.src, self.pos)
        if !dec.valid_utf8 || !IsIdentStartCp(dec.cp) {
            fail LexError(kind: if is_private { LexErrorKind.InvalidPrivateIdent } else { LexErrorKind.UnexpectedChar }, pos: epos)
        }
        self.pos += dec.n
    } else {
        fail LexError(kind: if is_private { LexErrorKind.InvalidPrivateIdent } else { LexErrorKind.UnexpectedChar }, pos: start_pos)
    }

    has_escape = try self.ScanIdentTail(has_escape)
    end_pos := Trunc[u32](self.pos)
    len := end_pos - start_pos
    var flags: u8 = if newline_before { FlagNewlineBefore } else { 0 }
    if has_escape {
        flags = flags | FlagHasEscape
    }
    if is_private {
        return Token(kind: TokenKind.PrivateIdent, flags: flags, start: start_pos, len: len, aux: 0)
    }
    var kind := TokenKind.Ident
    if !has_escape && !non_ascii {
        raw := str.From(self.src[int(start_pos)..int(end_pos)]) else { "" }
        kind = ClassifyWord(raw).kind
    }
    return Token(kind: kind, flags: flags, start: start_pos, len: len, aux: 0)
}

// Scans digit run with optional '_' separators (radix 2, 8, 10, or 16).
// Returns `(ok, has_sep)` where `ok` is false on leading/trailing/consecutive '_'.
Lexer.ScanNumberDigits(mut self, radix: int, first_required: bool): (ok: bool, has_sep: bool, count: int) {
    n := self.src.Len()
    var count := 0
    var has_sep := false
    var prev_sep := false
    for self.pos < n {
        c := self.src[self.pos]
        if c == 0x5F {
            // '_'
            if count == 0 || prev_sep {
                return (ok: false, has_sep: true, count: count)
            }
            prev_sep = true
            has_sep = true
            self.pos += 1
            continue
        }
        valid := if radix == 10 {
            IsDecimalByte(c)
        } else if radix == 16 {
            IsHexByte(c)
        } else if radix == 8 {
            IsOctalByte(c)
        } else {
            IsBinaryByte(c)
        }
        if !valid {
            break
        }
        prev_sep = false
        count += 1
        self.pos += 1
    }
    if prev_sep {
        return (ok: false, has_sep: has_sep, count: count)
    }
    if first_required && count == 0 {
        return (ok: false, has_sep: has_sep, count: 0)
    }
    return (ok: true, has_sep: has_sep, count: count)
}

// ECMA-262 12.9.3: SourceCharacter immediately following a NumericLiteral must not be IdentifierStart or DecimalDigit.
Lexer.CheckNumberBoundary(mut self): LexError!void {
    n := self.src.Len()
    if self.pos >= n {
        return
    }
    c := self.src[self.pos]
    if IsDecimalByte(c) || IsAsciiIdentStart(c) || c == 0x5C {
        fail LexError(kind: LexErrorKind.NumberFollowedByIdent, pos: Trunc[u32](self.pos))
    }
    if c >= 0x80 {
        dec := DecodeWtf8At(self.src, self.pos)
        if dec.valid_utf8 && IsIdentStartCp(dec.cp) {
            fail LexError(kind: LexErrorKind.NumberFollowedByIdent, pos: Trunc[u32](self.pos))
        }
    }
}

// Lexes an ECMAScript NumericLiteral or BigIntLiteral (ECMA-262 12.9.3 + Annex B.1.1).
Lexer.LexNumber(mut self, start_pos: u32, newline_before: bool, starts_with_dot: bool): LexError!Token {
    n := self.src.Len()
    var flags: u8 = if newline_before { FlagNewlineBefore } else { 0 }

    if !starts_with_dot && self.src[self.pos] == 0x30 && self.pos + 1 < n {
        p := self.src[self.pos + 1]
        if p == 0x78 || p == 0x58 || p == 0x6F || p == 0x4F || p == 0x62 || p == 0x42 {
            radix := if p == 0x78 || p == 0x58 {
                16
            } else if p == 0x6F || p == 0x4F {
                8
            } else {
                2
            }
            self.pos += 2
            r := self.ScanNumberDigits(radix, true)
            if !r.ok {
                fail LexError(kind: LexErrorKind.MalformedNumber, pos: Trunc[u32](self.pos))
            }
            if r.has_sep {
                flags = flags | FlagHasSeparator
            }
            var kind := TokenKind.Number
            if self.pos < n && self.src[self.pos] == 0x6E {
                // 'n'
                self.pos += 1
                kind = TokenKind.BigInt
            }
            try self.CheckNumberBoundary()
            return Token(kind: kind, flags: flags, start: start_pos, len: Trunc[u32](self.pos) - start_pos, aux: 0)
        }
        if p == 0x5F {
            // '0_...' is always invalid in ECMA-262 12.9.3
            fail LexError(kind: LexErrorKind.MalformedNumber, pos: Trunc[u32](self.pos + 1))
        }
        if IsDecimalByte(p) {
            // Annex B.1.1: LegacyOctalIntegerLiteral vs NonOctalDecimalIntegerLiteral.
            self.pos += 1
            var all_octal := true
            for self.pos < n && IsDecimalByte(self.src[self.pos]) {
                if self.src[self.pos] > 0x37 {
                    all_octal = false
                }
                self.pos += 1
            }
            if self.pos < n && (self.src[self.pos] == 0x5F || self.src[self.pos] == 0x6E) {
                fail LexError(kind: LexErrorKind.MalformedNumber, pos: Trunc[u32](self.pos))
            }
            if self.strict {
                fail LexError(kind: LexErrorKind.LegacyOctalInStrict, pos: start_pos)
            }
            flags = flags | FlagLegacyOctalLiteral
            if all_octal {
                if self.pos < n && (self.src[self.pos] == 0x2E || self.src[self.pos] == 0x65 || self.src[self.pos] == 0x45) {
                    fail LexError(kind: LexErrorKind.MalformedNumber, pos: Trunc[u32](self.pos))
                }
                try self.CheckNumberBoundary()
                return Token(kind: TokenKind.Number, flags: flags, start: start_pos, len: Trunc[u32](self.pos) - start_pos, aux: 0)
            }
            // NonOctalDecimalIntegerLiteral (e.g. 08, 08.5, 08e2)
            flags = flags | FlagNonOctalDecimal
            if self.pos < n && self.src[self.pos] == 0x2E {
                self.pos += 1
                if self.pos < n && (IsDecimalByte(self.src[self.pos]) || self.src[self.pos] == 0x5F) {
                    fr := self.ScanNumberDigits(10, true)
                    if !fr.ok {
                        fail LexError(kind: LexErrorKind.MalformedNumber, pos: Trunc[u32](self.pos))
                    }
                    if fr.has_sep {
                        flags = flags | FlagHasSeparator
                    }
                }
            }
            if self.pos < n && (self.src[self.pos] == 0x65 || self.src[self.pos] == 0x45) {
                self.pos += 1
                if self.pos < n && (self.src[self.pos] == 0x2B || self.src[self.pos] == 0x2D) {
                    self.pos += 1
                }
                er := self.ScanNumberDigits(10, true)
                if !er.ok {
                    fail LexError(kind: LexErrorKind.MalformedNumber, pos: Trunc[u32](self.pos))
                }
                if er.has_sep {
                    flags = flags | FlagHasSeparator
                }
            }
            if self.pos < n && self.src[self.pos] == 0x6E {
                fail LexError(kind: LexErrorKind.MalformedNumber, pos: Trunc[u32](self.pos))
            }
            try self.CheckNumberBoundary()
            return Token(kind: TokenKind.Number, flags: flags, start: start_pos, len: Trunc[u32](self.pos) - start_pos, aux: 0)
        }
    }

    var has_dot := false
    var has_exp := false
    if !starts_with_dot {
        wr := self.ScanNumberDigits(10, true)
        if !wr.ok {
            fail LexError(kind: LexErrorKind.MalformedNumber, pos: Trunc[u32](self.pos))
        }
        if wr.has_sep {
            flags = flags | FlagHasSeparator
        }
        if self.pos < n && self.src[self.pos] == 0x2E {
            has_dot = true
            self.pos += 1
            if self.pos < n && (IsDecimalByte(self.src[self.pos]) || self.src[self.pos] == 0x5F) {
                fr := self.ScanNumberDigits(10, true)
                if !fr.ok {
                    fail LexError(kind: LexErrorKind.MalformedNumber, pos: Trunc[u32](self.pos))
                }
                if fr.has_sep {
                    flags = flags | FlagHasSeparator
                }
            }
        }
    } else {
        has_dot = true
        self.pos += 1 // skip '.'
        fr := self.ScanNumberDigits(10, true)
        if !fr.ok {
            fail LexError(kind: LexErrorKind.MalformedNumber, pos: Trunc[u32](self.pos))
        }
        if fr.has_sep {
            flags = flags | FlagHasSeparator
        }
    }

    if self.pos < n && (self.src[self.pos] == 0x65 || self.src[self.pos] == 0x45) {
        has_exp = true
        self.pos += 1
        if self.pos < n && (self.src[self.pos] == 0x2B || self.src[self.pos] == 0x2D) {
            self.pos += 1
        }
        er := self.ScanNumberDigits(10, true)
        if !er.ok {
            fail LexError(kind: LexErrorKind.MalformedNumber, pos: Trunc[u32](self.pos))
        }
        if er.has_sep {
            flags = flags | FlagHasSeparator
        }
    }

    var kind := TokenKind.Number
    if self.pos < n && self.src[self.pos] == 0x6E {
        if has_dot || has_exp {
            fail LexError(kind: LexErrorKind.MalformedNumber, pos: Trunc[u32](self.pos))
        }
        self.pos += 1
        kind = TokenKind.BigInt
    }
    try self.CheckNumberBoundary()
    return Token(kind: kind, flags: flags, start: start_pos, len: Trunc[u32](self.pos) - start_pos, aux: 0)
}

// Validates and advances past an escape sequence inside a string or template (`\` already consumed).
// Returns `(valid_escape, is_legacy_octal)`.
Lexer.SkipEscapeSeq(mut self, esc_pos: u32, in_template: bool): LexResultError!(valid: bool, legacy_octal: bool) {
    n := self.src.Len()
    if self.pos >= n {
        if in_template {
            fail LexError(kind: LexErrorKind.UnterminatedTemplate, pos: esc_pos)
        }
        fail LexError(kind: LexErrorKind.UnterminatedString, pos: esc_pos)
    }
    if try self.TryConsumeLineTerminator() {
        return (valid: true, legacy_octal: false)
    }
    c := self.src[self.pos]
    if c == 0x78 {
        // '\xHH'
        self.pos += 1
        if self.pos + 2 <= n && IsHexByte(self.src[self.pos]) && IsHexByte(self.src[self.pos + 1]) {
            self.pos += 2
            return (valid: true, legacy_octal: false)
        }
        if in_template {
            return (valid: false, legacy_octal: false)
        }
        fail LexError(kind: LexErrorKind.InvalidEscape, pos: esc_pos)
    }
    if c == 0x75 {
        // '\uHHHH' or '\u{H+}'
        self.pos += 1
        if self.pos < n && self.src[self.pos] == 0x7B {
            self.pos += 1
            var val: u32 = 0
            var digits := 0
            for self.pos < n {
                b := self.src[self.pos]
                if b == 0x7D {
                    self.pos += 1
                    if digits > 0 {
                        return (valid: true, legacy_octal: false)
                    }
                    if in_template {
                        return (valid: false, legacy_octal: false)
                    }
                    fail LexError(kind: LexErrorKind.InvalidEscape, pos: esc_pos)
                }
                if !IsHexByte(b) {
                    if in_template {
                        return (valid: false, legacy_octal: false)
                    }
                    fail LexError(kind: LexErrorKind.InvalidEscape, pos: esc_pos)
                }
                digits += 1
                val = (val << 4) | HexByteVal(b)
                if val > 0x10FFFF {
                    if in_template {
                        return (valid: false, legacy_octal: false)
                    }
                    fail LexError(kind: LexErrorKind.InvalidEscape, pos: esc_pos)
                }
                self.pos += 1
            }
            if in_template {
                return (valid: false, legacy_octal: false)
            }
            fail LexError(kind: LexErrorKind.InvalidEscape, pos: esc_pos)
        }
        if self.pos + 4 <= n && IsHexByte(self.src[self.pos]) && IsHexByte(self.src[self.pos + 1]) &&
            IsHexByte(self.src[self.pos + 2]) && IsHexByte(self.src[self.pos + 3]) {
            self.pos += 4
            return (valid: true, legacy_octal: false)
        }
        if in_template {
            return (valid: false, legacy_octal: false)
        }
        fail LexError(kind: LexErrorKind.InvalidEscape, pos: esc_pos)
    }
    if c == 0x30 {
        self.pos += 1
        if self.pos < n && IsDecimalByte(self.src[self.pos]) {
            if in_template {
                return (valid: false, legacy_octal: false)
            }
            if self.strict {
                fail LexError(kind: LexErrorKind.LegacyOctalEscapeInStrict, pos: esc_pos)
            }
            // Consume up to 2 more octal digits if octal.
            if IsOctalByte(self.src[self.pos]) {
                self.pos += 1
                if self.pos < n && IsOctalByte(self.src[self.pos]) {
                    self.pos += 1
                }
            }
            return (valid: true, legacy_octal: true)
        }
        return (valid: true, legacy_octal: false)
    }
    if c >= 0x31 && c <= 0x39 {
        if in_template {
            self.pos += 1
            return (valid: false, legacy_octal: false)
        }
        if self.strict {
            fail LexError(kind: LexErrorKind.LegacyOctalEscapeInStrict, pos: esc_pos)
        }
        if c <= 0x37 {
            self.pos += 1
            if self.pos < n && IsOctalByte(self.src[self.pos]) {
                self.pos += 1
                if c <= 0x33 && self.pos < n && IsOctalByte(self.src[self.pos]) {
                    self.pos += 1
                }
            }
        } else {
            // \8 or \9 (NonOctalDecimalEscapeSequence)
            self.pos += 1
        }
        return (valid: true, legacy_octal: true)
    }
    if c >= 0x80 {
        self.line_builder.MarkNonAscii()
        dec := DecodeWtf8At(self.src, self.pos)
        self.pos += dec.n
        return (valid: true, legacy_octal: false)
    }
    self.pos += 1
    return (valid: true, legacy_octal: false)
}

// Lexes a single- or double-quoted string literal using SIMD (`StopStringDouble` / `StopStringSingle`).
Lexer.LexString(mut self, start_pos: u32, quote_byte: u8, newline_before: bool): LexResultError!Token {
    n := self.src.Len()
    self.pos += 1 // skip opening quote
    stop_kind := if quote_byte == 0x22 { ScanStopKind.StopStringDouble } else { ScanStopKind.StopStringSingle }
    var flags: u8 = if newline_before { FlagNewlineBefore } else { 0 }

    for self.pos < n {
        next := self.scan_fn(self.src, self.pos, stop_kind)
        self.pos = next
        if self.pos >= n {
            fail LexError(kind: LexErrorKind.UnterminatedString, pos: start_pos)
        }
        c := self.src[self.pos]
        if c == quote_byte {
            self.pos += 1
            return Token(kind: TokenKind.String, flags: flags, start: start_pos, len: Trunc[u32](self.pos) - start_pos, aux: 0)
        }
        if c == 0x0A || c == 0x0D {
            fail LexError(kind: LexErrorKind.UnterminatedString, pos: start_pos)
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
        // c == '\'
        esc_pos := Trunc[u32](self.pos)
        self.pos += 1
        flags = flags | FlagHasEscape
        esc := try self.SkipEscapeSeq(esc_pos, false)
        if esc.legacy_octal {
            flags = flags | FlagLegacyOctalEscape
        }
    }
    fail LexError(kind: LexErrorKind.UnterminatedString, pos: start_pos)
}

// Lexes a template chunk (`TemplateNoSub`, `TemplateHead`, `TemplateMiddle`, `TemplateTail`) using SIMD.
Lexer.LexTemplate(mut self, start_pos: u32, is_tail: bool, newline_before: bool): LexResultError!Token {
    n := self.src.Len()
    self.pos += 1 // skip opening '`' or '}'
    var flags: u8 = if newline_before { FlagNewlineBefore } else { 0 }

    for self.pos < n {
        next := self.scan_fn(self.src, self.pos, ScanStopKind.StopTemplate)
        self.pos = next
        if self.pos >= n {
            fail LexError(kind: LexErrorKind.UnterminatedTemplate, pos: start_pos)
        }
        c := self.src[self.pos]
        if c == 0x60 {
            // '`'
            self.pos += 1
            kind := if is_tail { TokenKind.TemplateTail } else { TokenKind.TemplateNoSub }
            return Token(kind: kind, flags: flags, start: start_pos, len: Trunc[u32](self.pos) - start_pos, aux: 0)
        }
        if c == 0x24 {
            // '$'
            if self.pos + 1 < n && self.src[self.pos + 1] == 0x7B {
                // '${'
                self.pos += 2
                kind := if is_tail { TokenKind.TemplateMiddle } else { TokenKind.TemplateHead }
                return Token(kind: kind, flags: flags, start: start_pos, len: Trunc[u32](self.pos) - start_pos, aux: 0)
            }
            self.pos += 1
            continue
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
        // c == '\'
        esc_pos := Trunc[u32](self.pos)
        self.pos += 1
        flags = flags | FlagHasEscape
        esc := try self.SkipEscapeSeq(esc_pos, true)
        if !esc.valid {
            flags = flags | FlagInvalidTemplateEscape
        }
    }
    fail LexError(kind: LexErrorKind.UnterminatedTemplate, pos: start_pos)
}

// Lexes a regular-expression literal `/pattern/flags` (`/` at `start_pos`).
// Stores the closing `/` byte offset in `Token.aux`.
Lexer.LexRegExp(mut self, start_pos: u32, newline_before: bool): LexResultError!Token {
    n := self.src.Len()
    self.pos += 1 // skip opening '/'
    var in_class := false
    var slash_end := -1

    for self.pos < n {
        if LineTerminatorLenAt(self.src, self.pos) > 0 {
            fail LexError(kind: LexErrorKind.UnterminatedRegExp, pos: start_pos)
        }
        c := self.src[self.pos]
        if c == 0x5C {
            // '\'
            self.pos += 1
            if self.pos >= n || LineTerminatorLenAt(self.src, self.pos) > 0 {
                fail LexError(kind: LexErrorKind.UnterminatedRegExp, pos: start_pos)
            }
            if self.src[self.pos] >= 0x80 {
                self.line_builder.MarkNonAscii()
                dec := DecodeWtf8At(self.src, self.pos)
                self.pos += dec.n
            } else {
                self.pos += 1
            }
            continue
        }
        if c == 0x5B {
            // '['
            in_class = true
            self.pos += 1
            continue
        }
        if c == 0x5D {
            // ']'
            in_class = false
            self.pos += 1
            continue
        }
        if c == 0x2F && !in_class {
            // closing '/'
            slash_end = self.pos
            self.pos += 1
            break
        }
        if c >= 0x80 {
            self.line_builder.MarkNonAscii()
            dec := DecodeWtf8At(self.src, self.pos)
            self.pos += dec.n
            continue
        }
        self.pos += 1
    }
    if slash_end < 0 {
        fail LexError(kind: LexErrorKind.UnterminatedRegExp, pos: start_pos)
    }

    // Scan RegularExpressionFlags (IdentifierPart*, rejecting '\' escapes per ECMA-262 12.9.5.1).
    for self.pos < n {
        c := self.src[self.pos]
        if IsAsciiIdentContinue(c) {
            self.pos += 1
            continue
        }
        if c == 0x5C {
            fail LexError(kind: LexErrorKind.InvalidRegExpFlags, pos: Trunc[u32](self.pos))
        }
        if c >= 0x80 {
            dec := DecodeWtf8At(self.src, self.pos)
            if dec.valid_utf8 && IsIdentContinueCp(dec.cp) {
                fail LexError(kind: LexErrorKind.InvalidRegExpFlags, pos: Trunc[u32](self.pos))
            }
        }
        break
    }
    flags: u8 = if newline_before { FlagNewlineBefore } else { 0 }
    return Token(
        kind: TokenKind.RegExp,
        flags: flags,
        start: start_pos,
        len: Trunc[u32](self.pos) - start_pos,
        aux: Trunc[u32](slash_end),
    )
}
