// Why: Computes on-demand token values (numbers, cooked identifiers, strings, templates, and validated RegExps) from scanned source spans.
// What: `NumericValue`, `BigIntRawSpan`, `CookIdentifier`, `CheckEscapedKeyword`, `CookString`, `RawTemplate`, `CookTemplate`, `RegexParts`, `ValidateRegExpToken`, and `ScanIdentScalarRef`.
// How: Avoids allocating during lexing by decoding escapes into caller/arena WTF-8 buffers only when requested, while `ScanIdentScalarRef` provides a scalar reference for differential testing.

import oct_base.num
import prism.regexp

/// Evaluates a `TokenKind.Number` token's MV using `oct_base.num.NumericLiteralValue` directly
/// over the source span without owning any temporary buffer.
// ECMA-262 12.9.3 NumericLiteral MV
export NumericValue(src: []u8, tok: Token): f64 {
    s := int(tok.start)
    e := s + int(tok.len)
    if s < 0 || e > src.Len() || e <= s {
        return 0.0 / 0.0
    }
    raw := str.From(src[s..e]) else { return 0.0 / 0.0 }
    return num.NumericLiteralValue(raw)
}

/// Returns the raw digit span (without trailing `n`) of a `TokenKind.BigInt` token.
export BigIntRawSpan(src: []u8, tok: Token): []u8 from src {
    s := int(tok.start)
    e := s + int(tok.len)
    if s < 0 || e > src.Len() || e <= s + 1 {
        return src[0..0]
    }
    return src[s..e - 1]
}

// Appends code point `cp` as UTF-8 bytes into `out`.
PushUtf8Bytes(out: mut List[u8], cp: u32): OutOfMemory!void {
    if cp < 0x80 {
        try out.Push(Trunc[u8](cp))
    } else if cp < 0x800 {
        try out.Push(Trunc[u8](0xC0 | (cp >> 6)))
        try out.Push(Trunc[u8](0x80 | (cp & 0x3F)))
    } else if cp < 0x10000 {
        try out.Push(Trunc[u8](0xE0 | (cp >> 12)))
        try out.Push(Trunc[u8](0x80 | ((cp >> 6) & 0x3F)))
        try out.Push(Trunc[u8](0x80 | (cp & 0x3F)))
    } else {
        try out.Push(Trunc[u8](0xF0 | (cp >> 18)))
        try out.Push(Trunc[u8](0x80 | ((cp >> 12) & 0x3F)))
        try out.Push(Trunc[u8](0x80 | ((cp >> 6) & 0x3F)))
        try out.Push(Trunc[u8](0x80 | (cp & 0x3F)))
    }
}

// Appends a UTF-16 code unit / scalar to `out` in canonical WTF-8, combining adjacent surrogate pairs.
PushWtf8Unit(out: mut List[u8], pending_lead: mut u32, unit: u32): OutOfMemory!void {
    if *pending_lead != 0 {
        if unit >= 0xDC00 && unit <= 0xDFFF {
            cp := 0x10000 + ((*pending_lead - 0xD800) << 10) + (unit - 0xDC00)
            *pending_lead = 0
            try PushUtf8Bytes(out, cp)
            return
        }
        old := *pending_lead
        *pending_lead = 0
        try PushUtf8Bytes(out, old)
    }
    if unit >= 0xD800 && unit <= 0xDBFF {
        *pending_lead = unit
        return
    }
    try PushUtf8Bytes(out, unit)
}

FlushWtf8Unit(out: mut List[u8], pending_lead: mut u32): OutOfMemory!void {
    if *pending_lead != 0 {
        old := *pending_lead
        *pending_lead = 0
        try PushUtf8Bytes(out, old)
    }
}

/// Decodes an `Ident` or `PrivateIdent` token (resolving any `\u` escapes) into a UTF-8 `str`.
export CookIdentifier(a: &Arena, src: []u8, tok: Token): LexResultError!str from a, src {
    s := int(tok.start)
    e := s + int(tok.len)
    if s < 0 || e > src.Len() {
        fail LexError(kind: LexErrorKind.InvalidUnicodeIdent, pos: tok.start)
    }
    start_off := if tok.kind == TokenKind.PrivateIdent && s < e { s + 1 } else { s }
    // Without escapes the name is its source bytes: a view, no copy (the hot case).
    if !tok.HasEscape() {
        return str.From(src[start_off..e]) else {
            fail LexError(kind: LexErrorKind.InvalidUnicodeIdent, pos: tok.start)
        }
    }
    var out := List[u8].New(a)
    var i := start_off
    for i < e {
        if src[i] == 0x5C {
            epos := Trunc[u32](i)
            i += 2 // skip '\u'
            if i < e && src[i] == 0x7B {
                i += 1
                var val: u32 = 0
                for i < e && src[i] != 0x7D {
                    val = (val << 4) | HexByteVal(src[i])
                    i += 1
                }
                i += 1 // skip '}'
                try PushUtf8Bytes(mut out, val)
            } else if i + 4 <= e {
                var val: u32 = 0
                for k in 0..4 {
                    val = (val << 4) | HexByteVal(src[i + k])
                }
                i += 4
                try PushUtf8Bytes(mut out, val)
            } else {
                fail LexError(kind: LexErrorKind.InvalidUnicodeIdent, pos: epos)
            }
        } else {
            try out.Push(src[i])
            i += 1
        }
    }
    res := str.From(out.Done()[..]) else {
        fail LexError(kind: LexErrorKind.InvalidUnicodeIdent, pos: tok.start)
    }
    return res
}

/// Checks whether an escaped `Ident` token decodes to a reserved keyword.
export CheckEscapedKeyword(a: &Arena, src: []u8, tok: Token): LexResultError!(is_keyword: bool, kw_class: KeywordClass) {
    if !tok.HasEscape() {
        return (is_keyword: false, kw_class: KeywordClass.NotKeyword)
    }
    cooked := try CookIdentifier(a, src, tok)
    cls := ClassifyWord(cooked)
    is_kw := match cls.kw_class {
        .NotKeyword | .ContextualKeyword { false }
        _ { true }
    }
    return (is_keyword: is_kw, kw_class: cls.kw_class)
}

/// Computes the cooked WTF-8 byte value of a `TokenKind.String` token.
export CookString(a: &Arena, src: []u8, tok: Token): LexResultError![]u8 from a {
    s := int(tok.start) + 1
    e := int(tok.start) + int(tok.len) - 1
    if s < 1 || e < s || e + 1 > src.Len() {
        fail LexError(kind: LexErrorKind.UnterminatedString, pos: tok.start)
    }
    if !tok.HasEscape() {
        out := try a.Slice[u8](e - s)
        for i in 0..e - s {
            out[i] = src[s + i]
        }
        return out[..]
    }
    var out := List[u8].New(a)
    var pending_lead: u32 = 0
    var i := s
    for i < e {
        c := src[i]
        if c != 0x5C {
            if c < 0x80 {
                try PushWtf8Unit(mut out, mut pending_lead, u32(c))
                i += 1
            } else {
                dec := DecodeWtf8At(src, i)
                try PushWtf8Unit(mut out, mut pending_lead, dec.cp)
                i += dec.n
            }
            continue
        }
        i += 1 // skip '\'
        if i >= e {
            break
        }
        lt := LineTerminatorLenAt(src, i)
        if lt > 0 {
            // LineContinuation
            i += lt
            continue
        }
        esc := src[i]
        if esc == 0x6E {
            try PushWtf8Unit(mut out, mut pending_lead, 0x0A)
            i += 1
        } else if esc == 0x72 {
            try PushWtf8Unit(mut out, mut pending_lead, 0x0D)
            i += 1
        } else if esc == 0x74 {
            try PushWtf8Unit(mut out, mut pending_lead, 0x09)
            i += 1
        } else if esc == 0x62 {
            try PushWtf8Unit(mut out, mut pending_lead, 0x08)
            i += 1
        } else if esc == 0x66 {
            try PushWtf8Unit(mut out, mut pending_lead, 0x0C)
            i += 1
        } else if esc == 0x76 {
            try PushWtf8Unit(mut out, mut pending_lead, 0x0B)
            i += 1
        } else if esc == 0x78 && i + 2 < e {
            v := (HexByteVal(src[i + 1]) << 4) | HexByteVal(src[i + 2])
            try PushWtf8Unit(mut out, mut pending_lead, v)
            i += 3
        } else if esc == 0x75 {
            i += 1
            if i < e && src[i] == 0x7B {
                i += 1
                var val: u32 = 0
                for i < e && src[i] != 0x7D {
                    val = (val << 4) | HexByteVal(src[i])
                    i += 1
                }
                i += 1
                try PushWtf8Unit(mut out, mut pending_lead, val)
            } else if i + 4 <= e {
                var val: u32 = 0
                for k in 0..4 {
                    val = (val << 4) | HexByteVal(src[i + k])
                }
                try PushWtf8Unit(mut out, mut pending_lead, val)
                i += 4
            }
        } else if esc >= 0x30 && esc <= 0x37 {
            var val := u32(esc - 0x30)
            i += 1
            if i < e && IsOctalByte(src[i]) {
                val = val * 8 + u32(src[i] - 0x30)
                i += 1
                if esc <= 0x33 && i < e && IsOctalByte(src[i]) {
                    val = val * 8 + u32(src[i] - 0x30)
                    i += 1
                }
            }
            try PushWtf8Unit(mut out, mut pending_lead, val)
        } else if esc < 0x80 {
            try PushWtf8Unit(mut out, mut pending_lead, u32(esc))
            i += 1
        } else {
            dec := DecodeWtf8At(src, i)
            try PushWtf8Unit(mut out, mut pending_lead, dec.cp)
            i += dec.n
        }
    }
    try FlushWtf8Unit(mut out, mut pending_lead)
    return out.Done()[..]
}

// Returns `[content_start..content_end]` inside a template token (excluding `` ` ``/`}` and `` ` ``/`${`).
TemplateContentBounds(tok: Token): (s: int, e: int) {
    s := int(tok.start) + 1
    end_tok := int(tok.start) + int(tok.len)
    e := match tok.kind {
        .TemplateHead | .TemplateMiddle { end_tok - 2 }
        _ { end_tok - 1 }
    }
    return (s: s, e: e)
}

/// Computes the raw template string (ECMA-262 12.9.6.1 TRV) with `<CR><LF>` and `<CR>` normalized to `<LF>`.
export RawTemplate(a: &Arena, src: []u8, tok: Token): OutOfMemory![]u8 from a {
    b := TemplateContentBounds(tok)
    if b.s < 0 || b.e < b.s || b.e > src.Len() {
        empty := try a.Slice[u8](0)
        return empty[..]
    }
    var out := List[u8].New(a)
    var i := b.s
    for i < b.e {
        c := src[i]
        if c == 0x0D {
            try out.Push(0x0A)
            if i + 1 < b.e && src[i + 1] == 0x0A {
                i += 2
            } else {
                i += 1
            }
            continue
        }
        try out.Push(c)
        i += 1
    }
    return out.Done()[..]
}

/// Computes the cooked template value (ECMA-262 12.9.6.1 TV) in canonical WTF-8,
/// returning `none` if the template chunk contains an invalid escape (`NotEscapeSequence`, valid for tagged templates).
export CookTemplate(a: &Arena, src: []u8, tok: Token): LexResultError!?[]u8 from a {
    if tok.HasInvalidTemplateEscape() {
        return none
    }
    b := TemplateContentBounds(tok)
    if b.s < 0 || b.e < b.s || b.e > src.Len() {
        empty := try a.Slice[u8](0)
        return some(empty[..])
    }
    var out := List[u8].New(a)
    var pending_lead: u32 = 0
    var i := b.s
    for i < b.e {
        c := src[i]
        if c == 0x0D {
            try PushWtf8Unit(mut out, mut pending_lead, 0x0A)
            if i + 1 < b.e && src[i + 1] == 0x0A {
                i += 2
            } else {
                i += 1
            }
            continue
        }
        if c != 0x5C {
            if c < 0x80 {
                try PushWtf8Unit(mut out, mut pending_lead, u32(c))
                i += 1
            } else {
                dec := DecodeWtf8At(src, i)
                try PushWtf8Unit(mut out, mut pending_lead, dec.cp)
                i += dec.n
            }
            continue
        }
        i += 1 // skip '\'
        if i >= b.e {
            break
        }
        lt := LineTerminatorLenAt(src, i)
        if lt > 0 {
            i += lt
            continue
        }
        esc := src[i]
        if esc == 0x6E {
            try PushWtf8Unit(mut out, mut pending_lead, 0x0A)
            i += 1
        } else if esc == 0x72 {
            try PushWtf8Unit(mut out, mut pending_lead, 0x0D)
            i += 1
        } else if esc == 0x74 {
            try PushWtf8Unit(mut out, mut pending_lead, 0x09)
            i += 1
        } else if esc == 0x62 {
            try PushWtf8Unit(mut out, mut pending_lead, 0x08)
            i += 1
        } else if esc == 0x66 {
            try PushWtf8Unit(mut out, mut pending_lead, 0x0C)
            i += 1
        } else if esc == 0x76 {
            try PushWtf8Unit(mut out, mut pending_lead, 0x0B)
            i += 1
        } else if esc == 0x30 {
            try PushWtf8Unit(mut out, mut pending_lead, 0)
            i += 1
        } else if esc == 0x78 && i + 2 < b.e {
            v := (HexByteVal(src[i + 1]) << 4) | HexByteVal(src[i + 2])
            try PushWtf8Unit(mut out, mut pending_lead, v)
            i += 3
        } else if esc == 0x75 {
            i += 1
            if i < b.e && src[i] == 0x7B {
                i += 1
                var val: u32 = 0
                for i < b.e && src[i] != 0x7D {
                    val = (val << 4) | HexByteVal(src[i])
                    i += 1
                }
                i += 1
                try PushWtf8Unit(mut out, mut pending_lead, val)
            } else if i + 4 <= b.e {
                var val: u32 = 0
                for k in 0..4 {
                    val = (val << 4) | HexByteVal(src[i + k])
                }
                try PushWtf8Unit(mut out, mut pending_lead, val)
                i += 4
            }
        } else if esc < 0x80 {
            try PushWtf8Unit(mut out, mut pending_lead, u32(esc))
            i += 1
        } else {
            dec := DecodeWtf8At(src, i)
            try PushWtf8Unit(mut out, mut pending_lead, dec.cp)
            i += dec.n
        }
    }
    try FlushWtf8Unit(mut out, mut pending_lead)
    return some(out.Done()[..])
}

/// Extracts `(pattern_bytes, flags_bytes)` slices from a `TokenKind.RegExp` token.
export RegexParts(src: []u8, tok: Token): (pattern: []u8, flags: []u8) from src {
    s := int(tok.start) + 1
    slash := int(tok.aux)
    e := int(tok.start) + int(tok.len)
    if s < 1 || slash < s || slash + 1 > e || e > src.Len() {
        return (pattern: src[0..0], flags: src[0..0])
    }
    return (pattern: src[s..slash], flags: src[slash + 1..e])
}

/// Validates a `TokenKind.RegExp` token using `prism.regexp`.
export ValidateRegExpToken(a: &Arena, src: []u8, tok: Token): LexResultError!regexp.ParsedPattern from a {
    parts := RegexParts(src, tok)
    fstr := str.From(parts.flags) else {
        fail LexError(kind: LexErrorKind.InvalidRegExpFlags, pos: tok.aux + 1)
    }
    flags := regexp.ParseFlags(fstr) else err {
        match err {
            regexp.RegexParseError(kind: _, pos: p) {
                fail LexError(kind: LexErrorKind.InvalidRegExpFlags, pos: tok.aux + 1 + p)
            }
        }
    }
    parsed := regexp.ParseBytesWithFlags(a, parts.pattern, flags) else err {
        match err {
            OutOfMemory { fail OutOfMemory }
            regexp.RegexParseError(kind: _, pos: p) {
                fail LexError(kind: LexErrorKind.InvalidRegExpPattern, pos: tok.start + 1 + p)
            }
        }
    }
    return parsed
}

/// Scalar-only reference lexer for differential testing (classifies and scans without SIMD).
export ScanIdentScalarRef(src: []u8, pos: int): int {
    return ScanNextScalar(src, pos, ScanStopKind.StopNonIdent)
}
