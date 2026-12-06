// Why: Coarse, panic-free JavaScript tokenizer and bracket matcher for the delta reducer.
// What: `TokKind`, `Tok`, `MaxTemplateNest`, `LongPuncts`, and `Lex`.
// How: Tokenizes strings, nested template literals, comments, regex literals, numbers, names, and operators, pairing matching delimiters by index.

import std.simd

/// What a token is.
enum TokKind {
    Name
    Number
    String
    Template
    Regex
    Punct
}

/// One token: its kind, its bytes start..end in the text, its first byte,
/// and for a bracket the index of its partner (-1 for any other token, or
/// an unpaired bracket).
struct Tok {
    kind: TokKind
    start: int
    end: int
    ch: u8
    pair: int
}

// The deepest template nesting the scan follows. SkipTemplate and
// SkipSubstitution call each other once per level, so past it the rest of
// the text is one token and no input runs them off the stack (G1: without
// the bound, 40,000 levels ended in a stack-limit panic). No program a
// person writes nests templates this deep.
const MaxTemplateNest = 256

// The punctuators of more than one byte, longest first, so the scan takes
// the longest that matches.
const LongPuncts = [">>>=", "...", "===", "!==", "**=", "<<=", ">>=", ">>>", "&&=", "||=", "??=", "=>", "==", "!=", "<=", ">=", "&&", "||", "??", "?.", "++", "--", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<", ">>", "**"]

/// Lex splits text into tokens and pairs its brackets. O(text); allocates
/// the tokens in a.
Lex(a: &Arena, text: []u8): OutOfMemory![]Tok from a {
    var toks := List[Tok].New(a)
    var open := List[int].New(a)
    var i := 0
    n := text.Len()
    for i < n {
        c := text[i]
        if c == 0x20 || c == 0x9 || c == 0xA || c == 0xD {
            i += 1
            continue
        }
        if c == 0x2F && i + 1 < n && (text[i + 1] == 0x2F || text[i + 1] == 0x2A) {
            i = SkipComment(text, i)
            continue
        }
        start := i
        var kind := TokKind.Punct
        if c == 0x22 || c == 0x27 {
            kind = TokKind.String
            i = SkipString(text, i)
        } else if c == 0x60 {
            kind = TokKind.Template
            i = SkipTemplate(text, i, 0)
        } else if IsDigit(c) || (c == 0x2E && i + 1 < n && IsDigit(text[i + 1])) {
            kind = TokKind.Number
            i = SkipNumber(text, i)
        } else if IsNameStart(c) {
            kind = TokKind.Name
            i = SkipName(text, i + 1)
        } else if c == 0x2F && RegexMayStart(toks.Items(), text) {
            kind = TokKind.Regex
            i = SkipRegex(text, i)
        } else {
            i = PunctEnd(text, i)
        }
        try toks.Push(Tok(kind: kind, start: start, end: i, ch: c, pair: -1))
        if kind == TokKind.Punct && i - start == 1 {
            try Pair(mut toks, mut open)
        }
    }
    return toks.Done()[..]
}

// Pair records the bracket just pushed: an opener goes on open, a closer
// takes the opener on top when the two match.
Pair(toks: mut List[Tok], open: mut List[int]): OutOfMemory!void {
    k := toks.Len() - 1
    c := toks[k].ch
    if c == 0x28 || c == 0x5B || c == 0x7B {
        try open.Push(k)
        return
    }
    want: u8 = match c {
        0x29 { 0x28 }
        0x5D { 0x5B }
        0x7D { 0x7B }
        _ { 0 }
    }
    if want == 0 || open.Len() == 0 {
        return
    }
    top := open[open.Len() - 1]
    if toks[top].ch != want {
        return
    }
    _ = open.Pop()
    items := toks.ItemsMut()
    items[top].pair = k
    items[k].pair = top
}

// IsDigit: an ASCII digit.
IsDigit(c: u8): bool {
    return c >= 0x30 && c <= 0x39
}

// IsNameStart: a byte that starts a name: a letter, `_`, `$`, or any
// byte of a non-ASCII scalar.
IsNameStart(c: u8): bool {
    return (c >= 0x41 && c <= 0x5A) || (c >= 0x61 && c <= 0x7A) || c == 0x5F || c == 0x24 || c >= 0x80
}

// SkipName passes the bytes of a name from i.
SkipName(text: []u8, from: int): int {
    var i := from
    for i < text.Len() && (IsNameStart(text[i]) || IsDigit(text[i])) {
        i += 1
    }
    return i
}

// SkipNumber passes a numeric literal from i: digits, letters (for
// prefixes, exponents and suffixes), `.`, `_`, and a sign after an
// exponent's `e`.
SkipNumber(text: []u8, from: int): int {
    var i := from
    for i < text.Len() {
        c := text[i]
        sign := (c == 0x2B || c == 0x2D) && (text[i - 1] == 0x65 || text[i - 1] == 0x45) && !(text[from] == 0x30 && i > from + 1 && (text[from + 1] == 0x78 || text[from + 1] == 0x58))
        if !(IsNameStart(c) || IsDigit(c) || c == 0x2E || sign) {
            break
        }
        i += 1
    }
    return i
}

// SkipComment passes a `//` or `/* */` comment that starts at i.
SkipComment(text: []u8, at: int): int {
    var i := at + 2
    if text[at + 1] == 0x2F {
        for i < text.Len() && text[i] != 0xA {
            i += 1
        }
        return i
    }
    for i + 1 < text.Len() && !(text[i] == 0x2A && text[i + 1] == 0x2F) {
        i += 1
    }
    return if i + 1 < text.Len() { i + 2 } else { text.Len() }
}

// SkipString passes a quoted string that starts at i, escapes included;
// an unterminated one ends at the line's end.
SkipString(text: []u8, at: int): int {
    delim := text[at]
    var i := at + 1
    for i < text.Len() && text[i] != delim && text[i] != 0xA {
        i += if text[i] == 0x5C { 2 } else { 1 }
    }
    return if i < text.Len() { i + 1 } else { text.Len() }
}

// SkipTemplate passes a template literal nested `nest` templates deep,
// following `${` ... `}` and any string, template or brace nesting inside
// it; past MaxTemplateNest it passes the rest of the text.
SkipTemplate(text: []u8, at: int, nest: int): int {
    if nest >= MaxTemplateNest {
        return text.Len()
    }
    var i := at + 1
    for i < text.Len() {
        c := text[i]
        if c == 0x5C {
            i += 2
        } else if c == 0x60 {
            return i + 1
        } else if c == 0x24 && i + 1 < text.Len() && text[i + 1] == 0x7B {
            i = SkipSubstitution(text, i + 2, nest)
        } else {
            i += 1
        }
    }
    return text.Len()
}

// SkipSubstitution passes the `${ ... }` body of a template nested `nest`
// deep, from i to past its `}`.
SkipSubstitution(text: []u8, from: int, nest: int): int {
    var depth := 1
    var i := from
    for i < text.Len() && depth > 0 {
        c := text[i]
        if c == 0x22 || c == 0x27 {
            i = SkipString(text, i)
            continue
        }
        if c == 0x60 {
            i = SkipTemplate(text, i, nest + 1)
            continue
        }
        if c == 0x7B {
            depth += 1
        } else if c == 0x7D {
            depth -= 1
        }
        i += 1
    }
    return i
}

// RegexMayStart: a `/` starts a regular expression literal when the
// token before it cannot end an expression.
RegexMayStart(toks: []Tok, text: []u8): bool {
    if toks.Len() == 0 {
        return true
    }
    last := toks[toks.Len() - 1]
    return match last.kind {
        .Name { IsOperatorWord(text[last.start..last.end]) }
        .Number | .String | .Template | .Regex { false }
        .Punct {
            c := text[last.start]
            !(last.end - last.start == 1 && (c == 0x29 || c == 0x5D || c == 0x7D))
        }
    }
}

// IsOperatorWord: a keyword after which an expression starts.
IsOperatorWord(w: []u8): bool {
    s := str.From(w) else {
        return false
    }
    return s == "return" || s == "typeof" || s == "case" || s == "in" || s == "of" || s == "new" || s == "delete" || s == "void" || s == "throw" || s == "instanceof"
}

// SkipRegex passes a regular expression literal and its flags.
SkipRegex(text: []u8, at: int): int {
    var i := at + 1
    var in_class := false
    for i < text.Len() && text[i] != 0xA {
        c := text[i]
        if c == 0x5C {
            i += 2
            continue
        }
        if c == 0x5B {
            in_class = true
        } else if c == 0x5D {
            in_class = false
        } else if c == 0x2F && !in_class {
            return SkipName(text, i + 1)
        }
        i += 1
    }
    // A backslash at the end steps one past it.
    return if i > text.Len() { text.Len() } else { i }
}

// PunctEnd is the end of the punctuator at i: the longest of LongPuncts
// that matches, or one byte.
PunctEnd(text: []u8, at: int): int {
    rest := text[at..]
    for p in LongPuncts {
        pb := p.AsBytes()
        if pb[0] == rest[0] && rest.Len() >= pb.Len() && simd.Equal(rest[..pb.Len()], pb) {
            return at + pb.Len()
        }
    }
    return at + 1
}
