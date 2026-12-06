// Why: Extracts block, statement, argument/array element, binary-operand, and literal-replacement edits from tokens.
// What: `Edit`, `Lit`, `Span`, `Cut`, `Put`, `Bodies`, `Units`, `Removal`, `Elements`, `ElementRemoval`, `OperandEdits`, `Unwraps`, and `Literals`.
// How: Represents every candidate transformation purely as byte offsets into the source slice so no edit borrows the input text.

import std.simd

/// A candidate edit: text[start..end] replaced by a literal (`0` or `""`,
/// or nothing) followed by text[keep_lo..keep_hi]. It holds offsets, not
/// slices, so it borrows no text.
struct Edit {
    start: int
    end: int
    lit: Lit
    keep_lo: int
    keep_hi: int
}

/// The literal an edit puts in.
enum Lit {
    None
    Zero
    Empty
}

// Cut is the edit that removes start..end.
Cut(start: int, end: int): Edit {
    return Edit(start: start, end: end, lit: Lit.None, keep_lo: 0, keep_hi: 0)
}

// Put is the edit that replaces start..end with lit.
Put(start: int, end: int, lit: Lit): Edit {
    return Edit(start: start, end: end, lit: lit, keep_lo: 0, keep_hi: 0)
}

/// A run of tokens lo..hi.
struct Span {
    lo: int
    hi: int
}

// The keywords no literal replaces, and after which a name is declared.
const Keywords = ["var", "let", "const", "function", "return", "if", "else", "for", "while", "do", "switch", "case", "default", "break", "continue", "throw", "try", "catch", "finally", "new", "delete", "typeof", "instanceof", "in", "of", "void", "this", "null", "true", "false", "class", "extends", "super", "yield", "async", "await", "with", "debugger", "import", "export"]

// The statement keywords whose statement ends at a brace group's end.
const BlockStatements = ["function", "if", "for", "while", "do", "try", "switch", "class"]

// The binary operators an operand edit splits at.
const BinaryOps = ["+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>", ">>>", "&&", "||", "??", "==", "!=", "===", "!==", "<", ">", "<=", ">=", "instanceof", "in"]

/// Word is token k's text.
Word(text: []u8, toks: []Tok, k: int): []u8 from text {
    return text[toks[k].start..toks[k].end]
}

// Is reports whether token k is the word or punctuator w.
Is(text: []u8, toks: []Tok, k: int, w: str): bool {
    return k >= 0 && k < toks.Len() && simd.Equal(Word(text, toks, k), w.AsBytes())
}

// IsOneOf reports whether token k is one of words.
IsOneOf(text: []u8, toks: []Tok, k: int, words: []str): bool {
    for w in words {
        if Is(text, toks, k, w) {
            return true
        }
    }
    return false
}

// IsOpen reports whether token k opens a paired bracket `c`.
IsOpen(toks: []Tok, k: int, c: u8): bool {
    return toks[k].kind == TokKind.Punct && toks[k].ch == c && toks[k].pair > k
}

/// IsBlock reports whether the `{` at k opens a block (statements), not
/// an object literal: at a statement's start, after `)`, `=>`, `else`,
/// `do`, `try` or `finally`, or after a case's `:`.
IsBlock(text: []u8, toks: []Tok, k: int): bool {
    if k == 0 {
        return true
    }
    p := k - 1
    if Is(text, toks, p, ";") || Is(text, toks, p, "{") || Is(text, toks, p, "}") || Is(text, toks, p, ")") || Is(text, toks, p, "=>") {
        return true
    }
    if IsOneOf(text, toks, p, ["else", "do", "try", "finally"][..]) {
        return true
    }
    if !Is(text, toks, p, ":") {
        return false
    }
    // `case <expr>:` or `default:`: look back to the clause's keyword.
    var j := p - 1
    for j >= 0 && j > p - 24 {
        if Is(text, toks, j, "case") || Is(text, toks, j, "default") {
            return true
        }
        if Is(text, toks, j, ";") || Is(text, toks, j, "{") || Is(text, toks, j, "}") || Is(text, toks, j, ",") {
            return false
        }
        j -= 1
    }
    return false
}

/// Bodies lists the token runs that hold statements: the whole program,
/// then every block's inside, in token order.
Bodies(a: &Arena, text: []u8, toks: []Tok): OutOfMemory![]Span from a {
    var out := List[Span].New(a)
    try out.Push(Span(lo: 0, hi: toks.Len()))
    for k in 0..toks.Len() {
        if IsOpen(toks, k, 0x7B) && IsBlock(text, toks, k) {
            try out.Push(Span(lo: k + 1, hi: toks[k].pair))
        }
    }
    return out.Done()[..]
}

/// Units splits a body into its statements.
Units(a: &Arena, text: []u8, toks: []Tok, body: Span): OutOfMemory![]Span from a {
    var out := List[Span].New(a)
    var i := body.lo
    for i < body.hi {
        end := StatementEnd(text, toks, i, body.hi)
        try out.Push(Span(lo: i, hi: end))
        i = end
    }
    return out.Done()[..]
}

// StatementEnd is the token after the statement that starts at `from`: a
// `;` at its own depth ends it, and so does the brace group of a block
// statement (if, for, function, ...) unless else, catch, finally or a
// do's while continues it.
StatementEnd(text: []u8, toks: []Tok, from: int, hi: int): int {
    var lead := from
    for lead + 1 < hi && toks[lead].kind == TokKind.Name && Is(text, toks, lead + 1, ":") && !IsOneOf(text, toks, lead, ["case", "default"][..]) {
        lead += 2
    }
    block := IsOneOf(text, toks, lead, BlockStatements[..]) || Is(text, toks, lead, "{")
    is_do := Is(text, toks, lead, "do")
    var i := from
    for i < hi {
        t := toks[i]
        if t.pair > i && (t.ch == 0x28 || t.ch == 0x5B || t.ch == 0x7B) {
            i = t.pair + 1
            if t.ch == 0x7B && block && !(IsOneOf(text, toks, i, ["else", "catch", "finally"][..]) || (is_do && Is(text, toks, i, "while"))) {
                return if i > hi { hi } else { i }
            }
            continue
        }
        i += 1
        if t.kind == TokKind.Punct && t.ch == 0x3B {
            return i
        }
    }
    return hi
}

/// Removal is the edit that removes tokens lo..hi and the spaces and the
/// one newline after them, so a removed statement leaves no blank line.
Removal(text: []u8, toks: []Tok, lo: int, hi: int): Edit {
    var end := toks[hi - 1].end
    for end < text.Len() && (text[end] == 0x20 || text[end] == 0x9 || text[end] == 0xD) {
        end += 1
    }
    if end < text.Len() && text[end] == 0xA {
        end += 1
    }
    var start := toks[lo].start
    for start > 0 && (text[start - 1] == 0x20 || text[start - 1] == 0x9) {
        start -= 1
    }
    return Cut(start, end)
}

/// Elements lists the comma-separated items of every bracket group that
/// is not a block: arguments, parameters, array elements, properties.
Elements(a: &Arena, text: []u8, toks: []Tok): OutOfMemory![]Span from a {
    var out := List[Span].New(a)
    for k in 0..toks.Len() {
        t := toks[k]
        if t.pair <= k || !(t.ch == 0x28 || t.ch == 0x5B || (t.ch == 0x7B && !IsBlock(text, toks, k))) {
            continue
        }
        var start := k + 1
        var i := k + 1
        for i <= t.pair {
            if i == t.pair || Is(text, toks, i, ",") {
                if i > start {
                    try out.Push(Span(lo: start, hi: i))
                }
                start = i + 1
                i += 1
                continue
            }
            i = if toks[i].pair > i { toks[i].pair + 1 } else { i + 1 }
        }
    }
    return out.Done()[..]
}

/// ElementRemoval removes an element and the comma after it, or before
/// it when it is the last.
ElementRemoval(text: []u8, toks: []Tok, e: Span): Edit {
    if e.hi < toks.Len() && Is(text, toks, e.hi, ",") {
        return Cut(toks[e.lo].start, toks[e.hi].end)
    }
    if e.lo > 0 && Is(text, toks, e.lo - 1, ",") {
        return Cut(toks[e.lo - 1].start, toks[e.hi - 1].end)
    }
    return Cut(toks[e.lo].start, toks[e.hi - 1].end)
}

/// OperandEdits adds, for each binary operator at the top of span, the
/// edits that keep only its left side and only its right side.
OperandEdits(text: []u8, toks: []Tok, span: Span, out: mut List[Edit]): OutOfMemory!void {
    var k := span.lo
    for k < span.hi {
        t := toks[k]
        if t.pair > k {
            k = t.pair + 1
            continue
        }
        if k > span.lo && k + 1 < span.hi && IsOneOf(text, toks, k, BinaryOps[..]) && EndsOperand(text, toks, k - 1) {
            try out.Push(Cut(toks[k - 1].end, toks[span.hi - 1].end))
            try out.Push(Cut(toks[span.lo].start, toks[k + 1].start))
        }
        k += 1
    }
}

// EndsOperand reports whether token k can end an operand, so the
// operator after it is binary, not unary.
EndsOperand(text: []u8, toks: []Tok, k: int): bool {
    t := toks[k]
    if t.kind != TokKind.Punct {
        return !IsOneOf(text, toks, k, ["return", "typeof", "void", "delete", "new", "in", "instanceof", "case"][..])
    }
    return t.ch == 0x29 || t.ch == 0x5D || t.ch == 0x7D
}

/// Unwraps adds, for each parenthesized expression that is not a call's
/// or a statement head's, the edit that drops its parentheses.
Unwraps(text: []u8, toks: []Tok, out: mut List[Edit]): OutOfMemory!void {
    for k in 0..toks.Len() {
        if !IsOpen(toks, k, 0x28) || (k > 0 && !Grouping(text, toks, k)) {
            continue
        }
        close := toks[k].pair
        if close == k + 1 {
            continue
        }
        try out.Push(Edit(start: toks[k].start, end: toks[close].end, lit: Lit.None, keep_lo: toks[k].end, keep_hi: toks[close].start))
    }
}

// Grouping reports whether the `(` at k groups an expression: no name,
// `)` or `]` before it makes it a call, and no keyword a statement head.
Grouping(text: []u8, toks: []Tok, k: int): bool {
    p := toks[k - 1]
    if p.kind == TokKind.Name {
        return IsOneOf(text, toks, k - 1, ["return", "typeof", "void", "delete", "in", "instanceof", "case", "throw"][..])
    }
    return !(p.kind == TokKind.Punct && (p.ch == 0x29 || p.ch == 0x5D))
}

/// Literals adds the edits that put a literal in place of an expression:
/// `0` for a call, a parenthesized group, an array or object literal, a
/// name or a number, `""` for a string or template. Larger expressions
/// come first.
Literals(text: []u8, toks: []Tok, out: mut List[Edit]): OutOfMemory!void {
    for k in 0..toks.Len() {
        t := toks[k]
        if t.kind == TokKind.Name && Callee(text, toks, k) {
            var end := k
            for end + 2 < toks.Len() && Is(text, toks, end + 1, ".") && toks[end + 2].kind == TokKind.Name {
                end += 2
            }
            if end + 1 < toks.Len() && IsOpen(toks, end + 1, 0x28) {
                try out.Push(Put(t.start, toks[toks[end + 1].pair].end, Lit.Zero))
            }
        } else if t.pair > k && t.ch != 0x7B && (k == 0 || Grouping(text, toks, k)) {
            try out.Push(Put(t.start, toks[t.pair].end, Lit.Zero))
        } else if t.pair > k && t.ch == 0x7B && !IsBlock(text, toks, k) {
            try out.Push(Put(t.start, toks[t.pair].end, Lit.Zero))
        }
    }
    for k in 0..toks.Len() {
        t := toks[k]
        w := Word(text, toks, k)
        match t.kind {
            .Name {
                if Reference(text, toks, k) {
                    try out.Push(Put(t.start, t.end, Lit.Zero))
                }
            }
            .Number {
                if !simd.Equal(w, b"0") {
                    try out.Push(Put(t.start, t.end, Lit.Zero))
                }
            }
            .String | .Template {
                if w.Len() > 2 {
                    try out.Push(Put(t.start, t.end, Lit.Empty))
                }
            }
            _ {}
        }
    }
}

// Callee reports whether the name at k starts an expression: not after a
// `.`, not a keyword, not the name a declaration declares.
Callee(text: []u8, toks: []Tok, k: int): bool {
    if IsOneOf(text, toks, k, Keywords[..]) {
        return false
    }
    if k == 0 {
        return true
    }
    return !(Is(text, toks, k - 1, ".") || IsOneOf(text, toks, k - 1, ["var", "let", "const", "function", "catch"][..]))
}

// Reference reports whether the name at k is a value a literal may
// replace: an expression start that is not called, assigned, a label or a
// property name.
Reference(text: []u8, toks: []Tok, k: int): bool {
    if !Callee(text, toks, k) {
        return false
    }
    n := k + 1
    if n < toks.Len() && (Is(text, toks, n, "(") || Is(text, toks, n, ":") || Is(text, toks, n, ".") || Is(text, toks, n, "=") || Is(text, toks, n, "++") || Is(text, toks, n, "--")) {
        return false
    }
    return !(k > 0 && (Is(text, toks, k - 1, "++") || Is(text, toks, k - 1, "--")))
}
