// Why: Zero-allocation line, token, call-span, and comment-block scanning helpers for `oct_lint`.
// What: `LineEnd`, `LineAt`, `IsCommentOnly`, `IsTestBlockStart`, `FindCode`, `CallSpan`, `NextCall`, `QualifierOf`, `FindQualified`, `ImportedAs`, `TopDecl`, `CommentBlock`, `IdentEndingAt`, `IdentStartingAt`, `CalleeBefore`, and `EnclosingParen`.
// How: Operates strictly by slicing into the source string so lint rules allocate only when emitting findings.

// LineEnd returns the index of the LF that ends the line starting at `pos`, or text.Len().
LineEnd(text: str, pos: int): int {
    bs := text.AsBytes()
    var i := pos
    for i < bs.Len() && bs[i] != ByteLf {
        i += 1
    }
    return i
}

// LineAt returns text[pos..end] without a trailing CR.
LineAt(text: str, pos: int, end: int): str from text {
    if end > pos && text.AsBytes()[end - 1] == ByteCr {
        return text[pos..end - 1]
    }
    return text[pos..end]
}

// IsCommentOnly returns true if the line holds only a `//` comment.
IsCommentOnly(line: str): bool {
    return HasPrefix(TrimSpace(line), "//")
}

// IsTestBlockStart recognizes Mk's `test` block header keyword before its string name.
IsTestBlockStart(code: str): bool {
    if !HasPrefix(code, "test") {
        return false
    }
    if code.Len() == 4 {
        return true
    }
    next := code.AsBytes()[4]
    return IsSpace(next) || next == ByteLf || next == ByteQuote || HasPrefix(code[4..code.Len()], "//")
}

// FindCode finds `needle` in `code` at or after `start`, outside double-quoted strings, in one pass; a `whole`
// match is a whole identifier, and a member after a `.` only if `after_dot`; -1 if absent.
FindCode(code: str, needle: str, start: int, whole: bool, after_dot: bool): int {
    bs := code.AsBytes()
    nb := needle.AsBytes()
    var in_str := false
    var i := 0
    for i < bs.Len() {
        b := bs[i]
        if in_str {
            if b == ByteBackslash {
                i += 2
                continue
            }
            if b == ByteQuote {
                in_str = false
            }
            i += 1
            continue
        }
        if b == ByteQuote {
            in_str = true
            i += 1
            continue
        }
        if i >= start && BytesMatchAt(bs, i, nb) && (!whole || IsWordAt(bs, i, nb.Len(), after_dot)) {
            return i
        }
        i += 1
    }
    return -1
}

// IsWordAt returns true if the `n` bytes at `i` are a whole identifier, and not a member after a `.` unless
// `after_dot`.
IsWordAt(bs: []u8, i: int, n: int, after_dot: bool): bool {
    end := i + n
    prev_ok := i == 0 || (!IsIdentByte(bs[i - 1]) && (after_dot || bs[i - 1] != ByteDot))
    return prev_ok && (end >= bs.Len() || !IsIdentByte(bs[end]))
}

// FindCodeSub finds `needle` in `code` at or after `start`, outside double-quoted strings; -1 if absent.
FindCodeSub(code: str, needle: str, start: int): int {
    return FindCode(code, needle, start, false, true)
}

// FindCodeWord finds `word` as a whole identifier in `code` at or after `start`, outside strings; -1 if absent.
FindCodeWord(code: str, word: str, start: int): int {
    return FindCode(code, word, start, true, true)
}

// FindLocalWord finds local `word` in `code` at or after `start`: a whole identifier, outside strings, and not a
// member after a `.` (`x.a` is not local `a`); -1 if absent.
FindLocalWord(code: str, word: str, start: int): int {
    return FindCode(code, word, start, true, false)
}

// The span of a called name in a line of code; `start` is -1 when there is none.
struct CallSpan {
    start: int
    end: int
}

// NextCall returns the span of the next called name at or after `pos` in `code`, outside strings: an identifier
// that a `(` follows, after one optional generic argument list (`F[T](`). `pos` is 0 or the end of a span this
// returned, so it is never inside a string.
NextCall(code: str, pos: int): CallSpan {
    bs := code.AsBytes()
    var in_str := false
    var i := pos
    for i < bs.Len() {
        b := bs[i]
        if in_str {
            if b == ByteBackslash {
                i += 2
                continue
            }
            in_str = b != ByteQuote
            i += 1
            continue
        }
        if b == ByteQuote {
            in_str = true
            i += 1
            continue
        }
        if !IsIdentStart(b) || (i > 0 && IsIdentByte(bs[i - 1])) {
            i += 1
            continue
        }
        var end := i + 1
        for end < bs.Len() && IsIdentByte(bs[end]) {
            end += 1
        }
        after := SkipBrackets(code, end)
        if after < bs.Len() && bs[after] == ByteLParen {
            return CallSpan(start: i, end: end)
        }
        i = end
    }
    return CallSpan(start: -1, end: bs.Len())
}

// QualifierOf returns the module or receiver that qualifies the name starting at `start` (`cage` in
// `cage.ReadU32`), or "" if no `.` precedes it.
QualifierOf(code: str, start: int): str from code {
    if start < 2 || code.AsBytes()[start - 1] != ByteDot {
        return ""
    }
    return IdentEndingAt(code, start - 1)
}

// FindQualified finds `name` in `code` as a whole identifier qualified by `qual` (`mem.Custom`), or with any
// qualifier or none when `qual` is ""; -1 if absent.
FindQualified(code: str, name: str, qual: str): int {
    var at := FindCodeWord(code, name, 0)
    for at >= 0 {
        if qual.Len() == 0 || QualifierOf(code, at) == qual {
            return at
        }
        at = FindCodeWord(code, name, at + name.Len())
    }
    return -1
}

// ImportedAs returns the name file `text` reaches module `path` (`std.mem`) by: `x` after `import x = <path>`, else
// the path's last segment (e.g. `mem`).
ImportedAs(text: str, path: str): str from text, path {
    bs := text.AsBytes()
    var at := FindSub(text, path, 0)
    for at >= 0 {
        var start := at
        for start > 0 && bs[start - 1] != ByteLf {
            start -= 1
        }
        code := TrimSpace(StripLineComment(LineAt(text, start, LineEnd(text, at))))
        eq := FindByteFrom(code, ByteEq, 0)
        if eq > 7 && HasPrefix(code, "import ") && ParseImportTarget(code) == path {
            return TrimSpace(code[7..eq])
        }
        at = FindSub(text, path, at + path.Len())
    }
    var dot := path.Len()
    for dot > 0 && path.AsBytes()[dot - 1] != ByteDot {
        dot -= 1
    }
    return path[dot..path.Len()]
}

// Where a line sits among a file's top-level declarations: the brace depth, the open parentheses of a top-level
// header that spans lines (`test "x" (` ... `) {`), and whether the declaration is a `test` block.
struct TopDecl {
    depth: int
    header: int
    in_test: bool
}

// TopDecl.Enter takes a line's code (comment stripped, trimmed) before a rule reads it: outside every declaration, a
// `test` line starts a test, and any other line outside an open header starts another declaration. A `test` line
// also closes a header a stray parenthesis left open (one in a `"""` string the line reader cannot see).
TopDecl.Enter(mut self, code: str) {
    if self.depth != 0 {
        return
    }
    if IsTestBlockStart(code) {
        self.in_test = true
        self.header = 0
    } else if self.header == 0 {
        self.in_test = false
    }
}

// TopDecl.Leave counts the line's top-level parentheses and its braces after the rule read it; the declaration ends
// when its braces close outside an open header.
TopDecl.Leave(mut self, code: str) {
    if self.depth == 0 {
        self.header += CountParens(code)
        if self.header < 0 {
            self.header = 0
        }
    }
    self.depth += CountBraces(code)
    if self.depth <= 0 {
        self.depth = 0
        self.in_test = self.in_test && self.header > 0
    }
}

// The run of comment-only lines directly above the current line of a file, as offsets into its text (lo < 0:
// none).
struct CommentBlock {
    lo: int
    hi: int
}

// CommentBlock.Note records a line that holds no code: a comment-only line extends the block, a blank one ends it.
CommentBlock.Note(mut self, line: str, line_pos: int) {
    if !IsCommentOnly(line) {
        self.lo = -1
        return
    }
    if self.lo < 0 {
        self.lo = line_pos
    }
    self.hi = line_pos + line.Len()
}

// CommentBlock.Take returns the block above a code line in `text` ("" if none) and starts the next one.
CommentBlock.Take(mut self, text: str): str from text {
    block := if self.lo >= 0 { text[self.lo..self.hi] } else { "" }
    self.lo = -1
    return block
}

// IdentEndingAt returns the identifier that ends at `end` (exclusive) in `code`, or "".
IdentEndingAt(code: str, end: int): str from code {
    bs := code.AsBytes()
    var start := end
    for start > 0 && IsIdentByte(bs[start - 1]) {
        start -= 1
    }
    return code[start..end]
}

// IdentStartingAt returns the identifier that starts at `pos` in `code`, or "".
IdentStartingAt(code: str, pos: int): str from code {
    bs := code.AsBytes()
    var end := pos
    for end < bs.Len() && IsIdentByte(bs[end]) {
        end += 1
    }
    return code[pos..end]
}

// CalleeBefore returns the name of the function called by the `(` at `paren`: the identifier before it,
// skipping one generic argument list (`F[T](`); "" if `(` does not follow a name.
CalleeBefore(code: str, paren: int): str from code {
    bs := code.AsBytes()
    var end := paren
    if end > 0 && bs[end - 1] == ByteRBracket {
        var depth := 0
        var k := end - 1
        for k >= 0 {
            if bs[k] == ByteRBracket {
                depth += 1
            } else if bs[k] == ByteLBracket {
                depth -= 1
                if depth == 0 {
                    break
                }
            }
            k -= 1
        }
        if k <= 0 {
            return ""
        }
        end = k
    }
    return IdentEndingAt(code, end)
}

// EnclosingParen returns the index of the unmatched `(` that encloses `pos` on this line, or -1.
EnclosingParen(code: str, pos: int): int {
    bs := code.AsBytes()
    var depth := 0
    var k := pos - 1
    for k >= 0 {
        b := bs[k]
        if b == ByteRParen {
            depth += 1
        } else if b == ByteLParen {
            if depth == 0 {
                return k
            }
            depth -= 1
        }
        k -= 1
    }
    return -1
}

// SkipBrackets returns the index just past the `[...]` group starting at `pos`, or `pos` if none starts there.
SkipBrackets(code: str, pos: int): int {
    bs := code.AsBytes()
    if pos >= bs.Len() || bs[pos] != ByteLBracket {
        return pos
    }
    var depth := 0
    var k := pos
    for k < bs.Len() {
        if bs[k] == ByteLBracket {
            depth += 1
        } else if bs[k] == ByteRBracket {
            depth -= 1
            if depth == 0 {
                return k + 1
            }
        }
        k += 1
    }
    return pos
}

// DeclName returns the name of the function or method a top-level line declares (`export T[E].Get(` gives
// `Get`, `F[T](` gives `F`) and its owner type (`T`, or ""), or ("", "") if the line declares no function.
DeclName(code: str): (name: str, owner: str) from code {
    var s := code
    if HasPrefix(s, "export ") {
        s = TrimSpace(s[7..s.Len()])
    }
    bs := s.AsBytes()
    if bs.Len() == 0 || !IsIdentStart(bs[0]) {
        return (name: "", owner: "")
    }
    var owner := ""
    var i := 0
    for {
        id := IdentStartingAt(s, i)
        if id.Len() == 0 {
            return (name: "", owner: "")
        }
        after := SkipBrackets(s, i + id.Len())
        if after < bs.Len() && bs[after] == ByteDot {
            owner = id
            i = after + 1
            continue
        }
        if after < bs.Len() && bs[after] == ByteLParen {
            return (name: id, owner: owner)
        }
        return (name: "", owner: "")
    }
}
