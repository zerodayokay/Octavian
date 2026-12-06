// Why: Enforces the `jit-disp` rule forbidding raw integer literals in `oct_jit` memory displacements outside `oct_jit.layout`.
// What: `JitMember`, `JitDispName`, `AssignOps`, `DispFn`, `CheckJitDispWorkspace`, and displacement-expression helpers.
// How: Collects `disp` parameter signatures from `masm`/`masm_x64`, blanks comments/strings/`test` blocks, and flags literal displacements in `Mem` struct literals, field assignments, or `disp` arguments.

const JitMember: str = "oct_jit"
const JitDispName: str = "disp"
const JitDispWhat: str = "J4: integer literal in a memory displacement outside oct_jit.layout"
const JitDispFix: str = "name the offset in oct_jit.layout"

// Mk's assignment operators.
const AssignOps: [14]str = ["=", "+=", "-=", "*=", "/=", "%=", "+%=", "-%=", "*%=", "<<=", ">>=", "&=", "|=", "^="]

// Triple-quote delimiter for multi-line string literals.
const TripleQuote: str = "\"\"\""

// A masm function or method with a displacement parameter: its name, its owner type ("" for a free function),
// whether it takes `self` (then any receiver calls it), and the index of `disp` among the arguments a call passes.
struct DispFn {
    name: str
    owner: str
    has_self: bool
    index: int
}

// IsMasmModule is true for the modules whose declarations are the masm operand API: oct_jit.masm_x64 and oct_jit.masm.
IsMasmModule(sf: &SourceFile): bool {
    return sf.member == JitMember && (sf.mod_dir == "masm_x64" || sf.mod_dir == "masm")
}

// IsDispChecked is true for the files the rule reads: oct_jit's, outside layout, its tests and generator stubs.
IsDispChecked(sf: &SourceFile): bool {
    return sf.member == JitMember && sf.mod_dir != "layout" && !sf.is_test && !sf.is_stub
}

// CheckJitDispWorkspace blanks every file the rule reads once, reads the displacement parameters declared in
// masm_x64 and masm from those copies, then checks every copy.
CheckJitDispWorkspace(a: &Arena into findings, files: []SourceFile, findings: mut List[Finding]): OutOfMemory!void {
    // codes[k] is the blanked text of files[k], "" for a file the rule does not read.
    var codes := List[str].New(a)
    var fns := List[DispFn].New(a)
    for sf in files {
        code := if IsDispChecked(&sf) { try CodeOnly(a, sf.text) } else { "" }
        try codes.Push(code)
        if IsMasmModule(&sf) {
            try CollectDispFns(a, code, mut fns)
        }
    }
    for k in 0..files.Len() {
        code := codes.Items()[k]
        if code.Len() > 0 {
            try CheckJitDispCode(a, &files[k], code, fns.Items(), findings)
        }
    }
}

// CheckJitDispCode reports every integer literal in a displacement of code, the blanked text of sf: a `disp` field
// set or assigned, or the `disp` argument of a call of one of fns.
CheckJitDispCode(a: &Arena into findings, sf: &SourceFile, code: str, fns: []DispFn, findings: mut List[Finding]): OutOfMemory!void {
    bs := code.AsBytes()
    var i := 0
    for i < bs.Len() {
        if !IsIdentStart(bs[i]) || (i > 0 && IsIdentByte(bs[i - 1])) {
            i += 1
            continue
        }
        end := i + IdentStartingAt(code, i).Len()
        at := DispAt(code, i, end)
        if at >= 0 {
            try ReportDispLiteral(a, sf, code, at, findings)
        } else if fn_i := FindDispCall(code, i, end, fns) {
            if arg := NthArg(code, SkipBrackets(code, end), fns[fn_i].index) {
                try ReportDispLiteral(a, sf, code, arg, findings)
            }
        }
        i = end
    }
}

// DispAt is where the displacement expression begins when code[i..end] is the word `disp` that sets one, or -1:
// after the single `:` of a field (`disp: 8`), or after any assignment operator that sets a `.disp` field
// (`m.disp = 8`, `+=`, `+%=`, `<<=` and the rest; `m.disp == 8` and `m.disp <= 8` read it).
DispAt(code: str, i: int, end: int): int {
    if code[i..end] != JitDispName {
        return -1
    }
    bs := code.AsBytes()
    p := SkipSpaces(bs, end)
    if p >= bs.Len() {
        return -1
    }
    if i > 0 && bs[i - 1] == ByteDot {
        n := AssignLen(bs, p)
        return if n > 0 { p + n } else { -1 }
    }
    next := if p + 1 < bs.Len() { bs[p + 1] } else { ByteSpace }
    return if bs[p] == ByteColon && next != ByteColon { p + 1 } else { -1 }
}

// AssignLen is the length of the assignment operator at bs[p], or 0: `==`, `!=`, `<=`, `>=`, `<`, `>`, `<<` and `>>`
// assign nothing.
AssignLen(bs: []u8, p: int): int {
    for op in AssignOps {
        ob := op.AsBytes()
        after := p + ob.Len()
        if BytesMatchAt(bs, p, ob) && (after >= bs.Len() || bs[after] != ByteEq) {
            return ob.Len()
        }
    }
    return 0
}

// SkipSpaces is the first index at or after pos that is not a space or tab.
SkipSpaces(bs: []u8, pos: int): int {
    var p := pos
    for p < bs.Len() && (bs[p] == ByteSpace || bs[p] == ByteTab) {
        p += 1
    }
    return p
}

// SkipBlank is the first index at or after pos that is not a space, tab, CR or LF.
SkipBlank(bs: []u8, pos: int): int {
    var p := pos
    for p < bs.Len() && (IsSpace(bs[p]) || bs[p] == ByteLf) {
        p += 1
    }
    return p
}

// FindDispCall is the index in fns of the function the call at code[i..end] names, or none: the name must be
// followed by `(` (after one generic list), and qualified by the owner type for a static method.
FindDispCall(code: str, i: int, end: int, fns: []DispFn): ?int {
    paren := SkipBrackets(code, end)
    if paren >= code.Len() || code.AsBytes()[paren] != ByteLParen {
        return none
    }
    name := code[i..end]
    for k in 0..fns.Len() {
        f := &fns[k]
        if name != f.name {
            continue
        }
        if f.owner.Len() == 0 || f.has_self || QualifierOf(code, i) == f.owner {
            return some(k)
        }
    }
    return none
}

// NthArg is the start of argument n of the call whose `(` is at paren, or none when it has fewer.
NthArg(code: str, paren: int, n: int): ?int {
    if n == 0 {
        return some(paren + 1)
    }
    bs := code.AsBytes()
    var depth := 0
    var arg := 0
    for p in paren + 1..bs.Len() {
        b := bs[p]
        if b == ByteLParen || b == ByteLBracket || b == ByteLBrace {
            depth += 1
        } else if b == ByteRParen || b == ByteRBracket || b == ByteRBrace {
            if depth == 0 {
                return none
            }
            depth -= 1
        } else if b == ByteComma && depth == 0 {
            arg += 1
            if arg == n {
                return some(p + 1)
            }
        }
    }
    return none
}

// ExprEnd is the end of the expression starting at pos: the `,`, closing bracket or newline at its own depth.
ExprEnd(bs: []u8, pos: int): int {
    var depth := 0
    for p in pos..bs.Len() {
        b := bs[p]
        if b == ByteLParen || b == ByteLBracket || b == ByteLBrace {
            depth += 1
        } else if b == ByteRParen || b == ByteRBracket || b == ByteRBrace {
            if depth == 0 {
                return p
            }
            depth -= 1
        } else if depth == 0 && (b == ByteComma || b == ByteLf) {
            return p
        }
    }
    return bs.Len()
}

// ReportDispLiteral reports the first integer literal of the expression starting at pos, if it has one. An array type
// (`disp: [2]i32`, a declaration) is no displacement.
ReportDispLiteral(a: &Arena into findings, sf: &SourceFile, code: str, pos: int, findings: mut List[Finding]): OutOfMemory!void {
    bs := code.AsBytes()
    start := SkipBlank(bs, pos)
    if start < bs.Len() && bs[start] == ByteLBracket {
        return
    }
    for p in start..ExprEnd(bs, start) {
        if IsDigit(bs[p]) && (p == 0 || !IsIdentByte(bs[p - 1]) && bs[p - 1] != ByteDot) {
            msg := try a.Fmt("{w} (`{l}`); {f}", (w: JitDispWhat, l: IdentStartingAt(code, p), f: JitDispFix))
            try AddFinding(a, findings, "jit-disp", sf.rel_path, LineOf(bs, p), msg)
            return
        }
    }
}

// LineOf is the 1-based line of offset pos.
LineOf(bs: []u8, pos: int): int {
    var n := 1
    for p in 0..pos {
        if bs[p] == ByteLf {
            n += 1
        }
    }
    return n
}

// CollectDispFns appends to fns every top-level function or method of code (a masm module's blanked text) with a
// parameter named `disp`.
CollectDispFns(a: &Arena into fns, code: str, fns: mut List[DispFn]): OutOfMemory!void {
    bs := code.AsBytes()
    var depth := 0
    var line_start := true
    for p in 0..bs.Len() {
        b := bs[p]
        if line_start && depth == 0 && IsIdentStart(b) {
            decl := try DeclDispFn(a, code, p)
            if f := decl {
                try fns.Push(f)
            }
        }
        line_start = b == ByteLf
        if b == ByteLBrace {
            depth += 1
        } else if b == ByteRBrace && depth > 0 {
            depth -= 1
        }
    }
}

// DeclDispFn reads the declaration starting at p, at the start of a top-level line: none unless it declares a
// function or method with a `disp` parameter.
DeclDispFn(a: &Arena, code: str, p: int): OutOfMemory!?DispFn from a {
    line := code[p..LineEnd(code, p)]
    (name, owner) := DeclName(line)
    if name.Len() == 0 {
        return none
    }
    bs := code.AsBytes()
    var has_self := false
    var index := 0
    var q := p + FindByteFrom(line, ByteLParen, 0) + 1
    for {
        q = SkipBlank(bs, q)
        if q >= bs.Len() || bs[q] == ByteRParen {
            return none
        }
        pend := ExprEnd(bs, q)
        pname := ParamName(code, q, pend)
        if index == 0 && pname == "self" {
            has_self = true
        } else if pname == JitDispName {
            return some(DispFn(name: try DupStr(a, name), owner: try DupStr(a, owner), has_self: has_self, index: if has_self { index - 1 } else { index }))
        }
        index += 1
        if pend >= bs.Len() || bs[pend] != ByteComma {
            return none
        }
        q = pend + 1
    }
}

// ParamName is the name a parameter declares in code[q..end]: the last identifier before its `:` (`self` for
// `mut self` or `&self`).
ParamName(code: str, q: int, end: int): str from code {
    bs := code.AsBytes()
    var c := q
    for c < end && bs[c] != ByteColon {
        c += 1
    }
    var e := c
    for e > q && !IsIdentByte(bs[e - 1]) {
        e -= 1
    }
    return IdentEndingAt(code[q..e], e - q)
}

// CodeOnly copies text with each `//` comment, the inside of each string and character literal, and each top-level
// `test` block blanked to spaces, its newlines kept, so offsets and line numbers match text.
CodeOnly(a: &Arena, text: str): OutOfMemory!str from a {
    src := text.AsBytes()
    var out := List[u8].New(a)
    try out.Resize(src.Len(), ByteSpace)
    dst := out.Done()
    var open_q: u8 = 0
    var raw_string := false
    var depth := 0
    var in_test := false
    var line_start := true
    // Skip a leading UTF-8 BOM when checking line start.
    var i := if HasPrefix(text, "\u{FEFF}") { 3 } else { 0 }
    for i < src.Len() {
        b := src[i]
        if b == ByteLf {
            dst[i] = b
            line_start = true
            open_q = 0
            i += 1
            continue
        }
        if open_q != 0 {
            if b == ByteBackslash && !raw_string {
                i += 2
                continue
            }
            if b == open_q {
                open_q = 0
                dst[i] = b
            }
            i += 1
            continue
        }
        if b == ByteSlash && i + 1 < src.Len() && src[i + 1] == ByteSlash {
            for i < src.Len() && src[i] != ByteLf {
                i += 1
            }
            continue
        }
        // A brace inside a `"""` string would move the depth, and so the end of a `test` block.
        if b == ByteQuote && BytesMatchAt(src, i, TripleQuote.AsBytes()) {
            i = BlankMultiLine(src, dst, i)
            line_start = false
            continue
        }
        if line_start && depth == 0 && IsTestBlockStart(text[i..src.Len()]) {
            in_test = true
        }
        line_start = line_start && IsSpace(b)
        if b == ByteLBrace {
            depth += 1
        } else if b == ByteRBrace && depth > 0 {
            depth -= 1
            if depth == 0 && in_test {
                in_test = false
                i += 1
                continue
            }
        }
        if b == ByteQuote || b == 39 {
            open_q = b
            raw_string = b == ByteQuote && i > 0 && src[i - 1] == b'r' && IsWordAt(src, i - 1, 1, true)
        }
        if !in_test {
            dst[i] = b
        }
        i += 1
    }
    // Only whole characters are kept (a blanked region starts and ends at an ASCII byte or a line end), so the copy
    // is UTF-8 whenever text is; "" would only skip the file.
    return str.From(dst[..]) else { "" }
}

// BlankMultiLine leaves blank in dst the `"""` string whose opening quotes are at src[i], but for its newlines, and
// returns the index past its closing quotes (src's end when it has none). An escape such as `\"""` closes nothing
// Operators that combine with a following literal without making it standalone.
BlankMultiLine(src: []u8, dst: mut []u8, i: int): int {
    var j := i + TripleQuote.Len()
    for j < src.Len() && !BytesMatchAt(src, j, TripleQuote.AsBytes()) {
        if src[j] == ByteLf {
            dst[j] = ByteLf
        } else if src[j] == ByteBackslash && j + 1 < src.Len() && src[j + 1] != ByteLf {
            j += 1
        }
        j += 1
    }
    return if j < src.Len() { j + TripleQuote.Len() } else { j }
}
