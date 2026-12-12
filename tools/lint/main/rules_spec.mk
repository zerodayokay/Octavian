// Why: Enforces the `spec-header` rule on `oct_exec` exports and implements `oct_lint spec-names` to generate `spec-names.txt`.
// What: `SpecNamesPath`, `SpecVersionPath`, `SpecRow`, `SpecTable`, `SpecHeader`, `ParseSpecNames`, `ParseSpecHeader`, `CheckSpecHeaders`, and `RunSpecNames`.
// How: Validates `// ECMA-262 <sec> <Name> (<esid>)` comments against `tools/lint/spec-names.txt` and extracts algorithm tables from the pinned ECMA-262 `spec.html`.

import std.encoding
import std.fs
import std.hash

const SpecNamesPath: str = "tools/lint/spec-names.txt"
const SpecVersionPath: str = "tools/spec.version"
// The pinned ECMA-262 checkout's directory: `--spec <file>` names the text itself, else this environment variable
// names the directory, else tools/spec.version's `ecma262_checkout_default`, relative to the root.
const Ecma262DirEnv: str = "OCT_ECMA262_DIR"
const SpecHtmlName: str = "spec.html"
const SpecNamesHeader: str = "# Written by `oct_lint spec-names` from the ECMA-262 specification pinned in tools/spec.version; do not edit by hand.\n# Each row: specification, algorithm, section, esid, separated by tabs.\n"
const SpecLabels: [2]str = ["ECMA-262", "ECMA-402"]
const AnnexLetters: str = "ABCDEFGHIJKLMNOPQRSTUVWXYZ"

// One algorithm of the pinned text.
struct SpecRow {
    spec: str
    name: str
    section: str
    esid: str
}

// The table: the commit it was written from, its rows, and each name's row indexes; `source` is the pinned text the
// up-to-date check read.
struct SpecTable {
    commit: str
    rows: List[SpecRow]
    by_name: Map[str, List[int]]
    source: SpecSource
}

// The ECMA-262 pin of tools/spec.version: the commit, the checkout's default directory (from the root), and the git
// blob of spec.html at the commit, which `ecma262_files` names in prose: `spec.html (git blob <sha1>)`.
struct SpecPin {
    commit: str
    checkout_default: str
    blob: str
}

// Where the pinned text was looked for, and whether it was there; oct_lint says so when it was not.
struct SpecSource {
    path: str
    found: bool
}

// One header line `// ECMA-262 7.1.6 ToInt32 (sec-toint32)`, split; `ok` is false if the form is wrong.
struct SpecHeader {
    ok: bool
    spec: str
    section: str
    name: str
    esid: str
}

// One open clause while numbering: its number among its siblings, its children so far, and whether it is a
// top-level annex (numbered A, B, ...).
struct ClauseFrame {
    num: int
    children: int
    annex: bool
}

// SplitTab returns the field of `line` from `start` to the next tab (or the end), and the index after the tab.
SplitTab(line: str, start: int): (field: str, next: int) from line {
    if start > line.Len() {
        return (field: "", next: line.Len() + 1)
    }
    tab := FindByteFrom(line, ByteTab, start)
    if tab < 0 {
        return (field: line[start..line.Len()], next: line.Len() + 1)
    }
    return (field: line[start..tab], next: tab + 1)
}

// ParseSpecNames reads the table; a row without four tab-separated fields is a finding.
ParseSpecNames(a: &Arena into findings, text: str into a, findings: mut List[Finding]): OutOfMemory!SpecTable from a, text {
    var t := SpecTable(commit: "", rows: List[SpecRow].New(a), by_name: Map[str, List[int]].New(a), source: SpecSource(path: "", found: false))
    var pos := 0
    var ln := 0
    for pos < text.Len() {
        end := LineEnd(text, pos)
        line := LineAt(text, pos, end)
        pos = end + 1
        ln += 1
        if HasPrefix(line, "# commit: ") {
            t.commit = TrimSpace(line[10..line.Len()])
            continue
        }
        if line.Len() == 0 || HasPrefix(line, "#") {
            continue
        }
        f1 := SplitTab(line, 0)
        f2 := SplitTab(line, f1.next)
        f3 := SplitTab(line, f2.next)
        f4 := SplitTab(line, f3.next)
        if f3.next > line.Len() || f4.next <= line.Len() || f1.field.Len() == 0 || f2.field.Len() == 0 || f3.field.Len() == 0 || f4.field.Len() == 0 {
            try AddFinding(a, findings, "spec-header", SpecNamesPath, ln, "CS8: malformed row; rewrite the table with `oct_lint spec-names`")
            continue
        }
        idx := t.rows.Len()
        try t.rows.Push(SpecRow(spec: f1.field, name: f2.field, section: f3.field, esid: f4.field))
        same := try t.by_name.Ensure(f2.field, List[int].New(a))
        try same.Push(idx)
    }
    return t
}

// ParseSpecHeader splits a header comment `// <spec> <section> <name> (<esid>)`.
ParseSpecHeader(line: str): SpecHeader from line {
    bad := SpecHeader(ok: false, spec: "", section: "", name: "", esid: "")
    s := TrimSpace(line)
    if !HasPrefix(s, "// ") {
        return bad
    }
    body := s[3..s.Len()]
    sp1 := FindByteFrom(body, ByteSpace, 0)
    if sp1 <= 0 {
        return bad
    }
    spec := body[0..sp1]
    sp2 := FindByteFrom(body, ByteSpace, sp1 + 1)
    if sp2 <= sp1 + 1 || !HasSuffix(body, ")") {
        return bad
    }
    section := body[sp1 + 1..sp2]
    var open := body.Len() - 1
    for open > sp2 && body.AsBytes()[open] != ByteLParen {
        open -= 1
    }
    if open <= sp2 + 1 || body.AsBytes()[open - 1] != ByteSpace {
        return bad
    }
    name := TrimSpace(body[sp2 + 1..open - 1])
    esid := body[open + 1..body.Len() - 1]
    ok := ListHas(&SpecLabels, spec) && IsSectionNumber(section) && name.Len() > 0 && IsEsid(esid)
    return SpecHeader(ok: ok, spec: spec, section: section, name: name, esid: esid)
}

// IsSectionNumber accepts `7.1.6` and an annex's `B.3.1`: dot-separated numbers, the first may be one capital.
IsSectionNumber(s: str): bool {
    bs := s.AsBytes()
    if bs.Len() == 0 || bs[bs.Len() - 1] == ByteDot {
        return false
    }
    var prev_dot := true
    for i in 0..bs.Len() {
        b := bs[i]
        if b == ByteDot {
            if prev_dot {
                return false
            }
            prev_dot = true
            continue
        }
        annex := i == 0 && b >= ByteUpperA && b <= ByteUpperZ
        if !IsDigit(b) && !annex {
            return false
        }
        prev_dot = false
    }
    return true
}

// IsEsid accepts a clause id: non-empty, no spaces or parentheses.
IsEsid(s: str): bool {
    if s.Len() == 0 {
        return false
    }
    for b in s.AsBytes() {
        if IsSpace(b) || b == ByteLParen || b == ByteRParen {
            return false
        }
    }
    return true
}

// HeaderInTable returns true if a well-formed header names a row of the table.
HeaderInTable(t: &SpecTable, h: &SpecHeader): bool {
    same := t.by_name.Get(&h.name) else { return false }
    for idx in same.Items() {
        r := &t.rows[idx]
        if r.spec == h.spec && r.section == h.section && r.esid == h.esid {
            return true
        }
    }
    return false
}

// CheckSpecHeaders checks the header lines in comment block `block` above exported function `name`.
CheckSpecHeaders(
    a: &Arena into findings,
    sf: &SourceFile,
    ln: int,
    name: str,
    block: str,
    t: &SpecTable,
    findings: mut List[Finding],
): OutOfMemory!void {
    var has_header := false
    var pos := 0
    for pos < block.Len() {
        end := LineEnd(block, pos)
        line := TrimSpace(LineAt(block, pos, end))
        pos = end + 1
        if !HasPrefix(line, "// ECMA-262 ") && !HasPrefix(line, "// ECMA-402 ") {
            continue
        }
        has_header = true
        h := ParseSpecHeader(line)
        if !h.ok {
            try AddFinding(a, findings, "spec-header", sf.rel_path, ln, "CS8: header is not in the form `// ECMA-262 7.1.6 ToInt32 (sec-toint32)`")
        } else if t.rows.Len() > 0 && !HeaderInTable(t, &h) {
            try AddFinding(a, findings, "spec-header", sf.rel_path, ln, "CS8/SC1: header's section or esid is not the pinned text's (tools/lint/spec-names.txt)")
        }
    }
    if !has_header && t.by_name.Has(&name) {
        msg := try a.Fmt("CS8: `{n}` implements a specification algorithm and lacks its header (`// ECMA-262 <section> {n} (<esid>)`)", (n: name))
        try AddFinding(a, findings, "spec-header", sf.rel_path, ln, msg)
    }
}

// Checks `spec-header` over one `oct_exec` file: every exported function header matches the expected format,
// row of the table when it has rows, and every exported function the table names has one.
CheckSpecHeaderFile(a: &Arena into findings, sf: &SourceFile, t: &SpecTable, findings: mut List[Finding]): OutOfMemory!void {
    if sf.is_test || sf.member != "oct_exec" {
        return
    }
    text := sf.text
    var pos := 0
    var ln := 0
    var depth := 0
    var above := CommentBlock(lo: -1, hi: -1)
    for pos < text.Len() {
        end := LineEnd(text, pos)
        line := LineAt(text, pos, end)
        line_pos := pos
        pos = end + 1
        ln += 1
        code := TrimSpace(StripLineComment(line))
        if code.Len() == 0 {
            above.Note(line, line_pos)
            continue
        }
        block := above.Take(text)
        if depth == 0 && HasPrefix(code, "export ") {
            name := DeclName(code).name
            if name.Len() > 0 {
                try CheckSpecHeaders(a, sf, ln, name, block, t, findings)
            }
        }
        depth += CountBraces(code)
        if depth <= 0 {
            depth = 0
        }
    }
}

// AttrValue returns the value of attribute `name="..."` in tag text `tag`, or "".
AttrValue(tag: str, name: str): str from tag {
    var pos := 0
    for {
        hit := FindSub(tag, name, pos)
        if hit < 0 {
            return ""
        }
        pos = hit + 1
        q := hit + name.Len()
        bs := tag.AsBytes()
        if hit > 0 && IsSpace(bs[hit - 1]) && q + 1 < bs.Len() && bs[q] == ByteEq && bs[q + 1] == ByteQuote {
            close := FindByteFrom(tag, ByteQuote, q + 2)
            if close < 0 {
                return ""
            }
            return tag[q + 2..close]
        }
    }
}

// HeadingText returns the text of the first `<h1>` after `from`, tags removed and whitespace collapsed, or ""
// if a nested clause opens first.
HeadingText(a: &Arena, html: str, from: int): OutOfMemory!str from a {
    h1 := FindSub(html, "<h1", from)
    next_clause := FindSub(html, "<emu-", from)
    if h1 < 0 || (next_clause >= 0 && next_clause < h1) {
        return ""
    }
    open_end := FindByteFrom(html, ByteGt, h1)
    close := FindSub(html, "</h1>", h1)
    if open_end < 0 || close < open_end {
        return ""
    }
    raw := html[open_end + 1..close]
    var buf := try a.Slice[u8](raw.Len() + 1)
    var n := 0
    var in_tag := false
    var space := false
    for b in raw.AsBytes() {
        if b == ByteLt {
            in_tag = true
        } else if b == ByteGt {
            in_tag = false
        } else if !in_tag {
            if IsSpace(b) || b == ByteLf {
                space = n > 0
            } else {
                if space {
                    buf[n] = ByteSpace
                    n += 1
                    space = false
                }
                buf[n] = b
                n += 1
            }
        }
    }
    return str.From(buf[0..n]) else { "" }
}

// AlgorithmName returns the algorithm a heading names: the text before its parameter list, without a
// `Static Semantics: ` or `Runtime Semantics: ` prefix.
AlgorithmName(heading: str): str from heading {
    var s := heading
    if HasPrefix(s, "Static Semantics: ") {
        s = s[18..s.Len()]
    } else if HasPrefix(s, "Runtime Semantics: ") {
        s = s[19..s.Len()]
    }
    paren := FindSub(s, " (", 0)
    return TrimSpace(if paren > 0 { s[0..paren] } else { s })
}

// SectionOf formats the open clauses' numbers, `7.1.6`, or `B.3.1` under an annex.
SectionOf(a: &Arena, frames: []ClauseFrame): OutOfMemory!str from a {
    var s := Text.New(a)
    for i in 0..frames.Len() {
        f := frames[i]
        if i > 0 {
            try s.Push(".")
        }
        if f.annex && f.num >= 1 && f.num <= AnnexLetters.Len() {
            try s.Push(AnnexLetters[f.num - 1..f.num])
        } else {
            try s.Push(try a.Fmt("{n}", (n: f.num)))
        }
    }
    return s.Done()
}

// OpensClause returns 1 if a clause tag opens at `pos`, 2 if an annex does, 0 otherwise.
OpensClause(html: str, pos: int): int {
    bs := html.AsBytes()
    kind := if BytesMatchAt(bs, pos, "<emu-clause".AsBytes()) { 1 } else if BytesMatchAt(bs, pos, "<emu-annex".AsBytes()) { 2 } else { 0 }
    if kind == 0 {
        return 0
    }
    tag_len := if kind == 1 { 11 } else { 10 }
    after := pos + tag_len
    if after < bs.Len() && (IsSpace(bs[after]) || bs[after] == ByteLf || bs[after] == ByteGt) {
        return kind
    }
    return 0
}

// ParseSpecClauses numbers the clauses of an ecmarkup text (`spec.html`) as ecmarkup does, top-level clauses
// 1, 2, ... and annexes A, B, ..., and returns each algorithm: a clause with a `type` attribute, or whose heading
// has a parameter list. Total on any input: an unclosed tag ends the scan.
ParseSpecClauses(a: &Arena, html: str): OutOfMemory!List[SpecRow] from a {
    var rows := List[SpecRow].New(a)
    var frames := List[ClauseFrame].New(a)
    var top_clauses := 0
    var top_annexes := 0
    var pos := 0
    for {
        lt := FindByteFrom(html, ByteLt, pos)
        if lt < 0 {
            return rows
        }
        pos = lt + 1
        kind := OpensClause(html, lt)
        if kind == 0 {
            if HasPrefix(html[lt..html.Len()], "</emu-clause>") || HasPrefix(html[lt..html.Len()], "</emu-annex>") {
                _ = frames.Pop()
            }
            continue
        }
        gt := FindByteFrom(html, ByteGt, lt)
        if gt < 0 {
            return rows
        }
        var num := 0
        if frames.Len() == 0 {
            if kind == 2 {
                top_annexes += 1
                num = top_annexes
            } else {
                top_clauses += 1
                num = top_clauses
            }
        } else {
            frames[frames.Len() - 1].children += 1
            num = frames[frames.Len() - 1].children
        }
        try frames.Push(ClauseFrame(num: num, children: 0, annex: frames.Len() == 0 && kind == 2))
        tag := html[lt..gt]
        id := AttrValue(tag, "id")
        heading := try HeadingText(a, html, gt + 1)
        name := AlgorithmName(heading)
        if id.Len() > 0 && name.Len() > 0 && (AttrValue(tag, "type").Len() > 0 || Contains(heading, "(")) {
            section := try SectionOf(a, frames.Items())
            try rows.Push(SpecRow(spec: "ECMA-262", name: name, section: section, esid: try DupStr(a, id)))
        }
        pos = gt + 1
    }
}

// GenerateSpecNames returns the text of tools/lint/spec-names.txt for the ECMA-262 text `html` at `commit`.
GenerateSpecNames(a: &Arena, html: str, commit: str): OutOfMemory!str from a {
    rows := try ParseSpecClauses(a, html)
    var out := Text.New(a)
    try out.Push(SpecNamesHeader)
    try out.Push("# commit: ")
    try out.Push(commit)
    try out.Push("\n")
    for r in rows.Items() {
        for field in [r.spec, r.name, r.section] {
            try out.Push(field)
            try out.Push("\t")
        }
        try out.Push(r.esid)
        try out.Push("\n")
    }
    return out.Done()
}

// BlobInFiles returns the sha1 in `ecma262_files`' `spec.html (git blob <sha1>)`, or "".
BlobInFiles(files: str): str from files {
    at := FindSub(files, SpecBlobMarker, 0)
    if at < 0 {
        return ""
    }
    start := at + SpecBlobMarker.Len()
    close := FindByteFrom(files, ByteRParen, start)
    return if close > start { TrimSpace(files[start..close]) } else { "" }
}

const SpecBlobMarker: str = "spec.html (git blob "

// ReadSpecPin reads the ECMA-262 pin from tools/spec.version (lines parsed as data-pins parses them); a missing
// file or key reads as "".
ReadSpecPin(a: &Arena, io: Io, root: str): OutOfMemory!SpecPin from a {
    var pin := SpecPin(commit: "", checkout_default: "", blob: "")
    path := try JoinPath(a, root, SpecVersionPath)
    text := fs.ReadText(a, io, path) else { return pin }
    var pos := 0
    for pos < text.Len() {
        end := LineEnd(text, pos)
        line := TrimSpace(LineAt(text, pos, end))
        pos = end + 1
        p := ParsePinLine(line)
        if !p.ok {
            continue
        }
        if p.key == "ecma262_commit" {
            pin.commit = try DupStr(a, p.value)
        } else if p.key == "ecma262_checkout_default" {
            pin.checkout_default = try DupStr(a, p.value)
        } else if p.key == "ecma262_files" {
            pin.blob = try DupStr(a, BlobInFiles(p.value))
        }
    }
    return pin
}

// GitBlobSha1 returns git's object name of `data` as a blob: the lower-case hex SHA-1 of `blob <len>`, a zero byte
// and the bytes, what `git hash-object` prints.
GitBlobSha1(a: &Arena, data: []u8): OutOfMemory!str from a {
    var h := hash.Sha1State.New()
    prefix := try a.Fmt("blob {n}", (n: data.Len()))
    h.Bytes(prefix.AsBytes())
    zero: [1]u8 = [0]
    h.Bytes(&zero)
    h.Bytes(data)
    sum := h.Sum()
    return try encoding.HexEncode(a, &sum)
}

// SpecTextPath returns where the pinned text is read: `--spec`'s file, else spec.html in the directory the
// environment names (`env_dir`), else in tools/spec.version's default checkout from the root; "" if none is named.
SpecTextPath(a: &Arena, root: str, spec_arg: str, env_dir: str, pin: &SpecPin): OutOfMemory!str from a {
    if spec_arg.Len() > 0 {
        return try DupStr(a, spec_arg)
    }
    if env_dir.Len() > 0 {
        return try JoinPath(a, env_dir, SpecHtmlName)
    }
    if pin.checkout_default.Len() == 0 {
        return ""
    }
    // The pin spells the directory as Windows does (`..\LuxJs-ext\...`); with `/` it joins on every host.
    dir := try JoinPath(a, root, try ReplaceByte(a, pin.checkout_default, ByteBackslash, ByteSlash))
    return try JoinPath(a, dir, SpecHtmlName)
}

// PinnedTextProblem returns why `html` does not match the commit pinned in `tools/spec.version`, or "" when it matches.
// pinned one.
PinnedTextProblem(a: &Arena, html: str, path: str, pin: &SpecPin): OutOfMemory!str from a {
    if pin.blob.Len() == 0 {
        return try a.Fmt("SC1: tools/spec.version names no git blob for spec.html (`ecma262_files: spec.html (git blob <sha1>)`), so the text at `{p}` cannot be checked", (p: path))
    }
    blob := try GitBlobSha1(a, html.AsBytes())
    if blob != pin.blob {
        return try a.Fmt("SC1: the ECMA-262 text at `{p}` is git blob {b}, but tools/spec.version pins {w}", (p: path, b: blob, w: pin.blob))
    }
    return ""
}

// LoadSpecTable reads the table and checks it against the pin: rows must come from the pinned commit, and when
// the pinned text is on disk (SpecTextPath) it must be the pinned blob and the table must equal what
// `oct_lint spec-names` extracts from it.
LoadSpecTable(
    a: &Arena into findings,
    io: Io,
    root: str,
    spec_arg: str,
    env_dir: str,
    findings: mut List[Finding],
): OutOfMemory!SpecTable from a {
    table_path := try JoinPath(a, root, SpecNamesPath)
    table_text := fs.ReadText(a, io, table_path) else {
        try AddFinding(a, findings, "spec-header", SpecNamesPath, 1, "CS8: tools/lint/spec-names.txt is missing; write it with `oct_lint spec-names`")
        ""
    }
    var t := try ParseSpecNames(a, table_text, findings)
    pin := try ReadSpecPin(a, io, root)
    if t.rows.Len() > 0 && t.commit != pin.commit {
        msg := try a.Fmt("SC1: the table was written from ECMA-262 `{c}`, but tools/spec.version pins `{p}`", (c: t.commit, p: pin.commit))
        try AddFinding(a, findings, "spec-header", SpecNamesPath, 1, msg)
    }
    t.source.path = try SpecTextPath(a, root, spec_arg, env_dir, &pin)
    if t.source.path.Len() == 0 {
        return t
    }
    html := fs.ReadText(a, io, t.source.path) else { return t }
    t.source.found = true
    problem := try PinnedTextProblem(a, html, t.source.path, &pin)
    if problem.Len() > 0 {
        try AddFinding(a, findings, "spec-header", SpecVersionPath, 1, problem)
        return t
    }
    want := try GenerateSpecNames(a, html, pin.commit)
    if want != table_text {
        msg := try a.Fmt("CS8: the table is not what the pinned text at `{p}` gives; run `oct_lint spec-names`", (p: t.source.path))
        try AddFinding(a, findings, "spec-header", SpecNamesPath, 1, msg)
    }
    return t
}

// RunSpecNames is `oct_lint spec-names`: writes tools/lint/spec-names.txt from the pinned text; false if the
// text or the pin is missing, the text is not the pinned blob, or the write fails.
RunSpecNames(sys: &System, root: str, spec_arg: str, env_dir: str): OutOfMemory!bool {
    a := sys.arena
    pin := try ReadSpecPin(a, sys.io, root)
    if pin.commit.Len() == 0 {
        sys.PrintErr("oct_lint spec-names: tools/spec.version names no ecma262_commit\n") else {}
        return false
    }
    spec_path := try SpecTextPath(a, root, spec_arg, env_dir, &pin)
    html := fs.ReadText(a, sys.io, spec_path) else {
        sys.PrintErr("oct_lint spec-names: cannot read the pinned ECMA-262 text at `{p}` (set --spec or {e})\n", (p: spec_path, e: Ecma262DirEnv)) else {}
        return false
    }
    problem := try PinnedTextProblem(a, html, spec_path, &pin)
    if problem.Len() > 0 {
        sys.PrintErr("oct_lint spec-names: {m}\n", (m: problem)) else {}
        return false
    }
    out := try GenerateSpecNames(a, html, pin.commit)
    out_path := try JoinPath(a, root, SpecNamesPath)
    fs.WriteAll(sys.io, out_path, out.AsBytes()) else {
        sys.PrintErr("oct_lint spec-names: cannot write `{p}`\n", (p: out_path)) else {}
        return false
    }
    return true
}
