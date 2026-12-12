// Why: Parses Test262 YAML `/*--- ... ---*/` frontmatter, normalizes run modes, and computes effective harness includes.
// What: `Test262Error`, `RunMode`, `RunModeName`, `ParseRunMode`, `NegPhase`, `NegPhaseName`, `ParseNegPhase`, `NegativeSpec`, `Frontmatter`, `TrimAscii`, `IsFixturePath`, `ExtractTopAndSubDir`, `ParseFrontmatter`, `ExpandRunModes`, and `EffectiveIncludes`.
// How: Implements a self-contained bounded YAML subset parser supporting flow/block lists, folded/literal/quoted/plain scalars, `negative` expectations, and `async`/`raw`/`module`/`onlyStrict` flags.

/// Error returned when parsing, validating, or running test262 metadata or suites.
export error Test262Error

SetDiag(diag: mut Text, msg: str) {
    diag.Clear()
    diag.Push(msg) else {}
}

/// Execution mode for a single test262 run.
export enum RunMode {
    Sloppy
    Strict
    Module
    Raw
}

/// Returns the canonical name (`sloppy`, `strict`, `module`, `raw`) for `m`.
export RunModeName(m: RunMode): str {
    return match m {
        .Sloppy { "sloppy" }
        .Strict { "strict" }
        .Module { "module" }
        .Raw { "raw" }
    }
}

/// Parses a mode string (`sloppy`, `strict`, `module`, `raw`) into `RunMode`.
export ParseRunMode(s: str): ?RunMode {
    if s == "sloppy" {
        return some(RunMode.Sloppy)
    }
    if s == "strict" {
        return some(RunMode.Strict)
    }
    if s == "module" {
        return some(RunMode.Module)
    }
    if s == "raw" {
        return some(RunMode.Raw)
    }
    return none
}

/// Expected failure phase for a test262 `negative` test.
export enum NegPhase {
    Parse
    Resolution
    Runtime
}

/// Returns the canonical phase name (`parse`, `resolution`, `runtime`) for `p`.
export NegPhaseName(p: NegPhase): str {
    return match p {
        .Parse { "parse" }
        .Resolution { "resolution" }
        .Runtime { "runtime" }
    }
}

/// Parses a negative phase string (`parse`, `resolution`, `runtime`).
export ParseNegPhase(s: str): ?NegPhase {
    if s == "parse" {
        return some(NegPhase.Parse)
    }
    if s == "resolution" {
        return some(NegPhase.Resolution)
    }
    if s == "runtime" {
        return some(NegPhase.Runtime)
    }
    return none
}

/// Parsed `negative` expectation from test262 frontmatter.
export struct NegativeSpec {
    /// Expected failure phase (`parse`, `resolution`, or `runtime`).
    export phase: NegPhase
    /// Expected error constructor name (e.g. `SyntaxError`, `TypeError`).
    export err_type: str
}

/// Parsed test262 YAML frontmatter metadata.
export struct Frontmatter {
    /// Test description text.
    export description: str
    /// Specification section identifier (`esid`), if present.
    export esid: str
    /// Harness include files listed in `includes`.
    export includes: []str
    /// Raw flag names listed in `flags`.
    export flags: []str
    /// Feature flags listed in `features`.
    export features: []str
    /// Locale tags listed in `locale`.
    export locales: []str
    /// Negative test expectation, if present.
    export negative: ?NegativeSpec
    /// True if `onlyStrict` flag is set.
    export has_only_strict: bool
    /// True if `noStrict` flag is set.
    export has_no_strict: bool
    /// True if `module` flag is set.
    export has_module: bool
    /// True if `raw` flag is set.
    export has_raw: bool
    /// True if `async` flag is set.
    export has_async: bool
    /// True if `CanBlockIsFalse` flag is set.
    export has_can_block_false: bool
    /// True if `CanBlockIsTrue` flag is set.
    export has_can_block_true: bool
    /// True if `generated` flag is set.
    export has_generated: bool
    /// True if `non-deterministic` flag is set.
    export has_non_deterministic: bool
}

/// Trims leading and trailing ASCII whitespace (`' '`, `'\t'`, `'\r'`, `'\n'`).
export TrimAscii(s: str): str {
    bs := s.AsBytes()
    var start := 0
    for start < bs.Len() {
        b := bs[start]
        if b == b' ' || b == b'\t' || b == b'\r' || b == b'\n' {
            start += 1
        } else {
            break
        }
    }
    var end := bs.Len()
    for end > start {
        b := bs[end - 1]
        if b == b' ' || b == b'\t' || b == b'\r' || b == b'\n' {
            end -= 1
        } else {
            break
        }
    }
    return s[start..end]
}

/// Returns true iff `rel_path` is a test262 fixture helper rather than a runnable test (`_FIXTURE`).
export IsFixturePath(rel_path: str): bool {
    var base := rel_path
    bs := rel_path.AsBytes()
    var i := bs.Len()
    for i > 0 {
        i -= 1
        if bs[i] == b'/' {
            base = rel_path[i + 1..]
            break
        }
    }
    return base.Has("_FIXTURE")
}

/// Returns the `(top_dir, second_level_dir)` pair used in test262 status tables.
export ExtractTopAndSubDir(a: &Arena, rel_path: str): OutOfMemory!(top: str, sub: str) from a, rel_path {
    if parts := rel_path.SplitOnce("/") {
        top := parts.before
        rest := parts.after
        if sub_parts := rest.SplitOnce("/") {
            sub := try a.Fmt("{t}/{s}", (t: top, s: sub_parts.before))
            return (top: top, sub: sub)
        }
        return (top: top, sub: top)
    }
    return (top: "(root)", sub: "(root)")
}

CountLeadingSpaces(line: str): int {
    bs := line.AsBytes()
    var i := 0
    for i < bs.Len() {
        if bs[i] == b' ' {
            i += 1
        } else {
            break
        }
    }
    return i
}

HasLeadingTab(line: str): bool {
    bs := line.AsBytes()
    for i in 0..bs.Len() {
        b := bs[i]
        if b == b'\t' {
            return true
        }
        if b != b' ' {
            return false
        }
    }
    return false
}

SplitLinesNormalized(a: &Arena, s: str into a): OutOfMemory!List[str] from a, s {
    var out := List[str].New(a)
    bs := s.AsBytes()
    var start := 0
    // Test262 deliberately uses lone CR as well as CRLF and LF. Split
    // the metadata only. The worker must run the original source bytes.
    var i := 0
    for i < bs.Len() {
        if bs[i] == b'\r' || bs[i] == b'\n' {
            try out.Push(s[start..i])
            if bs[i] == b'\r' && i + 1 < bs.Len() && bs[i + 1] == b'\n' {
                i += 1
            }
            start = i + 1
        }
        i += 1
    }
    if start < bs.Len() {
        try out.Push(s[start..bs.Len()])
    }
    return out
}

// Strips a trailing `# ...` comment if `#` starts the string or is preceded by whitespace outside quotes.
StripYamlComment(s: str): str {
    bs := s.AsBytes()
    var in_sq := false
    var in_dq := false
    var i := 0
    for i < bs.Len() {
        b := bs[i]
        if in_sq {
            if b == b'\'' {
                if i + 1 < bs.Len() && bs[i + 1] == b'\'' {
                    i += 2
                    continue
                }
                in_sq = false
            }
        } else if in_dq {
            if b == b'\\' {
                i += 2
                continue
            }
            if b == b'"' {
                in_dq = false
            }
        } else {
            if b == b'\'' {
                in_sq = true
            } else if b == b'"' {
                in_dq = true
            } else if b == b'#' {
                if i == 0 || bs[i - 1] == b' ' || bs[i - 1] == b'\t' {
                    return TrimAscii(s[..i])
                }
            }
        }
        i += 1
    }
    return TrimAscii(s)
}

UnquoteScalar(a: &Arena, raw: str, diag: mut Text): Test262Error!str from a, raw {
    t := TrimAscii(raw)
    if t.Len() == 0 {
        return ""
    }
    bs := t.AsBytes()
    if bs[0] == b'\'' {
        if bs.Len() < 2 || bs[bs.Len() - 1] != b'\'' {
            SetDiag(diag, "unclosed single-quoted YAML scalar")
            fail Test262Error
        }
        var out := List[u8].New(a)
        var i := 1
        for i < bs.Len() - 1 {
            if bs[i] == b'\'' {
                if i + 1 < bs.Len() - 1 && bs[i + 1] == b'\'' {
                    out.Push(b'\'') else { SetDiag(diag, "out of memory")
                        fail Test262Error }
                    i += 2
                    continue
                }
                SetDiag(diag, "unescaped single quote inside YAML scalar")
                fail Test262Error
            }
            out.Push(bs[i]) else { SetDiag(diag, "out of memory")
                fail Test262Error }
            i += 1
        }
        return str.From(out.Done()[..]) else { SetDiag(diag, "invalid UTF-8 in single-quoted scalar")
            fail Test262Error }
    }
    if bs[0] == b'"' {
        if bs.Len() < 2 || bs[bs.Len() - 1] != b'"' {
            SetDiag(diag, "unclosed double-quoted YAML scalar")
            fail Test262Error
        }
        var out := List[u8].New(a)
        var i := 1
        for i < bs.Len() - 1 {
            if bs[i] == b'\\' {
                if i + 1 >= bs.Len() - 1 {
                    SetDiag(diag, "dangling escape in double-quoted YAML scalar")
                    fail Test262Error
                }
                esc := bs[i + 1]
                if esc == b'"' {
                    out.Push(b'"') else { SetDiag(diag, "out of memory")
                        fail Test262Error }
                } else if esc == b'\\' {
                    out.Push(b'\\') else { SetDiag(diag, "out of memory")
                        fail Test262Error }
                } else if esc == b'n' {
                    out.Push(b'\n') else { SetDiag(diag, "out of memory")
                        fail Test262Error }
                } else if esc == b'r' {
                    out.Push(b'\r') else { SetDiag(diag, "out of memory")
                        fail Test262Error }
                } else if esc == b't' {
                    out.Push(b'\t') else { SetDiag(diag, "out of memory")
                        fail Test262Error }
                } else if esc == b'0' {
                    out.Push(0) else { SetDiag(diag, "out of memory")
                        fail Test262Error }
                } else if esc == b'/' {
                    out.Push(b'/') else { SetDiag(diag, "out of memory")
                        fail Test262Error }
                } else {
                    out.Push(esc) else { SetDiag(diag, "out of memory")
                        fail Test262Error }
                }
                i += 2
                continue
            }
            if bs[i] == b'"' {
                SetDiag(diag, "unescaped double quote inside YAML scalar")
                fail Test262Error
            }
            out.Push(bs[i]) else { SetDiag(diag, "out of memory")
                fail Test262Error }
            i += 1
        }
        return str.From(out.Done()[..]) else { SetDiag(diag, "invalid UTF-8 in double-quoted scalar")
            fail Test262Error }
    }
    return t
}

ParseFlowList(a: &Arena, raw: str into a, diag: mut Text): Test262Error![]str from a, raw {
    t := TrimAscii(raw)
    bs := t.AsBytes()
    if bs.Len() < 2 || bs[0] != b'[' || bs[bs.Len() - 1] != b']' {
        SetDiag(diag, "malformed YAML flow sequence")
        fail Test262Error
    }
    inner := TrimAscii(t[1..t.Len() - 1])
    var items := List[str].New(a)
    if inner.Len() == 0 {
        return items.Done()[..]
    }
    ibs := inner.AsBytes()
    var start := 0
    var in_sq := false
    var in_dq := false
    var i := 0
    for i < ibs.Len() {
        b := ibs[i]
        if in_sq {
            if b == b'\'' {
                if i + 1 < ibs.Len() && ibs[i + 1] == b'\'' {
                    i += 2
                    continue
                }
                in_sq = false
            }
        } else if in_dq {
            if b == b'\\' {
                i += 2
                continue
            }
            if b == b'"' {
                in_dq = false
            }
        } else {
            if b == b'\'' {
                in_sq = true
            } else if b == b'"' {
                in_dq = true
            } else if b == b',' {
                seg := TrimAscii(inner[start..i])
                if seg.Len() == 0 {
                    SetDiag(diag, "empty element in YAML flow sequence")
                    fail Test262Error
                }
                val := try UnquoteScalar(a, seg, diag)
                items.Push(val) else { SetDiag(diag, "out of memory")
                    fail Test262Error }
                start = i + 1
            }
        }
        i += 1
    }
    if in_sq || in_dq {
        SetDiag(diag, "unclosed quote in YAML flow sequence")
        fail Test262Error
    }
    tail := TrimAscii(inner[start..])
    if tail.Len() > 0 {
        val := try UnquoteScalar(a, tail, diag)
        items.Push(val) else { SetDiag(diag, "out of memory")
            fail Test262Error }
    }
    return items.Done()[..]
}

ParseFlowMapping(a: &Arena, raw: str, diag: mut Text): Test262Error!(has_phase: bool, phase: str, has_type: bool, err_type: str) from a, raw {
    t := TrimAscii(raw)
    bs := t.AsBytes()
    if bs.Len() < 2 || bs[0] != b'{' || bs[bs.Len() - 1] != b'}' {
        SetDiag(diag, "malformed YAML flow mapping")
        fail Test262Error
    }
    inner := TrimAscii(t[1..t.Len() - 1])
    var res := (has_phase: false, phase: "", has_type: false, err_type: "")
    if inner.Len() == 0 {
        return res
    }
    ibs := inner.AsBytes()
    var start := 0
    var in_sq := false
    var in_dq := false
    var i := 0
    for i <= ibs.Len() {
        at_end := i == ibs.Len()
        is_sep := !at_end && !in_sq && !in_dq && ibs[i] == b','
        if at_end || is_sep {
            seg := TrimAscii(inner[start..i])
            if seg.Len() > 0 {
                colon := seg.Find(":") else { SetDiag(diag, "missing ':' in YAML flow mapping entry")
                    fail Test262Error }
                k := TrimAscii(seg[..colon])
                v := try UnquoteScalar(a, seg[colon + 1..], diag)
                if k == "phase" {
                    res.has_phase = true
                    res.phase = v
                } else if k == "type" {
                    res.has_type = true
                    res.err_type = v
                }
            }
            start = i + 1
            i += 1
            continue
        }
        b := ibs[i]
        if in_sq {
            if b == b'\'' {
                if i + 1 < ibs.Len() && ibs[i + 1] == b'\'' {
                    i += 2
                    continue
                }
                in_sq = false
            }
        } else if in_dq {
            if b == b'\\' {
                i += 2
                continue
            }
            if b == b'"' {
                in_dq = false
            }
        } else {
            if b == b'\'' {
                in_sq = true
            } else if b == b'"' {
                in_dq = true
            }
        }
        i += 1
    }
    if in_sq || in_dq {
        SetDiag(diag, "unclosed quote in YAML flow mapping")
        fail Test262Error
    }
    return res
}

IsValidYamlKey(k: str): bool {
    if k.Len() == 0 {
        return false
    }
    bs := k.AsBytes()
    for i in 0..bs.Len() {
        b := bs[i]
        ok := (b >= b'a' && b <= b'z') || (b >= b'A' && b <= b'Z') || (b >= b'0' && b <= b'9') || b == b'_' || b == b'-'
        if !ok {
            return false
        }
    }
    return true
}

FindUnquotedColon(s: str): ?int {
    bs := s.AsBytes()
    var in_sq := false
    var in_dq := false
    var i := 0
    for i < bs.Len() {
        b := bs[i]
        if in_sq {
            if b == b'\'' {
                if i + 1 < bs.Len() && bs[i + 1] == b'\'' {
                    i += 2
                    continue
                }
                in_sq = false
            }
        } else if in_dq {
            if b == b'\\' {
                i += 2
                continue
            }
            if b == b'"' {
                in_dq = false
            }
        } else {
            if b == b'\'' {
                in_sq = true
            } else if b == b'"' {
                in_dq = true
            } else if b == b':' {
                if i + 1 == bs.Len() || bs[i + 1] == b' ' || bs[i + 1] == b'\t' {
                    return some(i)
                }
            }
        }
        i += 1
    }
    return none
}

IsValidFlagName(flag: str): bool {
    return flag == "onlyStrict" ||
        flag == "noStrict" ||
        flag == "module" ||
        flag == "raw" ||
        flag == "async" ||
        flag == "generated" ||
        flag == "non-deterministic" ||
        flag == "CanBlockIsFalse" ||
        flag == "CanBlockIsTrue"
}

IsValidBlockScalarHeader(s: str): (ok: bool, folded: bool, chomp: u8) {
    t := TrimAscii(s)
    if t.Len() == 0 {
        return (ok: false, folded: false, chomp: b' ')
    }
    bs := t.AsBytes()
    if bs[0] != b'|' && bs[0] != b'>' {
        return (ok: false, folded: false, chomp: b' ')
    }
    folded := bs[0] == b'>'
    var chomp: u8 = b' '
    for i in 1..bs.Len() {
        b := bs[i]
        if b == b'-' || b == b'+' {
            chomp = b
        } else if b >= b'1' && b <= b'9' {
            // Explicit indentation indicator accepted.
        } else {
            return (ok: false, folded: false, chomp: b' ')
        }
    }
    return (ok: true, folded: folded, chomp: chomp)
}

ConsumeBlockScalar(a: &Arena, lines: []str into a, start_idx: int, parent_indent: int, folded: bool, chomp: u8, diag: mut Text): Test262Error!(text: str, next_idx: int) from a {
    var base_indent := -1
    var collected := List[str].New(a)
    var i := start_idx
    for i < lines.Len() {
        ln := lines[i]
        if HasLeadingTab(ln) {
            SetDiag(diag, "tab indentation inside YAML block scalar")
            fail Test262Error
        }
        trimmed := TrimAscii(ln)
        if trimmed.Len() == 0 {
            collected.Push("") else { SetDiag(diag, "out of memory")
                fail Test262Error }
            i += 1
            continue
        }
        ind := CountLeadingSpaces(ln)
        if base_indent < 0 {
            if ind <= parent_indent {
                break
            }
            base_indent = ind
        } else if ind < base_indent {
            break
        }
        collected.Push(ln[base_indent..]) else { SetDiag(diag, "out of memory")
            fail Test262Error }
        i += 1
    }
    items := collected.Done()
    var end := items.Len()
    if chomp != b'+' {
        for end > 0 && items[end - 1].Len() == 0 {
            end -= 1
        }
    }
    var buf := List[u8].New(a)
    if folded {
        var first := true
        var prev_blank := false
        for j in 0..end {
            seg := items[j]
            if seg.Len() == 0 {
                buf.Push(b'\n') else { SetDiag(diag, "out of memory")
                    fail Test262Error }
                prev_blank = true
            } else {
                if !first && !prev_blank {
                    buf.Push(b' ') else { SetDiag(diag, "out of memory")
                        fail Test262Error }
                }
                for k in 0..seg.Len() {
                    buf.Push(seg.AsBytes()[k]) else { SetDiag(diag, "out of memory")
                        fail Test262Error }
                }
                first = false
                prev_blank = false
            }
        }
    } else {
        for j in 0..end {
            if j > 0 {
                buf.Push(b'\n') else { SetDiag(diag, "out of memory")
                    fail Test262Error }
            }
            seg := items[j]
            for k in 0..seg.Len() {
                buf.Push(seg.AsBytes()[k]) else { SetDiag(diag, "out of memory")
                    fail Test262Error }
            }
        }
    }
    if chomp != b'-' && end > 0 {
        buf.Push(b'\n') else { SetDiag(diag, "out of memory")
            fail Test262Error }
    }
    text := str.From(buf.Done()[..]) else { SetDiag(diag, "invalid UTF-8 in block scalar")
        fail Test262Error }
    return (text: text, next_idx: i)
}

CollectBracketedValue(a: &Arena, lines: []str, first_rest: str, start_idx: int, open_ch: u8, close_ch: u8, diag: mut Text): Test262Error!(text: str, next_idx: int) from a {
    var buf := List[u8].New(a)
    var depth := 0
    var in_sq := false
    var in_dq := false
    var i := start_idx
    var cur := first_rest
    for {
        bs := cur.AsBytes()
        var j := 0
        for j < bs.Len() {
            b := bs[j]
            buf.Push(b) else { SetDiag(diag, "out of memory")
                fail Test262Error }
            if in_sq {
                if b == b'\'' {
                    if j + 1 < bs.Len() && bs[j + 1] == b'\'' {
                        buf.Push(b'\'') else { SetDiag(diag, "out of memory")
                            fail Test262Error }
                        j += 2
                        continue
                    }
                    in_sq = false
                }
            } else if in_dq {
                if b == b'\\' {
                    if j + 1 < bs.Len() {
                        buf.Push(bs[j + 1]) else { SetDiag(diag, "out of memory")
                            fail Test262Error }
                        j += 2
                        continue
                    }
                } else if b == b'"' {
                    in_dq = false
                }
            } else {
                if b == b'\'' {
                    in_sq = true
                } else if b == b'"' {
                    in_dq = true
                } else if b == b'#' && (j == 0 || bs[j - 1] == b' ' || bs[j - 1] == b'\t') {
                    _ = buf.Pop()
                    break
                } else if b == open_ch {
                    depth += 1
                } else if b == close_ch {
                    depth -= 1
                }
            }
            j += 1
        }
        if depth == 0 && !in_sq && !in_dq {
            text := str.From(buf.Done()[..]) else { SetDiag(diag, "invalid UTF-8 in flow collection")
                fail Test262Error }
            return (text: TrimAscii(text), next_idx: i)
        }
        if i >= lines.Len() {
            SetDiag(diag, "unclosed YAML flow sequence or mapping")
            fail Test262Error
        }
        buf.Push(b' ') else { SetDiag(diag, "out of memory")
            fail Test262Error }
        cur = StripYamlComment(lines[i])
        i += 1
    }
}

/// Parses test262 YAML frontmatter from `source`.
/// Fails with `Test262Error` (and writes the reason to `diag`) if frontmatter is missing, unclosed, or malformed.
export ParseFrontmatter(a: &Arena, source: str into a, diag: mut Text): Test262Error!Frontmatter from a, source {
    start := source.Find("/*---") else { SetDiag(diag, "missing /*--- frontmatter delimiter")
        fail Test262Error }
    after_start := source[start + 5..]
    rel_end := after_start.Find("---*/") else { SetDiag(diag, "unclosed ---*/ frontmatter delimiter")
        fail Test262Error }
    yaml_body := after_start[..rel_end]

    lines_list := SplitLinesNormalized(a, yaml_body) else { SetDiag(diag, "out of memory splitting frontmatter")
        fail Test262Error }
    lines := lines_list.Done()

    var description := ""
    var esid := ""
    var includes_list := List[str].New(a)
    var flags_list := List[str].New(a)
    var features_list := List[str].New(a)
    var locales_list := List[str].New(a)
    var has_negative := false
    var neg_phase_str := ""
    var has_neg_phase := false
    var neg_type_str := ""
    var has_neg_type := false

    var i := 0
    var top_indent := -1
    for i < lines.Len() {
        ln := lines[i]
        if HasLeadingTab(ln) {
            SetDiag(diag, "tab indentation in frontmatter")
            fail Test262Error
        }
        cleaned := StripYamlComment(ln)
        if cleaned.Len() == 0 {
            i += 1
            continue
        }
        indent := CountLeadingSpaces(ln)
        if top_indent < 0 {
            top_indent = indent
        } else if indent != top_indent {
            SetDiag(diag, "unexpected indentation at top level of frontmatter")
            fail Test262Error
        }
        colon := FindUnquotedColon(cleaned) else { SetDiag(diag, "expected key: value mapping in frontmatter")
            fail Test262Error }
        key := TrimAscii(cleaned[..colon])
        if !IsValidYamlKey(key) {
            SetDiag(diag, "invalid YAML key in frontmatter")
            fail Test262Error
        }
        rest := TrimAscii(cleaned[colon + 1..])
        i += 1

        var scalar_val := ""
        var seq_vals: []str = &EmptyStrSlice
        var has_seq := false

        if rest.Len() > 0 {
            bs_hdr := IsValidBlockScalarHeader(rest)
            if bs_hdr.ok {
                blk := try ConsumeBlockScalar(a, lines[..], i, top_indent, bs_hdr.folded, bs_hdr.chomp, diag)
                scalar_val = blk.text
                i = blk.next_idx
            } else if rest.StartsWith("[") {
                coll := try CollectBracketedValue(a, lines[..], rest, i, b'[', b']', diag)
                seq_vals = try ParseFlowList(a, coll.text, diag)
                has_seq = true
                i = coll.next_idx
            } else if rest.StartsWith("{") {
                coll := try CollectBracketedValue(a, lines[..], rest, i, b'{', b'}', diag)
                if key == "negative" {
                    has_negative = true
                    fm_map := try ParseFlowMapping(a, coll.text, diag)
                    has_neg_phase = fm_map.has_phase
                    neg_phase_str = fm_map.phase
                    has_neg_type = fm_map.has_type
                    neg_type_str = fm_map.err_type
                }
                i = coll.next_idx
            } else {
                first_scalar := try UnquoteScalar(a, rest, diag)
                var scalar_buf := Text.New(a)
                scalar_buf.Push(first_scalar) else { SetDiag(diag, "out of memory")
                    fail Test262Error }
                for i < lines.Len() {
                    if HasLeadingTab(lines[i]) {
                        SetDiag(diag, "tab indentation in frontmatter scalar")
                        fail Test262Error
                    }
                    c := StripYamlComment(lines[i])
                    if c.Len() == 0 {
                        i += 1
                        continue
                    }
                    if CountLeadingSpaces(lines[i]) <= top_indent {
                        break
                    }
                    cont := try UnquoteScalar(a, c, diag)
                    scalar_buf.Push(" ") else { SetDiag(diag, "out of memory")
                        fail Test262Error }
                    scalar_buf.Push(cont) else { SetDiag(diag, "out of memory")
                        fail Test262Error }
                    i += 1
                }
                scalar_val = scalar_buf.Done()
            }
        } else {
            var j := i
            for j < lines.Len() {
                if HasLeadingTab(lines[j]) {
                    SetDiag(diag, "tab indentation in frontmatter")
                    fail Test262Error
                }
                if StripYamlComment(lines[j]).Len() == 0 {
                    j += 1
                    continue
                }
                break
            }
            if j < lines.Len() {
                ind := CountLeadingSpaces(lines[j])
                if ind > top_indent {
                    first_clean := StripYamlComment(lines[j])
                    if first_clean.StartsWith("- ") || first_clean == "-" {
                        has_seq = true
                        var items := List[str].New(a)
                        for i < lines.Len() {
                            if HasLeadingTab(lines[i]) {
                                SetDiag(diag, "tab indentation in frontmatter sequence")
                                fail Test262Error
                            }
                            c := StripYamlComment(lines[i])
                            if c.Len() == 0 {
                                i += 1
                                continue
                            }
                            cind := CountLeadingSpaces(lines[i])
                            if cind <= top_indent {
                                break
                            }
                            if !c.StartsWith("- ") && c != "-" {
                                SetDiag(diag, "expected '-' sequence item in frontmatter")
                                fail Test262Error
                            }
                            item_raw := if c.Len() > 1 { TrimAscii(c[1..]) } else { "" }
                            item_val := try UnquoteScalar(a, item_raw, diag)
                            items.Push(item_val) else { SetDiag(diag, "out of memory")
                                fail Test262Error }
                            i += 1
                        }
                        seq_vals = items.Done()[..]
                    } else if FindUnquotedColon(first_clean).IsSome() {
                        if key == "negative" {
                            has_negative = true
                        }
                        for i < lines.Len() {
                            if HasLeadingTab(lines[i]) {
                                SetDiag(diag, "tab indentation in nested YAML mapping")
                                fail Test262Error
                            }
                            c := StripYamlComment(lines[i])
                            if c.Len() == 0 {
                                i += 1
                                continue
                            }
                            cind := CountLeadingSpaces(lines[i])
                            if cind <= top_indent {
                                break
                            }
                            scolon := FindUnquotedColon(c) else { SetDiag(diag, "expected key: value in nested YAML mapping")
                                fail Test262Error }
                            sk := TrimAscii(c[..scolon])
                            if !IsValidYamlKey(sk) {
                                SetDiag(diag, "invalid nested YAML key")
                                fail Test262Error
                            }
                            srest := TrimAscii(c[scolon + 1..])
                            i += 1
                            var sval := ""
                            if srest.Len() > 0 {
                                s_hdr := IsValidBlockScalarHeader(srest)
                                if s_hdr.ok {
                                    sblk := try ConsumeBlockScalar(a, lines[..], i, cind, s_hdr.folded, s_hdr.chomp, diag)
                                    sval = sblk.text
                                    i = sblk.next_idx
                                } else {
                                    sval = try UnquoteScalar(a, srest, diag)
                                }
                            }
                            if key == "negative" {
                                if sk == "phase" {
                                    has_neg_phase = true
                                    neg_phase_str = sval
                                } else if sk == "type" {
                                    has_neg_type = true
                                    neg_type_str = sval
                                }
                            }
                        }
                    } else {
                        for i < lines.Len() {
                            if HasLeadingTab(lines[i]) {
                                SetDiag(diag, "tab indentation in frontmatter scalar")
                                fail Test262Error
                            }
                            c := StripYamlComment(lines[i])
                            if c.Len() == 0 {
                                i += 1
                                continue
                            }
                            cind := CountLeadingSpaces(lines[i])
                            if cind <= top_indent {
                                break
                            }
                            i += 1
                        }
                    }
                }
            }
        }

        if key == "description" {
            description = scalar_val
        } else if key == "esid" {
            esid = scalar_val
        } else if key == "includes" {
            if !has_seq && scalar_val.Len() > 0 {
                SetDiag(diag, "includes must be a sequence")
                fail Test262Error
            }
            for k in 0..seq_vals.Len() {
                includes_list.Push(seq_vals[k]) else { SetDiag(diag, "out of memory")
                    fail Test262Error }
            }
        } else if key == "flags" {
            if !has_seq && scalar_val.Len() > 0 {
                SetDiag(diag, "flags must be a sequence")
                fail Test262Error
            }
            for k in 0..seq_vals.Len() {
                flags_list.Push(seq_vals[k]) else { SetDiag(diag, "out of memory")
                    fail Test262Error }
            }
        } else if key == "features" {
            if !has_seq && scalar_val.Len() > 0 {
                SetDiag(diag, "features must be a sequence")
                fail Test262Error
            }
            for k in 0..seq_vals.Len() {
                features_list.Push(seq_vals[k]) else { SetDiag(diag, "out of memory")
                    fail Test262Error }
            }
        } else if key == "locale" {
            if !has_seq && scalar_val.Len() > 0 {
                SetDiag(diag, "locale must be a sequence")
                fail Test262Error
            }
            for k in 0..seq_vals.Len() {
                locales_list.Push(seq_vals[k]) else { SetDiag(diag, "out of memory")
                    fail Test262Error }
            }
        }
    }

    flags := flags_list.Done()[..]
    includes := includes_list.Done()[..]
    features := features_list.Done()[..]
    locales := locales_list.Done()[..]

    var has_only_strict := false
    var has_no_strict := false
    var has_module := false
    var has_raw := false
    var has_async := false
    var has_can_block_false := false
    var has_can_block_true := false
    var has_generated := false
    var has_non_deterministic := false

    for k in 0..flags.Len() {
        fl := flags[k]
        if !IsValidFlagName(fl) {
            msg := a.Fmt("unknown test262 flag `{f}`", (f: fl)) else { "unknown test262 flag" }
            SetDiag(diag, msg)
            fail Test262Error
        }
        if fl == "onlyStrict" {
            has_only_strict = true
        } else if fl == "noStrict" {
            has_no_strict = true
        } else if fl == "module" {
            has_module = true
        } else if fl == "raw" {
            has_raw = true
        } else if fl == "async" {
            has_async = true
        } else if fl == "CanBlockIsFalse" {
            has_can_block_false = true
        } else if fl == "CanBlockIsTrue" {
            has_can_block_true = true
        } else if fl == "generated" {
            has_generated = true
        } else if fl == "non-deterministic" {
            has_non_deterministic = true
        }
    }

    if has_only_strict && has_no_strict {
        SetDiag(diag, "conflicting flags: onlyStrict and noStrict")
        fail Test262Error
    }
    if has_module && (has_only_strict || has_no_strict) {
        SetDiag(diag, "conflicting flags: module cannot be combined with onlyStrict or noStrict")
        fail Test262Error
    }
    if has_raw && (has_only_strict || has_no_strict || has_async || includes.Len() > 0) {
        SetDiag(diag, "conflicting flags: raw cannot be combined with strict/async flags or includes")
        fail Test262Error
    }
    if has_can_block_false && has_can_block_true {
        SetDiag(diag, "conflicting flags: CanBlockIsFalse and CanBlockIsTrue")
        fail Test262Error
    }

    var neg: ?NegativeSpec = none
    if has_negative {
        if !has_neg_phase || !has_neg_type || neg_type_str.Len() == 0 {
            SetDiag(diag, "negative frontmatter requires both phase and type")
            fail Test262Error
        }
        ph := ParseNegPhase(neg_phase_str) else { SetDiag(diag, "invalid negative.phase (expected parse, resolution, or runtime)")
            fail Test262Error }
        neg = some(NegativeSpec(phase: ph, err_type: neg_type_str))
    }

    return Frontmatter(
        description: description,
        esid: esid,
        includes: includes,
        flags: flags,
        features: features,
        locales: locales,
        negative: neg,
        has_only_strict: has_only_strict,
        has_no_strict: has_no_strict,
        has_module: has_module,
        has_raw: has_raw,
        has_async: has_async,
        has_can_block_false: has_can_block_false,
        has_can_block_true: has_can_block_true,
        has_generated: has_generated,
        has_non_deterministic: has_non_deterministic,
    )
}

const EmptyStrSlice: [0]str = []

/// Expands frontmatter flags into the exact sequence of `RunMode` executions (`INTERPRETING.md`).
export ExpandRunModes(a: &Arena, fm: &Frontmatter): OutOfMemory![]RunMode {
    var modes := List[RunMode].New(a)
    if fm.has_module {
        try modes.Push(RunMode.Module)
    } else if fm.has_raw {
        try modes.Push(RunMode.Raw)
    } else if fm.has_only_strict {
        try modes.Push(RunMode.Strict)
    } else if fm.has_no_strict {
        try modes.Push(RunMode.Sloppy)
    } else {
        try modes.Push(RunMode.Sloppy)
        try modes.Push(RunMode.Strict)
    }
    return modes.Done()[..]
}

/// Returns the ordered list of harness files to preload before the test body (`assert.js`, `sta.js`, `includes`, plus `doneprintHandle.js` if `async`; empty for `raw`).
export EffectiveIncludes(a: &Arena, fm: &Frontmatter): OutOfMemory![]str from a {
    if fm.has_raw {
        return &EmptyStrSlice
    }
    var out := List[str].New(a)
    try out.Push("assert.js")
    try out.Push("sta.js")
    var has_done := false
    for i in 0..fm.includes.Len() {
        inc := fm.includes[i]
        if inc == "doneprintHandle.js" {
            has_done = true
        }
        if inc != "assert.js" && inc != "sta.js" {
            try out.Push(try a.Dup(inc))
        }
    }
    if fm.has_async && !has_done {
        try out.Push("doneprintHandle.js")
    }
    return out.Done()[..]
}
