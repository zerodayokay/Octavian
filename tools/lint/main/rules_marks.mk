// Why: Enforces the `defect-ids`, `todo`, `no-io`, and `invariant-marks` lint rules.
// What: `ParseOpenHoles`, `ParseBugIdsValidated`, `ParseBugIds`, `ParseIoAllowed`, `CheckDefectIdsFile`, `CheckTodoFile`, `CheckNoIoFile`, `CheckFunctionContractClauses`, `CheckInvariantMarksFromPanicsJson`, `CheckInvariantMarksWorkspace`, and `CheckInvariantMarksSource`.
// How: Validates `// DEFECT` and `// TODO` tracking IDs, checks `Io` capability confinement below the API layer, and verifies `// INVARIANT` annotations on explicit panic sites and `requires`/`ensures` contracts.

import std.fs
import std.json

// ParseOpenHoles reads tools/lint/defects.json and returns all OPEN MKH-<n> ids.
ParseOpenHoles(a: &Arena, text: str into a): OutOfMemory!List[str] from a, text {
    var open_ids := List[str].New(a)
    root := json.ParseDom(a, text) else { return open_ids }
    recs_val := root.Get("records") else { return open_ids }
    match recs_val {
        .Array(items) {
            arr := items.Items()
            for idx in 0..arr.Len() {
                item := &arr[idx]
                id_val := item.Get("id") else { continue }
                id_str := id_val.Str() else { continue }
                id_copy := try DupStr(a, id_str)
                var is_closed := false
                tbl_val := item.Get("table") else {
                    try open_ids.Push(id_copy)
                    continue
                }
                if state_val := tbl_val.Get("mk_state_table") {
                    if st := state_val.Str() {
                        if HasPrefix(st, "closed") || HasPrefix(st, "Closed") || HasPrefix(st, "merged in ") || HasPrefix(st, "Merged in ") || HasPrefix(st, "refused") || HasPrefix(st, "Refused") || HasPrefix(st, "no change") || HasPrefix(st, "No change") {
                            is_closed = true
                        }
                    }
                }
                if !is_closed {
                    try open_ids.Push(id_copy)
                }
            }
        }
        _ {}
    }
    return open_ids
}

// IsIsoDate returns true for `YYYY-MM-DD`.
IsIsoDate(s: str): bool {
    bs := s.AsBytes()
    if bs.Len() != 10 {
        return false
    }
    return IsDigit(bs[0]) && IsDigit(bs[1]) && IsDigit(bs[2]) && IsDigit(bs[3]) && bs[4] == ByteMinus && IsDigit(bs[5]) && IsDigit(bs[6]) && bs[7] == ByteMinus && IsDigit(bs[8]) && IsDigit(bs[9])
}

// IsBugIdToken returns true for `BUG-<digits>`.
IsBugIdToken(s: str): bool {
    if !HasPrefix(s, "BUG-") || s.Len() <= 4 {
        return false
    }
    bs := s.AsBytes()
    for i in 4..bs.Len() {
        if !IsDigit(bs[i]) {
            return false
        }
    }
    return true
}

// ParseBugIdsValidated parses tests/bugs.txt
// and records findings for malformed lines.
ParseBugIdsValidated(a: &Arena into findings, text: str, findings: mut List[Finding]): OutOfMemory!List[str] from a {
    var ids := List[str].New(a)
    lines := try SplitLines(a, text)
    var ln := 0
    for raw in lines.Items() {
        ln += 1
        line := TrimSpace(raw)
        if line.Len() == 0 || line.AsBytes()[0] == ByteHash {
            continue
        }
        p1 := FindByteFrom(line, BytePipe, 0)
        p2 := if p1 >= 0 { FindByteFrom(line, BytePipe, p1 + 1) } else { -1 }
        p3 := if p2 >= 0 { FindByteFrom(line, BytePipe, p2 + 1) } else { -1 }
        if p1 < 0 || p2 < 0 || p3 < 0 {
            try AddFinding(a, findings, "todo", "tests/bugs.txt", ln, "L-214: bugs.txt row must have 4 fields: BUG-<n> | <YYYY-MM-DD> | <summary> | <owner>")
            continue
        }
        id := TrimSpace(line[0..p1])
        dt := TrimSpace(line[p1 + 1..p2])
        summary := TrimSpace(line[p2 + 1..p3])
        owner := TrimSpace(line[p3 + 1..line.Len()])
        if !IsBugIdToken(id) || !IsIsoDate(dt) || summary.Len() == 0 || owner.Len() == 0 {
            try AddFinding(a, findings, "todo", "tests/bugs.txt", ln, "L-214: malformed bugs.txt entry (expected BUG-<n> | YYYY-MM-DD | summary | owner)")
            continue
        }
        try ids.Push(try DupStr(a, id))
    }
    return ids
}

// ParseBugIds parses valid rows from tests/bugs.txt.
ParseBugIds(a: &Arena, text: str): OutOfMemory!List[str] from a {
    var ignored := List[Finding].New(a)
    return try ParseBugIdsValidated(a, text, mut ignored)
}

// ParseIoAllowed parses tools/lint/io-allowed.txt (`<member>.<module>.<Item> | <reason>`).
ParseIoAllowed(a: &Arena, text: str): OutOfMemory!List[str] from a {
    var allowed := List[str].New(a)
    lines := try SplitLines(a, text)
    for raw in lines.Items() {
        line := TrimSpace(raw)
        if line.Len() == 0 || line.AsBytes()[0] == ByteHash {
            continue
        }
        pipe := FindByteFrom(line, BytePipe, 0)
        key := if pipe >= 0 { TrimSpace(line[0..pipe]) } else { line }
        if key.Len() > 0 {
            try allowed.Push(try DupStr(a, key))
        }
    }
    return allowed
}

// Rule 5: `defect-ids` (CS24) — every `// DEFECT MKH-<n>` names an OPEN hole in tools/lint/defects.json.
CheckDefectIdsFile(a: &Arena into findings, sf: &SourceFile, open_holes: []str, findings: mut List[Finding]): OutOfMemory!void {
    lines := try SplitLines(a, sf.text)
    var ln := 0
    for raw in lines.Items() {
        ln += 1
        // Match `// DEFECT ...` marker at start of comment (CS24).
        rest := DefectMarkRest(raw) else { continue }
        if !HasPrefix(rest, "MKH-") {
            try AddFinding(a, findings, "defect-ids", sf.rel_path, ln, "CS24: `// DEFECT` must cite `MKH-<n>`")
            continue
        }
        // Validate every `MKH-<digits>` cited in the DEFECT tag.
        bs := rest.AsBytes()
        var found_any := false
        var i := 0
        for i < bs.Len() {
            end := MkhIdEnd(bs, i)
            if end >= 0 {
                if end == i + 4 {
                    try AddFinding(a, findings, "defect-ids", sf.rel_path, ln, "CS24: `// DEFECT` has malformed MKH id")
                    found_any = true
                    i = end
                    continue
                }
                found_any = true
                id := rest[i..end]
                if !ListHas(open_holes, id) {
                    msg := try a.Fmt("CS24: DEFECT id `{id}` is not an open hole in tools/lint/defects.json", (id: id))
                    try AddFinding(a, findings, "defect-ids", sf.rel_path, ln, msg)
                }
                i = end
                continue
            }
            if bs[i] == ByteColon {
                break
            }
            i += 1
        }
        if !found_any {
            try AddFinding(a, findings, "defect-ids", sf.rel_path, ln, "CS24: `// DEFECT` has malformed MKH id")
        }
    }
}

// HasValidTodoId checks whether comment text contains a valid L<n>-<nn>, MKH-<n>, or registered BUG-<n>,
// and rejects any unregistered BUG-<n> cited in the same TODO.
HasValidTodoId(cmt: str, bug_ids: []str): bool {
    bs := cmt.AsBytes()
    var has_valid := false
    var has_unregistered_bug := false
    var i := 0
    for i < bs.Len() {
        // Check L<digits>-<digits>
        if bs[i] == 76 && (i == 0 || !IsIdentByte(bs[i - 1])) {
            var j := i + 1
            for j < bs.Len() && IsDigit(bs[j]) {
                j += 1
            }
            if j > i + 1 && j < bs.Len() && bs[j] == ByteMinus {
                var k := j + 1
                for k < bs.Len() && IsDigit(bs[k]) {
                    k += 1
                }
                if k > j + 1 && (k == bs.Len() || !IsIdentByte(bs[k])) {
                    has_valid = true
                }
            }
        }
        // Check MKH-<digits>
        if BytesMatchAt(bs, i, b"MKH-") && (i == 0 || !IsIdentByte(bs[i - 1])) {
            var j := i + 4
            for j < bs.Len() && IsDigit(bs[j]) {
                j += 1
            }
            if j > i + 4 && (j == bs.Len() || !IsIdentByte(bs[j])) {
                has_valid = true
            }
        }
        // Check BUG-<digits> against tests/bugs.txt
        if BytesMatchAt(bs, i, b"BUG-") && (i == 0 || !IsIdentByte(bs[i - 1])) {
            var j := i + 4
            for j < bs.Len() && IsDigit(bs[j]) {
                j += 1
            }
            if j > i + 4 && (j == bs.Len() || !IsIdentByte(bs[j])) {
                id := cmt[i..j]
                if ListHas(bug_ids, id) {
                    has_valid = true
                } else {
                    has_unregistered_bug = true
                }
            }
        }
        i += 1
    }
    return has_valid && !has_unregistered_bug
}

// Rule 6: `todo` — every TODO comment has a valid task id, hole id, or registered BUG-<n>.
CheckTodoFile(a: &Arena into findings, sf: &SourceFile, bug_ids: []str, findings: mut List[Finding]): OutOfMemory!void {
    lines := try SplitLines(a, sf.text)
    var ln := 0
    for raw in lines.Items() {
        ln += 1
        cmt := TrimSpace(LineComment(raw))
        if cmt.Len() == 0 {
            continue
        }
        is_todo := (HasPrefix(cmt, "TODO") && (cmt.Len() == 4 || !IsIdentByte(cmt.AsBytes()[4]))) || Contains(cmt, "TODO:") || Contains(cmt, "TODO(")
        if is_todo {
            if !HasValidTodoId(cmt, bug_ids) {
                try AddFinding(a, findings, "todo", sf.rel_path, ln, "L-214: TODO must carry a valid L<n>-<nn>, MKH-<n>, or registered BUG-<n> from tests/bugs.txt")
            }
        }
    }
}

// HasIoType returns true if a type annotation (after `:` not `:=`, or after `=` in a `type` alias) references `Io`.
HasIoType(code: str): bool {
    if HasPrefix(code, "type ") || HasPrefix(code, "export type ") {
        eq := FindByteFrom(code, ByteEq, 0)
        if eq >= 0 && ContainsWord(code[eq + 1..code.Len()], "Io") {
            return true
        }
    }
    var pos := 0
    for {
        c := FindByteFrom(code, ByteColon, pos)
        if c < 0 {
            return false
        }
        if c + 1 < code.Len() && code.AsBytes()[c + 1] == ByteEq {
            pos = c + 2
            continue
        }
        // Scan type slice up to `{` or end of line.
        end_brace := FindByteFrom(code, ByteLBrace, c + 1)
        seg := if end_brace >= 0 { code[c + 1..end_brace] } else { code[c + 1..code.Len()] }
        if ContainsWord(seg, "Io") {
            return true
        }
        pos = c + 1
    }
}

// ExtractTopLevelItemName extracts the function/type name on a top-level declaration line.
ExtractTopLevelItemName(code: str): str from code {
    var rest := code
    if HasPrefix(rest, "export ") {
        rest = TrimSpace(rest[7..rest.Len()])
    }
    if HasPrefix(rest, "extern ") {
        rest = TrimSpace(rest[7..rest.Len()])
        if rest.Len() > 0 && rest.AsBytes()[0] == ByteQuote {
            sp := ParseQuotedString(rest, 0)
            if sp.next > 0 {
                rest = TrimSpace(rest[sp.next..rest.Len()])
            }
        }
    }
    if HasPrefix(rest, "plain ") {
        rest = TrimSpace(rest[6..rest.Len()])
    }
    if HasPrefix(rest, "mut ") {
        rest = TrimSpace(rest[4..rest.Len()])
    }
    if HasPrefix(rest, "linear ") {
        rest = TrimSpace(rest[7..rest.Len()])
    }
    if HasPrefix(rest, "view ") {
        rest = TrimSpace(rest[5..rest.Len()])
    }
    if HasPrefix(rest, "open ") {
        rest = TrimSpace(rest[5..rest.Len()])
    }
    if HasPrefix(rest, "struct ") {
        rest = TrimSpace(rest[7..rest.Len()])
    } else if HasPrefix(rest, "enum ") {
        rest = TrimSpace(rest[5..rest.Len()])
    } else if HasPrefix(rest, "interface ") {
        rest = TrimSpace(rest[10..rest.Len()])
    } else if HasPrefix(rest, "type ") {
        rest = TrimSpace(rest[5..rest.Len()])
    } else if HasPrefix(rest, "const ") {
        rest = TrimSpace(rest[6..rest.Len()])
    } else if HasPrefix(rest, "var ") {
        rest = TrimSpace(rest[4..rest.Len()])
    } else if HasPrefix(rest, "error ") {
        rest = TrimSpace(rest[6..rest.Len()])
    }
    bs := rest.AsBytes()
    var end := 0
    for end < bs.Len() && (IsIdentByte(bs[end]) || bs[end] == ByteDot) {
        end += 1
    }
    // Handle generic owner methods like `Type[T].Method(...)`.
    if end < bs.Len() && bs[end] == ByteLBracket {
        rb := FindByteFrom(rest, ByteRBracket, end + 1)
        if rb > end && rb + 1 < bs.Len() && bs[rb + 1] == ByteDot {
            var mend := rb + 2
            for mend < bs.Len() && IsIdentByte(bs[mend]) {
                mend += 1
            }
            if mend > rb + 2 {
                // Return `Type.Method` in-place only if no generics; callers handle generic owner via CheckFunctionContractClauses.
                return rest[0..mend]
            }
        }
    }
    return rest[0..end]
}

// IsIoAllowed checks both exact `<member>.<mod_dir>.<item>` and normalized `oct_platform.native.<item>`.
IsIoAllowed(a: &Arena, io_allowed: []str, member: str, mod_dir: str, item: str): OutOfMemory!bool {
    key := try a.Fmt("{m}.{d}.{i}", (m: member, d: mod_dir, i: item))
    if ListHas(io_allowed, key) {
        return true
    }
    if member == "oct_platform" && (mod_dir == "windows" || mod_dir == "linux" || mod_dir == "macos") {
        nkey := try a.Fmt("oct_platform.native.{i}", (i: item))
        if ListHas(io_allowed, nkey) {
            return true
        }
    }
    return false
}

// Rule 9: `no-io` (CS5, AS5) — no function or type in layers 0..6 holds/takes Io unless in io-allowed.txt.
// Supports both single-line and multi-line function signatures, return types, type aliases, and structs/enums.
CheckNoIoFile(a: &Arena into findings, sf: &SourceFile, io_allowed: []str, findings: mut List[Finding]): OutOfMemory!void {
    if !IsBelowApiLayer(sf.member) || sf.is_test {
        return
    }
    lines := try SplitLines(a, sf.text)
    var depth := 0
    var in_type := false
    var in_fn_sig := false
    var cur_item := ""
    var in_test := false
    var ln := 0
    for raw in lines.Items() {
        ln += 1
        code := TrimSpace(StripLineComment(raw))
        if code.Len() == 0 {
            continue
        }
        if depth == 0 {
            if !in_fn_sig {
                in_test = HasPrefix(code, "test ") || HasPrefix(code, "test\"")
                in_type = false
                cur_item = ""
                if !in_test {
                    if ContainsWord(code, "struct") || ContainsWord(code, "enum") {
                        cur_item = ExtractTopLevelItemName(code)
                        in_type = true
                        // Handle single-line `struct S { io: Io }` too.
                        if HasIoType(code) {
                            if !(try IsIoAllowed(a, io_allowed, sf.member, sf.mod_dir, cur_item)) {
                                msg := try a.Fmt("CS5/AS5: type `{m}.{d}.{t}` holds Io below the API layer and is not in tools/lint/io-allowed.txt", (m: sf.member, d: sf.mod_dir, t: cur_item))
                                try AddFinding(a, findings, "no-io", sf.rel_path, ln, msg)
                            }
                        }
                    } else if HasPrefix(code, "type ") || HasPrefix(code, "export type ") {
                        cur_item = ExtractTopLevelItemName(code)
                        if HasIoType(code) {
                            if !(try IsIoAllowed(a, io_allowed, sf.member, sf.mod_dir, cur_item)) {
                                msg := try a.Fmt("CS5/AS5: type `{m}.{d}.{t}` references Io below the API layer and is not in tools/lint/io-allowed.txt", (m: sf.member, d: sf.mod_dir, t: cur_item))
                                try AddFinding(a, findings, "no-io", sf.rel_path, ln, msg)
                            }
                        }
                    } else if Contains(code, "(") && !HasPrefix(code, "import ") && !HasPrefix(code, "const ") && !HasPrefix(code, "export const ") && !HasPrefix(code, "gen ") {
                        cur_item = ExtractTopLevelItemName(code)
                        in_fn_sig = true
                        if HasIoType(code) {
                            if !(try IsIoAllowed(a, io_allowed, sf.member, sf.mod_dir, cur_item)) {
                                msg := try a.Fmt("CS5/AS5: `{m}.{d}.{f}` takes or returns Io below the API layer and is not in tools/lint/io-allowed.txt", (m: sf.member, d: sf.mod_dir, f: cur_item))
                                try AddFinding(a, findings, "no-io", sf.rel_path, ln, msg)
                            }
                        }
                    }
                }
            } else {
                // Continuation line of a multi-line function signature at depth 0 (before `{`).
                if HasIoType(code) {
                    if !(try IsIoAllowed(a, io_allowed, sf.member, sf.mod_dir, cur_item)) {
                        msg := try a.Fmt("CS5/AS5: `{m}.{d}.{f}` takes or returns Io below the API layer and is not in tools/lint/io-allowed.txt", (m: sf.member, d: sf.mod_dir, f: cur_item))
                        try AddFinding(a, findings, "no-io", sf.rel_path, ln, msg)
                    }
                }
            }
        } else if in_type && !in_test && depth == 1 {
            if HasIoType(code) {
                if !(try IsIoAllowed(a, io_allowed, sf.member, sf.mod_dir, cur_item)) {
                    msg := try a.Fmt("CS5/AS5: type `{m}.{d}.{t}` holds Io below the API layer and is not in tools/lint/io-allowed.txt", (m: sf.member, d: sf.mod_dir, t: cur_item))
                    try AddFinding(a, findings, "no-io", sf.rel_path, ln, msg)
                }
            }
        }
        delta := CountBraces(code)
        if delta > 0 {
            in_fn_sig = false
        }
        depth += delta
        if depth <= 0 {
            depth = 0
            in_type = false
            in_test = false
            if Contains(code, "{") || (in_fn_sig && HasPrefix(code, "extern ")) {
                in_fn_sig = false
            }
        }
    }
}

// HasInvariantMark returns true if line text contains `// INVARIANT <id>: <why>`.
HasInvariantMark(line: str): bool {
    cmt := TrimSpace(LineComment(line))
    if !HasPrefix(cmt, "INVARIANT ") {
        return false
    }
    rest := TrimSpace(cmt[10..cmt.Len()])
    colon := FindByteFrom(rest, ByteColon, 0)
    if colon <= 0 {
        return false
    }
    why := TrimSpace(rest[colon + 1..rest.Len()])
    return why.Len() > 0
}

// CheckFunctionContractClauses implements (1):
// for a function with a `kind == "contract"` site in `mk query panics`, locate its declaration in `ls`
// and require `// INVARIANT <id>: <why>` on every `requires`/`ensures` clause line (or the line above it).
CheckFunctionContractClauses(
    a: &Arena into findings,
    full_rel: str,
    fn_name: str,
    ls: []str,
    findings: mut List[Finding],
): OutOfMemory!void {
    // Find top-level declaration matching fn_name (e.g. `Foo` or `Type.Foo`).
    var depth := 0
    var in_target := false
    var checked_any := false
    for idx in 0..ls.Len() {
        code := TrimSpace(StripLineComment(ls[idx]))
        if depth == 0 && !in_target && code.Len() > 0 {
            if Contains(code, "(") && !HasPrefix(code, "import ") && !HasPrefix(code, "const ") && !HasPrefix(code, "gen ") && !HasPrefix(code, "test ") {
                decl_name := ExtractTopLevelItemName(code)
                // Normalize `Type[T].Method` -> `Type.Method` for matching mk query panics function names.
                var norm_decl := decl_name
                lb := FindByteFrom(decl_name, ByteLBracket, 0)
                rb := if lb >= 0 { FindByteFrom(decl_name, ByteRBracket, lb + 1) } else { -1 }
                if lb > 0 && rb > lb {
                    norm_decl = try a.Fmt("{pre}{post}", (pre: decl_name[0..lb], post: decl_name[rb + 1..decl_name.Len()]))
                }
                if norm_decl == fn_name {
                    in_target = true
                }
            }
        }
        if in_target {
            if HasPrefix(code, "requires ") || HasPrefix(code, "requires\t") || HasPrefix(code, "ensures ") || HasPrefix(code, "ensures\t") || HasPrefix(code, "invariant ") || HasPrefix(code, "invariant\t") || ContainsWord(code, "requires") || ContainsWord(code, "ensures") {
                checked_any = true
                here_ok := HasInvariantMark(ls[idx])
                above_ok := idx > 0 && HasInvariantMark(ls[idx - 1])
                if !here_ok && !above_ok {
                    msg := try a.Fmt("CS12/L-319: contract clause of `{f}` lacks `// INVARIANT <id>: <why>`", (f: fn_name))
                    try AddFinding(a, findings, "invariant-marks", full_rel, idx + 1, msg)
                }
            }
            if Contains(code, "{") {
                in_target = false
            }
        }
        depth += CountBraces(code)
        if depth < 0 {
            depth = 0
        }
    }
    if !checked_any {
        msg := try a.Fmt("CS12/L-319: function `{f}` reported a contract panic site but no contract clauses were found", (f: fn_name))
        try AddFinding(a, findings, "invariant-marks", full_rel, 1, msg)
    }
}

// CheckInvariantMarksFromPanicsJson checks explicit non-test panic sites from `mk query panics --member <name> --json`
// including (1) contract clause checks and `complete == true` verification.
CheckInvariantMarksFromPanicsJson(
    a: &Arena into findings,
    io: Io,
    root: str,
    member_dir: str,
    json_text: str into a,
    findings: mut List[Finding],
): OutOfMemory!void {
    doc := json.ParseDom(a, json_text) else {
        try AddFinding(a, findings, "invariant-marks", member_dir, 1, "failed to parse mk query panics JSON")
        return
    }
    if cv := doc.Get("complete") {
        match cv {
            .Bool(b) {
                if !*b {
                    try AddFinding(a, findings, "invariant-marks", member_dir, 1, "CS12: mk query panics reported complete=false (missing function bodies)")
                }
            }
            _ {}
        }
    }
    sites_val := doc.Get("sites") else { return }
    var checked_contract_fns := List[str].New(a)
    match sites_val {
        .Array(items) {
            arr := items.Items()
            for sidx in 0..arr.Len() {
                site := &arr[sidx]
                var is_explicit := false
                if ev := site.Get("explicit") {
                    match ev {
                        .Bool(b) { is_explicit = *b }
                        _ {}
                    }
                }
                if !is_explicit {
                    continue
                }
                var is_test := false
                if tv := site.Get("test") {
                    match tv {
                        .Bool(b) { is_test = *b }
                        _ {}
                    }
                }
                if is_test {
                    continue
                }
                file_rel := if fv := site.Get("file") { fv.Str() else { "" } } else { "" }
                kind := if kv := site.Get("kind") { kv.Str() else { "" } } else { "" }
                fn_name := if nv := site.Get("function") { nv.Str() else { "" } } else { "" }
                line_num := if lv := site.Get("line") {
                    if n := lv.Int() { Cast[int](n) } else { 0 }
                } else { 0 }
                if file_rel.Len() == 0 || line_num <= 0 {
                    continue
                }
                full_rel := try JoinPath(a, member_dir, file_rel)
                full_path := try JoinPath(a, root, full_rel)
                src := fs.ReadText(a, io, full_path) else {
                    try AddFinding(a, findings, "invariant-marks", full_rel, line_num, "CS12: cannot read source file for panic site")
                    continue
                }
                lines := try SplitLines(a, src)
                ls := lines.Items()
                // (1): contract sites report at `requires` or at each `return` guarded by `ensures`;
                // verify `// INVARIANT` on every contract clause of that function once per function.
                if kind == "contract" && fn_name.Len() > 0 {
                    ckey := try a.Fmt("{f}::{n}", (f: full_rel, n: fn_name))
                    if !ListHas(checked_contract_fns.Items(), ckey) {
                        try checked_contract_fns.Push(ckey)
                        try CheckFunctionContractClauses(a, full_rel, fn_name, ls, findings)
                    }
                    continue
                }
                if line_num > ls.Len() {
                    continue
                }
                here_ok := HasInvariantMark(ls[line_num - 1])
                above_ok := line_num >= 2 && HasInvariantMark(ls[line_num - 2])
                if !here_ok && !above_ok {
                    try AddFinding(a, findings, "invariant-marks", full_rel, line_num, "CS12: explicit panic site outside test block lacks `// INVARIANT <id>: <why>`")
                }
            }
        }
        _ {}
    }
}

// Rule 10 (workspace): run `mk query panics --member <name> --root <root> --json` for every engine member, oct_shell, and oct_checking.
CheckInvariantMarksWorkspace(
    a: &Arena into findings,
    io: Io,
    root: str,
    mk_exe: str,
    layout: &WorkspaceLayout,
    findings: mut List[Finding],
): OutOfMemory!void {
    ms := layout.members.Items()
    for mi in 0..ms.Len() {
        m := &ms[mi]
        if !IsEngineOrShell(m.name) {
            continue
        }
        if text := try RunMemberQuery(a, io, mk_exe, "panics", root, m, "invariant-marks", findings) {
            try CheckInvariantMarksFromPanicsJson(a, io, root, m.dir, text, findings)
        }
    }
}

// CheckInvariantMarksSource checks explicit panic sites (Assert, Panic, Must, requires/ensures/invariant)
// directly in source text (used for unit tests and offline checks).
CheckInvariantMarksSource(a: &Arena into findings, sf: &SourceFile, findings: mut List[Finding]): OutOfMemory!void {
    if sf.is_test {
        return
    }
    lines := try SplitLines(a, sf.text)
    ls := lines.Items()
    var depth := 0
    var in_test := false
    for idx in 0..ls.Len() {
        code := TrimSpace(StripLineComment(ls[idx]))
        if depth == 0 {
            in_test = HasPrefix(code, "test ") || HasPrefix(code, "test\"")
        }
        if !in_test {
            is_explicit := Contains(code, "Assert(") || Contains(code, "Panic(") || Contains(code, ".Must(") || HasPrefix(code, "requires ") || HasPrefix(code, "ensures ") || HasPrefix(code, "invariant ")
            if is_explicit {
                here_ok := HasInvariantMark(ls[idx])
                above_ok := idx > 0 && HasInvariantMark(ls[idx - 1])
                if !here_ok && !above_ok {
                    try AddFinding(a, findings, "invariant-marks", sf.rel_path, idx + 1, "CS12: explicit panic site outside test block lacks `// INVARIANT <id>: <why>`")
                }
            }
        }
        depth += CountBraces(code)
        if depth <= 0 {
            depth = 0
            in_test = false
        }
    }
}
