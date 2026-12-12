// Why: Enforces G1 panic-freedom invariants by checking fuzz targets, `testing.Fuzz` conventions, seed corpora, and `mk query stack` boundedness.
// What: `FuzzTargetRow`, `StackAuditRow`, `CheckG1StaticTables`, `CheckFuzzConvention`, `CheckStackQueryJson`, `ReadModuleMkFiles`, `CountCorpusSeeds`, and `RunG1Check`.
// How: Cross-checks `tools/fuzz/targets.txt` against `tools/fuzz/stack-audit.txt`, scans module `.mk` files for `testing.Fuzz` wiring, and validates `mk query stack --json` bounds for active targets.

import std.fs
import std.json
import std.proc

// Parsed row from tools/fuzz/targets.txt.
plain view struct FuzzTargetRow {
    target: str
    member_dir: str
    module: str
    fuzz_fn: str
    test_name: str
    corpus_dir: str
    due_milestone: str
    due_task: str
    active: bool
}

// Parsed row from tools/fuzz/stack-audit.txt.
plain view struct StackAuditRow {
    target: str
    member_dir: str
    stack_symbol: str
    bound_kind: str
    max_frames: int
    note: str
}

// Strips `// ...` comments outside string literals for lightweight Mk declaration scanning.
StripLineCommentG1(raw: str): str from raw {
    bs := raw.AsBytes()
    var in_str := false
    var i := 0
    for i < bs.Len() {
        b := bs[i]
        if in_str {
            if b == 92 && i + 1 < bs.Len() {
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
        if b == 47 && i + 1 < bs.Len() && bs[i + 1] == 47 {
            return raw[0..i]
        }
        i += 1
    }
    return raw
}

// Counts net `{` minus `}` outside string literals on a comment-stripped line.
CountBracesG1(code: str): int {
    bs := code.AsBytes()
    var in_str := false
    var d := 0
    var i := 0
    for i < bs.Len() {
        b := bs[i]
        if in_str {
            if b == 92 && i + 1 < bs.Len() {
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
        } else if b == 123 {
            d += 1
        } else if b == 125 {
            d -= 1
        }
        i += 1
    }
    return d
}

// Parses tools/fuzz/targets.txt and appends schema findings.
ParseFuzzTargetsTxt(
    a: &Arena into findings,
    text: str,
    findings: mut List[CiFinding],
): OutOfMemory!List[FuzzTargetRow] from a {
    var out := List[FuzzTargetRow].New(a)
    var seen := List[str].New(a)
    lines := try SplitLines(a, text)
    for raw in lines.Items() {
        line := TrimAll(raw)
        if line.Len() == 0 || line.AsBytes()[0] == ByteHash {
            continue
        }
        cols := try SplitPipe(a, line)
        if cols.Len() != 9 {
            try AddCiFinding(a, findings, "G1", try a.Fmt("malformed tools/fuzz/targets.txt line (expected 9 columns): {l}", (l: line)))
            continue
        }
        tgt := cols[0]
        mdir := cols[1]
        mod := cols[2]
        fn_name := cols[3]
        tname := cols[4]
        cdir := cols[5]
        due_m := cols[6]
        due_t := cols[7]
        st_s := cols[8]

        if tgt.Len() == 0 || mdir.Len() == 0 || mod.Len() == 0 || fn_name.Len() == 0 || tname.Len() == 0 || cdir.Len() == 0 {
            try AddCiFinding(a, findings, "G1", try a.Fmt("empty column in targets.txt for '{t}'", (t: tgt)))
            continue
        }
        if ListContainsStr(seen.Items(), tgt) {
            try AddCiFinding(a, findings, "G1", try a.Fmt("duplicate target '{t}' in tools/fuzz/targets.txt", (t: tgt)))
            continue
        }
        try seen.Push(tgt)

        if ParseMilestoneNum(due_m).IsNone() {
            try AddCiFinding(a, findings, "G1", try a.Fmt("invalid due_milestone '{m}' for target '{t}'", (m: due_m, t: tgt)))
            continue
        }
        if !IsValidTaskId(due_t) {
            try AddCiFinding(a, findings, "G1", try a.Fmt("invalid due_task '{k}' for target '{t}'", (k: due_t, t: tgt)))
            continue
        }
        var is_active := false
        if st_s == "active" {
            is_active = true
        } else if st_s != "planned" {
            try AddCiFinding(a, findings, "G1", try a.Fmt("invalid status '{s}' for target '{t}' (expected active or planned)", (s: st_s, t: tgt)))
            continue
        }
        try out.Push(FuzzTargetRow(
            target: tgt,
            member_dir: mdir,
            module: mod,
            fuzz_fn: fn_name,
            test_name: tname,
            corpus_dir: cdir,
            due_milestone: due_m,
            due_task: due_t,
            active: is_active,
        ))
    }
    return out
}

// Parses tools/fuzz/stack-audit.txt and appends schema findings.
ParseStackAuditRowsTxt(
    a: &Arena into findings,
    text: str,
    findings: mut List[CiFinding],
): OutOfMemory!List[StackAuditRow] from a {
    var out := List[StackAuditRow].New(a)
    var seen := List[str].New(a)
    lines := try SplitLines(a, text)
    for raw in lines.Items() {
        line := TrimAll(raw)
        if line.Len() == 0 || line.AsBytes()[0] == ByteHash {
            continue
        }
        cols := try SplitPipe(a, line)
        if cols.Len() != 6 {
            try AddCiFinding(a, findings, "G1", try a.Fmt("malformed tools/fuzz/stack-audit.txt line (expected 6 columns): {l}", (l: line)))
            continue
        }
        tgt := cols[0]
        mdir := cols[1]
        sym := cols[2]
        bkind := cols[3]
        mf_s := cols[4]
        note := cols[5]

        if tgt.Len() == 0 || mdir.Len() == 0 || sym.Len() == 0 || note.Len() == 0 {
            try AddCiFinding(a, findings, "G1", try a.Fmt("empty column in stack-audit.txt for '{t}'", (t: tgt)))
            continue
        }
        if ListContainsStr(seen.Items(), tgt) {
            try AddCiFinding(a, findings, "G1", try a.Fmt("duplicate target '{t}' in tools/fuzz/stack-audit.txt", (t: tgt)))
            continue
        }
        try seen.Push(tgt)
        if bkind != "bounded" && bkind != "audited" {
            try AddCiFinding(a, findings, "G1", try a.Fmt("invalid bound_kind '{b}' for '{t}' (expected bounded or audited)", (b: bkind, t: tgt)))
            continue
        }
        max_f := ParseDecInt(mf_s) else {
            try AddCiFinding(a, findings, "G1", try a.Fmt("invalid max_frames '{m}' for '{t}'", (m: mf_s, t: tgt)))
            continue
        }
        if max_f <= 0 {
            try AddCiFinding(a, findings, "G1", try a.Fmt("max_frames must be positive for '{t}'", (t: tgt)))
            continue
        }
        try out.Push(StackAuditRow(
            target: tgt,
            member_dir: mdir,
            stack_symbol: sym,
            bound_kind: bkind,
            max_frames: max_f,
            note: note,
        ))
    }
    return out
}

// Finds StackAuditRow for target name.
FindStackAuditByTarget(audits: []StackAuditRow, target: str): ?StackAuditRow from audits {
    for r in audits {
        if r.target == target {
            return some(r)
        }
    }
    return none
}

// Validates cross-table consistency between targets.txt and stack-audit.txt.
CheckG1StaticTables(
    a: &Arena into findings,
    targets_text: str,
    audits_text: str,
    findings: mut List[CiFinding],
): OutOfMemory!(targets: List[FuzzTargetRow], audits: List[StackAuditRow]) from a {
    targets := try ParseFuzzTargetsTxt(a, targets_text, findings)
    audits := try ParseStackAuditRowsTxt(a, audits_text, findings)

    for ar in audits.Items() {
        var matched := false
        for t in targets.Items() {
            if t.target == ar.target {
                matched = true
                break
            }
        }
        if !matched {
            try AddCiFinding(a, findings, "G1", try a.Fmt("stack-audit.txt cites unknown target '{t}'", (t: ar.target)))
        }
    }

    for t in targets.Items() {
        if !t.active {
            continue
        }
        ar := FindStackAuditByTarget(audits.Items(), t.target) else {
            try AddCiFinding(a, findings, "G1", try a.Fmt("active target '{t}' in targets.txt has no audit row in tools/fuzz/stack-audit.txt (AES 2f)", (t: t.target)))
            continue
        }
        if ar.member_dir != t.member_dir {
            try AddCiFinding(a, findings, "G1", try a.Fmt("stack-audit.txt member_dir '{a}' disagrees with targets.txt '{b}' for '{t}'", (a: ar.member_dir, b: t.member_dir, t: t.target)))
        }
        if ar.stack_symbol != t.fuzz_fn && !HasSuffix(ar.stack_symbol, try a.Fmt(".{f}", (f: t.fuzz_fn))) {
            try AddCiFinding(a, findings, "G1", try a.Fmt("stack-audit.txt symbol '{s}' does not match fuzz_fn '{f}' for '{t}'", (s: ar.stack_symbol, f: t.fuzz_fn, t: t.target)))
        }
    }
    return (targets: targets, audits: audits)
}

// Checks whether a module's `.mk` files satisfy the G1 `testing.Fuzz` convention:
//   1. Function `<fuzz_fn>(data: []u8)` is defined;
//   2. A `tests_*.mk` file defines `test "<test_name>"` containing `testing.Fuzz(<fuzz_fn>)`.
CheckModuleFuzzConvention(
    a: &Arena into findings,
    target: &FuzzTargetRow,
    file_names: []str,
    file_texts: []str,
    findings: mut List[CiFinding],
): OutOfMemory!void {
    fn_pat := try a.Fmt("{f}(", (f: target.fuzz_fn))
    test_hdr := try a.Fmt("test \"{n}\"", (n: target.test_name))
    fuzz_call := try a.Fmt("testing.Fuzz({f})", (f: target.fuzz_fn))

    var has_fn_decl := false
    var has_fuzz_test := false

    n := if file_names.Len() < file_texts.Len() { file_names.Len() } else { file_texts.Len() }
    for fi in 0..n {
        fname := file_names[fi]
        is_tests_file := HasPrefix(fname, "tests_") && HasSuffix(fname, ".mk")
        lines := try SplitLines(a, file_texts[fi])
        var depth := 0
        var in_target_test := false
        var in_fn_sig := false
        for raw in lines.Items() {
            code := TrimAll(StripLineCommentG1(raw))
            if depth == 0 && code.Len() > 0 {
                if !HasPrefix(code, "test ") {
                    pos := FindSub(code, fn_pat, 0)
                    // Ensure exact function name match (preceded by start-of-line or space).
                    if pos == 0 || (pos > 0 && IsSpace(code.AsBytes()[pos - 1])) {
                        in_fn_sig = true
                    }
                }
                if in_fn_sig && ContainsSub(code, "[]u8") {
                    has_fn_decl = true
                    in_fn_sig = false
                }
                if is_tests_file && HasPrefix(code, test_hdr) {
                    in_target_test = true
                }
            }
            if in_target_test && ContainsSub(code, fuzz_call) {
                has_fuzz_test = true
            }
            depth += CountBracesG1(code)
            if depth > 0 {
                in_fn_sig = false
            }
            if depth <= 0 {
                depth = 0
                in_target_test = false
            }
        }
    }

    if !has_fn_decl {
        try AddCiFinding(
            a,
            findings,
            "G1",
            try a.Fmt("active target '{t}': missing `{f}(data: []u8)` in {m}/{mod} (AES 2f)", (t: target.target, f: target.fuzz_fn, m: target.member_dir, mod: target.module)),
        )
    }
    if !has_fuzz_test {
        try AddCiFinding(
            a,
            findings,
            "G1",
            try a.Fmt("active target '{t}': missing `test \"{tn}\" {{ testing.Fuzz({f}) }}` in {m}/{mod}/tests_*.mk (AES 2f)", (t: target.target, tn: target.test_name, f: target.fuzz_fn, m: target.member_dir, mod: target.module)),
        )
    }
}

// Validates `mk query stack --json` output against an audit row's bound_kind and max_frames. The answer's lines
// include a `bounded:` header (no recursion, or every recursion bounded by a depth parameter), or `no static bound:`
// with an unbounded recursion, a walk cut short, or indirect calls; then `deepest direct chain: N frame(s)` and one
// `depth-bounded recursion ...` line per bounded recursion. Only `no static bound:` lines say a stack is unbounded,
// and an `audited` row accepts the indirect-call form alone (its dispatch is audited by hand).
CheckStackQueryJson(
    a: &Arena into findings,
    target_name: str,
    json_text: str,
    bound_kind: str,
    max_frames: int,
    findings: mut List[CiFinding],
): OutOfMemory!void {
    doc := json.ParseDom(a, try DupStr(a, json_text)) else {
        try AddCiFinding(a, findings, "G1", try a.Fmt("target '{t}': invalid JSON from mk query stack", (t: target_name)))
        return
    }
    found_val := doc.Get("found") else {
        try AddCiFinding(a, findings, "G1", try a.Fmt("target '{t}': mk query stack JSON missing `found`", (t: target_name)))
        return
    }
    found_b := match found_val {
        .Bool(b) { *b }
        _ { false }
    }
    if !found_b {
        try AddCiFinding(a, findings, "G1", try a.Fmt("target '{t}': mk query stack could not resolve audited symbol (AES 2f)", (t: target_name)))
        return
    }
    ans_val := doc.Get("answer") else {
        try AddCiFinding(a, findings, "G1", try a.Fmt("target '{t}': mk query stack JSON missing `answer`", (t: target_name)))
        return
    }
    var is_bounded := false
    var has_indirect := false
    var unbounded := ""
    var observed_frames := -1
    match ans_val {
        .Array(items) {
            arr := items.Items()
            for idx in 0..arr.Len() {
                line := arr[idx].Str() else { continue }
                if HasPrefix(line, "bounded:") {
                    is_bounded = true
                } else if HasPrefix(line, NoStaticBound) {
                    if IsIndirectCallsBound(line[NoStaticBound.Len()..line.Len()]) {
                        has_indirect = true
                    } else if unbounded.Len() == 0 {
                        unbounded = line
                    }
                } else if HasPrefix(line, DeepestChain) {
                    observed_frames = LeadingDecimal(line[DeepestChain.Len()..line.Len()])
                }
            }
        }
        _ {
            try AddCiFinding(a, findings, "G1", try a.Fmt("target '{t}': mk query stack `answer` is not an array", (t: target_name)))
            return
        }
    }

    // An unbounded answer is a recursion or a cut walk alone, with no chain to count: one finding says it all.
    if unbounded.Len() > 0 {
        try AddCiFinding(a, findings, "G1", try a.Fmt("target '{t}': mk query stack found no static bound ({l})", (t: target_name, l: unbounded)))
        return
    }
    if !is_bounded && !has_indirect {
        try AddCiFinding(a, findings, "G1", try a.Fmt("target '{t}': stack audit did not receive expected stack bound summary from mk query stack", (t: target_name)))
    } else if bound_kind == "bounded" && !is_bounded {
        try AddCiFinding(a, findings, "G1", try a.Fmt("target '{t}': stack audit expects strictly `bounded:` but mk query stack reported indirect calls", (t: target_name)))
    }
    if observed_frames < 0 {
        try AddCiFinding(a, findings, "G1", try a.Fmt("target '{t}': mk query stack gave no deepest direct chain", (t: target_name)))
    } else if observed_frames > max_frames {
        try AddCiFinding(a, findings, "G1", try a.Fmt("target '{t}': deepest direct frame chain ({obs}) exceeds audited max_frames ({mx})", (t: target_name, obs: observed_frames, mx: max_frames)))
    }
}

// The prefix of an answer line that says a stack has no static bound.
const NoStaticBound: str = "no static bound: "

// The prefix of the answer line that gives the deepest direct chain's frame count.
const DeepestChain: str = "deepest direct chain: "

// Whether the rest of a `no static bound:` line is the indirect-call form, `N indirect call(s), first ...`.
IsIndirectCallsBound(rest: str): bool {
    k := DigitRun(rest)
    return k > 0 && HasPrefix(rest[k..rest.Len()], " indirect call(s)")
}

// The decimal number `s` starts with, or -1 when it starts with no digit (or with more than ParseDecInt reads).
LeadingDecimal(s: str): int {
    return ParseDecInt(s[0..DigitRun(s)]) else { -1 }
}

// The number of ASCII digits `s` starts with.
DigitRun(s: str): int {
    bs := s.AsBytes()
    var k := 0
    for k < bs.Len() && bs[k] >= ByteZero && bs[k] <= ByteNine {
        k += 1
    }
    return k
}

// Single `.mk` source file read from a module directory.
plain view struct MkFileEntry {
    name: str
    text: str
}

// Collects all `.mk` files directly inside `mod_dir`.
ReadModuleMkFiles(a: &Arena, io: Io, mod_dir: str): OutOfMemory!?List[MkFileEntry] from a {
    var out := List[MkFileEntry].New(a)
    var d := fs.Dir.Open(io, mod_dir) else { return none }
    defer d.Close()
    for {
        ent_opt := d.Next(a, io) else { return none }
        ent := ent_opt else { break }
        if ent.is_dir {
            continue
        }
        name := ent.name.Str() else { continue }
        if !HasSuffix(name, ".mk") {
            continue
        }
        full := try JoinPath(a, mod_dir, name)
        txt := fs.ReadText(a, io, full) else { return none }
        try out.Push(MkFileEntry(name: try DupStr(a, name), text: txt))
    }
    return some(out)
}

// Counts non-hidden seed files inside `corpus_dir`.
CountCorpusSeeds(a: &Arena, io: Io, corpus_dir: str): OutOfMemory!int {
    var d := fs.Dir.Open(io, corpus_dir) else { return -1 }
    defer d.Close()
    var count := 0
    for {
        ent_opt := d.Next(a, io) else { return -1 }
        ent := ent_opt else { break }
        if ent.is_dir {
            continue
        }
        name := ent.name.Str() else { continue }
        if name.Len() > 0 && name.AsBytes()[0] != ByteDot {
            count += 1
        }
    }
    return count
}

// Executes the full G1 check against `root` using pinned `mk_exe` (`mk query stack`).
RunG1Check(sys: &System, mk_exe: str, root: str): OutOfMemory!bool {
    sys.Print("[ci] G1 fuzz targets, corpora, & mk query stack audit ... ") else {}
    tpath := try JoinPath(sys.arena, root, "tools/fuzz/targets.txt")
    apath := try JoinPath(sys.arena, root, "tools/fuzz/stack-audit.txt")

    t_text := fs.ReadText(sys.arena, sys.io, tpath) else {
        sys.Print("FAIL\n") else {}
        sys.PrintErr("  [G1] cannot read {p}\n", (p: tpath)) else {}
        return false
    }
    a_text := fs.ReadText(sys.arena, sys.io, apath) else {
        sys.Print("FAIL\n") else {}
        sys.PrintErr("  [G1] cannot read {p}\n", (p: apath)) else {}
        return false
    }

    var findings := List[CiFinding].New(sys.arena)
    parsed := try CheckG1StaticTables(sys.arena, t_text, a_text, mut findings)

    for t in parsed.targets.Items() {
        if !t.active {
            continue
        }
        mod_path := try JoinPath(sys.arena, try JoinPath(sys.arena, root, t.member_dir), t.module)
        files_opt := try ReadModuleMkFiles(sys.arena, sys.io, mod_path)
        match files_opt {
            none {
                try AddCiFinding(sys.arena, mut findings, "G1", try sys.arena.Fmt("active target '{t}': cannot open module dir {p}", (t: t.target, p: mod_path)))
            }
            some(files) {
                var fnames := List[str].New(sys.arena)
                var ftexts := List[str].New(sys.arena)
                for fe in files.Items() {
                    try fnames.Push(fe.name)
                    try ftexts.Push(fe.text)
                }
                try CheckModuleFuzzConvention(sys.arena, &t, fnames.Items(), ftexts.Items(), mut findings)
            }
        }

        cdir := try JoinPath(sys.arena, root, t.corpus_dir)
        seed_cnt := try CountCorpusSeeds(sys.arena, sys.io, cdir)
        if seed_cnt <= 0 {
            try AddCiFinding(sys.arena, mut findings, "G1", try sys.arena.Fmt("active target '{t}': missing or empty corpus dir {p}", (t: t.target, p: cdir)))
        }

        if ar := FindStackAuditByTarget(parsed.audits.Items(), t.target) {
            member_root := try JoinPath(sys.arena, root, t.member_dir)
            q_argv := [mk_exe, "query", "stack", "--root", member_root, ar.stack_symbol, "--json"]
            res := proc.Run(sys.arena, sys.io, &q_argv, b"", 1_048_576) else {
                try AddCiFinding(sys.arena, mut findings, "G1", try sys.arena.Fmt("active target '{t}': failed to invoke mk query stack", (t: t.target)))
                continue
            }
            if res.code != 0 {
                try AddCiFinding(sys.arena, mut findings, "G1", try sys.arena.Fmt("active target '{t}': mk query stack exited {c}", (t: t.target, c: res.code)))
                continue
            }
            out_s := str.From(res.stdout) else { "" }
            try CheckStackQueryJson(sys.arena, t.target, out_s, ar.bound_kind, ar.max_frames, mut findings)
        }
    }

    if findings.Len() > 0 {
        sys.Print("FAIL\n") else {}
        PrintFindings(sys, findings.Items())
        return false
    }
    sys.Print("OK\n") else {}
    return true
}
