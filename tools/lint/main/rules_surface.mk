// Why: Enforces the `exports`, `gen-leaf`, `lock-table`, `gen-fuel`, and `module-tests` surface lint rules.
// What: `RawPerimExport`, `ExportQueryItem`, `ExportsAcc`, `CheckExportsFile`, `CheckExportsQueryWorkspace`, `CheckGenLeafFile`, `ParseLockTable`, `CheckLockTableFile`, `CheckGenFuelFile`, and `CheckModuleTests`.
// How: Checks doc comments and non-perimeter raw-pointer exposure via `mk query sig`, restricts `gen` modules to leaf constants/codecs, validates `// lock` annotations, requires explicit `gen` fuel, and checks non-stub module tests.

import std.json
import std.proc

// IsRawTypeInSignature returns true if a signature holds `*T` / `*[N]T` / `*mut T` or `std.raw` (under `raw` or `raw_alias`).
IsRawTypeInSignature(sig: str, raw_alias: str): bool {
    if Contains(sig, "raw.") || Contains(sig, "std.raw") {
        return true
    }
    if raw_alias.Len() > 0 && raw_alias != "raw" {
        bs := sig.AsBytes()
        ab := raw_alias.AsBytes()
        var k := 0
        for k + ab.Len() < bs.Len() {
            prev_ok := k == 0 || !IsIdentByte(bs[k - 1])
            if prev_ok && BytesMatchAt(bs, k, ab) && bs[k + ab.Len()] == ByteDot {
                return true
            }
            k += 1
        }
    }
    bs := sig.AsBytes()
    var i := 0
    for i < bs.Len() {
        if bs[i] == ByteStar && i + 1 < bs.Len() && (IsIdentStart(bs[i + 1]) || bs[i + 1] == ByteLBracket || bs[i + 1] == ByteLParen) {
            var l := i - 1
            for l >= 0 && IsSpace(bs[l]) {
                l -= 1
            }
            if l < 0 || bs[l] == ByteColon || bs[l] == ByteLParen || bs[l] == ByteComma || bs[l] == ByteLBracket || bs[l] == 33 || bs[l] == 63 || bs[l] == ByteEq {
                if !IsFlowClauseAt(bs, i) {
                    return true
                }
            }
        }
        i += 1
    }
    return false
}

// IsFlowClauseAt returns true if the `*` at bs[star] opens a flow clause `*name into x`: a second clause after a
// comma (`from a *base into a, *head into a`) is preceded by `,` like a raw pointer parameter, and only the ` into `
// after the name tells them apart.
IsFlowClauseAt(bs: []u8, star: int): bool {
    var j := star + 1
    for j < bs.Len() && IsIdentByte(bs[j]) {
        j += 1
    }
    if j == star + 1 || j >= bs.Len() || !IsSpace(bs[j]) {
        return false
    }
    for j < bs.Len() && IsSpace(bs[j]) {
        j += 1
    }
    into := "into".AsBytes()
    if !BytesMatchAt(bs, j, into) {
        return false
    }
    end := j + into.Len()
    return end == bs.Len() || !IsIdentByte(bs[end])
}

// One raw-signature export from a perimeter module, for cross-module SX4 enforcement.
struct RawPerimExport {
    member: str
    norm_mod: str
    item: str
}

// One exported item candidate for `mk query sig` verification.
struct ExportQueryItem {
    member: str
    member_dir: str
    norm_mod: str
    item: str
    rel_path: str
    line: int
    is_perimeter: bool
    is_internal: bool
    is_stub: bool
    suspicious: bool
}

// Holds raw-signature perimeter exports, query candidates, and lint findings for CheckExportsFile.
struct ExportsAcc {
    raw_perim_exports: List[RawPerimExport]
    query_items: List[ExportQueryItem]
    findings: List[Finding]
}

// NormalizeModDir maps oct_platform's target directories `windows`/`linux` to `native`.
NormalizeModDir(member: str, mod_dir: str): str from mod_dir {
    if member == "oct_platform" && (mod_dir == "windows" || mod_dir == "linux") {
        return "native"
    }
    return mod_dir
}

// Rule 11: `exports`.
// - Every exported item outside `internal/` has a `///` doc comment.
// - No exported signature (including multi-line signatures and exported struct fields) outside the perimeter
// holds `*T` or `std.raw` types.
// - A perimeter module's exported raw-signature function is only referenced by perimeter modules.
CheckExportsFile(
    a: &Arena into acc,
    sf: &SourceFile,
    acc: mut ExportsAcc,
): OutOfMemory!void {
    if sf.is_test {
        return
    }
    is_internal := HasPrefix(sf.mod_dir, "internal/") || sf.mod_dir == "internal" || Contains(sf.mod_dir, "/internal/")
    norm_mod := NormalizeModDir(sf.member, sf.mod_dir)
    lines := try SplitLines(a, sf.text)
    ls := lines.Items()

    // Detect if this file imports `std.raw` (possibly aliased) or imports any perimeter module.
    var raw_alias := ""
    for raw in ls {
        code := TrimSpace(StripLineComment(raw))
        tgt := ParseImportTarget(code)
        if tgt == "std.raw" {
            raw_alias = ExtractImportAlias(code)
        }
    }

    var depth := 0
    var in_export_struct := false
    var in_export_sig := false
    var exp_line := 0
    var exp_name := ""
    var exp_sig := ""

    for idx in 0..ls.Len() {
        raw := ls[idx]
        code := TrimSpace(StripLineComment(raw))
        if depth == 0 && in_export_sig && code.Len() > 0 {
            // Continue accumulating multi-line exported signature until `{` or closing line.
            brace := FindByteFrom(code, ByteLBrace, 0)
            seg := if brace >= 0 { code[0..brace] } else { code }
            exp_sig = try a.Fmt("{p} {s}", (p: exp_sig, s: seg))
            if brace >= 0 || HasPrefix(code, "requires ") || HasPrefix(code, "ensures ") {
                if IsRawTypeInSignature(exp_sig, raw_alias) {
                    if !sf.is_perimeter {
                        try AddFinding(a, mut acc.findings, "exports", sf.rel_path, exp_line, "SX4: non-perimeter exported signature exposes raw pointer or std.raw type")
                    } else if exp_name.Len() > 0 {
                        try acc.raw_perim_exports.Push(RawPerimExport(
                            member: try DupStr(a, sf.member),
                            norm_mod: try DupStr(a, norm_mod),
                            item: try DupStr(a, exp_name),
                        ))
                    }
                }
                in_export_sig = false
            }
        }
        if depth == 0 && (HasPrefix(code, "export ") || HasPrefix(code, "export\t")) {
            // 1. CS40: every exported item outside internal/ must have a `///` doc comment immediately above.
            if !is_internal {
                var has_doc := false
                var k := idx - 1
                for k >= 0 {
                    prev := TrimSpace(ls[k])
                    if HasPrefix(prev, "///") {
                        has_doc = true
                        break
                    }
                    if HasPrefix(prev, "//") {
                        k -= 1
                        continue
                    }
                    break
                }
                if !has_doc {
                    try AddFinding(a, mut acc.findings, "exports", sf.rel_path, idx + 1, "CS40: exported item outside internal/ lacks a `///` doc comment")
                }
            }
            item_name := ExtractTopLevelItemName(code)
            in_export_struct = ContainsWord(code, "struct") || ContainsWord(code, "enum")
            brace := FindByteFrom(code, ByteLBrace, 0)
            sig_part := if brace >= 0 { code[0..brace] } else { code }
            is_single_line := brace >= 0 || HasPrefix(code, "export type ") || HasPrefix(code, "export const ") || HasPrefix(code, "export var ") || HasPrefix(code, "export extern ")
            if is_single_line {
                if IsRawTypeInSignature(sig_part, raw_alias) {
                    if !sf.is_perimeter {
                        try AddFinding(a, mut acc.findings, "exports", sf.rel_path, idx + 1, "SX4: non-perimeter exported signature exposes raw pointer or std.raw type")
                    } else if item_name.Len() > 0 {
                        try acc.raw_perim_exports.Push(RawPerimExport(
                            member: try DupStr(a, sf.member),
                            norm_mod: try DupStr(a, norm_mod),
                            item: try DupStr(a, item_name),
                        ))
                    }
                }
            } else {
                in_export_sig = true
                exp_line = idx + 1
                exp_name = try DupStr(a, item_name)
                exp_sig = try DupStr(a, sig_part)
            }
            if item_name.Len() > 0 && !HasPrefix(code, "export const ") && !HasPrefix(code, "export var ") {
                susp := raw_alias.Len() > 0 || Contains(sig_part, "*") || Contains(sig_part, "raw")
                try acc.query_items.Push(ExportQueryItem(
                    member: try DupStr(a, sf.member),
                    member_dir: try DupStr(a, sf.member_dir),
                    norm_mod: try DupStr(a, norm_mod),
                    item: try DupStr(a, item_name),
                    rel_path: try DupStr(a, sf.rel_path),
                    line: idx + 1,
                    is_perimeter: sf.is_perimeter,
                    is_internal: is_internal,
                    is_stub: sf.is_stub,
                    suspicious: susp,
                ))
            }
        } else if depth == 1 && in_export_struct && (HasPrefix(code, "export ") || HasPrefix(code, "export\t")) {
            // Check exported struct fields exposing raw pointers or std.raw types.
            if IsRawTypeInSignature(code, raw_alias) && !sf.is_perimeter {
                try AddFinding(a, mut acc.findings, "exports", sf.rel_path, idx + 1, "SX4: non-perimeter exported struct field exposes raw pointer or std.raw type")
            }
        }
        depth += CountBraces(code)
        if depth <= 0 {
            depth = 0
            in_export_struct = false
        }
    }
    // Flush any bodiless multi-line signature at EOF.
    if in_export_sig {
        if IsRawTypeInSignature(exp_sig, raw_alias) {
            if !sf.is_perimeter {
                try AddFinding(a, mut acc.findings, "exports", sf.rel_path, exp_line, "SX4: non-perimeter exported signature exposes raw pointer or std.raw type")
            } else if exp_name.Len() > 0 {
                try acc.raw_perim_exports.Push(RawPerimExport(
                    member: try DupStr(a, sf.member),
                    norm_mod: try DupStr(a, norm_mod),
                    item: try DupStr(a, exp_name),
                ))
            }
        }
    }
}

// CheckExportSigJson checks a `mk query sig --json` response for SX4 raw types and CS40 doc comments.
CheckExportSigJson(
    a: &Arena into acc,
    item: &ExportQueryItem,
    json_text: str,
    acc: mut ExportsAcc,
): OutOfMemory!void {
    doc := json.ParseDom(a, try DupStr(a, json_text)) else { return }
    ans_val := doc.Get("answer") else { return }
    var sig_line := ""
    var has_doc := false
    match ans_val {
        .Array(items) {
            arr := items.Items()
            if arr.Len() > 0 {
                if s := arr[0].Str() {
                    sig_line = try DupStr(a, s)
                }
            }
            for i in 1..arr.Len() {
                if s := arr[i].Str() {
                    if HasPrefix(TrimSpace(s), "///") {
                        has_doc = true
                    }
                }
            }
        }
        _ {}
    }
    if sig_line.Len() == 0 {
        return
    }
    try CheckExportAnswer(a, item, sig_line, has_doc, acc)
}

// CheckExportAnswer checks `sig`'s answer for one exported item, its first line `sig_line` and whether a `///` line
// followed, for SX4 raw types and CS40 doc comments.
CheckExportAnswer(
    a: &Arena into acc,
    item: &ExportQueryItem,
    sig_line: str,
    has_doc: bool,
    acc: mut ExportsAcc,
): OutOfMemory!void {
    if !item.is_internal && !has_doc {
        try AddFinding(a, mut acc.findings, "exports", item.rel_path, item.line, "CS40: `mk query sig` reports exported item outside internal/ lacks `///` doc")
    }
    if IsRawTypeInSignature(sig_line, "") {
        if !item.is_perimeter {
            try AddFinding(a, mut acc.findings, "exports", item.rel_path, item.line, "SX4: `mk query sig` reports raw pointer or std.raw type in non-perimeter export")
        } else {
            // Ensure it is tracked for cross-module perimeter-only check.
            var already := false
            for ex in acc.raw_perim_exports.Items() {
                if ex.member == item.member && ex.norm_mod == item.norm_mod && ex.item == item.item {
                    already = true
                    break
                }
            }
            if !already {
                try acc.raw_perim_exports.Push(RawPerimExport(
                    member: try DupStr(a, item.member),
                    norm_mod: try DupStr(a, item.norm_mod),
                    item: try DupStr(a, item.item),
                ))
            }
        }
    }
}

// ExportSubject returns the subject `mk query sig` takes for item `q`: its name, after its module's dotted path
// outside the member's root module.
ExportSubject(a: &Arena, q: &ExportQueryItem): OutOfMemory!str from a {
    if q.norm_mod == "." {
        return try DupStr(a, q.item)
    }
    dot_mod := try a.Fmt("{m}.{i}", (m: q.norm_mod, i: q.item))
    return try ReplaceByte(a, dot_mod, ByteSlash, ByteDot)
}

// NonStubExports returns how many of `items` are not in stub files.
NonStubExports(items: []ExportQueryItem): int {
    var n := 0
    for q in items {
        if !q.is_stub {
            n += 1
        }
    }
    return n
}

// IsQueriedExport returns true if the exports rule checks item `q` by `mk query sig`'s answer: a non-stub perimeter
// export, or a suspicious one, and every non-stub one while there are at most 64 (`non_stub` of them).
IsQueriedExport(q: &ExportQueryItem, non_stub: int): bool {
    return !q.is_stub && (q.is_perimeter || q.suspicious || non_stub <= 64)
}

// QueriedExportMembers returns the members of the items the exports rule checks by `mk query sig`'s answer.
QueriedExportMembers(a: &Arena, items: []ExportQueryItem): OutOfMemory!Set[str] from a {
    var out := Set[str].New(a)
    non_stub := NonStubExports(items)
    for q in items {
        if IsQueriedExport(&q, non_stub) && !out.Has(&q.member) {
            _ = try out.Add(try DupStr(a, q.member))
        }
    }
    return out
}

// NeverFoundSubject returns true for a generic owner's method (`Table[K, V].Get`): no entry's name holds its type
// parameters (displayName, internal/driver/query.go:323-336@cc2eefa1), so `sig` finds none and exits 1, which gives
// no verdict.
NeverFoundSubject(subj: str): bool {
    return FindByteFrom(subj, ByteLBracket, 0) >= 0
}

// CheckExportsQueryWorkspace checks the non-stub perimeter exports and the candidate non-perimeter exports by
// `mk query sig`'s answer: derived from the member's listing where it can be (exports_listing.mk), else from the
// item's own `mk query sig <subject> --root <member> --json`. `queried` is QueriedExportMembers's, and `listings`
// holds their runs.
CheckExportsQueryWorkspace(
    a: &Arena into acc,
    io: Io,
    root: str,
    mk_exe: str,
    layout: &WorkspaceLayout,
    listings: &SigListings,
    queried: &Set[str],
    acc: mut ExportsAcc,
): OutOfMemory!void {
    non_stub := NonStubExports(acc.query_items.Items())
    index := try NewExportsListingIndex(a, layout, listings, queried)
    q_len := acc.query_items.Items().Len()
    for qi in 0..q_len {
        q_ref := &acc.query_items.Items()[qi]
        if !IsQueriedExport(q_ref, non_stub) {
            continue
        }
        q := ExportQueryItem(
            member: try DupStr(a, q_ref.member),
            member_dir: try DupStr(a, q_ref.member_dir),
            norm_mod: try DupStr(a, q_ref.norm_mod),
            item: try DupStr(a, q_ref.item),
            rel_path: try DupStr(a, q_ref.rel_path),
            line: q_ref.line,
            is_perimeter: q_ref.is_perimeter,
            is_internal: q_ref.is_internal,
            is_stub: q_ref.is_stub,
            suspicious: q_ref.suspicious,
        )
        key := try ExportListingKey(a, q.rel_path, q.item)
        if ans := index.Get(&key) {
            try CheckExportAnswer(a, &q, ans.sig, ans.has_doc, acc)
            continue
        }
        subj := try ExportSubject(a, &q)
        if NeverFoundSubject(subj) {
            continue
        }
        mroot := try JoinPath(a, root, q.member_dir)
        args := [mk_exe, "query", "sig", subj, "--root", mroot, "--json"]
        res := proc.Run(a, io, &args, b"", 1_048_576) else { continue }
        if res.code != 0 {
            continue
        }
        jtext := str.From(res.stdout) else { continue }
        try CheckExportSigJson(a, &q, jtext, acc)
    }
}

// Resolved import edge inside a source file: `alias` -> `(member, norm_mod)`.
struct FileImport {
    alias: str
    member: str
    norm_mod: str
}

// ParseFileImports resolves each `import` line of sf into `(alias, target_member, target_mod)`.
ParseFileImports(a: &Arena, layout: &WorkspaceLayout, sf: &SourceFile): OutOfMemory!List[FileImport] from a {
    return try ParseResolvedImports(a, layout, sf.member, sf.text)
}

ParseResolvedImports(a: &Arena, layout: &WorkspaceLayout, member: str, text: str): OutOfMemory!List[FileImport] from a {
    var out := List[FileImport].New(a)
    lines := try SplitLines(a, text)
    var pending := ""
    for raw in lines.Items() {
        var code := TrimSpace(StripLineComment(raw))
        if pending != "" {
            code = try a.Fmt("{p} {c}", (p: pending, c: code))
            code = TrimSpace(code)
            pending = ""
        }
        if code == "import" || ((HasPrefix(code, "import ") || HasPrefix(code, "import\t")) && (HasSuffix(code, "=") || HasSuffix(code, "."))) {
            pending = code
            continue
        }
        if !HasPrefix(code, "import ") && !HasPrefix(code, "import\t") {
            continue
        }
        rest := code[7..code.Len()]
        eq := FindByteFrom(rest, ByteEq, 0)
        path := TrimSpace(rest[eq + 1..rest.Len()])
        tgt := if FirstField(path) == path { path } else { try CompactImportPath(a, path) }
        if tgt.Len() == 0 || HasPrefix(tgt, "std.") {
            continue
        }
        alias := if eq >= 0 { TrimSpace(rest[0..eq]) } else { ImportTail(tgt) }
        if alias.Len() == 0 {
            continue
        }
        dot := FindByteFrom(tgt, ByteDot, 0)
        head := if dot >= 0 { tgt[0..dot] } else { tgt }
        if FindMember(layout, head) >= 0 {
            sub := if dot >= 0 { try ReplaceByte(a, tgt[dot + 1..tgt.Len()], ByteDot, ByteSlash) } else { "." }
            try out.Push(FileImport(
                alias: try DupStr(a, alias),
                member: try DupStr(a, head),
                norm_mod: try DupStr(a, NormalizeModDir(head, sub)),
            ))
        } else {
            sub := if dot >= 0 { try ReplaceByte(a, tgt, ByteDot, ByteSlash) } else { tgt }
            try out.Push(FileImport(
                alias: try DupStr(a, alias),
                member: try DupStr(a, member),
                norm_mod: try DupStr(a, NormalizeModDir(member, sub)),
            ))
        }
    }
    return out
}

// An import item ends at the line break, and spaces around its path separators are insignificant.
CompactImportPath(a: &Arena, path: str): OutOfMemory!str from a {
    var b := List[u8].New(a)
    for ch in path.AsBytes() {
        if !IsSpace(ch) {
            try b.Push(ch)
        }
    }
    return str.From(b.Done()[..]) else { "" }
}

// ContainsQualifiedCall returns true if `alias.item` appears in `code` with identifier boundaries.
ContainsQualifiedCall(code: str, alias: str, item: str): bool {
    bs := code.AsBytes()
    ab := alias.AsBytes()
    ib := item.AsBytes()
    need := ab.Len() + 1 + ib.Len()
    if need > bs.Len() {
        return false
    }
    var i := 0
    for i + need <= bs.Len() {
        prev_ok := i == 0 || !IsIdentByte(bs[i - 1])
        next_ok := i + need == bs.Len() || !IsIdentByte(bs[i + need])
        if prev_ok && next_ok && BytesMatchAt(bs, i, ab) && bs[i + ab.Len()] == ByteDot && BytesMatchAt(bs, i + ab.Len() + 1, ib) {
            return true
        }
        i += 1
    }
    return false
}

// CheckRawPerimeterImports ensures raw-signature perimeter exports are not called by non-perimeter modules,
// resolving import aliases (including `import c = oct_heap.cage` and `oct_platform.native`).
CheckRawPerimeterImports(
    a: &Arena into findings,
    layout: &WorkspaceLayout,
    files: []SourceFile,
    raw_perim_exports: []RawPerimExport,
    findings: mut List[Finding],
): OutOfMemory!void {
    if raw_perim_exports.Len() == 0 {
        return
    }
    for sf in files {
        if sf.is_test || sf.is_perimeter {
            continue
        }
        imps := try ParseFileImports(a, layout, &sf)
        lines := try SplitLines(a, sf.text)
        var ln := 0
        for raw in lines.Items() {
            ln += 1
            code := StripLineComment(raw)
            for exp in raw_perim_exports {
                // Check via resolved import alias.
                for imp in imps.Items() {
                    if imp.member == exp.member && imp.norm_mod == exp.norm_mod {
                        if ContainsQualifiedCall(code, imp.alias, exp.item) {
                            msg := try a.Fmt("SX4: non-perimeter module references raw-signature perimeter export `{m}.{d}.{i}`", (m: exp.member, d: exp.norm_mod, i: exp.item))
                            try AddFinding(a, findings, "exports", sf.rel_path, ln, msg)
                        }
                    }
                }
            }
        }
    }
}

// Rule 12: `gen-leaf` (CS49, AS10) — a module holding `gen` lines contains ONLY imports, constants, gen lines, and tests_*.mk,
// plus the struct declarations its own `gen json.Codec(T)` lines target: Mk requires the Codec impl in T's module (E0704),
// so CS49 admits them). Tracks brace, paren, and bracket depth so multi-line `const` tables, multi-line `gen`
// calls and the admitted structs' bodies are accepted.
CheckGenLeafModule(a: &Arena into findings, mod_files: []SourceFile, findings: mut List[Finding]): OutOfMemory!void {
    var has_gen := false
    var targets := List[str].New(a)
    for sf in mod_files {
        if sf.is_test {
            continue
        }
        lines := try SplitLines(a, sf.text)
        var bdepth := 0
        var pdepth := 0
        var kdepth := 0
        for raw in lines.Items() {
            code := TrimSpace(StripLineComment(raw))
            if bdepth == 0 && pdepth == 0 && kdepth == 0 && (HasPrefix(code, "gen ") || HasPrefix(code, "gen\t")) {
                has_gen = true
                t := GenCodecTarget(code)
                if t.Len() > 0 {
                    try targets.Push(try DupStr(a, t))
                }
            }
            bdepth += CountBraces(code)
            pdepth += CountParens(code)
            kdepth += CountBrackets(code)
            if bdepth < 0 { bdepth = 0 }
            if pdepth < 0 { pdepth = 0 }
            if kdepth < 0 { kdepth = 0 }
        }
    }
    if !has_gen {
        return
    }
    for sf in mod_files {
        if sf.is_test {
            continue
        }
        lines := try SplitLines(a, sf.text)
        var bdepth := 0
        var pdepth := 0
        var kdepth := 0
        var ln := 0
        for raw in lines.Items() {
            ln += 1
            code := TrimSpace(StripLineComment(raw))
            if bdepth == 0 && pdepth == 0 && kdepth == 0 && code.Len() > 0 {
                ok := HasPrefix(code, "import ") || HasPrefix(code, "const ") || HasPrefix(code, "export const ") || HasPrefix(code, "gen ") || HasPrefix(code, "gen\t") || IsCodecTargetStruct(code, targets.Items())
                if !ok {
                    try AddFinding(a, findings, "gen-leaf", sf.rel_path, ln, "CS49: module with `gen` lines may hold only imports, constants, gen lines, the structs its own `gen json.Codec` lines target (L-371 (a)), and tests_*.mk")
                }
            }
            bdepth += CountBraces(code)
            pdepth += CountParens(code)
            kdepth += CountBrackets(code)
            if bdepth < 0 { bdepth = 0 }
            if pdepth < 0 { pdepth = 0 }
            if kdepth < 0 { kdepth = 0 }
        }
    }
}

// GenCodecTarget returns `T` of a `gen json.Codec(T) ...` line, or "" for any other gen line).
GenCodecTarget(code: str): str from code {
    pre := "gen json.Codec("
    if !HasPrefix(code, pre) {
        return code[0..0]
    }
    close := FindByteFrom(code, ByteRParen, pre.Len())
    if close < 0 {
        return code[0..0]
    }
    return TrimSpace(code[pre.Len()..close])
}

// IsCodecTargetStruct returns true for a depth-0 `struct T {` or `export struct T {` line whose `T` one of the module's
// own `gen json.Codec(T)` lines targets rules it).
IsCodecTargetStruct(code: str, targets: []str): bool {
    var rest := code
    if HasPrefix(rest, "export ") {
        rest = TrimSpace(rest[7..rest.Len()])
    }
    if !HasPrefix(rest, "struct ") {
        return false
    }
    rest = TrimSpace(rest[7..rest.Len()])
    bs := rest.AsBytes()
    var n := 0
    for n < bs.Len() && IsIdentByte(bs[n]) {
        n += 1
    }
    if n == 0 {
        return false
    }
    return ListHas(targets, rest[0..n])
}

// ParseLockTable reads doc/concurrency.md's Lock Hierarchy table and returns each row's Lock column text.
ParseLockTable(a: &Arena, text: str): OutOfMemory!List[str] from a {
    var rows := List[str].New(a)
    lines := try SplitLines(a, text)
    var in_sec := false
    var in_table := false
    for raw in lines.Items() {
        line := TrimSpace(raw)
        if HasPrefix(line, "## Lock Hierarchy") || HasPrefix(line, "### 13.3") {
            in_sec = true
            continue
        }
        if in_sec && HasPrefix(line, "## ") {
            break
        }
        if !in_sec {
            continue
        }
        if HasPrefix(line, "| Rank | Lock |") {
            in_table = true
            continue
        }
        if in_table {
            if !HasPrefix(line, "|") {
                break
            }
            if HasPrefix(line, "|---") {
                continue
            }
            p1 := FindByteFrom(line, BytePipe, 1)
            if p1 < 0 {
                continue
            }
            p2 := FindByteFrom(line, BytePipe, p1 + 1)
            if p2 < 0 {
                continue
            }
            lock_col := TrimSpace(line[p1 + 1..p2])
            if lock_col.Len() > 0 {
                try rows.Push(try DupStr(a, lock_col))
            }
        }
    }
    return rows
}

// IsLockTypeMentioned returns true if a field/var type mentions a Mk lock type.
IsLockTypeMentioned(code: str): bool {
    return ContainsWord(code, "Mutex") || ContainsWord(code, "RwLock") || ContainsWord(code, "SpinLock") || Contains(code, "atomic.Spin")
}

// ExtractLockMark extracts `<name>` from `// lock <name>` on a line, or empty string if absent.
ExtractLockMark(line: str): str from line {
    cmt := TrimSpace(LineComment(line))
    if HasPrefix(cmt, "lock ") || HasPrefix(cmt, "lock\t") {
        return TrimSpace(cmt[5..cmt.Len()])
    }
    return ""
}

// NormalizeLockText lowers ASCII and maps `-`/`_`/backticks to spaces for robust lock-table matching.
NormalizeLockText(a: &Arena, s: str): OutOfMemory!str from a {
    bs := s.AsBytes()
    var buf := try a.Slice[u8](if bs.Len() > 0 { bs.Len() } else { 1 })
    for i in 0..bs.Len() {
        b := ToLowerAscii(bs[i])
        if b == ByteMinus || b == ByteUnderscore || b == 96 {
            buf[i] = ByteSpace
        } else {
            buf[i] = b
        }
    }
    out := str.From(buf[0..bs.Len()]) else { return try DupStr(a, s) }
    return try DupStr(a, out)
}

// IsGenericLockStopword rejects vague one-word names that trivially appear in lock descriptions.
IsGenericLockStopword(low: str): bool {
    return low == "lock" || low == "the" || low == "table" || low == "mutex" || low == "spin" || low == "stripe" || low == "bucket" || low == "cluster" || low == "writer" || low == "one" || low == "any" || low == "for" || low == "atomic"
}

// ContainsPhraseWordBoundary returns true if normalized phrase `pat` occurs in `hay` on word boundaries.
ContainsPhraseWordBoundary(hay: str, pat: str): bool {
    hb := hay.AsBytes()
    pb := pat.AsBytes()
    if pb.Len() == 0 || pb.Len() > hb.Len() {
        return false
    }
    limit := hb.Len() - pb.Len() + 1
    var i := 0
    for i < limit {
        prev_ok := i == 0 || !IsIdentByte(hb[i - 1])
        next_ok := i + pb.Len() == hb.Len() || !IsIdentByte(hb[i + pb.Len()])
        if prev_ok && next_ok && BytesMatchAt(hb, i, pb) {
            return true
        }
        i += 1
    }
    return false
}

// LockNameInTable returns true if `name` unambiguously matches a row of doc/concurrency.md's Lock Hierarchy table.
LockNameInTable(a: &Arena, name: str, lock_rows: []str): OutOfMemory!bool {
    norm_name := TrimSpace(try NormalizeLockText(a, name))
    if norm_name.Len() < 3 || IsGenericLockStopword(norm_name) {
        return false
    }
    for row in lock_rows {
        norm_row := try NormalizeLockText(a, row)
        if ContainsPhraseWordBoundary(norm_row, norm_name) {
            return true
        }
    }
    return false
}

// Rule 13: `lock-table` (CS18) — every lock declaration (struct field or var) carries `// lock <name>` matching doc/concurrency.md.
CheckLockTableFile(a: &Arena into findings, sf: &SourceFile, lock_rows: []str, findings: mut List[Finding]): OutOfMemory!void {
    if !IsEngineOrShell(sf.member) || sf.is_test {
        return
    }
    lines := try SplitLines(a, sf.text)
    ls := lines.Items()
    var depth := 0
    var in_struct := false
    var in_test := false
    for idx in 0..ls.Len() {
        code := TrimSpace(StripLineComment(ls[idx]))
        if depth == 0 {
            in_test = HasPrefix(code, "test ") || HasPrefix(code, "test\"")
            in_struct = !in_test && ContainsWord(code, "struct")
        }
        is_var_decl := HasPrefix(code, "var ") || HasPrefix(code, "var\t") || HasPrefix(code, "export var ") || HasPrefix(code, "export var\t")
        is_struct_field := in_struct && depth == 1 && Contains(code, ":") && !Contains(code, ":=") && !Contains(code, "(")
        if !in_test && (is_var_decl || is_struct_field) && IsLockTypeMentioned(code) {
            var mark := ExtractLockMark(ls[idx])
            if mark.Len() == 0 && idx > 0 {
                mark = ExtractLockMark(ls[idx - 1])
            }
            if mark.Len() == 0 {
                try AddFinding(a, findings, "lock-table", sf.rel_path, idx + 1, "CS18: lock declaration lacks `// lock <name>` mark")
            } else if !(try LockNameInTable(a, mark, lock_rows)) {
                msg := try a.Fmt("CS18: lock `{n}` is not in doc/concurrency.md Lock Hierarchy table", (n: mark))
                try AddFinding(a, findings, "lock-table", sf.rel_path, idx + 1, msg)
            }
        }
        depth += CountBraces(code)
        if depth <= 0 {
            depth = 0
            in_struct = false
            in_test = false
        }
    }
}

// IsIntLiteral returns true for an Mk integer literal (digits and `_`).
IsIntLiteral(tok: str): bool {
    bs := tok.AsBytes()
    if bs.Len() == 0 || !IsDigit(bs[0]) {
        return false
    }
    for b in bs {
        if !IsDigit(b) && b != ByteUnderscore {
            return false
        }
    }
    return true
}

// FirstToken returns the first whitespace-delimited token of s.
FirstToken(s: str): str from s {
    t := TrimSpace(s)
    bs := t.AsBytes()
    var end := 0
    for end < bs.Len() && !IsSpace(bs[end]) {
        end += 1
    }
    return t[0..end]
}

// IsImportedConst returns true for `<alias>.<Const>` where `<alias>` is in imported_aliases.
IsImportedConst(tok: str, imported_aliases: []str): bool {
    dot := FindByteFrom(tok, ByteDot, 0)
    if dot <= 0 || dot + 1 >= tok.Len() {
        return false
    }
    mod_name := tok[0..dot]
    const_name := tok[dot + 1..tok.Len()]
    if !ListHas(imported_aliases, mod_name) {
        return false
    }
    bs := const_name.AsBytes()
    if !IsIdentStart(bs[0]) {
        return false
    }
    for b in bs {
        if !IsIdentByte(b) {
            return false
        }
    }
    return true
}

// ExtractImportAlias returns the local alias of an `import` line (`import foo` -> `foo`,
// `import a = b.c` -> `a`, `import oct_front.spectrum/gens` -> `gens`).
ExtractImportAlias(code: str): str from code {
    if !HasPrefix(code, "import ") && !HasPrefix(code, "import\t") {
        return ""
    }
    rest := TrimSpace(code[7..code.Len()])
    eq := FindByteFrom(rest, ByteEq, 0)
    if eq > 0 {
        return TrimSpace(rest[0..eq])
    }
    return ImportTail(rest)
}

ImportTail(path: str): str from path {
    var start := 0
    bs := path.AsBytes()
    for i in 0..bs.Len() {
        if bs[i] == ByteDot || bs[i] == ByteSlash {
            start = i + 1
        }
    }
    var end := start
    for end < bs.Len() && IsIdentByte(bs[end]) {
        end += 1
    }
    return path[start..end]
}

// Rule 14: `gen-fuel` — every `gen` line states fuel as a literal or constant of an imported module;
// a `const` initializer with `fuel` states literal fuel (handles multi-line gen/const and trailing `section "..."`).
CheckGenFuelFile(a: &Arena into findings, sf: &SourceFile, findings: mut List[Finding]): OutOfMemory!void {
    if sf.is_test {
        return
    }
    lines := try SplitLines(a, sf.text)
    var imports := List[str].New(a)
    var bdepth := 0
    var pdepth := 0
    var kdepth := 0
    var in_gen := false
    var in_const := false
    var stmt_line := 0
    var stmt_acc := ""
    var ln := 0
    for raw in lines.Items() {
        ln += 1
        code := TrimSpace(StripLineComment(raw))
        if bdepth == 0 && pdepth == 0 && kdepth == 0 && !in_gen && !in_const {
            alias := ExtractImportAlias(code)
            if alias.Len() > 0 {
                try imports.Push(try DupStr(a, alias))
            } else if HasPrefix(code, "gen ") || HasPrefix(code, "gen\t") {
                in_gen = true
                stmt_line = ln
                stmt_acc = try DupStr(a, code)
            } else if HasPrefix(code, "const ") || HasPrefix(code, "export const ") {
                in_const = true
                stmt_line = ln
                stmt_acc = try DupStr(a, code)
            }
        } else if in_gen || in_const {
            if code.Len() > 0 {
                stmt_acc = try a.Fmt("{p} {c}", (p: stmt_acc, c: code))
            }
        }
        bdepth += CountBraces(code)
        pdepth += CountParens(code)
        kdepth += CountBrackets(code)
        if bdepth < 0 { bdepth = 0 }
        if pdepth < 0 { pdepth = 0 }
        if kdepth < 0 { kdepth = 0 }
        if bdepth == 0 && pdepth == 0 && kdepth == 0 {
            if in_gen {
                fpos := FindSub(stmt_acc, " fuel ", 0)
                if fpos < 0 {
                    try AddFinding(a, findings, "gen-fuel", sf.rel_path, stmt_line, "CS28: `gen` line must state `fuel <literal | imported.Const>`")
                } else {
                    ftok := FirstToken(stmt_acc[fpos + 6..stmt_acc.Len()])
                    if !IsIntLiteral(ftok) && !IsImportedConst(ftok, imports.Items()) {
                        msg := try a.Fmt("CS28: `gen` fuel `{f}` must be a literal or constant of an imported module", (f: ftok))
                        try AddFinding(a, findings, "gen-fuel", sf.rel_path, stmt_line, msg)
                    }
                }
                in_gen = false
                stmt_acc = ""
            } else if in_const {
                fpos := FindSub(stmt_acc, " fuel ", 0)
                if fpos >= 0 {
                    ftok := FirstToken(stmt_acc[fpos + 6..stmt_acc.Len()])
                    if !IsIntLiteral(ftok) {
                        msg := try a.Fmt("CS28/L-184: `const` fuel `{f}` must be a literal integer (MKH-27)", (f: ftok))
                        try AddFinding(a, findings, "gen-fuel", sf.rel_path, stmt_line, msg)
                    }
                }
                in_const = false
                stmt_acc = ""
            }
        }
    }
}

// FileHasTopLevelTestBlock returns true if text has a non-comment top-level `test "..."` block.
FileHasTopLevelTestBlock(a: &Arena, text: str): OutOfMemory!bool {
    lines := try SplitLines(a, text)
    var depth := 0
    for raw in lines.Items() {
        code := TrimSpace(StripLineComment(raw))
        if depth == 0 && (HasPrefix(code, "test \"") || HasPrefix(code, "test\t\"")) {
            return true
        }
        depth += CountBraces(code)
        if depth < 0 {
            depth = 0
        }
    }
    return false
}

// Rule 15: `module-tests` — every non-stub module has a `tests_*.mk` with a real `test` block.
CheckModuleTests(a: &Arena into findings, member: str, mod_dir: str, mod_files: []SourceFile, findings: mut List[Finding]): OutOfMemory!void {
    var has_implemented := false
    var has_test_block := false
    var first_impl_path := ""
    for sf in mod_files {
        if sf.is_test {
            if HasPrefix(sf.file_name, "tests_") && (try FileHasTopLevelTestBlock(a, sf.text)) {
                has_test_block = true
            }
        } else if !sf.is_stub {
            has_implemented = true
            if first_impl_path.Len() == 0 {
                first_impl_path = sf.rel_path
            }
        }
    }
    if has_implemented && !has_test_block {
        msg := try a.Fmt("CS30/CS43: implemented module `{m}.{d}` has no `tests_*.mk` with a `test` block", (m: member, d: mod_dir))
        try AddFinding(a, findings, "module-tests", first_impl_path, 1, msg)
    }
}
