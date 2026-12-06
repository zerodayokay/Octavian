// Why: Enforces the `layout`, `dag`, `unsafe-reason`, and `globals` workspace structure and safety-annotation rules.
// What: `ExtractManifestFieldStrings`, `CheckSingleMemberManifest`, `CheckLayoutManifests`, `CheckLayoutSourceFile`, `CheckDagFile`, `CheckUnsafeReasonFile`, and `CheckGlobalsFile`.
// How: Validates `pkg.mk` manifests against workspace tables, checks intra-member module DAG import order, enforces `unsafe` invariant/established-by clauses, and restricts module-level `var`s.

import std.fs

// ExtractManifestFieldStrings extracts quoted strings from a manifest field like `members: [...]`
// or `unsafe_modules: [...]` in a pkg.mk file.
ExtractManifestFieldStrings(a: &Arena, text: str, field: str): OutOfMemory!List[str] from a {
    var out := List[str].New(a)
    lines := try SplitLines(a, text)
    var collecting := false
    for raw in lines.Items() {
        code := TrimSpace(StripLineComment(raw))
        if !collecting {
            needle := try a.Fmt("{f}:", (f: field))
            pos := FindSub(code, needle, 0)
            if pos >= 0 {
                br := FindByteFrom(code, ByteLBracket, pos + needle.Len())
                if br >= 0 {
                    // Single-line or multi-line bracket list.
                    end_br := FindByteFrom(code, ByteRBracket, br + 1)
                    if end_br >= 0 {
                        ls := try ParseBracketStrings(a, code, br)
                        for it in ls.items.Items() {
                            try out.Push(try DupStr(a, it))
                        }
                        return out
                    }
                    // Multi-line: extract any strings on this line after '[' and continue.
                    var i := br + 1
                    for i < code.Len() {
                        q := FindByteFrom(code, ByteQuote, i)
                        if q < 0 {
                            break
                        }
                        sp := ParseQuotedString(code, q)
                        if sp.next < 0 {
                            break
                        }
                        try out.Push(try DupStr(a, sp.val))
                        i = sp.next
                    }
                    collecting = true
                }
            }
        } else {
            end_br := FindByteFrom(code, ByteRBracket, 0)
            limit := if end_br >= 0 { end_br } else { code.Len() }
            seg := code[0..limit]
            var i := 0
            for i < seg.Len() {
                q := FindByteFrom(seg, ByteQuote, i)
                if q < 0 {
                    break
                }
                sp := ParseQuotedString(seg, q)
                if sp.next < 0 {
                    break
                }
                try out.Push(try DupStr(a, sp.val))
                i = sp.next
            }
            if end_br >= 0 {
                return out
            }
        }
    }
    return out
}

// ExtractManifestName extracts `name: "..."` from a pkg.mk file.
ExtractManifestName(text: str): str from text {
    pos := FindSub(text, "name:", 0)
    if pos < 0 {
        return ""
    }
    q := FindByteFrom(text, ByteQuote, pos + 5)
    if q < 0 {
        return ""
    }
    sp := ParseQuotedString(text, q)
    return sp.val
}

// ExtractManifestEntryKey extracts the quoted value of `key:` inside each item of a manifest list field
// (e.g. `deps` -> `name:`, `bins` -> `name:`, `asm_sources` -> `path:`, `c_sources` -> `path:`).
ExtractManifestEntryKey(a: &Arena, text: str, field: str, key: str): OutOfMemory!List[str] from a {
    var out := List[str].New(a)
    lines := try SplitLines(a, text)
    field_prefix := try a.Fmt("{f}:", (f: field))
    key_needle := try a.Fmt("{k}:", (k: key))
    var in_list := false
    for raw in lines.Items() {
        code := TrimSpace(StripLineComment(raw))
        var scan_from := 0
        if !in_list {
            if !HasPrefix(code, field_prefix) {
                continue
            }
            if Contains(code, "[]") {
                return out
            }
            in_list = true
            scan_from = field_prefix.Len()
        }
        var pos := scan_from
        for {
            npos := FindSub(code, key_needle, pos)
            if npos < 0 {
                break
            }
            q := FindByteFrom(code, ByteQuote, npos + key_needle.Len())
            if q < 0 {
                break
            }
            sp := ParseQuotedString(code, q)
            if sp.next < 0 {
                break
            }
            if sp.val.Len() > 0 {
                try out.Push(try DupStr(a, sp.val))
            }
            pos = sp.next
        }
        if HasPrefix(code, "]") || Contains(code, "],") || (scan_from > 0 && Contains(code, "]")) {
            return out
        }
    }
    return out
}

// ExtractManifestDeps extracts dependency names from `deps: [...]` in a pkg.mk file.
ExtractManifestDeps(a: &Arena, text: str): OutOfMemory!List[str] from a {
    return try ExtractManifestEntryKey(a, text, "deps", "name")
}

// ExtractManifestBins extracts binary names from `bins: [...]` in a pkg.mk file.
ExtractManifestBins(a: &Arena, text: str): OutOfMemory!List[str] from a {
    return try ExtractManifestEntryKey(a, text, "bins", "name")
}

// ExtractManifestAsmSources extracts assembly paths from `asm_sources: [...]` in a pkg.mk file.
ExtractManifestAsmSources(a: &Arena, text: str): OutOfMemory!List[str] from a {
    return try ExtractManifestEntryKey(a, text, "asm_sources", "path")
}

// ExtractManifestCSources extracts C source paths from `c_sources: [...]` in a pkg.mk file.
ExtractManifestCSources(a: &Arena, text: str): OutOfMemory!List[str] from a {
    return try ExtractManifestEntryKey(a, text, "c_sources", "path")
}

// ListsEqualSet compares two string lists as sets (same length and mutual containment).
ListsEqualSet(a_list: []str, b_list: []str): bool {
    if a_list.Len() != b_list.Len() {
        return false
    }
    for x in a_list {
        if !ListHas(b_list, x) {
            return false
        }
    }
    for y in b_list {
        if !ListHas(a_list, y) {
            return false
        }
    }
    return true
}

// CollectAsmGlobals parses `.globl <sym>` and `.global <sym>` lines from assembly text.
CollectAsmGlobals(a: &Arena into out, text: str, out: mut List[str]): OutOfMemory!void {
    lines := try SplitLines(a, text)
    for raw in lines.Items() {
        line := TrimSpace(StripLineComment(raw))
        var rest := ""
        if HasPrefix(line, ".globl ") || HasPrefix(line, ".globl\t") {
            rest = TrimSpace(line[7..line.Len()])
        } else if HasPrefix(line, ".global ") || HasPrefix(line, ".global\t") {
            rest = TrimSpace(line[8..line.Len()])
        }
        if rest.Len() > 0 {
            var end := 0
            bs := rest.AsBytes()
            for end < bs.Len() && !IsSpace(bs[end]) && bs[end] != ByteComma && bs[end] != ByteHash && bs[end] != 59 {
                end += 1
            }
            if end > 0 {
                try out.Push(try DupStr(a, rest[0..end]))
            }
        }
    }
}

// ExtractExternSymbolName extracts the identifier after `extern`, `export extern`,
// `extern var`, or `export extern var`, handling optional `"C"` / calling convention.
ExtractExternSymbolName(code: str): str from code {
    pos := FindSub(code, "extern", 0)
    if pos < 0 {
        return ""
    }
    var rest := TrimSpace(code[pos + 6..code.Len()])
    if rest.Len() > 0 && rest.AsBytes()[0] == ByteQuote {
        sp := ParseQuotedString(rest, 0)
        if sp.next > 0 {
            rest = TrimSpace(rest[sp.next..rest.Len()])
        }
    }
    if HasPrefix(rest, "var ") || HasPrefix(rest, "var\t") {
        rest = TrimSpace(rest[4..rest.Len()])
    } else if HasPrefix(rest, "fn ") || HasPrefix(rest, "fn\t") {
        rest = TrimSpace(rest[3..rest.Len()])
    }
    bs := rest.AsBytes()
    var end := 0
    for end < bs.Len() && IsIdentByte(bs[end]) {
        end += 1
    }
    return rest[0..end]
}

// CheckSingleMemberManifest compares one member's pkg.mk text against its MemberSpec row.
CheckSingleMemberManifest(
    a: &Arena into findings,
    m: &MemberSpec,
    mp_rel: str,
    mtext: str,
    findings: mut List[Finding],
): OutOfMemory!void {
    got_name := ExtractManifestName(mtext)
    if got_name != m.name {
        msg := try a.Fmt("member name `{g}` does not match table `{w}`", (g: got_name, w: m.name))
        try AddFinding(a, findings, "layout", mp_rel, 1, msg)
    }
    got_deps := try ExtractManifestDeps(a, mtext)
    if !ListsEqualSet(got_deps.Items(), m.deps.Items()) {
        msg := try a.Fmt("member `{n}` deps differ from tools/workspace/layout.py", (n: m.name))
        try AddFinding(a, findings, "layout", mp_rel, 1, msg)
    }
    // CS4: no engine member may depend on oct_checking.
    if IsBelowApiLayer(m.name) || m.name == "octavian" || m.name == "oct_inspector" || m.name == "oct_capi" {
        if ListHas(got_deps.Items(), "oct_checking") {
            msg := try a.Fmt("CS4: engine member `{n}` must not depend on oct_checking", (n: m.name))
            try AddFinding(a, findings, "layout", mp_rel, 1, msg)
        }
    }
    got_unsafe := try ExtractManifestFieldStrings(a, mtext, "unsafe_modules")
    if !ListsEqualSet(got_unsafe.Items(), m.unsafe_modules.Items()) {
        msg := try a.Fmt("member `{n}` unsafe_modules differ from tools/workspace/layout.py", (n: m.name))
        try AddFinding(a, findings, "layout", mp_rel, 1, msg)
    }
    got_asm := try ExtractManifestAsmSources(a, mtext)
    if !ListsEqualSet(got_asm.Items(), m.asm_sources.Items()) {
        msg := try a.Fmt("member `{n}` asm_sources differ from tools/workspace/layout.py", (n: m.name))
        try AddFinding(a, findings, "layout", mp_rel, 1, msg)
    }
    got_csrc := try ExtractManifestCSources(a, mtext)
    if !ListsEqualSet(got_csrc.Items(), m.c_sources.Items()) {
        msg := try a.Fmt("member `{n}` c_sources differ from tools/workspace/layout.py", (n: m.name))
        try AddFinding(a, findings, "layout", mp_rel, 1, msg)
    }
    if IsEngineOrShell(m.name) && got_csrc.Items().Len() > 0 {
        msg := try a.Fmt("CS35: engine/shell member `{n}` must not declare c_sources", (n: m.name))
        try AddFinding(a, findings, "layout", mp_rel, 1, msg)
    }
    got_bins := try ExtractManifestBins(a, mtext)
    if !ListsEqualSet(got_bins.Items(), m.bins.Items()) {
        msg := try a.Fmt("member `{n}` bins differ from tools/workspace/layout.py", (n: m.name))
        try AddFinding(a, findings, "layout", mp_rel, 1, msg)
    }
}

// CheckLayoutManifests verifies root pkg.mk, every member pkg.mk, and checks for unlisted member dirs.
CheckLayoutManifests(a: &Arena into findings, io: Io, root: str, layout: &WorkspaceLayout, findings: mut List[Finding]): OutOfMemory!void {
    root_pkg_path := try JoinPath(a, root, "pkg.mk")
    root_pkg := fs.ReadText(a, io, root_pkg_path) else {
        try AddFinding(a, findings, "layout", "pkg.mk", 1, "missing root pkg.mk")
        return
    }
    got_members := try ExtractManifestFieldStrings(a, root_pkg, "members")
    var want_dirs := List[str].New(a)
    ms := layout.members.Items()
    for mi in 0..ms.Len() {
        try want_dirs.Push(try DupStr(a, ms[mi].dir))
    }
    if !ListsEqualSet(got_members.Items(), want_dirs.Items()) {
        try AddFinding(a, findings, "layout", "pkg.mk", 1, "root pkg.mk members differ from tools/workspace/layout.py")
    }

    for mi in 0..ms.Len() {
        m := &ms[mi]
        mp_rel := try JoinPath(a, m.dir, "pkg.mk")
        mp_full := try JoinPath(a, root, mp_rel)
        mtext := fs.ReadText(a, io, mp_full) else {
            try AddFinding(a, findings, "layout", mp_rel, 1, "missing member pkg.mk")
            continue
        }
        try CheckSingleMemberManifest(a, m, mp_rel, mtext, findings)
    }

    // Check for unlisted member pkg.mk directories directly under engine/, cmd/, tools/.
    parents := ["engine", "cmd", "tools"]
    for parent in parents {
        p_full := try JoinPath(a, root, parent)
        var d := fs.Dir.Open(io, p_full) else { continue }
        defer d.Close()
        for {
            ent_opt := d.Next(a, io) else { break }
            ent := ent_opt else { break }
            if !ent.is_dir {
                continue
            }
            sub := ent.name.Str() else { continue }
            if HasPrefix(sub, ".") {
                continue
            }
            rel := try JoinPath(a, parent, sub)
            pkg_cand := try JoinPath(a, root, try JoinPath(a, rel, "pkg.mk"))
            var has_pkg := true
            _ = fs.Stat(io, pkg_cand) else { has_pkg = false }
            if has_pkg && !ListHas(want_dirs.Items(), rel) {
                msg := try a.Fmt("unlisted member directory `{d}` with pkg.mk is not in tools/workspace/layout.py", (d: rel))
                try AddFinding(a, findings, "layout", rel, 1, msg)
            }
        }
    }
}

// CheckLayoutSourceFile checks module membership, SC10 wasm-name prohibition, and AS13 extern placement on one file.
CheckLayoutSourceFile(
    a: &Arena into findings,
    layout: &WorkspaceLayout,
    sf: &SourceFile,
    asm_globals: []str,
    findings: mut List[Finding],
): OutOfMemory!void {
    // 1. Module directory must exist in layout.modules (tools/workspace/layout.py).
    if FindModuleOrder(layout, sf.member, sf.mod_dir) < 0 {
        msg := try a.Fmt("module `{m}.{d}` is not listed in tools/workspace/layout.py", (m: sf.member, d: sf.mod_dir))
        try AddFinding(a, findings, "layout", sf.rel_path, 1, msg)
    }

    // 2. SC10: no module or member name contains `wasm` (case-insensitive).
    if ContainsLower(sf.member, "wasm") || ContainsLower(sf.mod_dir, "wasm") {
        msg := try a.Fmt("module `{m}.{d}` violates SC10 (contains `wasm` outside 11-contracts.md Part 4 reservations)", (m: sf.member, d: sf.mod_dir))
        try AddFinding(a, findings, "layout", sf.rel_path, 1, msg)
    }

    // 3. AS13: extern, export extern, extern var, std.linux placement
    // governs engine members and oct_shell (including tests_*.mk inside those modules).
    if !IsEngineOrShell(sf.member) {
        return
    }
    is_native := sf.member == "oct_platform" && (sf.mod_dir == "windows" || sf.mod_dir == "linux" || sf.mod_dir == "native")
    is_export_extern_mod := (sf.member == "oct_capi" && sf.mod_dir == "capi") || (sf.member == "oct_jit" && sf.mod_dir == "rt") || (sf.member == "oct_shell" && sf.mod_dir == "hook")
    is_asm_owner := is_native || (sf.member == "oct_heap" && sf.mod_dir == "shared_mem") || (sf.member == "oct_jit" && sf.mod_dir == "rt")

    lines := try SplitLines(a, sf.text)
    var ln := 0
    for raw in lines.Items() {
        ln += 1
        code := TrimSpace(StripLineComment(raw))
        if code.Len() == 0 {
            continue
        }
        // std.linux import only in oct_platform.native.
        if HasPrefix(code, "import ") && ContainsWord(code, "linux") && Contains(code, "std.linux") {
            if !is_native {
                try AddFinding(a, findings, "layout", sf.rel_path, ln, "AS13: `import std.linux` is allowed only in oct_platform.native")
            }
        }
        // export extern (including export extern var).
        if HasPrefix(code, "export extern ") || HasPrefix(code, "export extern\t") {
            if !is_export_extern_mod {
                try AddFinding(a, findings, "layout", sf.rel_path, ln, "AS13: `export extern` is allowed only in oct_capi.capi, oct_jit.rt, or oct_shell.hook")
            }
            continue
        }
        // extern / extern var (not export extern).
        if HasPrefix(code, "extern ") || HasPrefix(code, "extern\t") {
            if is_native {
                continue
            }
            if !is_asm_owner {
                try AddFinding(a, findings, "layout", sf.rel_path, ln, "AS13: `extern` is allowed only in oct_platform.native or asm_sources owner modules")
                continue
            }
            sym := ExtractExternSymbolName(code)
            if sym.Len() == 0 || !ListHas(asm_globals, sym) {
                msg := try a.Fmt("AS13: extern `{s}` in `{m}.{d}` is not a `.globl` symbol in its member's asm_sources", (s: sym, m: sf.member, d: sf.mod_dir))
                try AddFinding(a, findings, "layout", sf.rel_path, ln, msg)
            }
        }
    }
}

// ParseImportTarget extracts the module path from an `import ...` line.
ParseImportTarget(code: str): str from code {
    if !HasPrefix(code, "import ") && !HasPrefix(code, "import\t") {
        return ""
    }
    var rest := TrimSpace(code[7..code.Len()])
    eq := FindByteFrom(rest, ByteEq, 0)
    if eq >= 0 {
        rest = TrimSpace(rest[eq + 1..rest.Len()])
    }
    bs := rest.AsBytes()
    var end := 0
    for end < bs.Len() && !IsSpace(bs[end]) {
        end += 1
    }
    return rest[0..end]
}

// Rule 2: `dag` — within each member, a module imports only modules listed before it in tools/workspace/layout.py.
// Handles both single-segment (`import cage`) and dotted subpath (`import lumen.rows`, `import prism.regexp`) imports.
CheckDagFile(a: &Arena into findings, layout: &WorkspaceLayout, sf: &SourceFile, findings: mut List[Finding]): OutOfMemory!void {
    my_order := FindModuleOrder(layout, sf.member, sf.mod_dir)
    if my_order < 0 {
        return
    }
    lines := try SplitLines(a, sf.text)
    var ln := 0
    for raw in lines.Items() {
        ln += 1
        code := TrimSpace(StripLineComment(raw))
        target := ParseImportTarget(code)
        if target.Len() == 0 {
            continue
        }
        if HasPrefix(target, "std.") {
            continue
        }
        dot := FindByteFrom(target, ByteDot, 0)
        head := if dot >= 0 { target[0..dot] } else { target }
        // Cross-member import (e.g. `oct_heap.cage` or `octavian`) — checked by compiler member DAG.
        if head != sf.member && FindMember(layout, head) >= 0 {
            continue
        }
        // Importing the root member package itself is not an intra-member module import.
        if target == sf.member {
            continue
        }
        slash_target := if dot >= 0 { try ReplaceByte(a, target, ByteDot, ByteSlash) } else { target }
        target_order := FindModuleOrder(layout, sf.member, slash_target)
        if target_order >= 0 && target_order >= my_order {
            msg := try a.Fmt("dag violation: `{m}.{d}` (order {o1}) imports `{t}` (order {o2}) which is not listed before it", (m: sf.member, d: sf.mod_dir, o1: my_order, t: slash_target, o2: target_order))
            try AddFinding(a, findings, "dag", sf.rel_path, ln, msg)
        }
    }
}

// HasNonEmptyClauseAfter checks that reason contains needle (case-insensitive) followed by substantive text.
HasNonEmptyClauseAfter(reason: str, needle_lower: str): bool {
    sb := reason.AsBytes()
    nb := needle_lower.AsBytes()
    if nb.Len() == 0 || sb.Len() < nb.Len() {
        return false
    }
    limit := sb.Len() - nb.Len() + 1
    var i := 0
    for i < limit {
        var ok := true
        for j in 0..nb.Len() {
            if ToLowerAscii(sb[i + j]) != nb[j] {
                ok = false
                break
            }
        }
        if ok {
            var k := i + nb.Len()
            for k < sb.Len() && (IsSpace(sb[k]) || sb[k] == ByteColon) {
                k += 1
            }
            if k < sb.Len() && sb[k] != 59 {
                return true
            }
        }
        i += 1
    }
    return false
}

// Rule 3: `unsafe-reason` (SX3, CS21) — every `unsafe "..."` reason names an invariant AND "established by".
CheckUnsafeReasonFile(a: &Arena into findings, sf: &SourceFile, findings: mut List[Finding]): OutOfMemory!void {
    lines := try SplitLines(a, sf.text)
    var ln := 0
    for raw in lines.Items() {
        ln += 1
        code := StripLineComment(raw)
        bs := code.AsBytes()
        var in_str := false
        var i := 0
        for i < bs.Len() {
            b := bs[i]
            if in_str {
                if b == ByteBackslash && i + 1 < bs.Len() {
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
            if BytesMatchAt(bs, i, b"unsafe") {
                prev_ok := i == 0 || !IsIdentByte(bs[i - 1])
                next_ok := i + 6 == bs.Len() || !IsIdentByte(bs[i + 6])
                if prev_ok && next_ok {
                    var j := i + 6
                    for j < bs.Len() && IsSpace(bs[j]) {
                        j += 1
                    }
                    if j < bs.Len() && bs[j] == ByteQuote {
                        sp := ParseQuotedString(code, j)
                        if sp.next > 0 {
                            has_inv := HasNonEmptyClauseAfter(sp.val, "invariant")
                            has_est := HasNonEmptyClauseAfter(sp.val, "established by")
                            if !has_inv || !has_est {
                                try AddFinding(a, findings, "unsafe-reason", sf.rel_path, ln, "SX3: unsafe reason must state the invariant and `established by`")
                            }
                            i = sp.next
                            continue
                        }
                    }
                }
            }
            i += 1
        }
    }
}

// Rule 4: `globals` — no module-level `var` outside oct_platform.vm, oct_platform.fault, and oct_capi.capi.
CheckGlobalsFile(a: &Arena into findings, sf: &SourceFile, findings: mut List[Finding]): OutOfMemory!void {
    if !IsEngineOrShell(sf.member) || sf.is_test {
        return
    }
    allowed := (sf.member == "oct_platform" && (sf.mod_dir == "vm" || sf.mod_dir == "fault")) || (sf.member == "oct_capi" && sf.mod_dir == "capi")
    if allowed {
        return
    }
    lines := try SplitLines(a, sf.text)
    var depth := 0
    var ln := 0
    for raw in lines.Items() {
        ln += 1
        code := TrimSpace(StripLineComment(raw))
        if depth == 0 && (HasPrefix(code, "var ") || HasPrefix(code, "var\t") || HasPrefix(code, "export var ") || HasPrefix(code, "export var\t")) {
            try AddFinding(a, findings, "globals", sf.rel_path, ln, "AS4: module-level `var` is allowed only in oct_platform.vm, oct_platform.fault, or oct_capi.capi")
        }
        depth += CountBraces(code)
        if depth < 0 {
            depth = 0
        }
    }
}
