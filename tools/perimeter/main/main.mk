// Why: Audits `unsafe` module boundaries, `oct_jit.rt` confinement, `OWNERS.txt` roles, and NBNC/`unsafe`-block budgets.
// What: `MemberModules`, `CountLimit`, `ModuleSize`, `PerimeterFinding`, `OwnerEntry`, `RunResult`, `CheckSX1AndSX2`, `CheckPerimeterQueryJson`, `CheckSX5`, `ParseOwnersTxt`, `CheckOwnersCoverage`, `RunPerimeterCheck`, and `Main`.
// How: Cross-checks `pkg.mk` manifests and `mk query perimeter --json` against `tools/perimeter/modules.txt` and `counts.txt`, verifying no undocumented `unsafe` growth.

import std.fs
import std.json
import std.proc

const ByteTab: u8 = 9
const ByteLf: u8 = 10
const ByteCr: u8 = 13
const ByteSpace: u8 = 32
const ByteQuote: u8 = 34
const ByteHash: u8 = 35
const ByteSlash: u8 = 47
const ByteZero: u8 = 48
const ByteNine: u8 = 57
const ByteUpperA: u8 = 65
const ByteUpperZ: u8 = 90
const ByteLBracket: u8 = 91
const ByteBackslash: u8 = 92
const ByteRBracket: u8 = 93
const ByteUnderscore: u8 = 95
const ByteLowerA: u8 = 97
const ByteLowerZ: u8 = 122

struct MemberModules {
    member: str
    modules: List[str]
}

struct CountLimit {
    key: str
    max_unsafe: int
}

struct ModuleSize {
    key: str
    nbnc_lines: int
    unsafe_blocks: int
}

struct PerimeterFinding {
    rule: str
    subject: str
    message: str
}

IsSpace(b: u8): bool {
    return b == ByteSpace || b == ByteTab || b == ByteCr
}

IsIdentByte(b: u8): bool {
    return (b >= ByteLowerA && b <= ByteLowerZ) || (b >= ByteUpperA && b <= ByteUpperZ) || (b >= ByteZero && b <= ByteNine) || b == ByteUnderscore
}

TrimSpace(s: str): str from s {
    bs := s.AsBytes()
    var lo := 0
    var hi := bs.Len()
    for lo < hi && IsSpace(bs[lo]) {
        lo += 1
    }
    for hi > lo && IsSpace(bs[hi - 1]) {
        hi -= 1
    }
    return s[lo..hi]
}

HasPrefix(s: str, prefix: str): bool {
    sb := s.AsBytes()
    pb := prefix.AsBytes()
    if sb.Len() < pb.Len() {
        return false
    }
    for i in 0..pb.Len() {
        if sb[i] != pb[i] {
            return false
        }
    }
    return true
}

HasSuffix(s: str, suffix: str): bool {
    sb := s.AsBytes()
    pb := suffix.AsBytes()
    if sb.Len() < pb.Len() {
        return false
    }
    off := sb.Len() - pb.Len()
    for i in 0..pb.Len() {
        if sb[off + i] != pb[i] {
            return false
        }
    }
    return true
}

BytesMatchAt(bs: []u8, pos: int, pat: []u8): bool {
    if pos < 0 || pos + pat.Len() > bs.Len() {
        return false
    }
    for j in 0..pat.Len() {
        if bs[pos + j] != pat[j] {
            return false
        }
    }
    return true
}

DupStr(a: &Arena, s: str): OutOfMemory!str from a {
    return try a.Fmt("{s}", (s: s))
}

JoinPath(a: &Arena, left: str, right: str): OutOfMemory!str from a {
    if left.Len() == 0 || left == "." {
        return try a.Fmt("{r}", (r: right))
    }
    return try a.Fmt("{l}/{r}", (l: left, r: right))
}

SplitLines(a: &Arena, text: str): OutOfMemory!List[str] from a {
    var out := List[str].New(a)
    bs := text.AsBytes()
    var pos := 0
    for pos < bs.Len() {
        var end := pos
        for end < bs.Len() && bs[end] != ByteLf {
            end += 1
        }
        line_end := if end > pos && bs[end - 1] == ByteCr { end - 1 } else { end }
        try out.Push(try DupStr(a, text[pos..line_end]))
        pos = if end < bs.Len() { end + 1 } else { bs.Len() }
    }
    return out
}

StripLineComment(line: str): str from line {
    bs := line.AsBytes()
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
        if b == ByteSlash && i + 1 < bs.Len() && bs[i + 1] == ByteSlash {
            return line[0..i]
        }
        i += 1
    }
    return line
}

ListHas(items: []str, target: str): bool {
    for it in items {
        if it == target {
            return true
        }
    }
    return false
}

ListsEqualSet(x: []str, y: []str): bool {
    if x.Len() != y.Len() {
        return false
    }
    for it in x {
        if !ListHas(y, it) {
            return false
        }
    }
    for it in y {
        if !ListHas(x, it) {
            return false
        }
    }
    return true
}

AddFinding(a: &Arena into findings, findings: mut List[PerimeterFinding], rule: str, subject: str, message: str): OutOfMemory!void {
    try findings.Push(PerimeterFinding(
        rule: try DupStr(a, rule),
        subject: try DupStr(a, subject),
        message: try DupStr(a, message),
    ))
}

// ParseModulesTxt parses tools/perimeter/modules.txt.
ParseModulesTxt(a: &Arena, text: str): OutOfMemory!List[MemberModules] from a {
    var out := List[MemberModules].New(a)
    lines := try SplitLines(a, text)
    var cur_name := ""
    var cur_mods := List[str].New(a)
    var has_cur := false
    for raw in lines.Items() {
        trimmed := TrimSpace(raw)
        if trimmed.Len() == 0 || trimmed.AsBytes()[0] == ByteHash {
            continue
        }
        if HasPrefix(trimmed, "member ") || HasPrefix(trimmed, "member\t") {
            if has_cur {
                try out.Push(MemberModules(member: cur_name, modules: cur_mods))
            }
            cur_name = try DupStr(a, TrimSpace(trimmed[7..trimmed.Len()]))
            cur_mods = List[str].New(a)
            has_cur = true
        } else if has_cur {
            try cur_mods.Push(try DupStr(a, trimmed))
        }
    }
    if has_cur {
        try out.Push(MemberModules(member: cur_name, modules: cur_mods))
    }
    return out
}

// ParseCountsTxtValidated parses tools/perimeter/counts.txt (`<member>.<module> <max_unsafe>`)
// and records findings for malformed lines.
ParseCountsTxtValidated(a: &Arena into findings, text: str, findings: mut List[PerimeterFinding]): OutOfMemory!List[CountLimit] from a {
    var out := List[CountLimit].New(a)
    lines := try SplitLines(a, text)
    for raw in lines.Items() {
        line := TrimSpace(raw)
        if line.Len() == 0 || line.AsBytes()[0] == ByteHash {
            continue
        }
        bs := line.AsBytes()
        var sp := 0
        for sp < bs.Len() && !IsSpace(bs[sp]) {
            sp += 1
        }
        if sp == 0 || sp >= bs.Len() {
            try AddFinding(a, findings, "SX5", line, "malformed line in tools/perimeter/counts.txt (expected `<member>.<module> <count>`)")
            continue
        }
        key := try DupStr(a, line[0..sp])
        num_str := TrimSpace(line[sp..line.Len()])
        val := num_str.ParseInt() else {
            try AddFinding(a, findings, "SX5", key, "non-integer count in tools/perimeter/counts.txt")
            continue
        }
        if val < 0 {
            try AddFinding(a, findings, "SX5", key, "negative count in tools/perimeter/counts.txt")
            continue
        }
        try out.Push(CountLimit(key: key, max_unsafe: Cast[int](val)))
    }
    return out
}

// ParseCountsTxt parses valid entries from tools/perimeter/counts.txt.
ParseCountsTxt(a: &Arena, text: str): OutOfMemory!List[CountLimit] from a {
    var ignored := List[PerimeterFinding].New(a)
    return try ParseCountsTxtValidated(a, text, mut ignored)
}

// FindMemberModules looks up expected unsafe_modules for member in modules.txt.
FindMemberModules(entries: []MemberModules, member: str): int {
    for i in 0..entries.Len() {
        if entries[i].member == member {
            return i
        }
    }
    return -1
}

// CheckSX1AndSX2 verifies a member's actual unsafe_modules against modules.txt (SX1) and oct_jit's rt-only rule (SX2).
CheckSX1AndSX2(
    a: &Arena into findings,
    expected: []MemberModules,
    member: str,
    actual_unsafe: []str,
    findings: mut List[PerimeterFinding],
): OutOfMemory!void {
    // SX2: inside oct_jit, only `rt` may ever be in unsafe_modules.
    if member == "oct_jit" {
        for u in actual_unsafe {
            if u != "rt" {
                msg := try a.Fmt("SX2: oct_jit module `{u}` must not be in unsafe_modules (only `rt` is permitted)", (u: u))
                try AddFinding(a, findings, "SX2", member, msg)
            }
        }
    }
    idx := FindMemberModules(expected, member)
    if idx < 0 {
        try AddFinding(a, findings, "SX1", member, "member is missing from tools/perimeter/modules.txt")
        return
    }
    if !ListsEqualSet(expected[idx].modules.Items(), actual_unsafe) {
        try AddFinding(a, findings, "SX1", member, "member unsafe_modules differs from tools/perimeter/modules.txt")
    }
}

// CheckPerimeterQueryJson validates every entry of `mk query perimeter --json` against modules.txt.
CheckPerimeterQueryJson(
    a: &Arena into findings,
    expected: []MemberModules,
    json_text: str,
    findings: mut List[PerimeterFinding],
): OutOfMemory!void {
    doc := json.ParseDom(a, try DupStr(a, json_text)) else {
        try AddFinding(a, findings, "SX1", "mk-query", "failed to parse mk query perimeter JSON")
        return
    }
    perim_val := doc.Get("perimeter") else {
        try AddFinding(a, findings, "SX1", "mk-query", "mk query perimeter JSON is missing `perimeter` array")
        return
    }
    match perim_val {
        .Array(items) {
            arr := items.Items()
            for idx in 0..arr.Len() {
                ent := &arr[idx]
                var mname := ""
                if nv := ent.Get("names") {
                    match nv {
                        .Array(items: ns) {
                            narr := ns.Items()
                            if narr.Len() > 0 {
                                if s := narr[0].Str() {
                                    mname = try DupStr(a, s)
                                }
                            }
                        }
                        _ {}
                    }
                }
                if mname.Len() == 0 || mname == "octavian_workspace" {
                    continue
                }
                var actual := List[str].New(a)
                if uv := ent.Get("unsafe_modules") {
                    match uv {
                        .Array(items: us) {
                            uarr := us.Items()
                            for ui in 0..uarr.Len() {
                                if s := uarr[ui].Str() {
                                    try actual.Push(try DupStr(a, s))
                                }
                            }
                        }
                        _ {}
                    }
                }
                try CheckSX1AndSX2(a, expected, mname, actual.Items(), findings)
            }
        }
        _ {}
    }
}

// CountSourceStats counts non-blank non-comment lines and `unsafe` block keywords in Mk source text.
CountSourceStats(a: &Arena, text: str): OutOfMemory!ModuleSize from a {
    lines := try SplitLines(a, text)
    var nbnc := 0
    var unsafe_count := 0
    for raw in lines.Items() {
        code := TrimSpace(StripLineComment(raw))
        if code.Len() == 0 {
            continue
        }
        nbnc += 1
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
                    unsafe_count += 1
                    i += 6
                    continue
                }
            }
            i += 1
        }
    }
    return ModuleSize(key: "", nbnc_lines: nbnc, unsafe_blocks: unsafe_count)
}

// CheckSX5 verifies measured unsafe block counts against committed tools/perimeter/counts.txt
// and flags any stale entry in counts.txt not present in the perimeter.
CheckSX5(
    a: &Arena into findings,
    limits: []CountLimit,
    sizes: []ModuleSize,
    findings: mut List[PerimeterFinding],
): OutOfMemory!void {
    for sz in sizes {
        var found := false
        var max_allowed := 0
        for lim in limits {
            if lim.key == sz.key {
                found = true
                max_allowed = lim.max_unsafe
                break
            }
        }
        if !found {
            try AddFinding(a, findings, "SX5", sz.key, "perimeter module is missing from tools/perimeter/counts.txt")
        } else if sz.unsafe_blocks > max_allowed {
            msg := try a.Fmt("SX5: unsafe block count {g} exceeds committed limit {w} in tools/perimeter/counts.txt", (g: sz.unsafe_blocks, w: max_allowed))
            try AddFinding(a, findings, "SX5", sz.key, msg)
        }
    }
    for lim in limits {
        var present := false
        for sz in sizes {
            if sz.key == lim.key {
                present = true
                break
            }
        }
        if !present {
            try AddFinding(a, findings, "SX5", lim.key, "stale entry in tools/perimeter/counts.txt does not name a perimeter module")
        }
    }
}

struct OwnerEntry {
    path: str
    role: str
}

IsValidOwnerRole(role: str): bool {
    return role == "perimeter" || role == "heap" || role == "objects" || role == "front" || role == "execution" || role == "compilers" || role == "api" || role == "tools"
}

// ParseOwnersTxt parses tools/perimeter/owners.txt (`<path> <role>`) and validates each role.
ParseOwnersTxt(a: &Arena into findings, text: str, findings: mut List[PerimeterFinding]): OutOfMemory!List[OwnerEntry] from a {
    var out := List[OwnerEntry].New(a)
    lines := try SplitLines(a, text)
    for raw in lines.Items() {
        line := TrimSpace(raw)
        if line.Len() == 0 || line.AsBytes()[0] == ByteHash {
            continue
        }
        bs := line.AsBytes()
        var sp := 0
        for sp < bs.Len() && !IsSpace(bs[sp]) {
            sp += 1
        }
        if sp == 0 || sp >= bs.Len() {
            try AddFinding(a, findings, "OWNERS", line, "malformed tools/perimeter/owners.txt line (expected `<path> <role>`)")
            continue
        }
        p := try DupStr(a, line[0..sp])
        role := try DupStr(a, TrimSpace(line[sp..line.Len()]))
        if !IsValidOwnerRole(role) {
            msg := try a.Fmt("invalid role `{r}` in tools/perimeter/owners.txt", (r: role))
            try AddFinding(a, findings, "OWNERS", p, msg)
            continue
        }
        try out.Push(OwnerEntry(path: p, role: role))
    }
    return out
}

FindOwnerRole(entries: []OwnerEntry, path: str): ?str from entries {
    for ent in entries {
        if ent.path == path {
            return some(ent.role)
        }
    }
    return none
}

// CollectModuleDirs recursively collects directories under member_dir containing `.mk` files.
CollectModuleDirs(a: &Arena into out, io: Io, root: str, rel_dir: str, out: mut List[str]): OutOfMemory!void {
    full := try JoinPath(a, root, rel_dir)
    var d := fs.Dir.Open(io, full) else { return }
    defer d.Close()
    var has_mk := false
    for {
        ent_opt := d.Next(a, io) else { break }
        ent := ent_opt else { break }
        name := ent.name.Str() else { continue }
        if ent.is_dir {
            if name == "gen" || name == "testdata" || HasPrefix(name, ".") {
                continue
            }
            next_rel := try JoinPath(a, rel_dir, name)
            try CollectModuleDirs(a, io, root, next_rel, out)
            continue
        }
        if HasSuffix(name, ".mk") && name != "pkg.mk" {
            has_mk = true
        }
    }
    if has_mk && !ListHas(out.Items(), rel_dir) {
        try out.Push(try DupStr(a, rel_dir))
    }
}

// CheckOwnersCoverage checks that every member dir and module dir has an entry in tools/perimeter/owners.txt,
// and every perimeter module is owned by role `perimeter`.
CheckOwnersCoverage(
    a: &Arena into findings,
    owners: []OwnerEntry,
    member_dirs: []str,
    module_dirs: []str,
    perim_dirs: []str,
    findings: mut List[PerimeterFinding],
): OutOfMemory!void {
    for mdir in member_dirs {
        _ = FindOwnerRole(owners, mdir) else {
            try AddFinding(a, findings, "OWNERS", mdir, "workspace member missing from tools/perimeter/owners.txt")
            continue
        }
    }
    for mod_dir in module_dirs {
        role := FindOwnerRole(owners, mod_dir) else {
            try AddFinding(a, findings, "OWNERS", mod_dir, "module directory missing from tools/perimeter/owners.txt")
            continue
        }
        if ListHas(perim_dirs, mod_dir) && role != "perimeter" {
            msg := try a.Fmt("perimeter module has tools/perimeter/owners.txt role `{r}`, expected `perimeter`", (r: role))
            try AddFinding(a, findings, "OWNERS", mod_dir, msg)
        }
    }
}

// ExtractPkgStrings parses quoted strings from a manifest field like `members:` or `unsafe_modules:`.
ExtractPkgStrings(a: &Arena, text: str, field: str): OutOfMemory!List[str] from a {
    var out := List[str].New(a)
    lines := try SplitLines(a, text)
    needle := try a.Fmt("{f}:", (f: field))
    var collecting := false
    for raw in lines.Items() {
        code := TrimSpace(StripLineComment(raw))
        var start_i := 0
        var stop_on_rb := false
        if !collecting {
            if !HasPrefix(code, needle) {
                continue
            }
            bs := code.AsBytes()
            var lb := -1
            for k in needle.Len()..bs.Len() {
                if bs[k] == ByteLBracket {
                    lb = k
                    break
                }
            }
            if lb < 0 {
                continue
            }
            start_i = lb + 1
            collecting = true
            stop_on_rb = true
        } else {
            stop_on_rb = true
        }
        bs := code.AsBytes()
        var i := start_i
        for i < bs.Len() {
            if stop_on_rb && bs[i] == ByteRBracket {
                return out
            }
            if bs[i] == ByteQuote {
                var j := i + 1
                for j < bs.Len() && bs[j] != ByteQuote {
                    if bs[j] == ByteBackslash && j + 1 < bs.Len() {
                        j += 2
                        continue
                    }
                    j += 1
                }
                if j < bs.Len() {
                    try out.Push(try DupStr(a, code[i + 1..j]))
                    i = j + 1
                    continue
                }
                break
            }
            i += 1
        }
    }
    return out
}

// ExtractPkgName extracts `name: "..."` from a member pkg.mk.
ExtractPkgName(a: &Arena, text: str): OutOfMemory!str from a {
    lines := try SplitLines(a, text)
    for raw in lines.Items() {
        code := TrimSpace(StripLineComment(raw))
        if HasPrefix(code, "name:") {
            bs := code.AsBytes()
            var q1 := -1
            for k in 5..bs.Len() {
                if bs[k] == ByteQuote {
                    q1 = k
                    break
                }
            }
            if q1 >= 0 {
                var q2 := q1 + 1
                for q2 < bs.Len() && bs[q2] != ByteQuote {
                    q2 += 1
                }
                if q2 < bs.Len() {
                    return try DupStr(a, code[q1 + 1..q2])
                }
            }
        }
    }
    return ""
}

// ReadPinnedMkPath reads `path:` from MK_VERSION and verifies the binary exists.
ReadPinnedMkPath(a: &Arena, io: Io, root: str): OutOfMemory!?str from a {
    pin_path := try JoinPath(a, root, "MK_VERSION")
    text := fs.ReadText(a, io, pin_path) else { return none }
    lines := try SplitLines(a, text)
    for raw in lines.Items() {
        line := TrimSpace(raw)
        if HasPrefix(line, "path:") {
            rel := TrimSpace(line[5..line.Len()])
            if rel.Len() > 0 {
                cand := try JoinPath(a, root, rel)
                var ok := true
                _ = fs.Stat(io, cand) else { ok = false }
                if ok {
                    return some(cand)
                }
            }
        }
    }
    return none
}

// MeasureModuleDir counts NBNC lines and unsafe blocks across non-test `.mk` files in dir_path.
MeasureModuleDir(a: &Arena, io: Io, dir_path: str, key: str): OutOfMemory!ModuleSize from a {
    var total_nbnc := 0
    var total_unsafe := 0
    var d := fs.Dir.Open(io, dir_path) else {
        return ModuleSize(key: try DupStr(a, key), nbnc_lines: 0, unsafe_blocks: 0)
    }
    defer d.Close()
    for {
        ent_opt := d.Next(a, io) else { break }
        ent := ent_opt else { break }
        name := ent.name.Str() else { continue }
        if ent.is_dir || !HasSuffix(name, ".mk") || HasPrefix(name, "tests_") || name == "pkg.mk" {
            continue
        }
        fpath := try JoinPath(a, dir_path, name)
        text := fs.ReadText(a, io, fpath) else { continue }
        st := try CountSourceStats(a, text)
        total_nbnc += st.nbnc_lines
        total_unsafe += st.unsafe_blocks
    }
    return ModuleSize(key: try DupStr(a, key), nbnc_lines: total_nbnc, unsafe_blocks: total_unsafe)
}

struct RunResult {
    findings: List[PerimeterFinding]
    sizes: List[ModuleSize]
}

// RunPerimeterCheck runs SX1, SX2, SX5 checks and gathers the 07 3.4 size report.
RunPerimeterCheck(a: &Arena, io: Io, root: str, skip_query: bool): OutOfMemory!RunResult from a {
    var findings := List[PerimeterFinding].New(a)
    var sizes := List[ModuleSize].New(a)

    mods_path := try JoinPath(a, root, "tools/perimeter/modules.txt")
    mods_text := fs.ReadText(a, io, mods_path) else {
        try AddFinding(a, mut findings, "SX1", "tools/perimeter/modules.txt", "missing tools/perimeter/modules.txt")
        return RunResult(findings: findings, sizes: sizes)
    }
    expected := try ParseModulesTxt(a, mods_text)

    counts_path := try JoinPath(a, root, "tools/perimeter/counts.txt")
    counts_text := fs.ReadText(a, io, counts_path) else {
        try AddFinding(a, mut findings, "SX5", "tools/perimeter/counts.txt", "missing tools/perimeter/counts.txt")
        return RunResult(findings: findings, sizes: sizes)
    }
    limits := try ParseCountsTxtValidated(a, counts_text, mut findings)

    // 1. Query Mk directly (`mk query perimeter --root <dir> --json`) covering all engine/checking members.
    if !skip_query {
        if mk_exe := try ReadPinnedMkPath(a, io, root) {
            roots := ["cmd/octavian", "tools/abitest"]
            for qr in roots {
                qroot := try JoinPath(a, root, qr)
                args := [mk_exe, "query", "perimeter", "--root", qroot, "--json"]
                res := proc.Run(a, io, &args, b"", 16_777_216) else {
                    try AddFinding(a, mut findings, "SX1", qr, "failed to invoke mk query perimeter")
                    continue
                }
                if res.code != 0 {
                    try AddFinding(a, mut findings, "SX1", qr, "mk query perimeter returned non-zero exit code")
                    continue
                }
                jtext := str.From(res.stdout) else {
                    try AddFinding(a, mut findings, "SX1", qr, "mk query perimeter output is not valid UTF-8")
                    continue
                }
                try CheckPerimeterQueryJson(a, expected.Items(), jtext, mut findings)
            }
        } else {
            try AddFinding(a, mut findings, "SX1", "MK_VERSION", "cannot locate pinned mk binary from MK_VERSION")
        }
    }

    // 2. Check every workspace member's pkg.mk (including leaf members like oct_shell and oct_tool_abitest)
    // and measure every perimeter module's NBNC lines and unsafe block count.
    root_pkg_path := try JoinPath(a, root, "pkg.mk")
    root_pkg := fs.ReadText(a, io, root_pkg_path) else {
        try AddFinding(a, mut findings, "SX1", "pkg.mk", "missing root pkg.mk")
        return RunResult(findings: findings, sizes: sizes)
    }
    member_dirs := try ExtractPkgStrings(a, root_pkg, "members")
    var seen_members := List[str].New(a)
    var all_mod_dirs := List[str].New(a)
    var perim_dirs := List[str].New(a)
    for mdir in member_dirs.Items() {
        mp := try JoinPath(a, root, try JoinPath(a, mdir, "pkg.mk"))
        mtext := fs.ReadText(a, io, mp) else {
            try AddFinding(a, mut findings, "SX1", mdir, "cannot read member pkg.mk")
            continue
        }
        mname := try ExtractPkgName(a, mtext)
        try seen_members.Push(mname)
        actual_unsafe := try ExtractPkgStrings(a, mtext, "unsafe_modules")
        try CheckSX1AndSX2(a, expected.Items(), mname, actual_unsafe.Items(), mut findings)
        try CollectModuleDirs(a, io, root, mdir, mut all_mod_dirs)
        for umod in actual_unsafe.Items() {
            key := try a.Fmt("{m}.{u}", (m: mname, u: umod))
            rel_mod := try JoinPath(a, mdir, umod)
            try perim_dirs.Push(rel_mod)
            mod_dir := try JoinPath(a, root, rel_mod)
            sz := try MeasureModuleDir(a, io, mod_dir, key)
            try sizes.Push(sz)
        }
    }
    exp_items := expected.Items()
    for ei in 0..exp_items.Len() {
        if !ListHas(seen_members.Items(), exp_items[ei].member) {
            try AddFinding(a, mut findings, "SX1", exp_items[ei].member, "stale member in tools/perimeter/modules.txt not present in root pkg.mk")
        }
    }

    // 3. Verify SX5 against counts.txt.
    try CheckSX5(a, limits.Items(), sizes.Items(), mut findings)

    // 4. Verify tools/perimeter/owners.txt covers every workspace member and module with valid roles.
    owners_path := try JoinPath(a, root, "tools/perimeter/owners.txt")
    owners_text := fs.ReadText(a, io, owners_path) else {
        try AddFinding(a, mut findings, "OWNERS", "tools/perimeter/owners.txt", "missing tools/perimeter/owners.txt")
        return RunResult(findings: findings, sizes: sizes)
    }
    owners := try ParseOwnersTxt(a, owners_text, mut findings)
    try CheckOwnersCoverage(a, owners.Items(), member_dirs.Items(), all_mod_dirs.Items(), perim_dirs.Items(), mut findings)

    return RunResult(findings: findings, sizes: sizes)
}

/// Main runs oct_perimeter over the Octavian workspace and emits the perimeter size report.
export Main(sys: &System) {
    var root := "."
    var skip_query := false
    args := sys.args
    var i := 1
    for i < args.Len() {
        arg := args[i]
        if arg == "--root" {
            if i + 1 >= args.Len() {
                sys.PrintErr("oct_perimeter: --root requires a directory argument\n") else {}
                proc.Exit(2)
            }
            root = args[i + 1]
            i += 2
        } else if arg == "--no-query" {
            skip_query = true
            i += 1
        } else if arg == "-h" || arg == "--help" {
            sys.Print("usage: oct_perimeter [--root <dir>] [--no-query]\n") else {}
            return
        } else {
            sys.PrintErr("oct_perimeter: unknown argument `{arg}`\n", (arg: arg)) else {}
            proc.Exit(2)
        }
    }

    res := RunPerimeterCheck(sys.arena, sys.io, root, skip_query) else {
        sys.PrintErr("oct_perimeter: out of memory\n") else {}
        proc.Exit(1)
    }

    // Print perimeter size report (doc/security.md).
    var total_nbnc := 0
    var total_unsafe := 0
    sys.Print("Perimeter size report (doc/security.md):\n") else {}
    for sz in res.sizes.Items() {
        total_nbnc += sz.nbnc_lines
        total_unsafe += sz.unsafe_blocks
        sys.Print("  {k}: {l} nbnc lines, {u} unsafe blocks\n", (k: sz.key, l: sz.nbnc_lines, u: sz.unsafe_blocks)) else {}
    }
    sys.Print("  TOTAL: {l} nbnc lines, {u} unsafe blocks across {m} perimeter modules\n", (l: total_nbnc, u: total_unsafe, m: res.sizes.Items().Len())) else {}

    fs_list := res.findings.Items()
    if fs_list.Len() == 0 {
        sys.Print("oct_perimeter: ok (SX1, SX2, SX5 passed)\n") else {}
        return
    }
    for f in fs_list {
        sys.PrintErr("[{rule}] {subj}: {msg}\n", (rule: f.rule, subj: f.subject, msg: f.message)) else {}
    }
    sys.PrintErr("oct_perimeter: {n} violation(s)\n", (n: fs_list.Len())) else {}
    proc.Exit(1)
}
