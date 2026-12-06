// Why: Implements pure text- and byte-level CI validators for version agreement, gate tables, quarantine lists, binary sentinels, shipping PE imports, and negative compile diagnostics.
// What: `GateRow`, `YmdDate`, `CiFinding`, `CheckVersionAgreement`, `CheckGatesTxt`, `CheckQuarantineTxt`, `ParseObjdumpImports`, `CheckBinarySentinel`, `CheckShippingImports`, and `CheckNegResult`.
// How: Parses `MK_VERSION`, `version.mk`, `gates.txt`, `quarantine.txt`, `bugs.txt`, and `llvm-objdump -p` import tables without I/O, returning `CiFinding` records.

const BytePipe: u8 = 124
const ByteQuote: u8 = 34
const ByteComma: u8 = 44
const ByteDot: u8 = 46

// A single parsed row from tools/ci/gates.txt (VT19).
struct GateRow {
    gate: str
    due_milestone: str
    tiers: str
    jobs: str
}

// A single YYYY-MM-DD calendar date.
struct YmdDate {
    year: int
    month: int
    day: int
}

// A validation violation produced by any pure CI check.
struct CiFinding {
    check: str
    detail: str
}

// DupStr allocates an arena copy of s.
DupStr(a: &Arena, s: str): OutOfMemory!str from a {
    return try a.Fmt("{s}", (s: s))
}

// HasSuffix returns true when s ends with suffix.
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

// FindSub returns the first index of needle in haystack starting at start, or -1.
FindSub(haystack: str, needle: str, start: int): int {
    hb := haystack.AsBytes()
    nb := needle.AsBytes()
    if nb.Len() == 0 {
        return start
    }
    if start < 0 || hb.Len() < nb.Len() || start > hb.Len() - nb.Len() {
        return -1
    }
    limit := hb.Len() - nb.Len() + 1
    var i := start
    for i < limit {
        var matched := true
        for j in 0..nb.Len() {
            if hb[i + j] != nb[j] {
                matched = false
                break
            }
        }
        if matched {
            return i
        }
        i = i + 1
    }
    return -1
}

// ContainsSub returns true when haystack contains needle.
ContainsSub(haystack: str, needle: str): bool {
    return FindSub(haystack, needle, 0) >= 0
}

// TrimAll strips leading and trailing ASCII spaces, tabs, CR, and LF.
TrimAll(s: str): str from s {
    bs := s.AsBytes()
    var lo := 0
    var hi := bs.Len()
    for lo < hi && (bs[lo] == ByteSpace || bs[lo] == ByteTab || bs[lo] == ByteCr || bs[lo] == ByteLf) {
        lo = lo + 1
    }
    for hi > lo && (bs[hi - 1] == ByteSpace || bs[hi - 1] == ByteTab || bs[hi - 1] == ByteCr || bs[hi - 1] == ByteLf) {
        hi = hi - 1
    }
    return s[lo..hi]
}

// SplitLines splits text into LF/CRLF-stripped lines.
SplitLines(a: &Arena, text: str): OutOfMemory!List[str] from a {
    var out := List[str].New(a)
    bs := text.AsBytes()
    var pos := 0
    for pos < bs.Len() {
        var end := pos
        for end < bs.Len() && bs[end] != ByteLf {
            end = end + 1
        }
        line_end := if end > pos && bs[end - 1] == ByteCr { end - 1 } else { end }
        try out.Push(try DupStr(a, text[pos..line_end]))
        pos = if end < bs.Len() { end + 1 } else { bs.Len() }
    }
    return out
}

// SplitPipe splits a line by '|' and trims each field.
SplitPipe(a: &Arena, line: str): OutOfMemory!List[str] from a {
    var out := List[str].New(a)
    bs := line.AsBytes()
    var start := 0
    var i := 0
    for i <= bs.Len() {
        if i == bs.Len() || bs[i] == BytePipe {
            part := TrimAll(line[start..i])
            try out.Push(try DupStr(a, part))
            start = i + 1
        }
        i = i + 1
    }
    return out
}

// ParseDecInt parses a non-empty ASCII decimal non-negative integer.
ParseDecInt(s: str): ?int {
    bs := s.AsBytes()
    if bs.Len() == 0 || bs.Len() > 9 {
        return none
    }
    var v := 0
    for b in bs {
        if b < ByteZero || b > ByteNine {
            return none
        }
        v = v * 10 + int(b - ByteZero)
    }
    return some(v)
}

// ListContainsStr returns true when needle is in items.
ListContainsStr(items: []str, needle: str): bool {
    for it in items {
        if it == needle {
            return true
        }
    }
    return false
}

// AddCiFinding appends a finding to findings.
AddCiFinding(a: &Arena into findings, findings: mut List[CiFinding], check: str, detail: str): OutOfMemory!void {
    c := try DupStr(a, check)
    d := try DupStr(a, detail)
    try findings.Push(CiFinding(check: c, detail: d))
}

// ExtractMkVersionField extracts the value of a top-level `key: value` line from MK_VERSION.
ExtractMkVersionField(a: &Arena, text: str, want_key: str): OutOfMemory!?str from a {
    lines := try SplitLines(a, text)
    for raw in lines.Items() {
        line := TrimAll(raw)
        if line.Len() == 0 || line.AsBytes()[0] == ByteHash {
            continue
        }
        colon := FindByte(line, ByteColon)
        if colon < 0 {
            continue
        }
        key := TrimAll(line[0..colon])
        if key == want_key {
            val := TrimAll(line[colon + 1..line.Len()])
            return some(try DupStr(a, val))
        }
    }
    return none
}

// ExtractExportConstStr extracts the quoted string literal from `export const <name>: str = "..."`.
ExtractExportConstStr(a: &Arena, text: str, const_name: str): OutOfMemory!?str from a {
    prefix := try a.Fmt("export const {n}: str =", (n: const_name))
    lines := try SplitLines(a, text)
    for raw in lines.Items() {
        line := TrimAll(raw)
        if !HasPrefix(line, prefix) {
            continue
        }
        rest := TrimAll(line[prefix.Len()..line.Len()])
        rb := rest.AsBytes()
        if rb.Len() < 2 || rb[0] != ByteQuote || rb[rb.Len() - 1] != ByteQuote {
            return none
        }
        return some(try DupStr(a, rest[1..rb.Len() - 1]))
    }
    return none
}

// CheckVersionAgreement verifies that MK_VERSION is valid and cmd/octavian/version/version.mk agrees with it.
CheckVersionAgreement(a: &Arena, mk_version_text: str, version_mk_text: str): OutOfMemory!List[CiFinding] from a {
    var findings := List[CiFinding].New(a)
    pin := ParseMkVersion(mk_version_text) else {
        try AddCiFinding(a, mut findings, "version", "MK_VERSION failed validation")
        return findings
    }
    got_commit := try ExtractExportConstStr(a, version_mk_text, "MkCommit")
    match got_commit {
        some(c) {
            if c != pin.commit {
                try AddCiFinding(
                    a,
                    mut findings,
                    "version",
                    try a.Fmt("oct_shell.version MkCommit '{g}' disagrees with MK_VERSION '{w}'", (g: c, w: pin.commit)),
                )
            }
        }
        none {
            try AddCiFinding(a, mut findings, "version", "oct_shell.version missing export const MkCommit: str")
        }
    }
    got_build := try ExtractExportConstStr(a, version_mk_text, "MkBuild")
    match got_build {
        some(b) {
            if b != pin.build {
                try AddCiFinding(
                    a,
                    mut findings,
                    "version",
                    try a.Fmt("oct_shell.version MkBuild '{g}' disagrees with MK_VERSION '{w}'", (g: b, w: pin.build)),
                )
            }
        }
        none {
            try AddCiFinding(a, mut findings, "version", "oct_shell.version missing export const MkBuild: str")
        }
    }
    if ContainsSub(version_mk_text, "generated by tools/workspace/layout.py") {
        try AddCiFinding(a, mut findings, "version", "oct_shell.version must not contain generator marker line")
    }
    return findings
}

// ParseMilestoneNum parses "L<n>" into <n>.
ParseMilestoneNum(s: str): ?int {
    bs := s.AsBytes()
    if bs.Len() < 2 || bs[0] != 76 {
        return none
    }
    return ParseDecInt(s[1..s.Len()])
}

// CheckGatesTxt validates tools/ci/gates.txt against VT19 for current_milestone (e.g. "L0").
CheckGatesTxt(a: &Arena, gates_text: str, current_milestone: str): OutOfMemory!List[CiFinding] from a {
    var findings := List[CiFinding].New(a)
    cur_num := ParseMilestoneNum(current_milestone) else {
        try AddCiFinding(a, mut findings, "VT19", try a.Fmt("invalid current milestone '{m}'", (m: current_milestone)))
        return findings
    }

    var seen_gates := List[str].New(a)
    lines := try SplitLines(a, gates_text)
    for raw in lines.Items() {
        line := TrimAll(raw)
        if line.Len() == 0 || line.AsBytes()[0] == ByteHash {
            continue
        }
        parts := try SplitPipe(a, line)
        if parts.Len() != 4 {
            try AddCiFinding(a, mut findings, "VT19", try a.Fmt("malformed gates.txt line (expected 4 columns): {l}", (l: line)))
            continue
        }
        gate := parts[0]
        due_str := parts[1]
        tiers := parts[2]
        jobs := parts[3]

        if gate.Len() < 2 || gate.AsBytes()[0] != 71 {
            try AddCiFinding(a, mut findings, "VT19", try a.Fmt("invalid gate id '{g}'", (g: gate)))
            continue
        }
        _ = ParseDecInt(gate[1..gate.Len()]) else {
            try AddCiFinding(a, mut findings, "VT19", try a.Fmt("invalid gate number '{g}'", (g: gate)))
            continue
        }
        if ListContainsStr(seen_gates.Items(), gate) {
            try AddCiFinding(a, mut findings, "VT19", try a.Fmt("duplicate gate '{g}' in gates.txt", (g: gate)))
            continue
        }
        try seen_gates.Push(gate)

        due_num := ParseMilestoneNum(due_str) else {
            try AddCiFinding(a, mut findings, "VT19", try a.Fmt("invalid due milestone '{d}' for gate {g}", (d: due_str, g: gate)))
            continue
        }
        if tiers.Len() == 0 || tiers == "-" || tiers == "none" {
            try AddCiFinding(a, mut findings, "VT19", try a.Fmt("missing tiers for gate {g}", (g: gate)))
        }

        if due_num <= cur_num {
            if jobs.Len() == 0 || jobs == "-" || jobs == "none" || jobs == "TBD" {
                try AddCiFinding(
                    a,
                    mut findings,
                    "VT19",
                    try a.Fmt("gate {g} is due by {d} (current {c}) but has no job", (g: gate, d: due_str, c: current_milestone)),
                )
            }
        }
    }

    // Verify all 9 security gates G1..G9 (doc/security.md) are present.
    required_gates := ["G1", "G2", "G3", "G4", "G5", "G6", "G7", "G8", "G9"]
    for req in required_gates {
        if !ListContainsStr(seen_gates.Items(), req) {
            try AddCiFinding(a, mut findings, "VT19", try a.Fmt("missing required security gate {g} in tools/ci/gates.txt", (g: req)))
        }
    }
    return findings
}

// IsLeapYear returns true for Gregorian leap years.
IsLeapYear(y: int): bool {
    return (y % 4 == 0 && y % 100 != 0) || (y % 400 == 0)
}

// DaysInMonth returns the number of days in (year, month), or 0 if invalid.
DaysInMonth(y: int, m: int): int {
    if m == 1 || m == 3 || m == 5 || m == 7 || m == 8 || m == 10 || m == 12 {
        return 31
    }
    if m == 4 || m == 6 || m == 9 || m == 11 {
        return 30
    }
    if m == 2 {
        return if IsLeapYear(y) { 29 } else { 28 }
    }
    return 0
}

// ParseDateYmd strictly parses YYYY-MM-DD into a valid calendar date.
ParseDateYmd(s: str): ?YmdDate {
    bs := s.AsBytes()
    if bs.Len() != 10 || bs[4] != ByteDash || bs[7] != ByteDash {
        return none
    }
    y := ParseDecInt(s[0..4]) else { return none }
    m := ParseDecInt(s[5..7]) else { return none }
    d := ParseDecInt(s[8..10]) else { return none }
    max_d := DaysInMonth(y, m)
    if max_d == 0 || d < 1 || d > max_d {
        return none
    }
    return some(YmdDate(year: y, month: m, day: d))
}

// CompareDateYmd returns -1 if a < b, 0 if a == b, 1 if a > b.
CompareDateYmd(a: YmdDate, b: YmdDate): int {
    if a.year != b.year {
        return if a.year < b.year { -1 } else { 1 }
    }
    if a.month != b.month {
        return if a.month < b.month { -1 } else { 1 }
    }
    if a.day != b.day {
        return if a.day < b.day { -1 } else { 1 }
    }
    return 0
}

// ParseKnownBugs extracts all BUG-<n> IDs declared in tests/bugs.txt.
ParseKnownBugs(a: &Arena, bugs_text: str): OutOfMemory!List[str] from a {
    var out := List[str].New(a)
    lines := try SplitLines(a, bugs_text)
    for raw in lines.Items() {
        line := TrimAll(raw)
        if line.Len() == 0 || line.AsBytes()[0] == ByteHash {
            continue
        }
        parts := try SplitPipe(a, line)
        if parts.Len() < 1 {
            continue
        }
        id := parts[0]
        if HasPrefix(id, "BUG-") {
            if num := ParseDecInt(id[4..id.Len()]) {
                _ = num
                try out.Push(id)
            }
        }
    }
    return out
}

// IsValidTaskId checks L<n>-<nn>.
IsValidTaskId(s: str): bool {
    bs := s.AsBytes()
    if bs.Len() < 4 || bs[0] != 76 {
        return false
    }
    dash := FindByte(s, ByteDash)
    if dash <= 1 || dash + 1 >= bs.Len() {
        return false
    }
    _ = ParseDecInt(s[1..dash]) else { return false }
    _ = ParseDecInt(s[dash + 1..bs.Len()]) else { return false }
    return true
}

// IsValidMkhId checks MKH-<n>.
IsValidMkhId(s: str): bool {
    if !HasPrefix(s, "MKH-") {
        return false
    }
    _ = ParseDecInt(s[4..s.Len()]) else { return false }
    return true
}

// CheckQuarantineTxt validates tests/quarantine.txt against VT20 and .
CheckQuarantineTxt(a: &Arena, quarantine_text: str, bugs_text: str, today_str: str): OutOfMemory!List[CiFinding] from a {
    var findings := List[CiFinding].New(a)
    today := ParseDateYmd(today_str) else {
        try AddCiFinding(a, mut findings, "VT20", try a.Fmt("invalid today date '{t}'", (t: today_str)))
        return findings
    }
    known_bugs := try ParseKnownBugs(a, bugs_text)
    lines := try SplitLines(a, quarantine_text)
    for raw in lines.Items() {
        line := TrimAll(raw)
        if line.Len() == 0 || line.AsBytes()[0] == ByteHash {
            continue
        }
        parts := try SplitPipe(a, line)
        if parts.Len() != 4 {
            try AddCiFinding(a, mut findings, "VT20", try a.Fmt("malformed quarantine line (expected 4 columns): {l}", (l: line)))
            continue
        }
        test_id := parts[0]
        bug_id := parts[1]
        exp_str := parts[2]
        reason := parts[3]

        if test_id.Len() == 0 {
            try AddCiFinding(a, mut findings, "VT20", "empty test id in quarantine.txt")
        }
        if reason.Len() == 0 {
            try AddCiFinding(a, mut findings, "VT20", try a.Fmt("missing reason for quarantined test '{t}'", (t: test_id)))
        }

        // Bug id must be L<n>-<nn>, MKH-<n>, or BUG-<n> present in tests/bugs.txt.
        if HasPrefix(bug_id, "BUG-") {
            if num := ParseDecInt(bug_id[4..bug_id.Len()]) {
                _ = num
                if !ListContainsStr(known_bugs.Items(), bug_id) {
                    try AddCiFinding(
                        a,
                        mut findings,
                        "VT20",
                        try a.Fmt("quarantined test '{t}' cites '{b}' which is not in tests/bugs.txt (L-214)", (t: test_id, b: bug_id)),
                    )
                }
            } else {
                try AddCiFinding(a, mut findings, "VT20", try a.Fmt("malformed bug id '{b}' for '{t}'", (b: bug_id, t: test_id)))
            }
        } else if !IsValidTaskId(bug_id) && !IsValidMkhId(bug_id) {
            try AddCiFinding(
                a,
                mut findings,
                "VT20",
                try a.Fmt("quarantined test '{t}' has invalid bug id '{b}' (expected BUG-<n>, L<n>-<nn>, or MKH-<n>)", (t: test_id, b: bug_id)),
            )
        }

        exp_date := ParseDateYmd(exp_str) else {
            try AddCiFinding(
                a,
                mut findings,
                "VT20",
                try a.Fmt("quarantined test '{t}' has invalid expiry date '{e}' (expected YYYY-MM-DD)", (t: test_id, e: exp_str)),
            )
            continue
        }
        if CompareDateYmd(exp_date, today) < 0 {
            try AddCiFinding(
                a,
                mut findings,
                "VT20",
                try a.Fmt("quarantined test '{t}' expired on {e} (today is {now})", (t: test_id, e: exp_str, now: today_str)),
            )
        }
    }
    return findings
}

// ParseObjdumpImports parses imported symbol names from `llvm-objdump -p` output on a Windows PE binary.
ParseObjdumpImports(a: &Arena, objdump_out: str): OutOfMemory!List[str] from a {
    var imports := List[str].New(a)
    lines := try SplitLines(a, objdump_out)
    var in_import_tables := false
    var in_dll_entries := false
    for raw in lines.Items() {
        trimmed := TrimAll(raw)
        if trimmed == "The Import Tables:" || trimmed == "Delay Import Tables:" {
            in_import_tables = true
            in_dll_entries = false
            continue
        }
        if !in_import_tables {
            continue
        }
        // Any non-indented top-level PE section header ends the current import tables section
        // (e.g. `Export Table:` in DLLs, `The Export Tables:`, `Base Relocation Table:`).
        if raw.Len() > 0 && !IsSpace(raw.AsBytes()[0]) && HasSuffix(trimmed, ":") {
            in_import_tables = false
            in_dll_entries = false
            continue
        }
        if HasPrefix(trimmed, "DLL Name:") {
            in_dll_entries = false
            continue
        }
        if HasPrefix(trimmed, "Hint/Ord") {
            in_dll_entries = true
            continue
        }
        if trimmed.Len() == 0 {
            in_dll_entries = false
            continue
        }
        if !in_dll_entries {
            continue
        }
        // Each entry line has `<hint_or_ord> <symbol_name>`.
        bs := trimmed.AsBytes()
        var sp := 0
        for sp < bs.Len() && !IsSpace(bs[sp]) {
            sp = sp + 1
        }
        if sp >= bs.Len() {
            continue
        }
        sym := TrimAll(trimmed[sp..bs.Len()])
        if sym.Len() > 0 && !ListContainsStr(imports.Items(), sym) {
            try imports.Push(try DupStr(a, sym))
        }
    }
    return imports
}

// ContainsBytesSub returns true when haystack contains the exact byte sequence needle.
ContainsBytesSub(haystack: []u8, needle: []u8): bool {
    if needle.Len() == 0 {
        return true
    }
    if haystack.Len() < needle.Len() {
        return false
    }
    limit := haystack.Len() - needle.Len() + 1
    var i := 0
    for i < limit {
        if haystack[i] == needle[0] {
            var matched := true
            for j in 1..needle.Len() {
                if haystack[i + j] != needle[j] {
                    matched = false
                    break
                }
            }
            if matched {
                return true
            }
        }
        i = i + 1
    }
    return false
}

// CheckBinarySentinel verifies VT2 sentinel presence/absence in a compiled binary image.
CheckBinarySentinel(
    a: &Arena,
    binary_label: str,
    image_bytes: []u8,
    sentinel: str,
    expect_present: bool,
): OutOfMemory!List[CiFinding] from a {
    var findings := List[CiFinding].New(a)
    if image_bytes.Len() == 0 {
        try AddCiFinding(a, mut findings, "VT2", try a.Fmt("{bin}: empty binary image", (bin: binary_label)))
        return findings
    }
    found := ContainsBytesSub(image_bytes, sentinel.AsBytes())
    if expect_present && !found {
        try AddCiFinding(
            a,
            mut findings,
            "VT2",
            try a.Fmt("{bin}: missing expected checking sentinel '{s}'", (bin: binary_label, s: sentinel)),
        )
    } else if !expect_present && found {
        try AddCiFinding(
            a,
            mut findings,
            "VT2",
            try a.Fmt("{bin}: shipping image contains checking sentinel '{s}'", (bin: binary_label, s: sentinel)),
        )
    }
    return findings
}

// CheckShippingImports verifies that a shipping binary (octavian.exe or octavianjs.dll) imports
// no tests-only OS API symbol absent from the same-kind Mk baseline binary.
CheckShippingImports(
    a: &Arena,
    binary_label: str,
    target_imports: []str,
    baseline_imports: []str,
): OutOfMemory!List[CiFinding] from a {
    var findings := List[CiFinding].New(a)
    tests_only := [
        "VirtualQuery",
        "VirtualQueryEx",
        "CreateThread",
        "SetProcessMitigationPolicy",
        "RtlLookupFunctionEntry",
        "RtlVirtualUnwind",
        "GetProcessMemoryInfo",
        "K32GetProcessMemoryInfo",
        "QueryWorkingSet",
        "QueryWorkingSetEx",
    ]
    for sym in tests_only {
        if ListContainsStr(target_imports, sym) && !ListContainsStr(baseline_imports, sym) {
            try AddCiFinding(
                a,
                mut findings,
                "shipping-imports",
                try a.Fmt("{bin} imports tests-only symbol '{s}' absent from baseline Mk binary (L-240/L-313/L-320)", (bin: binary_label, s: sym)),
            )
        }
    }
    return findings
}

// CheckNegResult verifies that a negative compile test failed with its expected diagnostic code.
CheckNegResult(a: &Arena, case_label: str, exit_code: int, expect_code: str, compiler_output: str): OutOfMemory!List[CiFinding] from a {
    var findings := List[CiFinding].New(a)
    want := TrimAll(expect_code)
    if want.Len() == 0 {
        try AddCiFinding(a, mut findings, "neg-test", try a.Fmt("{c}: empty expect.txt", (c: case_label)))
        return findings
    }
    if exit_code == 0 {
        try AddCiFinding(a, mut findings, "neg-test", try a.Fmt("{c}: unexpectedly compiled (expected {w})", (c: case_label, w: want)))
        return findings
    }
    if !ContainsSub(compiler_output, want) {
        try AddCiFinding(a, mut findings, "neg-test", try a.Fmt("{c}: failed without expected diagnostic '{w}'", (c: case_label, w: want)))
    }
    return findings
}
