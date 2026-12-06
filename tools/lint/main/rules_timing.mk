// Why: Enforces the `no-timing-asserts` rule forbidding wall or monotonic clock reads in tests outside allow-listed modules.
// What: `StdTimeClocks`, `NativeClocks`, `TimingAllowedPath`, `IsModuleEntryForm`, `ParseTimingAllowed`, `IsModuleEntry`, and `CheckNoTimingFile`.
// How: Scans `test` blocks for `std.time.Now`/`Wall` or `oct_platform.native` clock calls unless the module is listed with a reason in `tools/lint/timing-allowed.txt`.

// The clocks a test must not read: std.time's monotonic and wall clocks (std/time/time.mk:41,
// (`std.time`), named through the file's binding of `std.time` (`time.Now`, or `t.Now` after
// `import t = std.time`), and oct_platform.native's monotonic clock, whatever qualifies it.
const StdTimeClocks: [2]str = ["Now", "Wall"]
const NativeClocks: [2]str = ["MonotonicNowNs", "MonotonicNanos"]

const TimingAllowedPath: str = "tools/lint/timing-allowed.txt"

// IsModuleEntryForm returns true for `<member>.<module>`: identifier bytes, a non-empty member before the first `.`
// and a non-empty module after it, whose directories may be joined by `/` (`oct_exec.builtins/math`).
IsModuleEntryForm(entry: str): bool {
    bs := entry.AsBytes()
    dot := FindByteFrom(entry, ByteDot, 0)
    if dot <= 0 || dot + 1 >= bs.Len() {
        return false
    }
    for b in bs {
        if !IsIdentByte(b) && b != ByteDot && b != ByteSlash {
            return false
        }
    }
    return true
}

// ParseTimingAllowed reads tools/lint/timing-allowed.txt, `<member>.<module> | <reason>` per line; an entry in
// another form or without a reason is a finding and is not allowed.
ParseTimingAllowed(a: &Arena into findings, text: str into a, findings: mut List[Finding]): OutOfMemory!List[str] from a, text {
    var allowed := List[str].New(a)
    var pos := 0
    var ln := 0
    for pos < text.Len() {
        end := LineEnd(text, pos)
        line := TrimSpace(LineAt(text, pos, end))
        pos = end + 1
        ln += 1
        if line.Len() == 0 || line.AsBytes()[0] == ByteHash {
            continue
        }
        pipe := FindByteFrom(line, BytePipe, 0)
        entry := if pipe > 0 { TrimSpace(line[0..pipe]) } else { "" }
        if !IsModuleEntryForm(entry) || TrimSpace(line[pipe + 1..line.Len()]).Len() == 0 {
            try AddFinding(a, findings, "no-timing-asserts", TimingAllowedPath, ln, "PF5: an entry needs `<member>.<module> | <reason>`")
            continue
        }
        try allowed.Push(entry)
    }
    return allowed
}

// IsModuleEntry returns true if `entry` is `<member>.<mod>`.
IsModuleEntry(entry: str, member: str, mod: str): bool {
    return entry.Len() == member.Len() + 1 + mod.Len() && HasPrefix(entry, member) && entry.AsBytes()[member.Len()] == ByteDot && HasSuffix(entry, mod)
}

const ClockWhat: str = "PF5: a test reads the clock"
const ClockFix: str = "list its module in tools/lint/timing-allowed.txt with a reason, or assert no duration"

// Rule `no-timing-asserts`: no `test` block reads a clock unless its module (`oct_platform.windows` and
// `linux` being `native`) is in tools/lint/timing-allowed.txt with a reason. A file reads std.time's clocks only if
// it imports std.time.
CheckNoTimingFile(a: &Arena into findings, sf: &SourceFile, allowed: []str, findings: mut List[Finding]): OutOfMemory!void {
    text := sf.text
    if FindSub(text, "test", 0) < 0 || (FindSub(text, "std.time", 0) < 0 && FindSub(text, "Monotonic", 0) < 0) {
        return
    }
    mod := NormalizeModDir(sf.member, sf.mod_dir)
    for entry in allowed {
        if IsModuleEntry(entry, sf.member, mod) {
            return
        }
    }
    time_q := ImportedAs(text, "std.time")
    var top := TopDecl(depth: 0, header: 0, in_test: false)
    var pos := 0
    var ln := 0
    for pos < text.Len() {
        end := LineEnd(text, pos)
        code := TrimSpace(StripLineComment(LineAt(text, pos, end)))
        pos = end + 1
        ln += 1
        top.Enter(code)
        if top.in_test {
            try ReportQualified(a, sf, ln, code, time_q, StdTimeClocks[..], "no-timing-asserts", ClockWhat, ClockFix, findings)
            try ReportQualified(a, sf, ln, code, "", NativeClocks[..], "no-timing-asserts", ClockWhat, ClockFix, findings)
        }
        top.Leave(code)
    }
}
