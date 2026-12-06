// Why: Implements `--baseline <file>` carried-finding filtering and reporting for `oct_lint`.
// What: `BaselineRow`, `Baseline`, `BaselineVerdict`, `ParseBaseline`, `ApplyBaseline`, and `ReportAgainstBaseline`.
// How: Matches findings against per-`(rule, path)` carried caps, suppressing findings within budget and failing on unlisted findings or count increases.

import std.fs

// One baseline line `<rule> <path> <count>`, and how many of the run's findings it matched.
struct BaselineRow {
    rule: str
    path: str
    count: int
    seen: int
}

// A baseline file's rows, and a message per malformed line (`<line>: <why>`); a malformed line fails the run.
struct Baseline {
    rows: List[BaselineRow]
    errors: List[str]
}

// A run against a baseline: the indexes of the findings to print (the unlisted ones, and every finding of a rule and
// file over its count, since which of them is new cannot be told), how many findings are new (unlisted, or past a
// count) and how many are carried.
struct BaselineVerdict {
    reported: List[int]
    new_count: int
    carried: int
}

// The most digits a count may have, so ParseCount's sum cannot overflow.
const MaxCountDigits: int = 9

// FirstField returns the bytes of `s` before its first space or tab.
FirstField(s: str): str from s {
    bs := s.AsBytes()
    var i := 0
    for i < bs.Len() && !IsSpace(bs[i]) {
        i += 1
    }
    return s[0..i]
}

// ParseCount returns the value of `s` when it is a decimal count of at least 1.
ParseCount(s: str): ?int {
    if s.Len() == 0 || s.Len() > MaxCountDigits {
        return none
    }
    var n := 0
    for b in s.AsBytes() {
        if !IsDigit(b) {
            return none
        }
        n = n * 10 + int(b - ByteZero)
    }
    return if n > 0 { some(n) } else { none }
}

// FindRow returns the index of the row of `rule` and `path`, or -1. A linear scan: a baseline has a few dozen rows.
FindRow(rows: []BaselineRow, rule: str, path: str): int {
    for i in 0..rows.Len() {
        if rows[i].path == path && rows[i].rule == rule {
            return i
        }
    }
    return -1
}

// ParseBaseline reads a baseline's text: `<rule> <path> <count>` per line, blank lines and `#` comments skipped. A
// line with other fields, a count below 1, or a rule and path listed before is malformed.
ParseBaseline(a: &Arena, text: str into a): OutOfMemory!Baseline from a, text {
    var b := Baseline(rows: List[BaselineRow].New(a), errors: List[str].New(a))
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
        rule := FirstField(line)
        rest := TrimSpace(line[rule.Len()..line.Len()])
        path := FirstField(rest)
        count := ParseCount(TrimSpace(rest[path.Len()..rest.Len()])) else {
            try b.errors.Push(try a.Fmt("{n}: want `<rule> <path> <count>` with a count of at least 1: `{l}`", (n: ln, l: line)))
            continue
        }
        if FindRow(b.rows.Items(), rule, path) >= 0 {
            try b.errors.Push(try a.Fmt("{n}: `{r} {p}` is listed twice", (n: ln, r: rule, p: path)))
            continue
        }
        try b.rows.Push(BaselineRow(rule: rule, path: path, count: count, seen: 0))
    }
    return b
}

// ApplyBaseline counts `findings` against `rows` (setting each row's `seen`) and returns the verdict.
ApplyBaseline(a: &Arena, rows: mut List[BaselineRow], findings: []Finding): OutOfMemory!BaselineVerdict from a {
    var v := BaselineVerdict(reported: List[int].New(a), new_count: 0, carried: 0)
    // 1. Count each finding against its row; remember the row so the second pass does not search again.
    var row_of := List[int].New(a)
    for f in findings {
        idx := FindRow(rows.Items(), f.rule, f.file)
        if idx >= 0 {
            rows.ItemsMut()[idx].seen += 1
        }
        try row_of.Push(idx)
    }
    // 2. Report the unlisted findings and those of a row over its count, in the run's order.
    for i in 0..findings.Len() {
        idx := row_of.Items()[i]
        if idx < 0 || rows.Items()[idx].seen > rows.Items()[idx].count {
            try v.reported.Push(i)
        }
        if idx < 0 {
            v.new_count += 1
        }
    }
    // 3. A row over its count adds its excess to the new findings; the rest of the run is carried.
    for r in rows.Items() {
        if r.seen > r.count {
            v.new_count += r.seen - r.count
        }
    }
    v.carried = findings.Len() - v.new_count
    return v
}

// PrintFinding prints one finding in oct_lint's `<file>:<line>: [<rule>] <message>` form.
PrintFinding(sys: &System, f: &Finding) {
    sys.PrintErr("{file}:{line}: [{rule}] {msg}\n", (file: f.file, line: f.line, rule: f.rule, msg: f.message)) else {}
}

// ReportAgainstBaseline checks `findings` against the baseline at `path` and prints the new findings, each row over
// its count, each row the run fell below (its count can be lowered) and the summary. Returns true when nothing is
// new and the baseline is well formed.
ReportAgainstBaseline(sys: &System, findings: []Finding, path: str): OutOfMemory!bool {
    a := sys.arena
    text := fs.ReadText(a, sys.io, path) else {
        sys.PrintErr("oct_lint: cannot read baseline `{p}`\n", (p: path)) else {}
        return false
    }
    var b := try ParseBaseline(a, text)
    for e in b.errors.Items() {
        sys.PrintErr("{p}:{e}\n", (p: path, e: e)) else {}
    }
    v := try ApplyBaseline(a, mut b.rows, findings)
    for i in v.reported.Items() {
        PrintFinding(sys, &findings[i])
    }
    for r in b.rows.Items() {
        if r.seen > r.count {
            sys.PrintErr("oct_lint: [{r}] {p}: {s} finding(s), over its baseline of {c}\n", (r: r.rule, p: r.path, s: r.seen, c: r.count)) else {}
        } else if r.seen < r.count {
            sys.Print("oct_lint: [{r}] {p}: {s} finding(s), under its baseline of {c}; lower it in `{b}`\n", (r: r.rule, p: r.path, s: r.seen, c: r.count, b: path)) else {}
        }
    }
    sys.Print("oct_lint: {n} new violation(s) ({c} carried)\n", (n: v.new_count, c: v.carried)) else {}
    return v.new_count == 0 && b.errors.Items().Len() == 0
}
