// Why: Provides pure text validators over Test262 snapshots, status skip summaries, `oct_diff` verdicts, deterministic count budgets, bug-file additions, and nightly tier reports.
// What: `SnapRun`, `CheckX9Parity`, `MovedDirs`, `CheckMovedPass`, `CheckSkipSummary`, `CheckStatusSame`, `DiffCounts`, `ParseDiffSummary`, `CheckCorpusVerdicts`, `CheckCounts`, `NextBugLine`, `FormatReport`, `Test262StatusConfigsFor`, `ExtractFlagProposalsCsv`, and `AugmentDiffConfigsWithLockdown`.
// How: Performs sorted merge walks over snapshot lines, cross-checks skip reasons against `scope.txt`, enforces 1% count budgets with 64-bit integer arithmetic, and formats UTF-8-safe report rows.

/// One run of a test262 outcome snapshot (`<path> | <mode> | <outcome>`, oct_test262 --snapshot-out): the run's
/// key, `<path> | <mode>`, and its outcome.
struct SnapRun {
    key: str
    outcome: str
}

/// The runs of a snapshot sorted by key; a malformed line is a finding of `check`.
ParseSnapshot(a: &Arena into findings, check: str, text: str, findings: mut List[CiFinding]): OutOfMemory!List[SnapRun] from a {
    var out := List[SnapRun].New(a)
    for raw in text.Lines() {
        line := TrimAll(raw)
        if line.Len() == 0 {
            continue
        }
        cut := LastPipe(line)
        if cut <= 0 {
            try AddCiFinding(a, findings, check, try a.Fmt("malformed snapshot line: {l}", (l: line)))
            continue
        }
        try out.Push(SnapRun(key: try DupStr(a, TrimAll(line[0..cut])), outcome: try DupStr(a, TrimAll(line[cut + 1..]))))
    }
    try out.SortStable(a.Alloc(), fn(x: &SnapRun, y: &SnapRun): bool {
        return x.key < y.key
    })
    return out
}

// The index of the last `|` of s, or -1.
LastPipe(s: str): int {
    bs := s.AsBytes()
    var i := bs.Len() - 1
    for i >= 0 {
        if bs[i] == BytePipe {
            return i
        }
        i -= 1
    }
    return -1
}

/// Cross-tier parity over test262: every run ends the same in `ray` and in `ray-fallback`, and both ran the same
/// runs. One merge walk over the two sorted snapshots.
CheckX9Parity(a: &Arena, ray_text: str, fallback_text: str): OutOfMemory!List[CiFinding] from a {
    var findings := List[CiFinding].New(a)
    ray := try ParseSnapshot(a, "X9", ray_text, mut findings)
    fb := try ParseSnapshot(a, "X9", fallback_text, mut findings)
    r := ray.Items()
    f := fb.Items()
    if r.Len() == 0 {
        try AddCiFinding(a, mut findings, "X9", "the ray snapshot has no run")
    }
    var i := 0
    var j := 0
    for i < r.Len() || j < f.Len() {
        if j >= f.Len() || (i < r.Len() && r[i].key < f[j].key) {
            try AddCiFinding(a, mut findings, "X9", try a.Fmt("{k}: ran in ray only", (k: r[i].key)))
            i += 1
        } else if i >= r.Len() || f[j].key < r[i].key {
            try AddCiFinding(a, mut findings, "X9", try a.Fmt("{k}: ran in ray-fallback only", (k: f[j].key)))
            j += 1
        } else {
            if r[i].outcome != f[j].outcome {
                try AddCiFinding(a, mut findings, "X9", try a.Fmt("{k}: ray {o}, ray-fallback {p}", (k: r[i].key, o: r[i].outcome, p: f[j].outcome)))
            }
            i += 1
            j += 1
        }
    }
    return findings
}

/// Core test262 directories covering closures, TDZ, and calls.
/// `tools/ci/l1-moved-map.txt` maps the `l1-moved` pseudo-module to these prefixes for `oct_test262 --module`.
const MovedDirs: [7]str = [
    "language/function-code/",
    "language/expressions/function/",
    "language/expressions/arrow-function/",
    "language/block-scope/",
    "language/statements/let/",
    "language/statements/const/",
    "language/expressions/call/",
]

/// The core directories pass in `ray`: each ran at least one passing run, and no run under it ended other than
/// `pass` or `skip` (a skip names its reason).
CheckMovedPass(a: &Arena, ray_text: str): OutOfMemory!List[CiFinding] from a {
    var findings := List[CiFinding].New(a)
    runs := try ParseSnapshot(a, "moved", ray_text, mut findings)
    for dir in MovedDirs {
        var passed := 0
        for run in runs.Items() {
            if !run.key.StartsWith(dir) {
                continue
            }
            if run.outcome == "pass" {
                passed += 1
            } else if run.outcome != "skip" {
                try AddCiFinding(a, mut findings, "moved", try a.Fmt("{k}: {o} in ray", (k: run.key, o: run.outcome)))
            }
        }
        if passed == 0 {
            try AddCiFinding(a, mut findings, "moved", try a.Fmt("{d}: no run passed in ray", (d: dir)))
        }
    }
    return findings
}

/// Validates a status file printed by `oct_test262`: the skip summary's counts add up to the
/// header's skip total, so no skip went without a reason, and each reason is `path <rule>`, `feature <name>`,
/// `flag <name>` or `locale <tag>`, a feature or path listed in `scope.txt`.
CheckSkipSummary(a: &Arena, status_md: str, scope_text: str): OutOfMemory!List[CiFinding] from a {
    var findings := List[CiFinding].New(a)
    var total := -1
    var summed := 0
    var in_summary := false
    for raw in status_md.Lines() {
        line := TrimAll(raw)
        if line.StartsWith("- Skip: ") {
            total = ParseDecInt(TrimAll(line[8..])) else { -2 }
        } else if line.StartsWith("## ") {
            in_summary = line == "## Skip summary (VT6)"
        } else if in_summary && line.StartsWith("| ") && !line.StartsWith("| Reason ") {
            cols := try SplitPipe(a, line[1..line.Len() - 1])
            if cols.Len() != 2 {
                try AddCiFinding(a, mut findings, "VT6", try a.Fmt("malformed skip row: {l}", (l: line)))
                continue
            }
            n := ParseDecInt(cols[1]) else { 0 }
            summed += n
            if why := try SkipReasonFault(a, cols[0], scope_text) {
                try AddCiFinding(a, mut findings, "VT6", try a.Fmt("{n} skip(s) '{r}': {w}", (n: n, r: cols[0], w: why)))
            }
        }
    }
    if total < 0 {
        try AddCiFinding(a, mut findings, "VT6", "the status has no skip total")
    } else if summed != total {
        try AddCiFinding(a, mut findings, "VT6", try a.Fmt("{t} skip(s), {s} with a reason", (t: total, s: summed)))
    }
    return findings
}

// What is wrong with a skip reason, or none. A reason's source must be a row of scope.txt: `path | <rule> |` or
// `feature | <name> |`; a flag or locale names its source in itself (10 SC12, A-37).
SkipReasonFault(a: &Arena, reason: str, scope_text: str): OutOfMemory!?str from a {
    sp := FindByte(reason, ByteSpace)
    if sp <= 0 || sp + 1 >= reason.Len() {
        return some("no source named")
    }
    kind := reason[0..sp]
    rest := reason[sp + 1..]
    paren := FindSub(rest, " (", 0)
    name := if paren > 0 { rest[0..paren] } else { rest }
    if kind == "flag" || kind == "locale" {
        return none
    }
    if kind != "path" && kind != "feature" {
        return some("not a path, feature, flag or locale reason")
    }
    row := try a.Fmt("{k} | {n} |", (k: kind, n: name))
    if !ContainsSub(scope_text, row) {
        return some(try a.Fmt("scope.txt has no {k} row '{n}'", (k: kind, n: name)))
    }
    return none
}

/// VT7 (17 3.5): a status file regenerated from a full run equals the committed one (line ends ignored).
CheckStatusSame(a: &Arena, config: str, committed: str, regenerated: str): OutOfMemory!List[CiFinding] from a {
    var findings := List[CiFinding].New(a)
    c_lines := try SplitLines(a, committed)
    r_lines := try SplitLines(a, regenerated)
    c := c_lines.Items()
    r := r_lines.Items()
    n := if c.Len() < r.Len() { c.Len() } else { r.Len() }
    for i in 0..n {
        if c[i] != r[i] {
            try AddCiFinding(a, mut findings, "VT7", try a.Fmt("status/{c}.md differs from the run at line {l}: '{r}'", (c: config, l: i + 1, r: r[i])))
            return findings
        }
    }
    if c.Len() != r.Len() {
        try AddCiFinding(a, mut findings, "VT7", try a.Fmt("status/{c}.md has {x} lines, the run {y}", (c: config, x: c.Len(), y: r.Len())))
    }
    return findings
}

/// The counts of oct_diff's summary line (`<n> programs: <g> agree, <m> mismatch, <i> inconclusive, <b>
/// baseline-error, <d> nondeterministic, <x> runner-error`).
struct DiffCounts {
    agree: int
    mismatch: int
    inconclusive: int
    /// Baseline errors, nondeterminism and runner errors: each fails the run (17 4.3; oct_diff's IsFailure).
    failed: int
}

/// The summary of oct_diff's output (its last summary line), or none when it printed none.
ParseDiffSummary(a: &Arena, out: str): OutOfMemory!?DiffCounts {
    var got: ?DiffCounts = none
    for raw in out.Lines() {
        line := TrimAll(raw)
        colon := FindSub(line, " programs: ", 0)
        if colon <= 0 {
            continue
        }
        var nums: [6]int = [-1; 6]
        var k := 0
        for part in line[colon + 11..].Split(", ") {
            sp := FindByte(part, ByteSpace)
            if k < 6 && sp > 0 {
                nums[k] = ParseDecInt(part[0..sp]) else { -1 }
            }
            k += 1
        }
        if k == 6 && nums[0] >= 0 && nums[1] >= 0 && nums[2] >= 0 && nums[3] >= 0 && nums[4] >= 0 && nums[5] >= 0 {
            got = some(DiffCounts(agree: nums[0], mismatch: nums[1], inconclusive: nums[2], failed: nums[3] + nums[4] + nums[5]))
        }
    }
    _ = a
    return got
}

/// G2's gate-log line (gates_l1.mk) for one corpus in one configuration against `ray-fallback`; a run that failed
/// otherwise than by a mismatch counts in the mismatch column, so the gate fails on it too.
DiffLogLine(a: &Arena, corpus: str, config: str, c: DiffCounts): OutOfMemory!str from a {
    return try a.Fmt("diff | {k} | {c} | {g} | {m} | {i}\n", (k: corpus, c: config, g: c.agree, m: c.mismatch + c.failed, i: c.inconclusive))
}

/// VT8 (17 4.4): every program of a corpus still gives its recorded result, `agree` with `ray-fallback`, in one
/// configuration's oct_diff output; `files` are the corpus's file names.
CheckCorpusVerdicts(a: &Arena, config: str, files: []str, out: str): OutOfMemory!List[CiFinding] from a {
    var findings := List[CiFinding].New(a)
    for name in files {
        var verdict := ""
        for raw in out.Lines() {
            line := TrimAll(raw)
            if line.EndsWith(name) && line.Len() > name.Len() {
                before := line.AsBytes()[line.Len() - name.Len() - 1]
                if before == 47 || before == 92 || before == ByteSpace {
                    sp := FindByte(line, ByteSpace)
                    verdict = if sp > 0 { line[0..sp] } else { line }
                }
            }
        }
        if verdict.Len() == 0 {
            try AddCiFinding(a, mut findings, "VT8", try a.Fmt("{f}: no verdict in {c}", (f: name, c: config)))
        } else if verdict != "agree" {
            try AddCiFinding(a, mut findings, "VT8", try a.Fmt("{f}: {v} in {c}, recorded agree", (f: name, v: verdict, c: config)))
        }
    }
    return findings
}

/// PF5 (16 section 7) over the counting build's counts: each budget line of tests/bench/counts.txt (`budget |
/// <program> | <counter> | <count> | <reason>`) against the run's `count | <program> | <counter> | <count>` lines.
/// A count more than 1% over its budget, or a tracked count the run did not report, fails.
CheckCounts(a: &Arena, budgets: str, counts: str): OutOfMemory!List[CiFinding] from a {
    var findings := List[CiFinding].New(a)
    var tracked := 0
    for raw in budgets.Lines() {
        line := TrimAll(raw)
        if line.Len() == 0 || line.AsBytes()[0] == ByteHash {
            continue
        }
        b := try SplitPipe(a, line)
        if b.Len() != 5 || b[0] != "budget" {
            try AddCiFinding(a, mut findings, "PF5", try a.Fmt("malformed budget line: {l}", (l: line)))
            continue
        }
        budget := b[3].ParseInt() else {
            try AddCiFinding(a, mut findings, "PF5", try a.Fmt("malformed budget line: {l}", (l: line)))
            continue
        }
        tracked += 1
        got := try CountOfRun(a, counts, b[1], b[2])
        if got < 0 {
            try AddCiFinding(a, mut findings, "PF5", try a.Fmt("{p} {c}: not counted by the run", (p: b[1], c: b[2])))
        } else if got *% 100 > budget *% 101 {
            try AddCiFinding(a, mut findings, "PF5", try a.Fmt("{p} {c}: {g} over the budget {b} by more than 1%", (p: b[1], c: b[2], g: got, b: budget)))
        }
    }
    if tracked == 0 {
        try AddCiFinding(a, mut findings, "PF5", "no tracked count in the budgets")
    }
    return findings
}

// The run's count of `counter` in `program`, or -1. Counts are i64: a hot loop runs past 10^9 bytecodes.
CountOfRun(a: &Arena, counts: str, program: str, counter: str): OutOfMemory!i64 {
    for raw in counts.Lines() {
        line := TrimAll(raw)
        if !line.StartsWith("count |") {
            continue
        }
        c := try SplitPipe(a, line)
        if c.Len() == 4 && c[1] == program && c[2] == counter {
            n := c[3].ParseInt() else { return -1 }
            return if n < 0 { -1 } else { n }
        }
    }
    return -1
}

/// The `tests/bugs.txt` line a failed T2 job files: `BUG-<n> | <date> | <summary> | coordinator`,
/// numbered after the file's highest id, the summary naming the milestone and the job; none when an open line
/// already names that job in that milestone, so a job failing every night files one bug.
NextBugLine(a: &Arena, bugs: str, today: str, milestone: str, job: str, detail: str): OutOfMemory!?str from a {
    tag := try a.Fmt("{m} T2 job {j} failed", (m: milestone, j: job))
    var top := 0
    for raw in bugs.Lines() {
        line := TrimAll(raw)
        if !line.StartsWith("BUG-") {
            continue
        }
        bar := FindByte(line, BytePipe)
        if bar > 4 {
            n := ParseDecInt(TrimAll(line[4..bar])) else { 0 }
            if n > top {
                top = n
            }
        }
        if ContainsSub(line, tag) {
            return none
        }
    }
    clean := try OneLine(a, detail)
    return some(try a.Fmt("BUG-{n} | {d} | {t}: {w}. | coordinator\n", (n: top + 1, d: today, t: tag, w: clean)))
}

// s on one line, without `|`, cut to at most 200 bytes at a character boundary, so it stays one field of one line
// of bugs.txt or of the report.
OneLine(a: &Arena, s: str): OutOfMemory!str from a {
    bs := s.AsBytes()
    var n := bs.Len()
    if n > 200 {
        n = 200
        for n > 0 && (bs[n] & 0xC0) == 0x80 {
            n -= 1
        }
    }
    var out := List[u8].New(a)
    for b in bs[0..n] {
        try out.Push(if b == BytePipe || b == ByteLf || b == ByteCr || b == ByteTab { ByteSpace } else { b })
    }
    // Only ASCII bytes were replaced and the cut is at a character boundary, so the bytes stay UTF-8.
    return TrimAll(str.From(out.Done()[..]) else { "" })
}

/// One job's result, for the nightly report.
struct JobResult {
    name: str
    ok: bool
    secs: int
    detail: str
}

/// The tier's report (17 12): one row per job, its result, its seconds and what failed, then the coverage report
/// (17 6.2: each driver target's semantic coverage count).
FormatReport(a: &Arena, tier: str, milestone: str, today: str, jobs: []JobResult, coverage: []str): OutOfMemory!str from a {
    var t := Text.New(a)
    var failed := 0
    var secs := 0
    for j in jobs {
        secs += j.secs
        if !j.ok {
            failed += 1
        }
    }
    try t.Push(try a.Fmt("# oct_ci {t} report, {m}, {d}\n\n{n} jobs, {f} failed, {s} s.\n\n| Job | Result | Seconds | Detail |\n|---|---|---:|---|\n", (t: tier, m: milestone, d: today, n: jobs.Len(), f: failed, s: secs)))
    for j in jobs {
        try t.Push(try a.Fmt("| {n} | {r} | {s} | {d} |\n", (n: j.name, r: if j.ok { "pass" } else { "FAIL" }, s: j.secs, d: try OneLine(a, j.detail))))
    }
    if coverage.Len() > 0 {
        try t.Push("\n## Coverage (semantic table, 17 6.2)\n\n| oct_fuzzdrive's line per target |\n|---|\n")
        for c in coverage {
            try t.Push(try a.Fmt("| {c} |\n", (c: try OneLine(a, c))))
        }
    }
    return t.Done()
}

/// T2 test262 configurations whose committed Test262 status markdown files are checked for drift.
const L1Test262StatusConfigs: [2]str = ["ray", "ray-fallback"]
const L6Test262StatusConfigs: [4]str = ["ray", "ray-fallback", "lockdown", "flags-on"]

/// Returns the T2 test262 status configurations active at `milestone` (`lockdown` and `flags-on` join from L6 onward).
Test262StatusConfigsFor(a: &Arena, milestone: str): OutOfMemory!List[str] from a {
    var out := List[str].New(a)
    num := ParseMilestoneNum(milestone) else { 0 }
    if num >= 6 {
        for c in L6Test262StatusConfigs {
            try out.Push(c)
        }
    } else {
        for c in L1Test262StatusConfigs {
            try out.Push(c)
        }
    }
    return out
}

/// Extracts the comma-separated list of active `flag`-status features from `tests/test262/scope.txt`.
ExtractFlagProposalsCsv(a: &Arena, scope_text: str): OutOfMemory!str from a {
    var t := Text.New(a)
    var count := 0
    for raw in scope_text.Lines() {
        line := TrimAll(raw)
        if line.Len() == 0 || line.AsBytes()[0] == ByteHash {
            continue
        }
        cols := try SplitPipe(a, line)
        if cols.Len() >= 4 && cols[0] == "feature" && cols[2] != "-" && cols[3] == "flag" && cols[1].Len() > 0 {
            if count > 0 {
                try t.Push(",")
            }
            try t.Push(cols[1])
            count += 1
        }
    }
    return try DupStr(a, t.Str())
}

/// Returns true iff `table_text` already declares a `lockdown` row.
HasLockdownDiffConfig(table_text: str): bool {
    for raw in table_text.Lines() {
        line := TrimAll(raw)
        if line.Len() == 0 || line.AsBytes()[0] == ByteHash {
            continue
        }
        if line.StartsWith("lockdown ") || line.StartsWith("lockdown|") {
            return true
        }
    }
    return false
}

/// Appends the `lockdown | octavian | hash | ./octavian.exe --lockdown` row to `table_text` if absent.
AugmentDiffConfigsWithLockdown(a: &Arena, table_text: str): OutOfMemory!str from a {
    if HasLockdownDiffConfig(table_text) {
        return try DupStr(a, table_text)
    }
    sep := if table_text.Len() > 0 && !table_text.EndsWith("\n") { "\n" } else { "" }
    return try a.Fmt("{t}{s}lockdown | octavian | hash | ./octavian.exe --lockdown\n", (t: table_text, s: sep))
}
