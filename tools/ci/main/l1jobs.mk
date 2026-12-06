// Why: Executes the Test262, differential (`oct_diff`), fuzz, count-budget, semantic coverage, and cage-test CI jobs for `T1` and `T2`.
// What: `L1Run`, `Ran`, `Test262ArgvWithProposals`, `RunTest262Jobs`, `RunDiffJobs`, `RunFuzzJobs`, `RunCountsJob`, `RunCoverageJob`, `RunCageTestJob`, `RunL1Stage`, `PrintJobs`, and `FileT2Bugs`.
// How: Spawns each child binary in the workspace or binary directory, captures outputs and gate-log records, runs `l1check.mk` and `gates_l1.mk` validators, and files unique `BUG-<n>` entries on nightly failures.

import std.fs
import std.proc
import std.time

/// Configuration and scratch paths for one CI job-stage run.
struct L1Run {
    /// `T1` or `T2`.
    tier: str
    milestone: str
    /// YYYY-MM-DD; its digits seed diff-gen, so every change of a day runs the same programs.
    today: str
    /// The workspace root, absolute.
    root: str
    /// The directory holding the built bins (octavian.exe, octavian_check.exe, octavian_fuzz.exe, oct_test262.exe, oct_diff.exe,
    /// oct_fuzzdrive.exe), absolute; oct_diff's configuration table names `./octavian_check.exe`, so its jobs run there.
    bins: str
    /// The pinned mk, absolute.
    mk: str
    /// A directory the stage may fill; its snapshots, status files and gate log stay there for the report.
    scratch: str
    /// Worker processes per test262 or differential run.
    jobs: int
    /// test262's `test/` directory; empty for oct_test262's default sibling checkout.
    suite: str
}

/// T1's test262 sample (17 3.6) and diff-gen count (17 4.2): 12's budget rule lowers them to 5% and 500.
const T1SamplePercent: int = 10
const T1GenCount: int = 1000
const T2GenCount: int = 100000

/// Each fuzz target's T2 run (17 6.3): 10 minutes, and mk's per-process limit a minute above it.
const T2FuzzTime: str = "600s"
const T2FuzzLimit: str = "660s"

/// The guided driver's executions per target for the coverage report (17 6.2).
const CoverageExecs: str = "100000"

/// Output a job's child may print before it is cut (test262's status file and oct_diff's verdict lines).
const OutputLimit: int = 67_108_864

/// A finished child: its exit code, what it printed, and its wall seconds.
struct Ran {
    code: int
    out: str
    err: str
    secs: int
}

/// A job that ran no child of its own: its check alone judges it.
const NoRun: Ran = Ran(code: 0, out: "", err: "", secs: 0)

/// A job whose child alone judges it.
const NoFindings: [0]CiFinding = []

// argv run by `cmd.exe /d /c cd /d <dir> && ...`, the form of RunStepInDir, so a child runs in `dir`.
InDirArgv(a: &Arena, dir: str, argv: []str): OutOfMemory!List[str] from a {
    var out := List[str].New(a)
    for s in ["cmd.exe", "/d", "/c", "cd", "/d"] {
        try out.Push(s)
    }
    try out.Push(try DupStr(a, dir))
    try out.Push("&&")
    for s in argv {
        try out.Push(try DupStr(a, s))
    }
    return out
}

// Runs argv in `dir` and times it; a child that does not start, or prints past OutputLimit, is code -1.
RunIn(sys: &System, dir: str, argv: []str): OutOfMemory!Ran from sys.arena {
    full := try InDirArgv(sys.arena, dir, argv)
    start := time.Now(sys.io)
    res := proc.Run(sys.arena, sys.io, full.Items(), b"", OutputLimit) else e {
        return Ran(code: -1, out: "", err: try sys.arena.Fmt("cannot run {p}: {e}", (p: argv[0], e)), secs: SecsSince(sys, start))
    }
    return Ran(code: res.code, out: str.From(res.stdout) else { "" }, err: str.From(res.stderr) else { "" }, secs: SecsSince(sys, start))
}

SecsSince(sys: &System, start: time.Instant): int {
    return int(time.Now(sys.io).Since(start).Nanos() / 1_000_000_000)
}

// A job's result from its child and the findings of its check: ok when the child exited 0 and nothing was found.
Judge(a: &Arena, name: str, ran: &Ran, findings: []CiFinding): OutOfMemory!JobResult from a, name {
    if findings.Len() > 0 {
        f := findings[0]
        more := if findings.Len() > 1 { try a.Fmt(" (and {n} more)", (n: findings.Len() - 1)) } else { "" }
        return JobResult(name: name, ok: false, secs: ran.secs, detail: try a.Fmt("{c}: {d}{m}", (c: f.check, d: f.detail, m: more)))
    }
    if ran.code != 0 {
        why := if ran.err.Len() > 0 { ran.err } else { ran.out }
        return JobResult(name: name, ok: false, secs: ran.secs, detail: try a.Fmt("exit {c}: {w}", (c: ran.code, w: LastLines(why))))
    }
    return JobResult(name: name, ok: true, secs: ran.secs, detail: "")
}

// The tail of a child's output, where its summary and its first error usually are.
LastLines(s: str): str from s {
    t := TrimAll(s)
    return if t.Len() > 400 { t[t.Len() - 400..] } else { t }
}

Bin(r: &L1Run, a: &Arena, name: str): OutOfMemory!str from a {
    return try a.Fmt("{b}/{n}", (b: r.bins, n: name))
}

// Builds argv for one `oct_test262` run (`config`: `ray`, `ray-fallback`, `lockdown`, `flags-on`, etc.),
// appending `--worker-arg --proposals=<proposals_csv>` when `proposals_csv` is non-empty.
Test262ArgvWithProposals(r: &L1Run, a: &Arena, label: str, config: str, sample: bool, moved: bool, proposals_csv: str): OutOfMemory!List[str] from a {
    worker := if config == "ray" || config == "lockdown" || config == "flags-on" { "octavian.exe" } else { "octavian_check.exe" }
    var argv := List[str].New(a)
    for s in [try Bin(r, a, "oct_test262.exe"), "--root", r.root, "--milestone", r.milestone, "--config", config, "--worker", try Bin(r, a, worker), "--worker-arg", "--test262", "--jobs", try a.Fmt("{n}", (n: r.jobs)), "--snapshot-out", try a.Fmt("{s}/t262-{l}.txt", (s: r.scratch, l: label))] {
        try argv.Push(try DupStr(a, s))
    }
    if r.suite.Len() > 0 {
        try argv.Push("--suite")
        try argv.Push(try DupStr(a, r.suite))
    }
    if config == "lockdown" {
        try argv.Push("--worker-arg")
        try argv.Push("--lockdown")
    } else if config == "flags-on" {
        try argv.Push("--proposals")
        try argv.Push("--worker-arg")
        try argv.Push("--config=flags-on")
        if proposals_csv.Len() > 0 {
            try argv.Push("--worker-arg")
            try argv.Push(try a.Fmt("--proposals={p}", (p: proposals_csv)))
        }
    } else if config != "ray" {
        try argv.Push("--worker-arg")
        try argv.Push(try a.Fmt("--config={c}", (c: config)))
    }
    if sample {
        try argv.Push("--sample-percent")
        try argv.Push(try a.Fmt("{p}", (p: T1SamplePercent)))
    }
    if moved {
        try argv.Push("--map")
        try argv.Push(try a.Fmt("{r}/tools/ci/l1-moved-map.txt", (r: r.root)))
        try argv.Push("--module")
        try argv.Push("l1-moved")
    }
    if r.tier == "T2" {
        try argv.Push("--status-out")
        try argv.Push(try a.Fmt("{s}/status-{c}.md", (s: r.scratch, c: config)))
    }
    return argv
}

// Builds argv for one `oct_test262` run (`config`: `ray`, `ray-fallback`, `lockdown`, `flags-on`, etc.).
Test262Argv(r: &L1Run, a: &Arena, label: str, config: str, sample: bool, moved: bool): OutOfMemory!List[str] from a {
    return try Test262ArgvWithProposals(r, a, label, config, sample, moved, "")
}

// One test262 run of oct_test262 over L1's paths (17 3.6): `sample` keeps 17 3.6's 10% (T1); `moved` runs only
// the moved directories, through tools/ci/l1-moved-map.txt. The snapshot goes to scratch/t262-<label>.txt and, in
// T2, the status file to scratch/status-<config>.md.
Test262(r: &L1Run, sys: &System, label: str, config: str, sample: bool, moved: bool): OutOfMemory!Ran from sys.arena {
    argv := try Test262Argv(r, sys.arena, label, config, sample, moved)
    return try RunIn(sys, r.root, argv.Items())
}

// Like Test262, passing explicit `--proposals=<proposals_csv>` to the worker.
Test262WithProposals(r: &L1Run, sys: &System, label: str, config: str, sample: bool, moved: bool, proposals_csv: str): OutOfMemory!Ran from sys.arena {
    argv := try Test262ArgvWithProposals(r, sys.arena, label, config, sample, moved, proposals_csv)
    return try RunIn(sys, r.root, argv.Items())
}

// A snapshot a test262 job wrote, or empty when it wrote none (its check then finds no run).
Snapshot(r: &L1Run, sys: &System, label: str): str from sys {
    path := sys.arena.Fmt("{s}/t262-{l}.txt", (s: r.scratch, l: label)) else { return "" }
    return fs.ReadText(sys.arena, sys.io, path) else { "" }
}

/// test262's jobs: `ray` and `ray-fallback` parity, skip-summary checks over `ray`'s status, core directories in
/// `ray`, and in T2 `lockdown` (from L6 onward) and status-file checks for every active configuration.
RunTest262Jobs(r: &L1Run, sys: &System, out: mut List[JobResult]): OutOfMemory!void *sys into out {
    a := sys.arena
    t1 := r.tier == "T1"
    ray := try Test262(r, sys, "ray", "ray", t1, false)
    scope_text := fs.ReadText(a, sys.io, try a.Fmt("{r}/tests/test262/scope.txt", (r: r.root))) else { "" }
    vt6 := try CheckSkipSummary(a, ray.out, scope_text)
    try out.Push(try Judge(a, "test262 ray, VT6", &ray, vt6.Items()))
    fb := try Test262(r, sys, "ray-fallback", "ray-fallback", t1, false)
    try out.Push(try Judge(a, "test262 ray-fallback", &fb, NoFindings[..]))
    x9 := try CheckX9Parity(a, Snapshot(r, sys, "ray"), Snapshot(r, sys, "ray-fallback"))
    try out.Push(try Judge(a, "X9 test262 ray = ray-fallback", &NoRun, x9.Items()))
    // T1's sample holds a tenth of the moved directories; T2's full run holds them all.
    moved_label := if t1 { "moved" } else { "ray" }
    var moved_ran := NoRun
    if t1 {
        moved_ran = try Test262(r, sys, "moved", "ray", false, true)
    }
    moved := try CheckMovedPass(a, Snapshot(r, sys, moved_label))
    try out.Push(try Judge(a, "test262 moved directories in ray", &moved_ran, moved.Items()))
    if !t1 {
        if (ParseMilestoneNum(r.milestone) else { 0 }) >= 6 {
            ld := try Test262(r, sys, "lockdown", "lockdown", false, false)
            vt6_ld := try CheckSkipSummary(a, ld.out, scope_text)
            try out.Push(try Judge(a, "test262 lockdown, VT6", &ld, vt6_ld.Items()))
            proposals_csv := try ExtractFlagProposalsCsv(a, scope_text)
            fo := try Test262WithProposals(r, sys, "flags-on", "flags-on", false, false, proposals_csv)
            vt6_fo := try CheckSkipSummary(a, fo.out, scope_text)
            try out.Push(try Judge(a, "test262 flags-on, VT6", &fo, vt6_fo.Items()))
        }
        vt7_cfgs := try Test262StatusConfigsFor(a, r.milestone)
        for config in vt7_cfgs.Items() {
            committed := fs.ReadText(a, sys.io, try a.Fmt("{r}/tests/test262/status/{c}.md", (r: r.root, c: config))) else { "" }
            fresh := fs.ReadText(a, sys.io, try a.Fmt("{s}/status-{c}.md", (s: r.scratch, c: config))) else { "" }
            vt7 := try CheckStatusSame(a, config, committed, fresh)
            try out.Push(try Judge(a, try a.Fmt("VT7 status/{c}.md", (c: config)), &NoRun, vt7.Items()))
        }
    }
}

// The .js and .ts files of a corpus directory, by name.
CorpusFiles(sys: &System, dir: str): OutOfMemory!List[str] from sys.arena {
    var out := List[str].New(sys.arena)
    var d := fs.Dir.Open(sys.io, dir) else { return out }
    defer d.Close()
    for {
        ent_opt := d.Next(sys.arena, sys.io) else { break }
        ent := ent_opt else { break }
        name := ent.name.Str() else { continue }
        if !ent.is_dir && (name.EndsWith(".js") || name.EndsWith(".ts")) {
            try out.Push(try DupStr(sys.arena, name))
        }
    }
    return out
}

// The day's seed, YYYYMMDD from L1Run.today (a date ParseDateYmd accepted), for diff-gen and the driver.
SeedOf(a: &Arena, today: str): OutOfMemory!str from a {
    return try a.Fmt("{y}{m}{d}", (y: today[0..4], m: today[5..7], d: today[8..10]))
}

// Returns the oct_diff configuration table path for `r`, augmenting tools/diff/configs.txt with `lockdown` in
// `r.scratch` when running at milestone >= L6 and `tools/diff/configs.txt` does not list `lockdown` yet.
DiffTableForRun(r: &L1Run, sys: &System): OutOfMemory!str from sys.arena {
    a := sys.arena
    base_path := try a.Fmt("{r}/tools/diff/configs.txt", (r: r.root))
    if (ParseMilestoneNum(r.milestone) else { 0 }) < 6 {
        return base_path
    }
    base_text := fs.ReadText(a, sys.io, base_path) else {
        return base_path
    }
    if HasLockdownDiffConfig(base_text) {
        return base_path
    }
    aug := try AugmentDiffConfigsWithLockdown(a, base_text)
    out_path := try a.Fmt("{s}/diff-configs.txt", (s: r.scratch))
    fs.WriteAll(sys.io, out_path, aug.AsBytes()) else {
        return base_path
    }
    return out_path
}

/// G2's differential jobs (17 4.1, 4.2): each configuration for `r.milestone` against `ray-fallback` over the tier's
/// corpora, each run's counts a line of the gate log; VT8 (17 4.4) over `diff-tests`; `ray`'s runs are X9's.
RunDiffJobs(r: &L1Run, sys: &System, log: mut Text, out: mut List[JobResult]): OutOfMemory!void *sys into out, *sys into log {
    a := sys.arena
    table := try DiffTableForRun(r, sys)
    peers := try a.Fmt("{r}/tools/bench/peers.txt", (r: r.root))
    tests_dir := try a.Fmt("{r}/tests/corpus/diff-tests", (r: r.root))
    files := try CorpusFiles(sys, tests_dir)
    seed := try SeedOf(a, r.today)
    count := try a.Fmt("{n}", (n: if r.tier == "T1" { T1GenCount } else { T2GenCount }))
    jobs := try a.Fmt("{n}", (n: r.jobs))
    g2_cfgs := try G2ConfigsFor(a, r.milestone)
    for config in g2_cfgs.Items() {
        configs := try a.Fmt("ray-fallback,{c}", (c: config))
        tests := [try Bin(r, a, "oct_diff.exe"), "corpus", "--table", table, "--peers", peers, "--configs", configs, "--jobs", jobs, tests_dir]
        ran := try RunIn(sys, r.bins, tests[..])
        vt8 := try CheckCorpusVerdicts(a, config, files.Items(), ran.out)
        try LogDiff(a, "diff-tests", config, &ran, log)
        try out.Push(try Judge(a, try a.Fmt("diff-tests {c} (G2, VT8)", (c: config)), &ran, vt8.Items()))
        gen_argv := [try Bin(r, a, "oct_diff.exe"), "gen-run", "--seed", seed, "--count", count, "--table", table, "--peers", peers, "--configs", configs, "--jobs", jobs]
        gran := try RunIn(sys, r.bins, gen_argv[..])
        try LogDiff(a, "diff-gen", config, &gran, log)
        try out.Push(try Judge(a, try a.Fmt("diff-gen {c} (G2)", (c: config)), &gran, NoFindings[..]))
    }
    // OCT: stub until a diff-test262 exporter exists (17 4.2: test262's tests that print and throw nothing on pass,
    // as plain programs): T2 runs no diff-test262, so G2's T2 check reports it skipped.
}

// The gate-log line of a oct_diff run; none is written when it printed no summary, so G2 reports it skipped.
LogDiff(a: &Arena, corpus: str, config: str, ran: &Ran, log: mut Text): OutOfMemory!void {
    if c := try ParseDiffSummary(a, ran.out) {
        try log.Push(try DiffLogLine(a, corpus, config, c))
    }
}

/// The fuzz jobs (17 6.3; G9): T1 replays each G9 target's corpus (`mk test --run`); T2 runs every L1 target of
/// tools/fuzz/targets.txt for its duration (`mk test --fuzz --fuzztime`). Each G9 run is a gate-log line.
RunFuzzJobs(r: &L1Run, sys: &System, log: mut Text, out: mut List[JobResult]): OutOfMemory!void *sys into out, *sys into log {
    a := sys.arena
    var findings := List[CiFinding].New(a)
    text := fs.ReadText(a, sys.io, try a.Fmt("{r}/tools/fuzz/targets.txt", (r: r.root))) else { "" }
    rows := try ParseFuzzTargetsTxt(a, text, mut findings)
    if rows.Len() == 0 {
        try AddCiFinding(a, mut findings, "fuzz", "tools/fuzz/targets.txt lists no target")
    }
    for row in rows.Items() {
        gated := ListContainsStr(G9Targets[..], row.target)
        if !gated && (r.tier == "T1" || row.due_milestone != r.milestone) {
            continue
        }
        member := try a.Fmt("{r}/{m}", (r: r.root, m: row.member_dir))
        ran := if r.tier == "T1" {
            try RunIn(sys, r.root, [r.mk, "test", member, "--run", row.test_name][..])
        } else {
            try RunIn(sys, r.root, [r.mk, "test", member, "--fuzz", row.test_name, "--fuzztime", T2FuzzTime, "--timeout", T2FuzzLimit][..])
        }
        if gated {
            // OCT: stub until heap-verifier switch exists: no mk test run turns the heap verifier on, so the line says `off` and
            // G9 fails on it.
            secs := if r.tier == "T1" { 0 } else { ran.secs }
            try log.Push(try a.Fmt("fuzz | {t} | {tr} | {s} | {f} | off\n", (t: row.target, tr: r.tier, s: secs, f: if ran.code == 0 { 0 } else { 1 })))
        }
        try out.Push(try Judge(a, try a.Fmt("fuzz {t} {tr}", (t: row.target, tr: r.tier)), &ran, NoFindings[..]))
    }
    if findings.Len() > 0 {
        try out.Push(try Judge(a, "fuzz targets.txt", &NoRun, findings.Items()))
    }
}

/// Counts job: runs `octavian_check --count` over each program of the deterministic suite (`tools/bench/suites.txt`)
/// and checks its counts against `tests/bench/counts.txt` by the 1% rule.
/// OCT: stub until `octavian_check --count` prints per-program `count | <counter> | <n>` lines.
RunCountsJob(r: &L1Run, sys: &System, out: mut List[JobResult]): OutOfMemory!void *sys into out {
    a := sys.arena
    suites := fs.ReadText(a, sys.io, try a.Fmt("{r}/tools/bench/suites.txt", (r: r.root))) else { "" }
    var counts := Text.New(a)
    var last := NoRun
    var secs := 0
    for raw in suites.Lines() {
        line := TrimAll(raw)
        if !line.StartsWith("l1 |") {
            continue
        }
        cols := try SplitPipe(a, line)
        if cols.Len() < 5 {
            continue
        }
        ran := try RunIn(sys, r.root, [try Bin(r, a, "octavian_check.exe"), "--count", try a.Fmt("{r}/{p}", (r: r.root, p: cols[4]))][..])
        secs += ran.secs
        if ran.code != 0 {
            last = ran
        }
        for c in ran.out.Lines() {
            if c.StartsWith("count | ") {
                try counts.Push(try a.Fmt("count | {p} | {rest}\n", (p: cols[1], rest: c[8..])))
            }
        }
    }
    budgets := fs.ReadText(a, sys.io, try a.Fmt("{r}/tests/bench/counts.txt", (r: r.root))) else { "" }
    found := try CheckCounts(a, budgets, counts.Str())
    last.secs = secs
    try out.Push(try Judge(a, "counts (PF5)", &last, found.Items()))
}

/// The coverage report (17 6.2, 12): the guided driver's semantic coverage count per driver target, from a fixed
/// budget of executions seeded by the day.
RunCoverageJob(r: &L1Run, sys: &System, cov: mut List[str], out: mut List[JobResult]): OutOfMemory!void *sys into out, *sys into cov {
    a := sys.arena
    seed := try SeedOf(a, r.today)
    for target in ["parse", "numconv", "bytecode", "spectrum"] {
        // The driver writes the inputs it keeps into its corpus directory: a scratch one, so a nightly run never
        // changes the checkout's corpora (they grow by a fix's reduced input, VT8, not by a report).
        corpus := try a.Fmt("{s}/cov-corpus-{t}", (s: r.scratch, t: target))
        fs.MakeDirAll(sys.io, corpus) else {}
        argv := [try Bin(r, a, "oct_fuzzdrive.exe"), "run", "--target", target, "--exe", try Bin(r, a, "octavian_fuzz.exe"), "--root", r.root, "--corpus", corpus, "--out", try a.Fmt("{s}/fuzz-out", (s: r.scratch)), "--execs", CoverageExecs, "--seed", seed]
        ran := try RunIn(sys, r.root, argv[..])
        for line in ran.out.Lines() {
            if line.StartsWith(target) {
                try cov.Push(try DupStr(a, TrimAll(line)))
            }
        }
        try out.Push(try Judge(a, try a.Fmt("coverage {t}", (t: target)), &ran, NoFindings[..]))
    }
}

/// Builds argv for G6's `oct_cagetest` run in `r.tier`.
CageTestArgv(r: &L1Run, a: &Arena): OutOfMemory!List[str] from a {
    var argv := List[str].New(a)
    for s in [try Bin(r, a, "oct_cagetest.exe"), "--root", r.root, "--bins", r.bins, "--tier", r.tier] {
        try argv.Push(try DupStr(a, s))
    }
    if r.tier == "T2" {
        try argv.Push("--all-configs")
    }
    return argv
}

/// G6's Cage tests job: runs `oct_cagetest.exe` in `r.tier` (`T1` smoke or `T2`
/// every available configuration) and logs `cagetest | ...` lines to the gate log.
RunCageTestJob(r: &L1Run, sys: &System, log: mut Text, out: mut List[JobResult]): OutOfMemory!void *sys into out, *sys into log {
    a := sys.arena
    argv := try CageTestArgv(r, a)
    ran := try RunIn(sys, r.root, argv.Items())
    var g6_log := Text.New(a)
    for raw in ran.out.Lines() {
        line := TrimAll(raw)
        if line.StartsWith("cagetest | ") {
            try g6_log.Push(try a.Fmt("{l}\n", (l: line)))
            try log.Push(try a.Fmt("{l}\n", (l: line)))
        }
    }
    var g6 := List[CiFinding].New(a)
    recs := try ParseGateLog(a, g6_log.Str(), mut g6)
    cfgs := try G6ConfigsFor(a, r.tier)
    try CheckG6(a, recs.Items(), r.tier, cfgs.Items(), mut g6)
    try out.Push(try Judge(a, try a.Fmt("cagetest {t} (G6)", (t: r.tier)), &ran, g6.Items()))
}

/// Runs every stage job of `r.tier` and returns their results, with the gate-log check last. `cov` receives
/// semantic coverage report lines (T2). From milestone L3 onward, also runs G6 (`oct_cagetest`).
RunL1Stage(r: &L1Run, sys: &System, cov: mut List[str]): OutOfMemory!List[JobResult] from sys.arena *sys into cov {
    a := sys.arena
    var out := List[JobResult].New(a)
    var log := Text.New(a)
    try log.Push(try a.Fmt("# oct_ci {t} gate log, {m}, {d}\n", (t: r.tier, m: r.milestone, d: r.today)))
    try RunTest262Jobs(r, sys, mut out)
    try RunDiffJobs(r, sys, mut log, mut out)
    try RunFuzzJobs(r, sys, mut log, mut out)
    try RunCountsJob(r, sys, mut out)
    if (ParseMilestoneNum(r.milestone) else { 0 }) >= 3 {
        try RunCageTestJob(r, sys, mut log, mut out)
    }
    if r.tier == "T2" {
        try RunCoverageJob(r, sys, cov, mut out)
    }
    // OCT: stub until G3's counters exist: no job writes a `verifier` line,
    // so G3 fails here until octavian_check prints the bytecode and heap verifiers' enabled-check counters.
    log_text := log.Done()
    fs.WriteAll(sys.io, try a.Fmt("{s}/gates-{t}.log", (s: r.scratch, t: r.tier)), log_text.AsBytes()) else {}
    gates := try CheckGateLogWithG6(a, log_text, r.tier, r.milestone)
    g6_active := (ParseMilestoneNum(r.milestone) else { 0 }) >= 3
    gate_label := if g6_active { "gates G2 G3 G6 G9" } else { "gates G2 G3 G9" }
    try out.Push(try Judge(a, gate_label, &NoRun, gates.Items()))
    return out
}

/// Prints each job's line and returns whether all passed.
PrintJobs(sys: &System, jobs: []JobResult): bool {
    var ok := true
    for j in jobs {
        if j.ok {
            sys.Print("[ci] {n} ... OK ({s} s)\n", (n: j.name, s: j.secs)) else {}
        } else {
            ok = false
            sys.Print("[ci] {n} ... FAIL ({s} s)\n", (n: j.name, s: j.secs)) else {}
            sys.PrintErr("  [{n}] {d}\n", (n: j.name, d: j.detail)) else {}
        }
    }
    return ok
}

/// Files a `BUG-<n>` line in `tests/bugs.txt` for each failed T2 job not already recorded.
FileT2Bugs(sys: &System, root: str, milestone: str, today: str, jobs: []JobResult): OutOfMemory!bool {
    a := sys.arena
    path := try a.Fmt("{r}/tests/bugs.txt", (r: root))
    var bugs := fs.ReadText(a, sys.io, path) else {
        sys.PrintErr("oct_ci t2: cannot read {p}\n", (p: path)) else {}
        return false
    }
    var added := 0
    for j in jobs {
        if j.ok {
            continue
        }
        if line := try NextBugLine(a, bugs, today, milestone, j.name, j.detail) {
            sep := if bugs.Len() > 0 && !bugs.EndsWith("\n") { "\n" } else { "" }
            bugs = try a.Fmt("{b}{s}{l}", (b: bugs, s: sep, l: line))
            added += 1
        }
    }
    if added > 0 {
        fs.WriteAll(sys.io, path, bugs.AsBytes()) else {
            sys.PrintErr("oct_ci t2: cannot write {p}\n", (p: path)) else {}
            return false
        }
        sys.Print("[ci] filed {n} bug(s) in {p}\n", (n: added, p: path)) else {}
    }
    return true
}
