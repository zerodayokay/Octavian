// Why: Implements the `oct_ci l1` and `oct_ci t2` commands that drive Test262, differential, fuzz, count, and cage-test jobs.
// What: `DefaultL1Jobs`, `L1Args`, `ParseL1Args`, `L1Scratch`, `RunL1Tier`, and `RunL1Command`.
// How: Parses `--tier`, `--bins`, `--root`, `--milestone`, `--today`, `--jobs`, `--report`, and `--suite` flags, validates `--today` before seeding jobs, and triggers bug filing and nightly report generation in `T2`.

import std.fs

/// The default worker processes of a test262 or differential run.
const DefaultL1Jobs: int = 8

/// The parsed options of `oct_ci l1` and `oct_ci t2`.
struct L1Args {
    tier: str
    bins: str
    root: str
    milestone: str
    today: str
    jobs: int
    report: str
    suite: str
}

// Parses `--name value` pairs after the command; none on a usage error.
ParseL1Args(args: []str, tier: str): ?L1Args from args, tier {
    var o := L1Args(tier: tier, bins: "", root: ".", milestone: "L1", today: "", jobs: DefaultL1Jobs, report: "", suite: "")
    var i := 0
    for i + 1 < args.Len() {
        v := args[i + 1]
        match args[i] {
            "--tier" { o.tier = v }
            "--bins" { o.bins = v }
            "--root" { o.root = v }
            "--milestone" { o.milestone = v }
            "--today" { o.today = v }
            "--report" { o.report = v }
            "--suite" { o.suite = v }
            "--jobs" { o.jobs = ParseDecInt(v) else { return none } }
            _ { return none }
        }
        i += 2
    }
    if i != args.Len() || (o.tier != "T1" && o.tier != "T2") || o.jobs <= 0 || (ParseMilestoneNum(o.milestone) else { 0 }) < 1 {
        return none
    }
    return some(o)
}

/// A fresh scratch directory under the temp directory, or none.
L1Scratch(sys: &System, name: str): OutOfMemory!?str from sys.arena {
    tmp := fs.TempDir(sys.arena, sys.io) else { return none }
    dir := try sys.arena.Fmt("{t}/{n}", (t: tmp, n: name))
    fs.RemoveAll(sys.io, dir) else {}
    fs.MakeDirAll(sys.io, dir) else { return none }
    return some(dir)
}

/// Runs the stage's jobs for one tier over `bins`, prints each job and elapsed seconds, and returns the results.
RunL1Tier(sys: &System, r: &L1Run, cov: mut List[str]): OutOfMemory!List[JobResult] from sys.arena *sys into cov {
    // The day seeds the jobs (SeedOf slices it), so a malformed --today fails the stage without panicking.
    if ParseDateYmd(r.today).IsNone() {
        var bad := List[JobResult].New(sys.arena)
        try bad.Push(JobResult(name: "today", ok: false, secs: 0, detail: try sys.arena.Fmt("--today '{d}' is not YYYY-MM-DD", (d: r.today))))
        _ = PrintJobs(sys, bad.Items())
        return bad
    }
    sys.Print("[ci] L1 {t} jobs ({m}, {d}, seed {s}, bins {b}, scratch {w})\n", (t: r.tier, m: r.milestone, d: r.today, s: try SeedOf(sys.arena, r.today), b: r.bins, w: r.scratch)) else {}
    results := try RunL1Stage(r, sys, cov)
    var secs := 0
    for j in results.Items() {
        secs += j.secs
    }
    _ = PrintJobs(sys, results.Items())
    sys.Print("[ci] L1 {t} jobs: {s} s\n", (t: r.tier, s: secs)) else {}
    return results
}

/// `oct_ci l1` and `oct_ci t2`; false when a job failed or the command could not run.
RunL1Command(sys: &System, cmd: str, args: []str): OutOfMemory!bool {
    a := sys.arena
    o := ParseL1Args(args, if cmd == "t2" { "T2" } else { "T1" }) else {
        sys.PrintErr("usage: oct_ci l1 --tier T1|T2 --bins <dir> [--root d] [--milestone L1] [--today YYYY-MM-DD] [--jobs n] [--report f] [--suite <test262 test dir>]\n       oct_ci t2 [--root d] [--milestone L1] [--today YYYY-MM-DD] [--jobs n] [--report f] [--suite <test262 test dir>]\n") else {}
        return false
    }
    if cmd == "l1" && o.bins.Len() == 0 {
        sys.PrintErr("oct_ci l1: --bins <dir> is required\n") else {}
        return false
    }
    today := (try ResolveTodayYmd(sys, o.today)) else {
        sys.PrintErr("oct_ci {c}: cannot determine today's date\n", (c: cmd)) else {}
        return false
    }
    mk_exe := (try ResolvePinnedMk(sys, o.root)) else { return false }
    abs_mk := fs.Absolute(a, sys.io, mk_exe) else { return false }
    abs_root := fs.Absolute(a, sys.io, o.root) else { return false }
    scratch := (try L1Scratch(sys, try a.Fmt("oct_ci_l1_{t}", (t: o.tier)))) else {
        sys.PrintErr("oct_ci {c}: cannot make a scratch directory\n", (c: cmd)) else {}
        return false
    }
    var bins := o.bins
    if cmd == "t2" {
        bins = try a.Fmt("{s}/bins", (s: scratch))
        fs.MakeDirAll(sys.io, bins) else { return false }
        bld := [abs_mk, "build", try a.Fmt("{r}/...", (r: abs_root))]
        if !(try RunStepInDir(sys, "mk build ./... (dev, T2's bins)", bins, bld[..])) {
            return false
        }
    } else {
        bins = fs.Absolute(a, sys.io, o.bins) else { return false }
    }
    var cov := List[str].New(a)
    r := L1Run(tier: o.tier, milestone: o.milestone, today: today, root: abs_root, bins: bins, mk: abs_mk, scratch: scratch, jobs: o.jobs, suite: o.suite)
    jobs := try RunL1Tier(sys, &r, mut cov)
    var ok := true
    for j in jobs.Items() {
        ok = ok && j.ok
    }
    if cmd == "t2" && !(try FileT2Bugs(sys, abs_root, o.milestone, today, jobs.Items())) {
        ok = false
    }
    if o.report.Len() > 0 || cmd == "t2" {
        path := if o.report.Len() > 0 { o.report } else { try a.Fmt("{s}/report.md", (s: scratch)) }
        md := try FormatReport(a, o.tier, o.milestone, today, jobs.Items(), cov.Items())
        fs.WriteAll(sys.io, path, md.AsBytes()) else {
            sys.PrintErr("oct_ci {c}: cannot write {p}\n", (c: cmd, p: path)) else {}
            return false
        }
        sys.Print("[ci] report: {p}\n", (p: path)) else {}
    }
    sys.Print("oct_ci {c} ({t}): {r}\n", (c: cmd, t: o.tier, r: if ok { "ALL PASSED" } else { "FAILED" })) else {}
    return ok
}
