// Why: Verifies `l1check.mk` and `l1jobs.mk` behaviors across Test262 snapshots, skip summaries, `oct_diff` verdicts, count budgets, bug filing, tier reports, and `lockdown`/`flags-on` wiring.
// What: `Said`, `RaySnap`, `DiffOut`, and fifteen `test` blocks exercising `CheckX9Parity`, `CheckMovedPass`, `CheckSkipSummary`, `CheckStatusSame`, `CheckCorpusVerdicts`, `CheckCounts`, `NextBugLine`, `FormatReport`, `ParseL1Args`, `RunL1Tier`, `Test262ArgvWithProposals`, and `AugmentDiffConfigsWithLockdown`.
// How: Supplies planted pass and failure fixtures to each pure checker and checks generated command lines and workspace `l1-moved-map.txt` / `scope.txt` files.

import std.fs

// The findings as `check: detail` lines.
Said(a: &Arena, fs_: List[CiFinding]): str from a {
    var t := Text.New(a)
    for f in fs_.Items() {
        t.Push(a.Fmt("{c}: {d}\n", (c: f.check, d: f.detail)).Must()).Must()
    }
    return a.Fmt("{s}", (s: t.Str())).Must()
}

// A snapshot of runs in each moved directory and one elsewhere, all passing.
const RaySnap: str = "language/block-scope/a.js | sloppy | pass\nlanguage/block-scope/a.js | strict | pass\nlanguage/expressions/arrow-function/b.js | strict | pass\nlanguage/expressions/call/c.js | sloppy | pass\nlanguage/expressions/function/d.js | sloppy | pass\nlanguage/function-code/e.js | sloppy | pass\nlanguage/statements/const/f.js | sloppy | pass\nlanguage/statements/let/g.js | sloppy | skip\nlanguage/statements/let/h.js | sloppy | pass\nbuilt-ins/Math/x.js | sloppy | fail\n"

test "X9: test262 in ray and ray-fallback agree run by run; a planted difference or a missing run fails" (sys: &System) {
    a := sys.arena
    // The same runs in another order agree.
    shuffled := "built-ins/Math/x.js | sloppy | fail\nlanguage/statements/let/h.js | sloppy | pass\nlanguage/block-scope/a.js | strict | pass\nlanguage/block-scope/a.js | sloppy | pass\nlanguage/expressions/arrow-function/b.js | strict | pass\nlanguage/expressions/call/c.js | sloppy | pass\nlanguage/expressions/function/d.js | sloppy | pass\nlanguage/function-code/e.js | sloppy | pass\nlanguage/statements/const/f.js | sloppy | pass\nlanguage/statements/let/g.js | sloppy | skip\n"
    Assert(CheckX9Parity(a, RaySnap, shuffled).Must().Len() == 0)
    differ := Planted(a, RaySnap, "language/expressions/call/c.js | sloppy | pass", "language/expressions/call/c.js | sloppy | fail")
    Assert(ContainsSub(Said(a, CheckX9Parity(a, RaySnap, differ).Must()), "X9: language/expressions/call/c.js | sloppy: ray pass, ray-fallback fail"))
    fewer := Planted(a, RaySnap, "built-ins/Math/x.js | sloppy | fail\n", "")
    Assert(ContainsSub(Said(a, CheckX9Parity(a, RaySnap, fewer).Must()), "built-ins/Math/x.js | sloppy: ran in ray only"))
    Assert(ContainsSub(Said(a, CheckX9Parity(a, fewer, RaySnap).Must()), "built-ins/Math/x.js | sloppy: ran in ray-fallback only"))
    Assert(ContainsSub(Said(a, CheckX9Parity(a, "", "").Must()), "the ray snapshot has no run"))
    Assert(ContainsSub(Said(a, CheckX9Parity(a, "no pipes here\n", "").Must()), "malformed snapshot line"))
}

test "the moved directories pass in ray: a failing run, or a directory with no passing run, fails" (sys: &System) {
    a := sys.arena
    Assert(CheckMovedPass(a, RaySnap).Must().Len() == 0)
    failing := Planted(a, RaySnap, "language/expressions/call/c.js | sloppy | pass", "language/expressions/call/c.js | sloppy | timeout")
    said := Said(a, CheckMovedPass(a, failing).Must())
    Assert(ContainsSub(said, "moved: language/expressions/call/c.js | sloppy: timeout in ray"))
    Assert(ContainsSub(said, "moved: language/expressions/call/: no run passed in ray"))
    gone := Planted(a, RaySnap, "language/statements/const/f.js | sloppy | pass\n", "")
    Assert(ContainsSub(Said(a, CheckMovedPass(a, gone).Must()), "language/statements/const/: no run passed"))
}

test "tools/ci/l1-moved-map.txt maps l1-moved to exactly MovedDirs" (sys: &System) {
    root := FindTestWorkspaceRoot(sys.io) else {
        Assert(false)
        return
    }
    text := fs.ReadText(sys.arena, sys.io, JoinPath(sys.arena, root, "tools/ci/l1-moved-map.txt").Must()).Must()
    var row := ""
    for line in text.Lines() {
        if line.StartsWith("l1-moved |") {
            row = line[10..]
        }
    }
    var n := 0
    for part in row.Split(",") {
        Assert(TrimAll(part) == MovedDirs[n])
        n += 1
    }
    Assert(n == MovedDirs.Len())
}

const Scope: str = "path | language/ | L1 | core |\npath | language/statements/class/ | L3 | classes |\nfeature | Temporal | L3 | 1.0 |\n"

const StatusMd: str = "# test262 status: ray (L1)\n\n- Pass: 10\n- Fail: 1\n- Skip: 5\n- Crash: 0\n\n## Top-level directories\n\n| Directory | Pass |\n|---|---:|\n| language | 10 |\n\n## Skip summary (VT6)\n\n| Reason | Count |\n|---|---:|\n| feature Temporal (L3) | 2 |\n| path language/statements/class/ (L3) | 3 |\n"

test "VT6: every skip has a reason naming a scope.txt row; an uncounted skip or an unknown source fails" (sys: &System) {
    a := sys.arena
    Assert(CheckSkipSummary(a, StatusMd, Scope).Must().Len() == 0)
    uncounted := Planted(a, StatusMd, "- Skip: 5", "- Skip: 6")
    Assert(ContainsSub(Said(a, CheckSkipSummary(a, uncounted, Scope).Must()), "VT6: 6 skip(s), 5 with a reason"))
    unknown := Planted(a, StatusMd, "feature Temporal (L3)", "feature Nope (L3)")
    Assert(ContainsSub(Said(a, CheckSkipSummary(a, unknown, Scope).Must()), "scope.txt has no feature row 'Nope'"))
    odd := Planted(a, StatusMd, "feature Temporal (L3)", "because")
    Assert(ContainsSub(Said(a, CheckSkipSummary(a, odd, Scope).Must()), "no source named"))
    Assert(ContainsSub(Said(a, CheckSkipSummary(a, "nothing", Scope).Must()), "the status has no skip total"))
}

test "VT7: a regenerated status file equals the committed one, whatever its line ends; a difference fails" (sys: &System) {
    a := sys.arena
    crlf := "# test262 status: ray (L1)\r\n\r\n- Pass: 10\r\n"
    Assert(CheckStatusSame(a, "ray", crlf, "# test262 status: ray (L1)\n\n- Pass: 10\n").Must().Len() == 0)
    Assert(ContainsSub(Said(a, CheckStatusSame(a, "ray", crlf, "# test262 status: ray (L1)\n\n- Pass: 11\n").Must()), "VT7: status/ray.md differs from the run at line 3"))
    Assert(ContainsSub(Said(a, CheckStatusSame(a, "ray", "", "x\n").Must()), "has 0 lines, the run 1"))
}

// oct_diff's output for the corpus files a.js and b.js in `config`.
DiffOut(a: &Arena, config: str, b_verdict: str): str from a {
    return a.Fmt("agree {c} - F:/r/tests/corpus/diff-tests/a.js\n{v} {c} output F:/r/tests/corpus/diff-tests/b.js\n2 programs: 1 agree, 1 mismatch, 0 inconclusive, 0 baseline-error, 0 nondeterministic, 0 runner-error\n", (c: config, v: b_verdict)).Must()
}

test "G2 and X9 over oct_diff's runs: the summary becomes the gate log, and a mismatch in ray fails G2" (sys: &System) {
    a := sys.arena
    c := ParseDiffSummary(a, DiffOut(a, "ray", "mismatch")).Must().Must()
    Assert(c.agree == 1 && c.mismatch == 1 && c.inconclusive == 0 && c.failed == 0)
    Assert(ParseDiffSummary(a, "oct_diff: no configuration `default`\n").Must().IsNone())
    broken := ParseDiffSummary(a, "3 programs: 1 agree, 0 mismatch, 0 inconclusive, 1 baseline-error, 0 nondeterministic, 1 runner-error\n").Must().Must()
    Assert(DiffLogLine(a, "diff-gen", "ray-t4", broken).Must() == "diff | diff-gen | ray-t4 | 1 | 2 | 0\n")
    // A whole T1 log of clean runs passes G2; the same log with ray's diff-tests mismatch fails it (X9).
    var log := Text.New(a)
    clean := DiffCounts(agree: 12, mismatch: 0, inconclusive: 0, failed: 0)
    for corpus in ["diff-tests", "diff-gen"] {
        for config in G2Configs {
            counts := if corpus == "diff-tests" && config == "ray" { c } else { clean }
            log.Push(DiffLogLine(a, corpus, config, counts).Must()).Must()
        }
    }
    log.Push("verifier | bytecode | 5\nverifier | heap | 5\nfuzz | bytecode | T1 | 0 | 0 | on\n").Must()
    said := Said(a, CheckGateLog(a, log.Str(), "T1").Must())
    Assert(ContainsSub(said, "G2: ray on diff-tests: 1 mismatch(es) with ray-fallback"))
    Assert(FindSub(said, "G2:", 0) == FindSub(said, "G2: ray on diff-tests", 0) && FindSub(said, "G3:", 0) < 0 && FindSub(said, "G9:", 0) < 0)
}

test "VT8: every diff-tests program still agrees; a planted mismatch or a missing program fails" (sys: &System) {
    a := sys.arena
    files := ["a.js", "b.js"]
    Assert(CheckCorpusVerdicts(a, "ray", files[..], DiffOut(a, "ray", "agree")).Must().Len() == 0)
    Assert(ContainsSub(Said(a, CheckCorpusVerdicts(a, "ray", files[..], DiffOut(a, "ray", "mismatch")).Must()), "VT8: b.js: mismatch in ray, recorded agree"))
    more := ["a.js", "b.js", "c.js", "ab.js"]
    said := Said(a, CheckCorpusVerdicts(a, "ray-t4", more[..], DiffOut(a, "ray-t4", "agree")).Must())
    Assert(ContainsSub(said, "VT8: c.js: no verdict in ray-t4") && ContainsSub(said, "VT8: ab.js: no verdict"))
}

const Budgets: str = "# PF5 budgets\nbudget | arith-int | bytecodes | 1000 | L1-91 baseline\nbudget | call | bytecodes | 3000000000 | L1-91 baseline\n"

test "PF5's counts job: a planted extra bytecode past the 1% rule fails; within 1% passes" (sys: &System) {
    a := sys.arena
    within := "count | arith-int | bytecodes | 1010\ncount | call | bytecodes | 3030000000\n"
    Assert(CheckCounts(a, Budgets, within).Must().Len() == 0)
    planted := "count | arith-int | bytecodes | 1011\ncount | call | bytecodes | 3000000000\n"
    Assert(ContainsSub(Said(a, CheckCounts(a, Budgets, planted).Must()), "PF5: arith-int bytecodes: 1011 over the budget 1000 by more than 1%"))
    Assert(ContainsSub(Said(a, CheckCounts(a, Budgets, "count | call | bytecodes | 1\n").Must()), "PF5: arith-int bytecodes: not counted by the run"))
    Assert(ContainsSub(Said(a, CheckCounts(a, "", within).Must()), "no tracked count"))
    Assert(ContainsSub(Said(a, CheckCounts(a, "budget | x | y\n", within).Must()), "malformed budget line"))
}

test "T2: a planted failed job writes its BUG line to tests/bugs.txt, once, naming the milestone" (sys: &System) {
    a := sys.arena
    bugs := "# header\nBUG-7 | 2026-11-20 | Something else. | someone\n"
    line := NextBugLine(a, bugs, "2026-11-25", "L1", "diff-gen ray", "exit 1: a | b\nc").Must().Must()
    Assert(line == "BUG-8 | 2026-11-25 | L1 T2 job diff-gen ray failed: exit 1: a   b c. | coordinator\n")
    Assert(NextBugLine(a, a.Fmt("{b}{l}", (b: bugs, l: line)).Must(), "2026-11-26", "L1", "diff-gen ray", "again").Must().IsNone())
    // End to end through the file: a scratch root's tests/bugs.txt gains the line, and parses as a known bug (VT20).
    tmp := fs.TempDir(a, sys.io).Must()
    root := a.Fmt("{t}/oct_ci_l1_bugs_test", (t: tmp)).Must()
    fs.RemoveAll(sys.io, root) else {}
    fs.MakeDirAll(sys.io, a.Fmt("{r}/tests", (r: root)).Must()).Must()
    defer {
        fs.RemoveAll(sys.io, root) else {}
    }
    path := a.Fmt("{r}/tests/bugs.txt", (r: root)).Must()
    fs.WriteAll(sys.io, path, b"# Open bugs\n").Must()
    jobs := [JobResult(name: "fuzz bytecode T2", ok: false, secs: 600, detail: "exit 1: panic"), JobResult(name: "counts (PF5)", ok: true, secs: 1, detail: "")]
    Assert(FileT2Bugs(sys, root, "L1", "2026-11-25", jobs[..]).Must())
    after := fs.ReadText(a, sys.io, path).Must()
    Assert(after == "# Open bugs\nBUG-1 | 2026-11-25 | L1 T2 job fuzz bytecode T2 failed: exit 1: panic. | coordinator\n")
    Assert(ParseKnownBugs(a, after).Must().Items()[0] == "BUG-1")
    Assert(FileT2Bugs(sys, root, "L1", "2026-11-26", jobs[..]).Must())
    Assert(fs.ReadText(a, sys.io, path).Must() == after)
}

test "the nightly report lists each job, its result and the coverage lines" (sys: &System) {
    a := sys.arena
    jobs := [JobResult(name: "test262 ray, VT6", ok: true, secs: 100, detail: ""), JobResult(name: "gates G2 G3 G9", ok: false, secs: 0, detail: "G3: verifier heap: no counter | x")]
    cov := ["parse\tguided\tseed=20261125\texecs=100000\tcoverage=40\tkept=41\tfindings=0"]
    md := FormatReport(a, "T2", "L1", "2026-11-25", jobs[..], cov[..]).Must()
    Assert(ContainsSub(md, "# oct_ci T2 report, L1, 2026-11-25\n\n2 jobs, 1 failed, 100 s."))
    Assert(ContainsSub(md, "| gates G2 G3 G9 | FAIL | 0 | G3: verifier heap: no counter   x |"))
    Assert(ContainsSub(md, "coverage=40"))
}

test "oct_ci l1 and t2 parse their options; a bad tier, milestone or job count is a usage error" (sys: &System) {
    args := ["--tier", "T2", "--bins", "b", "--jobs", "4", "--today", "2026-11-25"]
    o := ParseL1Args(args[..], "T1").Must()
    Assert(o.tier == "T2" && o.bins == "b" && o.jobs == 4 && o.milestone == "L1" && o.today == "2026-11-25")
    none_given: [0]str = []
    Assert(ParseL1Args(none_given[..], "T2").Must().tier == "T2")
    Assert(ParseL1Args(["--tier", "T3"][..], "T1").IsNone())
    Assert(ParseL1Args(["--milestone", "L0"][..], "T1").IsNone())
    Assert(ParseL1Args(["--jobs", "0"][..], "T1").IsNone())
    Assert(ParseL1Args(["--nope", "x"][..], "T1").IsNone())
    Assert(ParseL1Args(["--bins"][..], "T1").IsNone())
    Assert(SeedOf(sys.arena, "2026-11-25").Must() == "20261125")
}

test "a malformed --today fails the L1 stage before any job runs, never a panic" (sys: &System) {
    r := L1Run(tier: "T1", milestone: "L1", today: "2026-1-5", root: ".", bins: ".", mk: "mk", scratch: ".", jobs: 1, suite: "")
    var cov := List[str].New(sys.arena)
    jobs := RunL1Tier(sys, &r, mut cov).Must()
    Assert(jobs.Len() == 1 && !jobs.Items()[0].ok && jobs.Items()[0].name == "today")
}

test "L8-29 lockdown wiring in test262 jobs, T2 VT7 status list, and diff config table augmentation" (sys: &System) {
    a := sys.arena

    // 1. Test262StatusConfigsFor adds `lockdown` and `flags-on` from L6 onward.
    s_l1 := Test262StatusConfigsFor(a, "L1").Must()
    s_l6 := Test262StatusConfigsFor(a, "L6").Must()
    Assert(s_l1.Len() == 2 && s_l1.Items()[0] == "ray" && s_l1.Items()[1] == "ray-fallback")
    Assert(s_l6.Len() == 4 && s_l6.Items()[2] == "lockdown" && s_l6.Items()[3] == "flags-on")

    // 2. Test262Argv for `lockdown` drives `octavian.exe --test262 --lockdown` and writes status-lockdown.md in T2.
    r := L1Run(tier: "T2", milestone: "L6", today: "2026-11-27", root: "R", bins: "B", mk: "mk", scratch: "S", jobs: 4, suite: "")
    argv := Test262Argv(&r, a, "lockdown", "lockdown", false, false).Must()
    var joined := Text.New(a)
    for it in argv.Items() {
        joined.Push(it).Must()
        joined.Push(" ").Must()
    }
    cmd := joined.Str()
    Assert(ContainsSub(cmd, "B/octavian.exe"))
    Assert(ContainsSub(cmd, "--config lockdown"))
    Assert(ContainsSub(cmd, "--worker-arg --test262"))
    Assert(ContainsSub(cmd, "--worker-arg --lockdown"))
    Assert(ContainsSub(cmd, "--status-out S/status-lockdown.md"))

    // 3. AugmentDiffConfigsWithLockdown appends `lockdown` row once when absent, and preserves when present.
    base := "# comment\nray-fallback | octavian | hash | ./octavian_check.exe --config=ray-fallback\nray | octavian | hash | ./octavian_check.exe --config=ray\n"
    Assert(!HasLockdownDiffConfig(base))
    aug := AugmentDiffConfigsWithLockdown(a, base).Must()
    Assert(HasLockdownDiffConfig(aug))
    Assert(ContainsSub(aug, "lockdown | octavian | hash | ./octavian.exe --lockdown\n"))
    aug2 := AugmentDiffConfigsWithLockdown(a, aug).Must()
    Assert(aug2 == aug)

    // 4. CheckStatusSame checks the lockdown status markdown cleanly.
    st_ok := "# test262 status: lockdown (L6)\n\n- Pass: 100\n"
    Assert(CheckStatusSame(a, "lockdown", st_ok, st_ok).Must().Len() == 0)
    st_diff := "# test262 status: lockdown (L6)\n\n- Pass: 99\n"
    Assert(ContainsSub(Said(a, CheckStatusSame(a, "lockdown", st_ok, st_diff).Must()), "VT7: status/lockdown.md differs"))
}

test "L8-30 flags-on wiring in test262 jobs, scope flag extraction, T2 VT7 status list, and VT6/VT7 checks" (sys: &System) {
    a := sys.arena

    // 1. Test262StatusConfigsFor includes `flags-on` at L6 and L8, and omits it before L6.
    s_l3 := Test262StatusConfigsFor(a, "L3").Must()
    s_l8 := Test262StatusConfigsFor(a, "L8").Must()
    Assert(s_l3.Len() == 2)
    Assert(s_l8.Len() == 4 && s_l8.Items()[3] == "flags-on")

    // 2. ExtractFlagProposalsCsv parses active `flag`-status features from real tests/test262/scope.txt.
    root := FindTestWorkspaceRoot(sys.io).Must()
    scope_text := fs.ReadText(a, sys.io, JoinPath(a, root, "tests/test262/scope.txt").Must()).Must()
    csv := ExtractFlagProposalsCsv(a, scope_text).Must()
    Assert(csv == "ShadowRealm,decorators,source-phase-imports,source-phase-imports-module-source,import-defer,import-text,nonextensible-applies-to-private,await-dictionary")

    // 3. Test262ArgvWithProposals for `flags-on` drives `octavian.exe --test262 --config=flags-on --proposals=...` and writes status-flags-on.md in T2.
    r := L1Run(tier: "T2", milestone: "L8", today: "2026-11-27", root: "R", bins: "B", mk: "mk", scratch: "S", jobs: 4, suite: "")
    argv := Test262ArgvWithProposals(&r, a, "flags-on", "flags-on", false, false, csv).Must()
    var joined := Text.New(a)
    for it in argv.Items() {
        joined.Push(it).Must()
        joined.Push(" ").Must()
    }
    cmd := joined.Str()
    Assert(ContainsSub(cmd, "B/octavian.exe"))
    Assert(ContainsSub(cmd, "--config flags-on"))
    Assert(ContainsSub(cmd, "--proposals"))
    Assert(ContainsSub(cmd, "--worker-arg --test262"))
    Assert(ContainsSub(cmd, "--worker-arg --config=flags-on"))
    Assert(ContainsSub(cmd, a.Fmt("--worker-arg --proposals={p}", (p: csv)).Must()))
    Assert(ContainsSub(cmd, "--status-out S/status-flags-on.md"))

    // 4. VT6 CheckSkipSummary and VT7 CheckStatusSame work cleanly on `flags-on` status markdown.
    fo_ok := "# test262 status: flags-on (L8)\n\n- Pass: 20\n- Fail: 0\n- Timeout: 0\n- Skip: 1\n- Crash: 0\n\n## Skip summary (VT6)\n\n| Reason | Count |\n|---|---:|\n| feature export-defer (-) | 1 |\n"
    Assert(CheckSkipSummary(a, fo_ok, scope_text).Must().Len() == 0)
    Assert(CheckStatusSame(a, "flags-on", fo_ok, fo_ok).Must().Len() == 0)
    fo_diff := Planted(a, fo_ok, "- Pass: 20", "- Pass: 19")
    Assert(ContainsSub(Said(a, CheckStatusSame(a, "flags-on", fo_ok, fo_diff).Must()), "VT7: status/flags-on.md differs"))
}
