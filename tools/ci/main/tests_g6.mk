// Why: Verifies G6 cage-test CI wiring across `tools/ci/gates.txt`, `G6ConfigsFor`, `CheckG6`, `CheckGateLogWithG6`, `ParseG6Args`, and `CageTestArgv`.
// What: Four `test` blocks validating `gates.txt` mapping, T1/T2 record validation, CLI argument parsing, and live `oct_ci g6` runs when binaries exist.
// How: Mutates synthetic `cagetest` gate-log lines and invokes `RunG6Command` if `oct_cagetest.exe` and `octavian_check.exe` are built.

import std.fs

test "VT19 committed tools/ci/gates.txt maps G6 to oct_cagetest in T1,T2 (L8-31)" (sys: &System) {
    a := sys.arena
    root := FindTestWorkspaceRoot(sys.io).Must()
    text := fs.ReadText(a, sys.io, JoinPath(a, root, "tools/ci/gates.txt").Must()).Must()
    Assert(ContainsSub(text, "G6 | L3 | T1,T2 | oct_cagetest"))

    // CheckGatesTxt at L3, L6, and L8 must report zero findings for G6.
    for ms in ["L3", "L6", "L8"] {
        fs_list := CheckGatesTxt(a, text, ms).Must()
        for f in fs_list.Items() {
            Assert(!ContainsSub(f.detail, "G6"))
        }
    }
}

test "G6ConfigsFor, CheckG6, and CheckGateLogWithG6 validate T1/T2 cagetest records and catch planted G6 faults" (sys: &System) {
    a := sys.arena
    t1_cfgs := G6ConfigsFor(a, "T1").Must()
    t2_cfgs := G6ConfigsFor(a, "T2").Must()
    Assert(t1_cfgs.Len() == 4)
    Assert(t2_cfgs.Len() == 9)
    Assert(G6ConfigsFor(a, "T9").Must().Len() == 0)

    // Clean T1 gate log with G2, G3, G9, and G6 passes CheckGateLogWithG6 at L3 and L6.
    t1_g6 := "cagetest | T1 | default | 7 | 0\ncagetest | T1 | ray | 7 | 0\ncagetest | T1 | ray-fallback | 7 | 0\ncagetest | T1 | lockdown | 7 | 0\n"
    full_t1 := a.Fmt("{g}{c}", (g: GoodT1Log, c: t1_g6)).Must()
    Assert(CheckGateLogWithG6(a, full_t1, "T1", "L3").Must().Len() == 0)

    // Missing lockdown config fails G6.
    no_ld := Planted(a, full_t1, "cagetest | T1 | lockdown | 7 | 0\n", "")
    f_missing := CheckGateLogWithG6(a, no_ld, "T1", "L3").Must()
    Assert(f_missing.Len() == 1 && f_missing[0].check == "G6" && ContainsSub(f_missing[0].detail, "lockdown missing"))

    // Non-zero cage finding fails G6.
    bad_finding := Planted(a, full_t1, "cagetest | T1 | ray | 7 | 0", "cagetest | T1 | ray | 7 | 1")
    f_bad := CheckGateLogWithG6(a, bad_finding, "T1", "L3").Must()
    Assert(f_bad.Len() == 1 && f_bad[0].check == "G6" && ContainsSub(f_bad[0].detail, "1 cage finding"))

    // Partial K-classes (< 7) fails G6.
    short_k := Planted(a, full_t1, "cagetest | T1 | default | 7 | 0", "cagetest | T1 | default | 6 | 0")
    f_short := CheckGateLogWithG6(a, short_k, "T1", "L3").Must()
    Assert(f_short.Len() == 1 && f_short[0].check == "G6" && ContainsSub(f_short[0].detail, "ran 6/7"))

    // Malformed cagetest line (wrong column count) is rejected by ParseGateLog.
    bad_cols := Planted(a, full_t1, "cagetest | T1 | default | 7 | 0", "cagetest | T1 | default | 7")
    f_mal := CheckGateLogWithG6(a, bad_cols, "T1", "L3").Must()
    Assert(f_mal.Len() >= 1)

    // T2 G6 check passes when all 9 configs are present and clean.
    var t2_g6 := Text.New(a)
    for c in G6T2Configs {
        t2_g6.Push(a.Fmt("cagetest | T2 | {c} | 7 | 0\n", (c)).Must()).Must()
    }
    var recs_f := List[CiFinding].New(a)
    recs := ParseGateLog(a, t2_g6.Str(), mut recs_f).Must()
    Assert(recs_f.Len() == 0)
    CheckG6(a, recs.Items(), "T2", t2_cfgs.Items(), mut recs_f).Must()
    Assert(recs_f.Len() == 0)
}

test "oct_ci gates --g6 enforces G6 and CageTestArgv wires T1/T2 oct_cagetest runs" (sys: &System) {
    a := sys.arena
    tmp := fs.TempDir(a, sys.io).Must()
    path := a.Fmt("{t}/oct_ci_g6_gates_test.log", (t: tmp)).Must()
    defer fs.Remove(sys.io, path) else {}

    t1_g6 := "cagetest | T1 | default | 7 | 0\ncagetest | T1 | ray | 7 | 0\ncagetest | T1 | ray-fallback | 7 | 0\ncagetest | T1 | lockdown | 7 | 0\n"
    full_t1 := a.Fmt("{g}{c}", (g: GoodT1Log, c: t1_g6)).Must()
    fs.WriteAll(sys.io, path, full_t1.AsBytes()).Must()
    Assert(RunGatesLog(sys, ["--log", path, "--tier", "T1", "--g6"][..]).Must())

    bad_t1 := Planted(a, full_t1, "cagetest | T1 | ray-fallback | 7 | 0", "cagetest | T1 | ray-fallback | 7 | 2")
    fs.WriteAll(sys.io, path, bad_t1.AsBytes()).Must()
    Assert(!RunGatesLog(sys, ["--log", path, "--tier", "T1", "--g6"][..]).Must())

    // CageTestArgv for T1 vs T2.
    r1 := L1Run(tier: "T1", milestone: "L6", today: "2026-11-28", root: "R", bins: "B", mk: "mk", scratch: "S", jobs: 4, suite: "")
    a1 := CageTestArgv(&r1, a).Must()
    Assert(a1.Len() == 7 && a1[0] == "B/oct_cagetest.exe" && a1[6] == "T1")

    r2 := L1Run(tier: "T2", milestone: "L6", today: "2026-11-28", root: "R", bins: "B", mk: "mk", scratch: "S", jobs: 4, suite: "")
    a2 := CageTestArgv(&r2, a).Must()
    Assert(a2.Len() == 8 && a2[6] == "T2" && a2[7] == "--all-configs")

    // ParseG6Args accepts valid flags and rejects invalid tier/unknown flags.
    g_args := ["--root", "R", "--bins", "B", "--tier", "T1"]
    g_ok := ParseG6Args(g_args[..]).Must()
    Assert(g_ok.root == "R" && g_ok.bins == "B" && g_ok.tier == "T1")
    var rejected := false
    _ = ParseG6Args(["--tier=T9"][..]) else {
        rejected = true
    }
    Assert(rejected)
}

test "oct_ci g6 end-to-end runs oct_cagetest when binaries exist in workspace root" (sys: &System) {
    a := sys.arena
    raw_root := FindTestWorkspaceRoot(sys.io).Must()
    root := fs.Absolute(a, sys.io, raw_root) else { raw_root }
    cagetest_exe := JoinPath(a, root, "oct_cagetest.exe").Must()
    chk_exe := JoinPath(a, root, "octavian_check.exe").Must()
    _ = fs.Stat(sys.io, cagetest_exe) else { return }
    _ = fs.Stat(sys.io, chk_exe) else { return }
    Assert(RunG6Command(sys, ["--root", root, "--bins", root, "--tier", "T1"][..]).Must())
}
