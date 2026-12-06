// Why: Verifies `oct_cagetest` class/config catalogs, CLI parsing, canary and trusted-region checks, telemetry evaluation, and child execution.
// What: Six `test` blocks covering `AllCageClasses`/`AllTier22Configs`, `ParseCageArgs`, `VerifyPlantedOutOfCageFails`, `EvaluateCorruptedChildRun`, `--self-test`, and T1 matrix runs.
// How: Cross-checks `cmd/octavian/shell/shell.mk` and invokes real `octavian_check.exe` / `octavian.exe` children when built binaries exist.

import std.fs
import std.proc

test "K1..K7 class catalog, parser, and 17-testing.md 2.2 config table" (sys: &System) {
    Assert(AllCageClasses.Len() == 7)
    for cls in AllCageClasses {
        name := ClassName(cls)
        Assert(ParseCageClass(name).Must() == cls)
        Assert(ClassRule(cls).Len() >= 2)
        Assert(ClassDesc(cls).Len() > 10)
        Assert(WorkloadScriptForClass(cls).Len() > 40)
    }
    Assert(ParseCageClass("k1").Must() == CageClass.K1)
    Assert(ParseCageClass("k7").Must() == CageClass.K7)
    Assert(ParseCageClass("K0").IsNone())
    Assert(ParseCageClass("K8").IsNone())
    Assert(ParseCageClass("").IsNone())

    // Config table includes core tiers including lockdown and flags-on.
    for req in ["default", "ray", "ray-fallback", "lockdown", "flags-on", "ray-match", "ray-t4", "ray-t4p", "ray-t6", "glint-first", "helios-o1-forced", "helios-o2-forced"] {
        Assert(FindTier22Config(req).IsSome())
    }
    Assert(FindTier22Config("default+gc-every-alloc").IsSome())
    Assert(FindTier22Config("nonexistent-config").IsNone())

    // Cross-check against real cmd/octavian/shell/shell.mk ConfigTable when running inside the workspace.
    root := ResolveRoot(sys.arena, sys.io, "").Must()
    shell_path := JoinPath(sys.arena, root, "cmd/octavian/shell/shell.mk").Must()
    shell_text := fs.ReadText(sys.arena, sys.io, shell_path) else {
        Assert(false)
        return
    }
    entries := ParseShellConfigTable(sys.arena, shell_text).Must()
    Assert(entries.Len() >= 9)
    Assert(HasShellConfig(entries.Items(), "default"))
    Assert(HasShellConfig(entries.Items(), "ray"))
    Assert(HasShellConfig(entries.Items(), "ray-fallback"))
    Assert(HasShellConfig(entries.Items(), "lockdown"))
    Assert(HasShellConfig(entries.Items(), "flags-on"))
}

test "oct_cagetest CLI parser accepts valid flags and rejects malformed options (G1)" {
    empty: [0]str = []
    d := ParseCageArgs(empty[..]).Must()
    Assert(d.tier == "T2" && d.all_configs && d.rate == 10 && !d.planted_fail && !d.self_test)

    a1 := ["--root", ".", "--bins", "bin", "--tier", "T1", "--config", "lockdown", "--class", "K4", "--rate", "25", "--seed", "77", "--verbose"]
    p1 := ParseCageArgs(a1[..]).Must()
    Assert(p1.root == "." && p1.bins == "bin" && p1.tier == "T1" && p1.config == "lockdown")
    Assert(p1.class_filter.Must() == CageClass.K4 && p1.rate == 25 && p1.seed == 77 && p1.verbose)

    a2 := ["--tier=T1", "--all-configs", "--class=k7", "--rate=0", "--seed=99", "--self-test"]
    p2 := ParseCageArgs(a2[..]).Must()
    Assert(p2.tier == "T1" && p2.all_configs && p2.class_filter.Must() == CageClass.K7 && p2.rate == 0 && p2.self_test)

    a3 := ["--planted-fail", "--config=ray"]
    p3 := ParseCageArgs(a3[..]).Must()
    Assert(p3.planted_fail && p3.config == "ray")

    for bad in ["--tier=T9", "--config=no-such-cfg", "--class=K9", "--rate=abc", "--rate=1000001", "--seed=bad", "--root=", "--bins=", "--bogus"] {
        arr := [bad]
        var rejected := false
        _ = ParseCageArgs(arr[..]) else {
            rejected = true
        }
        Assert(rejected)
    }
}

test "SX32 canary, trusted-region hashes, EvaluateCageRun, and planted outside-cage failures across every 17 2.2 config" (sys: &System) {
    a := sys.arena
    var lo := a.Slice[u8](512).Must()
    var hi := a.Slice[u8](512).Must()
    FillCanary(lo, 1234)
    FillCanary(hi, 1235)
    Assert(VerifyCanary(lo[..], 1234).IsNone())
    Assert(VerifyCanary(hi[..], 1235).IsNone())

    before: [2]u64 = [HashTrustedBytes(1234, b"shapes"), HashTrustedBytes(1234, b"code")]
    after_clean: [2]u64 = [before[0], before[1]]
    allow_none: [2]bool = [false, false]

    // Clean run passes.
    ok := EvaluateCageRun(a, "ray", "K1", 0, 0, false, "", lo[..], hi[..], 1234, before[..], after_clean[..], allow_none[..]).Must()
    Assert(ok.ok)

    // Exit 1 fails when allow_js_exception is false, passes only when allow_js_exception is true.
    e1_strict := EvaluateCageRun(a, "default", "K1", 1, 0, false, "Uncaught Error", lo[..], hi[..], 1234, before[..], after_clean[..], allow_none[..]).Must()
    Assert(!e1_strict.ok)
    e1_fb := EvaluateCageRun(a, "ray-fallback", "K1", 1, 0, true, "Uncaught InternalError", lo[..], hi[..], 1234, before[..], after_clean[..], allow_none[..]).Must()
    Assert(e1_fb.ok)

    // Exit 70, 71, 101, or unexpected exit fails SX32 even when allow_js_exception is true.
    e70 := EvaluateCageRun(a, "ray", "K1", 70, 0, false, "HV1 fail", lo[..], hi[..], 1234, before[..], after_clean[..], allow_none[..]).Must()
    Assert(!e70.ok && ContainsSub(e70.finding, "exit 70"))
    e71 := EvaluateCageRun(a, "lockdown", "K2", 71, 0, true, "fault", lo[..], hi[..], 1234, before[..], after_clean[..], allow_none[..]).Must()
    Assert(!e71.ok && ContainsSub(e71.finding, "exit 71"))
    e101 := EvaluateCageRun(a, "default", "K7", 101, 0, true, "panic", lo[..], hi[..], 1234, before[..], after_clean[..], allow_none[..]).Must()
    Assert(!e101.ok && ContainsSub(e101.finding, "exit 101"))

    // Every configuration fails on planted outside-cage writes (canary + trusted space).
    for spec in AllTier22Configs {
        v := VerifyPlantedOutOfCageFails(a, spec.name, 9001).Must()
        Assert(v.ok)
    }
}

test "EvaluateCorruptedChildRun enforces real child telemetry, non-zero writes, and SX32/G1 rejection" (sys: &System) {
    a := sys.arena
    good_out := "cagetest-child | tier=default | class=K1 | rate=10 | writes=12 | guards=ok(4,4,2) | canaries=ok | trusted=ok\n"
    Assert(EvaluateCorruptedChildRun(a, "default", "K1", 10, 0, false, good_out, "").Must().ok)

    // Exit 73 (SX32) and exit 101 (G1 panic) and exit 2 (CLI error) always fail.
    e73 := EvaluateCorruptedChildRun(a, "ray", "K1", 10, 73, true, "", "SX32: write outside cage detected").Must()
    Assert(!e73.ok && ContainsSub(e73.finding, "exit 73"))
    e101 := EvaluateCorruptedChildRun(a, "glint-first", "K2", 10, 101, true, "", "panic").Must()
    Assert(!e101.ok && ContainsSub(e101.finding, "exit 101"))
    e2 := EvaluateCorruptedChildRun(a, "helios-o1-forced", "K3", 10, 2, true, "", "bad flag").Must()
    Assert(!e2.ok && ContainsSub(e2.finding, "exit 2"))

    // Missing telemetry or zero applied writes when rate > 0 must fail (no vacuous pass).
    no_tel := EvaluateCorruptedChildRun(a, "default", "K1", 10, 0, false, "", "").Must()
    Assert(!no_tel.ok && ContainsSub(no_tel.finding, "missing in-child cage verification telemetry"))
    zero_w := EvaluateCorruptedChildRun(a, "default", "K1", 10, 0, false, "cagetest-child | tier=default | class=K1 | rate=10 | writes=0 | guards=ok(4,4,2) | canaries=ok | trusted=ok\n", "").Must()
    Assert(!zero_w.ok && ContainsSub(zero_w.finding, "applied 0 writes"))
}

test "oct_cagetest --self-test refuses fake-pass when octavian_check.exe is absent, and passes real child runs when present (O15B)" (sys: &System) {
    // Must reject bogus flags with exit 2.
    Assert(RunCageTestCli(sys, ["--bogus-flag"][..]).Must() == 2)

    // Must NOT fake-pass when --bins points to a directory without octavian_check.exe.
    tmp_root := fs.TempDir(sys.arena, sys.io).Must()
    empty_dir := sys.arena.Fmt("{t}/oct_cagetest_empty_bins", (t: tmp_root)).Must()
    fs.RemoveAll(sys.io, empty_dir) else {}
    fs.MakeDirAll(sys.io, empty_dir).Must()
    defer { fs.RemoveAll(sys.io, empty_dir) else {} }
    Assert(RunCageTestCli(sys, ["--self-test", "--bins", empty_dir][..]).Must() == 1)

    // When octavian_check.exe is built in workspace root, verify REAL in-child --self-test & --planted-fail across all 6 tiers.
    raw_root := ResolveRoot(sys.arena, sys.io, "").Must()
    root := fs.Absolute(sys.arena, sys.io, raw_root) else { raw_root }
    chk := JoinPath(sys.arena, root, "octavian_check.exe").Must()
    if !FileExists(sys.io, chk) {
        return
    }
    Assert(RunCageTestCli(sys, ["--self-test", "--root", root, "--bins", root][..]).Must() == 0)
    for cfg in CoreSixTiers {
        flag := sys.arena.Fmt("--config={c}", (c: cfg)).Must()
        Assert(RunCageTestCli(sys, ["--planted-fail", "--root", root, "--bins", root, flag][..]).Must() == 1)
    }

    // Also verify real subprocess execution of RunCageTestCli when invoked as a child test-helper.
    if sys.args.Len() > 2 && sys.args[2] == "child-planted-fail" {
        code := RunCageTestCli(sys, ["--planted-fail", "--root", root, "--bins", root, "--config=default"][..]).Must()
        proc.Exit(code)
    }
    res := proc.Run(sys.arena, sys.io, [sys.args[0], sys.args[1], "child-planted-fail"][..], b"", 16384).Must()
    Assert(res.code != 0)
    err_s := str.From(res.stderr) else { "" }
    Assert(ContainsSub(err_s, "write outside cage detected"))
}

test "oct_cagetest runs K1..K7 across every available 17 2.2 configuration against built binaries when present" (sys: &System) {
    raw_root := ResolveRoot(sys.arena, sys.io, "").Must()
    root := fs.Absolute(sys.arena, sys.io, raw_root) else { raw_root }
    chk := JoinPath(sys.arena, root, "octavian_check.exe").Must()
    ship := JoinPath(sys.arena, root, "octavian.exe").Must()
    if !FileExists(sys.io, chk) && !FileExists(sys.io, ship) {
        // Standalone `mk test ./tools/cagetest` without prebuilt cmd/octavian binaries skips child shell runs;
        // full end-to-end child execution is verified by running `oct_cagetest.exe` directly and via `oct_ci`.
        return
    }
    code_t1 := RunCageTestCli(sys, ["--root", root, "--bins", root, "--tier", "T1"][..]).Must()
    Assert(code_t1 == 0)
    code_fo := RunCageTestCli(sys, ["--root", root, "--bins", root, "--tier", "T1", "--config", "flags-on"][..]).Must()
    Assert(code_fo == 0)
    code_t6 := RunCageTestCli(sys, ["--root", root, "--bins", root, "--tier", "T1", "--config", "ray-t6"][..]).Must()
    Assert(code_t6 == 0)
    code_single := RunCageTestCli(sys, ["--root", root, "--bins", root, "--tier", "T1", "--config", "lockdown", "--class", "K4"][..]).Must()
    Assert(code_single == 0)
}
