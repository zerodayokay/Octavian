// Why: Verifies `octavian_check` configuration registration, `--count`/`--dump=cases` splitting, crash-record writing, `--stress` parsing, and extended `--corrupt`/tier dispatch.
// What: Five `test` blocks covering `CheckConfig`, `SplitCountArgs`, `--crash-record` + `--crash-test`, `--stress` combinations, and `ParseCheckExtArgs`/`RunCheckExt`.
// How: Invokes `shell.ExecuteWithArgs` and `RunCheckExt` directly while ensuring script arguments after the script path pass through unmodified.

import octavian
import oct_checking.stress
import shell
import std.fs
import std.proc

test "octavian_check bin config installs coarse checking hooks, sentinel, and registers all 5 checking flags" {
    Assert(Layer() > 0)
    cfg := CheckConfig()
    Assert(cfg.allow_checking_flags)
    Assert(cfg.HasCheckingFlag("--dispatch"))
    Assert(cfg.HasCheckingFlag("--ic"))
    Assert(cfg.HasCheckingFlag("--fallback-only"))
    Assert(cfg.HasCheckingFlag("--loop-guard-fail"))
    Assert(cfg.HasCheckingFlag("--crash-test"))
    Assert(cfg.checks_slot == stress.CoarseChecksSlot)
    Assert(cfg.check_sentinel == stress.CoarseCheckSentinel)
    // The root links the fallback-only arms and the dispatch shapes.
    Assert(cfg.fallback_loop.IsSome() && cfg.shape_loop.IsSome())
}

test "octavian_check splits --count and --dump=cases from the flags before the script, not from its arguments (18 1.1, 1.2)" (sys: &System) {
    args := ["--seed=5", "--count", "--dump=cases", "a.js", "--count", "x"]
    plain_args := ["--dump=bytecode", "a.js"]
    // A sub-arena dies before the argument arrays, which it borrows.
    var sc := sys.arena.Sub().Must()
    defer sc.Free()
    c := SplitCountArgs(&sc, args[..]).Must()
    Assert(c.count && c.dump_cases)
    // The script's own arguments, `--count` among them, pass through.
    Assert(c.rest.Len() == 4 && c.rest[0] == "--seed=5" && c.rest[1] == "a.js" && c.rest[2] == "--count" && c.rest[3] == "x")
    plain := SplitCountArgs(&sc, plain_args[..]).Must()
    Assert(!plain.count && !plain.dump_cases && plain.rest.Len() == 2)
}

StrContains(hay: str, needle: str): bool {
    hb := hay.AsBytes()
    nb := needle.AsBytes()
    if nb.Len() == 0 {
        return true
    }
    if nb.Len() > hb.Len() {
        return false
    }
    var i := 0
    for i + nb.Len() <= hb.Len() {
        var ok := true
        for j in 0..nb.Len() {
            if hb[i + j] != nb[j] {
                ok = false
                break
            }
        }
        if ok {
            return true
        }
        i += 1
    }
    return false
}

RunCrashChildIfRequested(sys: &System): bool {
    if sys.args.Len() <= 2 {
        return false
    }
    mode := sys.args[2]
    if mode == "panic" && sys.args.Len() > 3 {
        flag := sys.arena.Fmt("--crash-record={p}", (p: sys.args[3])) else {
            proc.Exit(2)
            return true
        }
        shell.RunMainWithArgs(sys, CheckConfig(), [flag, "--crash-test=panic"][..])
        return true
    }
    if mode == "exit70" && sys.args.Len() > 3 {
        flag := sys.arena.Fmt("--crash-record={p}", (p: sys.args[3])) else {
            proc.Exit(2)
            return true
        }
        shell.RunMainWithArgs(sys, CheckConfig(), [flag, "--crash-test=exit70"][..])
        return true
    }
    if mode == "no-record-panic" {
        shell.RunMainWithArgs(sys, CheckConfig(), ["--crash-test=panic"][..])
        return true
    }
    if mode == "ship-reject" {
        shell.RunMainWithArgs(sys, shell.ShippingConfig(), ["--crash-test=panic"][..])
        return true
    }
    return false
}

test "octavian_check --crash-record and --crash-test=panic|exit70 write v1 record and exit 101|70" (sys: &System) {
    if RunCrashChildIfRequested(sys) {
        return
    }

    // 1. --crash-record=<tmp> --crash-test=panic -> exit 101, parent reads v1 Panic header.
    (file: f1, path: path1) := fs.CreateTemp(sys.arena, sys.io, "", "oct_chk_panic_") else {
        Assert(false)
        return
    }
    f1.Close(sys.io) else {
        f1.Abandon()
        Assert(false)
        return
    }
    defer fs.Remove(sys.io, path1) else {}

    res1 := proc.Run(sys.arena, sys.io, [sys.args[0], sys.args[1], "panic", path1][..], b"", 65536) else {
        Assert(false)
        return
    }
    Assert(res1.code == 101)

    raw1 := fs.ReadBytes(sys.arena, sys.io, path1) else {
        Assert(false)
        return
    }
    Assert(raw1.Len() == Trunc[int](octavian.CrashRecordTotalBytes))
    hdr1 := octavian.ReadCrashRecord(sys.arena, raw1) else {
        Assert(false)
        return
    }
    Assert(hdr1.valid && hdr1.version == 1)
    is_panic := match hdr1.kind {
        .Panic { true }
        _ { false }
    }
    Assert(is_panic)
    Assert(hdr1.line > 0 && hdr1.column > 0 && hdr1.timestamp_ns > 0)
    Assert(StrContains(hdr1.file, "shell.mk"))
    Assert(StrContains(hdr1.message, "intentional crash-test panic"))

    // 2. --crash-record=<tmp> --crash-test=exit70 -> exit 70, parent reads v1 Exit70 header.
    (file: f2, path: path2) := fs.CreateTemp(sys.arena, sys.io, "", "oct_chk_e70_") else {
        Assert(false)
        return
    }
    f2.Close(sys.io) else {
        f2.Abandon()
        Assert(false)
        return
    }
    defer fs.Remove(sys.io, path2) else {}

    res2 := proc.Run(sys.arena, sys.io, [sys.args[0], sys.args[1], "exit70", path2][..], b"", 65536) else {
        Assert(false)
        return
    }
    Assert(res2.code == 70)

    raw2 := fs.ReadBytes(sys.arena, sys.io, path2) else {
        Assert(false)
        return
    }
    Assert(raw2.Len() == Trunc[int](octavian.CrashRecordTotalBytes))
    hdr2 := octavian.ReadCrashRecord(sys.arena, raw2) else {
        Assert(false)
        return
    }
    Assert(hdr2.valid && hdr2.version == 1 && hdr2.panic_code == 70 && hdr2.timestamp_ns > 0)
    is_e70 := match hdr2.kind {
        .Exit70 { true }
        _ { false }
    }
    Assert(is_e70)
    Assert(StrContains(hdr2.message, "intentional crash-test exit70"))

    // 3. Without --crash-record, no mapping is opened (CloseCrashRecord returns false),
    //    and --crash-test=panic still exits 101 cleanly without crashing WriteCrashReport.
    st_norec := shell.ExecuteWithArgs(sys, CheckConfig(), ["--crash-test=exit70"][..])
    Assert(st_norec.Code() == 70)
    Assert(!octavian.CloseCrashRecord())

    res3 := proc.Run(sys.arena, sys.io, [sys.args[0], sys.args[1], "no-record-panic"][..], b"", 65536) else {
        Assert(false)
        return
    }
    Assert(res3.code == 101)

    // 4. Shipping octavian config rejects --crash-test with exit code 2 (Usage).
    res4 := proc.Run(sys.arena, sys.io, [sys.args[0], sys.args[1], "ship-reject"][..], b"", 65536) else {
        Assert(false)
        return
    }
    Assert(res4.code == 2)
}

test "VT3: every --stress name of the table sets its bit, alone and as <configuration>+<mode>; an unknown one is a usage error" (sys: &System) {
    cfg := CheckConfig()
    Assert(cfg.HasCheckingFlag("--stress") && cfg.stress_of.IsSome())
    var sc := sys.arena.Sub().Must()
    defer sc.Free()
    for row in stress.StressBits {
        flag := sc.Fmt("--stress={n}", (n: row.name)).Must()
        by_flag: [1]str = [flag]
        p := shell.ParseArgs(by_flag[..], &cfg) else {
            Assert(false)
            return
        }
        Assert(p.stress == row.bit && p.config_name == "")
        name := sc.Fmt("--config=ray+{n}", (n: row.name)).Must()
        by_name: [1]str = [name]
        q := shell.ParseArgs(by_name[..], &cfg) else {
            Assert(false)
            return
        }
        Assert(q.stress == row.bit && q.config_name == "ray")
    }
    // Two modes at once, as 7.3's fixed pairs run them; with no --stress the word is 0.
    pair: [2]str = ["--config=default+gc-every-alloc+tiny-reserve", "--stress=shapes"]
    both := shell.ParseArgs(pair[..], &cfg) else {
        Assert(false)
        return
    }
    tiny := stress.StressOf("tiny-reserve") else { 0 }
    shapes := stress.StressOf("shapes") else { 0 }
    Assert(tiny != 0 && shapes != 0 && both.stress == (stress.StressGcEveryAlloc | tiny | shapes))
    none_given: [1]str = ["--config=ray"]
    plain := shell.ParseArgs(none_given[..], &cfg) else {
        Assert(false)
        return
    }
    Assert(plain.stress == 0)
    // Unknown names, an empty mode and an unknown base configuration exit with the usage status (2).
    for bad in ["--stress=no-such-mode", "--stress=", "--config=ray+no-such-mode", "--config=ray+", "--config=nope+shapes"] {
        argv: [1]str = [bad]
        Assert(shell.ExecuteWithArgs(sys, cfg, argv[..]) == shell.ExitStatus.Usage)
    }
    // The shipping bin links no stress table: every mode name is unknown there.
    ship := shell.ShippingConfig()
    for bad in ["--stress=shapes", "--config=ray+shapes"] {
        argv: [1]str = [bad]
        Assert(shell.ExecuteWithArgs(sys, ship, argv[..]) == shell.ExitStatus.Usage)
    }
}

test "O15B octavian_check parses --corrupt, --planted-cage-fail, and 6-tier configs and executes --count cleanly" (sys: &System) {
    cfg := CheckConfig()

    // Non-extended flags return none so normal shell handles them.
    plain := ["--config=ray", "-e", "1+2"]
    Assert(ParseCheckExtArgs(plain[..]).Must().IsNone())

    // --corrupt=K1,10 and live JIT tier configs parse cleanly.
    c1 := ["--config=glint-first", "--corrupt=K1,10", "--seed=42", "-e", "1+2"]
    e1 := ParseCheckExtArgs(c1[..]).Must().Must()
    Assert(e1.has_corrupt && e1.corrupt_spec == "K1,10" && e1.seed.Must() == 42)

    c2 := ["--config=helios-o2-forced", "--planted-cage-fail=upper-canary", "-e", "1+2"]
    e2 := ParseCheckExtArgs(c2[..]).Must().Must()
    Assert(RunCheckExt(sys, &cfg, &e2) == 73)

    // --count and --dump=cases run end-to-end with exit 0.
    cnt_args := ["--count", "--dump=cases", "-e", "var x = 0; for (var i = 0; i < 5; i++) x += i; x;"]
    var sc := sys.arena.Sub().Must()
    defer sc.Free()
    sp := SplitCountArgs(&sc, cnt_args[..]).Must()
    Assert(sp.count && sp.dump_cases)
    Assert(RunCountingFromArgs(sys, &cfg, &sp) == 0)
}
