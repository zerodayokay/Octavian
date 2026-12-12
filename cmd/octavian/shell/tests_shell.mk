// Why: Tests shell exit-status codes, `--version` formatting, configuration tables, checking-flag gating, and CLI option parsing.
// What: Ten `test` blocks covering `ExitStatus`, `FormatVersionLine`, `ConfigTable`, `FlagTable`, `--crash-record`/`--crash-test`, `--lockdown`, `--proposals`, `--experimental-structs`, `--spectre-index-mask`, and tier/mutex flags.
// How: Calls `ParseArgs` with `ShippingConfig()` and registered `NewCheckingConfig` instances to validate accepted flags and `UsageError` rejections.

import octavian
import version

test "shell status enum covers L0 TL2 exit codes 0, 2, and 70" {
    Assert(Layer() > 0)
    ok := ExitStatus.Ok
    usage := ExitStatus.Usage
    chk := ExitStatus.CheckFailed
    Assert(ok.Code() == 0)
    Assert(usage.Code() == 2)
    Assert(chk.Code() == 70)
}

test "shell --version prints both the engine release and its compiler stamp" (sys: &System) {
    line := FormatVersionLine(sys.arena) else {
        Assert(false)
        return
    }
    Assert(version.MkCommit.Len() == 40)
    Assert(version.MkBuild.Len() == 16)
    expected := sys.arena.Fmt(
        "octavian {v} (mk {c} build {b})\n",
        (v: octavian.Version, c: version.MkCommit, b: version.MkBuild),
    ) else {
        Assert(false)
        return
    }
    Assert(line == expected)
}

MakeFullCheckConfig(): BinConfig {
    var chk := NewCheckingConfig(BinKind.Check, 1, 0, "TEST_SENTINEL")
    _ = chk.RegisterCheckingFlag("--dispatch")
    _ = chk.RegisterCheckingFlag("--ic")
    _ = chk.RegisterCheckingFlag("--fallback-only")
    _ = chk.RegisterCheckingFlag("--loop-guard-fail")
    return chk
}

test "shell VT3 config table accepts every listed name and refuses unknown or checking-only in octavian" {
    ship := ShippingConfig()
    chk := MakeFullCheckConfig()

    // Every name in ConfigTable is accepted by octavian_check.
    for entry in ConfigTable {
        Assert(IsKnownConfig(entry.name, chk.allow_checking_flags))
        if entry.checking_only {
            Assert(!IsKnownConfig(entry.name, ship.allow_checking_flags))
        } else {
            Assert(IsKnownConfig(entry.name, ship.allow_checking_flags))
        }
    }
    // Parameterized loop-guard-fail-<k> config.
    Assert(IsKnownConfig("loop-guard-fail-0", chk.allow_checking_flags))
    Assert(IsKnownConfig("loop-guard-fail-4294967295", chk.allow_checking_flags))
    Assert(!IsKnownConfig("loop-guard-fail-0", ship.allow_checking_flags))
    Assert(!IsKnownConfig("loop-guard-fail-", chk.allow_checking_flags))
    Assert(!IsKnownConfig("loop-guard-fail-abc", chk.allow_checking_flags))
    Assert(!IsKnownConfig("loop-guard-fail-4294967296", chk.allow_checking_flags))
    Assert(!IsKnownConfig("loop-guard-fail--1", chk.allow_checking_flags))

    // Unknown config name is rejected in both.
    Assert(!IsKnownConfig("nonexistent-config", ship.allow_checking_flags))
    Assert(!IsKnownConfig("nonexistent-config", chk.allow_checking_flags))

    bad_cfg := ["--config=nonexistent-config"]
    var rejected := false
    _ = ParseArgs(bad_cfg[0..1], &chk) else {
        rejected = true
        return
    }
    Assert(rejected)
}

test "shell refuses checking-bin options in octavian and accepts valid values in octavian_check" {
    ship := ShippingConfig()
    chk := MakeFullCheckConfig()

    // Unregistered checking bin refuses checking flags until explicitly registered by the bin root.
    unreg := NewCheckingConfig(BinKind.Check, 1, 0, "TEST_SENTINEL")
    Assert(!unreg.HasCheckingFlag("--dispatch"))
    Assert(!unreg.HasCheckingFlag("--ic"))
    Assert(!unreg.HasCheckingFlag("--fallback-only"))
    Assert(!unreg.HasCheckingFlag("--loop-guard-fail"))
    unreg_argv := ["--fallback-only"]
    var unreg_refused := false
    _ = ParseArgs(unreg_argv[0..1], &unreg) else {
        unreg_refused = true
    }
    Assert(unreg_refused)

    // RegisterCheckingFlag rejects unknown flag names.
    var tmp_chk := NewCheckingConfig(BinKind.Check, 1, 0, "TEST_SENTINEL")
    Assert(!tmp_chk.RegisterCheckingFlag("--not-a-flag"))
    Assert(tmp_chk.RegisterCheckingFlag("--fallback-only"))
    Assert(tmp_chk.HasCheckingFlag("--fallback-only"))
    Assert(!tmp_chk.HasCheckingFlag("--dispatch"))

    // Shipping octavian refuses every checking-bin option.
    ship_cases := [
        "--dispatch=match",
        "--dispatch=t4",
        "--dispatch=t4p",
        "--dispatch=t6",
        "--ic=interpret",
        "--fallback-only",
        "--loop-guard-fail=3",
    ]
    for flag in ship_cases {
        argv := [flag]
        var refused := false
        _ = ParseArgs(argv[0..1], &ship) else {
            refused = true
            continue
        }
        Assert(refused)
    }

    // Checking bin accepts every dispatch mode individually.
    d_match := ["--dispatch=match"]
    pm := ParseArgs(d_match[0..1], &chk) else {
        Assert(false)
        return
    }
    Assert(
        match pm.dispatch {
            .Match { true }
            _ { false }
        },
    )

    d_t4 := ["--dispatch=t4"]
    pt4 := ParseArgs(d_t4[0..1], &chk) else {
        Assert(false)
        return
    }
    Assert(
        match pt4.dispatch {
            .T4 { true }
            _ { false }
        },
    )

    d_t6 := ["--dispatch=t6"]
    pt6 := ParseArgs(d_t6[0..1], &chk) else {
        Assert(false)
        return
    }
    Assert(
        match pt6.dispatch {
            .T6 { true }
            _ { false }
        },
    )

    // Checking bin accepts combined valid values including u32 boundary.
    valid_argv := ["--dispatch=t4p", "--ic=interpret", "--fallback-only", "--loop-guard-fail=4294967295"]
    parsed := ParseArgs(valid_argv[0..4], &chk) else {
        Assert(false)
        return
    }
    is_t4p := match parsed.dispatch {
        .T4p { true }
        _ { false }
    }
    Assert(is_t4p)
    Assert(parsed.ic_interpret)
    Assert(parsed.fallback_only)
    Assert(parsed.has_loop_guard_fail)
    Assert(parsed.loop_guard_fail == 4294967295)

    // Checking bin refuses unknown values, overflows, negatives, and bad flag combos.
    bad_cases := [
        "--dispatch=bogus",
        "--dispatch=",
        "--dispatch",
        "--ic=jit",
        "--ic=",
        "--ic",
        "--loop-guard-fail=",
        "--loop-guard-fail=abc",
        "--loop-guard-fail=-1",
        "--loop-guard-fail=+1",
        "--loop-guard-fail=4294967296",
        "--loop-guard-fail=99999999999999999999",
        "--unknown-flag",
    ]
    for bad in bad_cases {
        argv := [bad]
        var refused := false
        _ = ParseArgs(argv[0..1], &chk) else {
            refused = true
            continue
        }
        Assert(refused)
    }

    // --version combined with an invalid flag must fail with UsageError.
    ver_bad := ["--version", "--unknown"]
    var ver_bad_refused := false
    _ = ParseArgs(ver_bad[0..2], &ship) else {
        ver_bad_refused = true
    }
    Assert(ver_bad_refused)
}

test "shell --crash-record and checking-only --crash-test flag parsing" {
    ship := ShippingConfig()
    var chk_no_ct := MakeFullCheckConfig()
    var chk_with_ct := MakeFullCheckConfig()
    Assert(chk_with_ct.RegisterCheckingFlag("--crash-test"))

    // --crash-record=<file> and --crash-record <file> work in both shipping and checking bins.
    cr1 := ["--crash-record=out.bin"]
    p1 := ParseArgs(cr1[0..1], &ship) else {
        Assert(false)
        return
    }
    Assert(p1.crash_record == "out.bin")

    cr2 := ["--crash-record", "dir/rec.bin"]
    p2 := ParseArgs(cr2[0..2], &chk_no_ct) else {
        Assert(false)
        return
    }
    Assert(p2.crash_record == "dir/rec.bin")

    // Empty or missing --crash-record path fails with UsageError.
    var bad_cr1 := false
    _ = ParseArgs(["--crash-record="][..], &ship) else { bad_cr1 = true }
    Assert(bad_cr1)
    var bad_cr2 := false
    _ = ParseArgs(["--crash-record"][..], &ship) else { bad_cr2 = true }
    Assert(bad_cr2)
    var bad_cr3 := false
    _ = ParseArgs(["--crash-record", ""][..], &ship) else { bad_cr3 = true }
    Assert(bad_cr3)

    // --crash-test is rejected in shipping octavian and unregistered checking bins (e.g. octavian_fuzz).
    var rej_ship := false
    _ = ParseArgs(["--crash-test=panic"][..], &ship) else { rej_ship = true }
    Assert(rej_ship)
    var rej_fuzz := false
    _ = ParseArgs(["--crash-test=exit70"][..], &chk_no_ct) else { rej_fuzz = true }
    Assert(rej_fuzz)

    // --crash-test=panic and --crash-test=exit70 accepted when registered (octavian_check).
    ct_p_argv := ["--crash-test=panic"]
    ct_p := ParseArgs(ct_p_argv[..], &chk_with_ct) else {
        Assert(false)
        return
    }
    is_ct_p := match ct_p.crash_test {
        .Panic { true }
        _ { false }
    }
    Assert(is_ct_p)

    ct_e_argv := ["--crash-test=exit70"]
    ct_e := ParseArgs(ct_e_argv[..], &chk_with_ct) else {
        Assert(false)
        return
    }
    is_ct_e := match ct_e.crash_test {
        .Exit70 { true }
        _ { false }
    }
    Assert(is_ct_e)

    // Invalid --crash-test values are refused.
    for bad_ct in ["--crash-test=", "--crash-test=other", "--crash-test"] {
        var refused := false
        _ = ParseArgs([bad_ct][..], &chk_with_ct) else { refused = true }
        Assert(refused)
    }
}

test "L8-29 VT3: FlagTable and ConfigTable include --lockdown and lockdown for every bin" {
    ship := ShippingConfig()
    chk := MakeFullCheckConfig()

    var has_flag := false
    for f in FlagTable {
        if f.name == "--lockdown" {
            Assert(!f.checking_only)
            has_flag = true
        }
    }
    Assert(has_flag)

    var has_cfg := false
    for c in ConfigTable {
        if c.name == "lockdown" {
            Assert(!c.checking_only)
            has_cfg = true
        }
    }
    Assert(has_cfg)

    Assert(IsKnownConfig("lockdown", ship.allow_checking_flags))
    Assert(IsKnownConfig("lockdown", chk.allow_checking_flags))

    a_flag := ["--lockdown", "a.js"]
    p_flag := ParseArgs(a_flag[..], &ship) else {
        Assert(false)
        return
    }
    Assert(p_flag.run.lockdown && p_flag.config_name == "" && p_flag.run.script == "a.js")

    a_cfg := ["--config=lockdown", "a.js"]
    p_cfg := ParseArgs(a_cfg[..], &ship) else {
        Assert(false)
        return
    }
    Assert(!p_cfg.run.lockdown && p_cfg.config_name == "lockdown" && p_cfg.run.script == "a.js")

    // Unknown --lockdown=<val> must be refused with UsageError.
    var bad_ld := false
    _ = ParseArgs(["--lockdown=true"][..], &ship) else { bad_ld = true }
    Assert(bad_ld)
}

test "L8-30 VT3: FlagTable and ConfigTable include --proposals and flags-on for every bin" {
    ship := ShippingConfig()
    chk := MakeFullCheckConfig()

    var has_flag := false
    for f in FlagTable {
        if f.name == "--proposals" {
            Assert(!f.checking_only)
            has_flag = true
        }
    }
    Assert(has_flag)

    var has_cfg := false
    for c in ConfigTable {
        if c.name == "flags-on" {
            Assert(!c.checking_only)
            has_cfg = true
        }
    }
    Assert(has_cfg)

    Assert(IsKnownConfig("flags-on", ship.allow_checking_flags))
    Assert(IsKnownConfig("flags-on", chk.allow_checking_flags))

    a_prop := ["--proposals=ShadowRealm,decorators", "a.js"]
    p_prop := ParseArgs(a_prop[..], &ship) else {
        Assert(false)
        return
    }
    Assert(p_prop.run.proposals == "ShadowRealm,decorators" && p_prop.run.script == "a.js")

    a_cfg := ["--config=flags-on", "a.js"]
    p_cfg := ParseArgs(a_cfg[..], &ship) else {
        Assert(false)
        return
    }
    Assert(p_cfg.config_name == "flags-on" && EffectiveProposals(&p_cfg) == AllFlagProposals)

    for bad in ["--proposals", "--proposals=", "--proposals=no-such-feature", "--proposals=ShadowRealm,"] {
        var refused := false
        _ = ParseArgs([bad, "a.js"][..], &ship) else { refused = true }
        Assert(refused)
    }
}

test "L6-27 VT3: FlagTable includes --experimental-structs for every bin" {
    ship := ShippingConfig()
    chk := MakeFullCheckConfig()

    var has_flag := false
    for f in FlagTable {
        if f.name == "--experimental-structs" {
            Assert(!f.checking_only)
            has_flag = true
        }
    }
    Assert(has_flag)

    a_off := ["a.js"]
    p_off := ParseArgs(a_off[..], &ship) else {
        Assert(false)
        return
    }
    Assert(!p_off.run.experimental_structs && p_off.run.script == "a.js")

    for cfg in [ship, chk] {
        a_on := ["--experimental-structs", "a.js"]
        p_on := ParseArgs(a_on[..], &cfg) else {
            Assert(false)
            return
        }
        Assert(p_on.run.experimental_structs && p_on.run.script == "a.js")
    }

    for bad in ["--experimental-structs=true", "--experimental-structs=1", "--experimental-structs="] {
        var refused := false
        _ = ParseArgs([bad, "a.js"][..], &ship) else { refused = true }
        Assert(refused)
    }
}

test "L8-06 VT3: FlagTable includes --spectre-index-mask for every bin" {
    ship := ShippingConfig()
    chk := MakeFullCheckConfig()

    var has_flag := false
    for f in FlagTable {
        if f.name == "--spectre-index-mask" {
            Assert(!f.checking_only)
            has_flag = true
        }
    }
    Assert(has_flag)
    Assert(!NoRunArgs.spectre_index_mask)

    a_off := ["a.js"]
    p_off := ParseArgs(a_off[..], &ship) else {
        Assert(false)
        return
    }
    Assert(!p_off.run.spectre_index_mask && p_off.run.script == "a.js")

    for cfg in [ship, chk] {
        a_on := ["--spectre-index-mask", "a.js"]
        p_on := ParseArgs(a_on[..], &cfg) else {
            Assert(false)
            return
        }
        Assert(p_on.run.spectre_index_mask && p_on.run.script == "a.js")
    }

    for bad in ["--spectre-index-mask=true", "--spectre-index-mask=1", "--spectre-index-mask="] {
        var refused := false
        _ = ParseArgs([bad, "a.js"][..], &ship) else { refused = true }
        Assert(refused)
    }
}

test "O16 CLI flags: --mutex-policy, --deadline, --tiers, --dump=tier-stats, -- separator, and tier configs" {
    ship := ShippingConfig()

    // --mutex-policy=barging|fifo
    a_fifo := ["--mutex-policy=fifo", "a.js"]
    p_fifo := ParseArgs(a_fifo[..], &ship).Must()
    Assert(p_fifo.run.mutex_policy == octavian.MutexPolicy.Fifo)
    a_barg := ["--mutex-policy=barging", "a.js"]
    p_barg := ParseArgs(a_barg[..], &ship).Must()
    Assert(p_barg.run.mutex_policy == octavian.MutexPolicy.Barging)
    for bad_mp in ["--mutex-policy", "--mutex-policy=", "--mutex-policy=spin"] {
        var refused := false
        bad_arr := [bad_mp, "a.js"]
        _ = ParseArgs(bad_arr[..], &ship) else { refused = true }
        Assert(refused)
    }

    // --deadline=<ms> and EffectiveTimeoutMs
    a_dl := ["--deadline=250", "a.js"]
    p_dl := ParseArgs(a_dl[..], &ship).Must()
    Assert(p_dl.run.deadline_ms == 250 && EffectiveTimeoutMs(&p_dl.run) == 250)
    a_both := ["--timeout=500", "--deadline=120", "a.js"]
    p_both := ParseArgs(a_both[..], &ship).Must()
    Assert(EffectiveTimeoutMs(&p_both.run) == 120)
    for bad_dl in ["--deadline", "--deadline=", "--deadline=-1", "--deadline=abc"] {
        var refused := false
        bad_arr := [bad_dl, "a.js"]
        _ = ParseArgs(bad_arr[..], &ship) else { refused = true }
        Assert(refused)
    }

    // --tiers and --config tier modes
    Assert(EffectiveTierMode("ray", "") == octavian.TierMode.RayOnly)
    Assert(EffectiveTierMode("", "ray") == octavian.TierMode.RayOnly)
    Assert(EffectiveTierMode("", "ray,glint") == octavian.TierMode.GlintFirst)
    Assert(EffectiveTierMode("glint-first", "") == octavian.TierMode.GlintFirst)
    Assert(EffectiveTierMode("helios-o1-forced", "") == octavian.TierMode.HeliosO1Forced)
    Assert(EffectiveTierMode("helios-o2-forced", "") == octavian.TierMode.HeliosO2Forced)
    Assert(EffectiveTierMode("", "helios-o2") == octavian.TierMode.HeliosO2Forced)
    Assert(EffectiveTierMode("default", "") == octavian.TierMode.Default)

    // --dump=tier-stats
    a_ts := ["--dump=tier-stats", "a.js"]
    p_ts := ParseArgs(a_ts[..], &ship).Must()
    Assert(p_ts.run.dump_tier_stats && !p_ts.run.dump_bytecode)

    // `--` separator for both file scripts and `-e`
    a_dash := ["--", "-dash.js", "--foo", "bar"]
    p_dash := ParseArgs(a_dash[..], &ship).Must()
    Assert(p_dash.run.script == "-dash.js" && p_dash.run.script_args.Len() == 2 && p_dash.run.script_args[0] == "--foo" && p_dash.run.script_args[1] == "bar")
    a_ev := ["-e", "1+1", "--", "alpha", "--beta"]
    p_ev := ParseArgs(a_ev[..], &ship).Must()
    Assert(p_ev.run.has_eval && p_ev.run.script.Len() == 0 && p_ev.run.script_args.Len() == 2 && p_ev.run.script_args[0] == "alpha" && p_ev.run.script_args[1] == "--beta")
    var bad_dash := false
    a_empty_dash := ["--"]
    _ = ParseArgs(a_empty_dash[..], &ship) else { bad_dash = true }
    Assert(bad_dash)
}
