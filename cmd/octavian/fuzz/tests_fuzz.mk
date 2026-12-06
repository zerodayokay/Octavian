// Why: Verifies `octavian_fuzz` target resolution, CDP fuzz target smoke execution, and `FuzzConfig` checking-flag registration.
// What: Three `test` blocks covering `testing.Fuzz(FuzzCdpJsonRpc)`, all registered fuzz target names plus `RunLiveCdpSmoke`, and `FuzzConfig` checking flags.
// How: Resolves targets across `oct_checking.targets`, `oct_checking.fuzzio`, and `cdp`, and verifies `--crash-test` remains rejected in `FuzzConfig`.

import oct_checking.stress
import shell
import std.testing

test "cdp" {
    testing.Fuzz(FuzzCdpJsonRpc)
}

test "octavian_fuzz resolves all 25+ targets including cdp, heap_image, reprl_wire, and executes live CDP smoke" (sys: &System) {
    for name in [
        "boxing", "coll", "charCodeAt", "numconv", "share", "deserialize",
        "sweeper", "json", "dateparse", "atomics", "ic", "lumen_image",
        "rules", "exitdesc", "fold",
        "heap_image", "cdp", "prism_lex", "lumen_decode", "temporal",
        "unicode_case", "reprl_wire", "uri_base64", "ts_tokens", "ray_bytecode",
        "parse", "bytecode", "spectrum", "magic",
    ] {
        Assert(ResolveFuzzTarget(name).IsSome())
    }
    Assert(ResolveFuzzTarget("no-such-target").IsNone())

    msgs := [
        "{\"id\":1,\"method\":\"Runtime.enable\"}",
        "{\"id\":2,\"method\":\"Runtime.evaluate\",\"params\":{\"expression\":\"1 + 41\"}}",
        "{\"id\":3,\"method\":\"Debugger.enable\"}",
        "{bad json",
    ]
    Assert(RunLiveCdpSmoke(sys, msgs[..]) >= 3)
}

test "octavian_fuzz bin config installs coarse checking hooks, coverage, sentinel, and registers all 4 checking flags" (sys: &System) {
    Assert(Layer() > 0)
    cfg := FuzzConfig()
    Assert(cfg.allow_checking_flags)
    Assert(cfg.HasCheckingFlag("--dispatch"))
    Assert(cfg.HasCheckingFlag("--ic"))
    Assert(cfg.HasCheckingFlag("--fallback-only"))
    Assert(cfg.HasCheckingFlag("--loop-guard-fail"))
    Assert(!cfg.HasCheckingFlag("--crash-test"))
    Assert(cfg.checks_slot == stress.CoarseChecksSlot)
    Assert(cfg.coverage_slot == 1)
    Assert(cfg.check_sentinel == stress.CoarseCheckSentinel)

    st_panic := shell.ExecuteWithArgs(sys, cfg, ["--crash-test=panic"][..])
    Assert(st_panic.Code() == 2)
    st_exit70 := shell.ExecuteWithArgs(sys, cfg, ["--crash-test=exit70"][..])
    Assert(st_exit70.Code() == 2)
}
