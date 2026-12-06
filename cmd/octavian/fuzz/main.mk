// Why: Entry point and configuration builder for `octavian_fuzz`, multiplexing persistent fuzz targets, Fuzzilli REPRL modes, and checking shell execution.
// What: `Layer`, `FuzzConfig`, and `Main`.
// How: Dispatches `--fuzz-target=<name>` to `RunFuzzTarget`, `--reprl` / `--reprl-stdio` to `RunReprlMode`, and all other invocations to `shell.RunMainWithArgs` with coverage and checking hooks installed.

import hook
import oct_checking.cov
import oct_checking.octtest
import oct_checking.stress
import oct_checking.targets
import reprl
import shell
import std.proc

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + hook.Layer() + cov.Layer() + octtest.Layer() + stress.Layer() + targets.Layer() + reprl.Layer() + shell.Layer()
}

/// Builds the `octavian_fuzz` BinConfig with coarse checking hooks, coverage slot,
/// and registers the four checking-bin run-time flags with `shell`.
export FuzzConfig(): shell.BinConfig {
    hooks := stress.DefaultCheckingHooks()
    var cfg := shell.NewCheckingConfig(shell.BinKind.Fuzz, hooks.checks_slot, 1, hooks.sentinel)
    _ = cfg.RegisterCheckingFlag("--dispatch")
    _ = cfg.RegisterCheckingFlag("--ic")
    _ = cfg.RegisterCheckingFlag("--fallback-only")
    _ = cfg.RegisterCheckingFlag("--loop-guard-fail")
    return cfg
}

/// Entry point for the `octavian_fuzz` fuzzing binary.
export Main(sys: &System) {
    // Persistent child mode for the guided fuzz driver: `--fuzz-target=<name>` serves one target, never the shell.
    if name := FuzzTargetArg(sys.args[1..]) {
        proc.Exit(RunFuzzTarget(sys, name))
    }
    // Fuzzilli REPRL modes: `--reprl` (Linux POSIX fd 100..103) and `--reprl-stdio` (cross-platform).
    if HasFlag(sys.args[1..], "--reprl") {
        proc.Exit(RunReprlMode(sys, true))
    }
    if HasFlag(sys.args[1..], "--reprl-stdio") {
        proc.Exit(RunReprlMode(sys, false))
    }
    _ = hook.Layer() + cov.Layer() + octtest.Layer() + targets.Layer() + reprl.Layer()
    shell.RunMain(sys, FuzzConfig())
}
