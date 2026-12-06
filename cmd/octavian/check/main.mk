// Why: Entry point and configuration builder for `octavian_check`, enabling checking flags, dispatch-shape testing, heap verification, and `--count`/`--dump=cases` modes.
// What: `Layer`, `CheckConfig`, `CountArgs`, `SplitCountArgs`, and `Main`.
// How: Installs coarse checking hooks from `oct_checking.stress`, registers checking-only CLI flags on `shell.BinConfig`, handles extended corrupt/tier flags via `RunCheckExt`, and executes counting or standard shell runs.

import hook
import oct_checking.corrupt
import oct_checking.count
import oct_checking.dispatch
import oct_checking.icinterp
import oct_checking.octtest
import oct_checking.stress
import shell
import std.fs
import std.proc

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + hook.Layer() + corrupt.Layer() + count.Layer() + dispatch.Layer() + icinterp.Layer() + octtest.Layer() + stress.Layer() + shell.Layer()
}

/// Builds the `octavian_check` BinConfig with coarse checking hooks from `oct_checking.stress`
/// and registers the checking-bin run-time flags with `shell`, `--stress` among them.
export CheckConfig(): shell.BinConfig {
    hooks := stress.DefaultCheckingHooks()
    var cfg := shell.NewCheckingConfig(shell.BinKind.Check, hooks.checks_slot, 0, hooks.sentinel)
    _ = cfg.RegisterCheckingFlag("--dispatch")
    _ = cfg.RegisterCheckingFlag("--ic")
    _ = cfg.RegisterCheckingFlag("--fallback-only")
    _ = cfg.RegisterCheckingFlag("--loop-guard-fail")
    _ = cfg.RegisterCheckingFlag("--crash-test")
    // `--stress=<mode>` and `<configuration>+<mode>` take the names of oct_checking.stress's table.
    _ = cfg.RegisterCheckingFlag("--stress")
    cfg.stress_of = some(stress.StressOf)
    // Every octavian_check run verifies the heap after each collection (`verify-heap`), rides in the checks slot's
    // record with the run's other stress bits, and may print its collection count (`--gc-count`).
    cfg.check_stress = hooks.stress_mask
    _ = cfg.RegisterCheckingFlag("--gc-count")
    // `--fallback-only` and `ray-fallback` run Ray with the fallback-only arms.
    cfg.fallback_loop = some(dispatch.RunFrameFallbackOnly)
    // `--dispatch=match|t4|t4p|t6` and `ray-<shape>` run Ray in that shape.
    cfg.shape_loop = some(dispatch.ShapeLoop)
    return cfg
}

/// The counting build's flags, split from the rest of the command line parsed by the shell.
export struct CountArgs {
    /// `--count`: run on the counting Ray table and print the counts (16 section 6).
    export count: bool
    /// `--dump=cases`: print the Spectrum cases the run took.
    export dump_cases: bool
    /// Every other argument, in order.
    export rest: List[str]
}

/// Splits `--count` and `--dump=cases` from the flags of `args`, those before the script: the script's own
/// arguments, after it, pass through untouched, as the shell reads them. Allocates the rest in a.
export SplitCountArgs(a: &Arena, args: []str into a): OutOfMemory!CountArgs from a, args {
    var c := CountArgs(count: false, dump_cases: false, rest: List[str].New(a))
    var in_flags := true
    for arg in args {
        // The shell's first argument not starting with `-` is the script (shell.mk ParseArgs).
        if in_flags && !arg.StartsWith("-") {
            in_flags = false
        }
        if in_flags && arg == "--count" {
            c.count = true
        } else if in_flags && arg == "--dump=cases" {
            c.dump_cases = true
        } else {
            try c.rest.Push(arg)
        }
    }
    return c
}

RunCountingFromArgs(sys: &System, cfg: &shell.BinConfig, split: &CountArgs): int {
    rest := split.rest.Items()
    var eval_src: ?str = none
    var script_path := ""
    var seed: ?u64 = none
    var timeout_ms: u32 = 0
    var nursery_blocks: u32 = 0
    var stress_mask: u32 = 0
    var lockdown := false
    var proposals := ""

    var i := 0
    for i < rest.Len() {
        arg := rest[i]
        if arg == "-e" || arg == "--eval" {
            if i + 1 >= rest.Len() {
                sys.PrintErr("octavian_check: missing script after -e\n") else {}
                return 2
            }
            eval_src = some(rest[i + 1])
            i += 2
        } else if arg.StartsWith("--eval=") {
            eval_src = some(arg[7..])
            i += 1
        } else if arg == "--lockdown" {
            lockdown = true
            i += 1
        } else if arg.StartsWith("--config=") {
            if arg[9..] == "lockdown" {
                lockdown = true
            }
            i += 1
        } else if arg == "--config" && i + 1 < rest.Len() {
            if rest[i + 1] == "lockdown" {
                lockdown = true
            }
            i += 2
        } else if arg.StartsWith("--seed=") {
            seed = some(Cast[u64](arg[7..].ParseInt() else { return 2 }))
            i += 1
        } else if arg == "--seed" && i + 1 < rest.Len() {
            seed = some(Cast[u64](rest[i + 1].ParseInt() else { return 2 }))
            i += 2
        } else if arg.StartsWith("--timeout=") {
            timeout_ms = Trunc[u32](arg[10..].ParseInt() else { return 2 })
            i += 1
        } else if arg.StartsWith("--nursery=") {
            nursery_blocks = Trunc[u32](arg[10..].ParseInt() else { return 2 })
            i += 1
        } else if arg.StartsWith("--proposals=") {
            proposals = arg[12..]
            i += 1
        } else if arg.StartsWith("--stress=") {
            stress_mask = stress_mask | (stress.StressOf(arg[9..]) else { 0 })
            i += 1
        } else if !arg.StartsWith("-") {
            if script_path.Len() == 0 {
                script_path = arg
            }
            break
        } else {
            sys.PrintErr("octavian_check --count: unsupported flag '{f}'\n", (f: arg)) else {}
            return 2
        }
    }

    var src_name := "<eval>"
    var src_text := ""
    if e := eval_src {
        src_text = e
    } else if script_path.Len() > 0 {
        src_name = script_path
        src_text = fs.ReadText(sys.arena, sys.io, script_path) else {
            sys.PrintErr("octavian_check: cannot read '{p}'\n", (p: script_path)) else {}
            return 2
        }
    } else {
        sys.PrintErr("octavian_check: --count / --dump=cases requires a script file or -e <expr>\n") else {}
        return 2
    }

    opts := count.CountingRunOptions(
        count: split.count,
        dump_cases: split.dump_cases,
        script_name: src_name,
        script_src: src_text,
        seed: seed,
        timeout_ms: timeout_ms,
        nursery_blocks: nursery_blocks,
        stress: stress_mask,
        lockdown: lockdown,
        proposals: proposals,
    )
    return count.RunCountingScript(sys, &opts, cfg.checks_slot, cfg.check_stress)
}

/// Entry point for the `octavian_check` checking binary.
export Main(sys: &System) {
    _ = hook.Layer() + corrupt.Layer() + count.Layer() + dispatch.Layer() + icinterp.Layer() + octtest.Layer()
    // As shell.Execute slices them.
    args := if sys.args.Len() > 1 { sys.args[1..sys.args.Len()] } else { sys.args[0..0] }
    split := SplitCountArgs(sys.arena, args) else {
        proc.Exit(2)
        return
    }
    cfg := CheckConfig()
    if split.count || split.dump_cases {
        code := RunCountingFromArgs(sys, &cfg, &split)
        if code != 0 {
            proc.Exit(code)
        }
        return
    }
    ext_opt := ParseCheckExtArgs(split.rest.Items()) else {
        sys.PrintErr("octavian_check: invalid checking flag or argument\n") else {}
        proc.Exit(2)
        return
    }
    if ext := ext_opt {
        code := RunCheckExt(sys, &cfg, &ext)
        if code != 0 {
            proc.Exit(code)
        }
        return
    }
    shell.RunMainWithArgs(sys, cfg, split.rest.Items())
}
