// Why: Handles extended `octavian_check` CLI flags (`--corrupt`, `--planted-cage-fail`, and forced JIT tier configs) routed through `oct_checking.corrupt`.
// What: `BadCheckFlag`, `CheckExtArgs`, `ParseCheckExtArgs`, and `RunCheckExt`.
// How: Scans CLI flags before the script path; returns `none` when no extended checking flag is present so normal shell execution runs untouched, or dispatches directly to `corrupt.RunCorruptScript`.

import oct_checking.corrupt
import oct_checking.stress
import shell
import std.fs

// Extended checking-bin CLI dispatch for `--corrupt=<class>,<rate>`, `--planted-cage-fail=<kind>`,
// and live tier configs (`glint-first`, `helios-o1-forced`, `helios-o2-forced`) in `octavian_check`.

error BadCheckFlag

struct CheckExtArgs {
    use_corrupt_runner: bool
    tier: corrupt.CorruptTier
    tier_set: bool
    corrupt_spec: str
    has_corrupt: bool
    planted: corrupt.PlantedCageFail
    stress: u32
    nursery_blocks: u32
    seed: ?u64
    timeout_ms: u32
    proposals: str
    experimental_structs: bool
    spectre_index_mask: bool
    lockdown: bool
    has_eval: bool
    eval_src: str
    script: str
}

HasPrefixStr(s: str, prefix: str): bool {
    if s.Len() < prefix.Len() {
        return false
    }
    return s[0..prefix.Len()] == prefix
}

ParseDecU32(s: str): ?u32 {
    bs := s.AsBytes()
    if bs.Len() == 0 || bs.Len() > 10 {
        return none
    }
    var acc: u64 = 0
    for b in bs {
        if b < 48 || b > 57 {
            return none
        }
        acc = (acc *% 10) +% u64(b -% 48)
        if acc > 0xFFFF_FFFF {
            return none
        }
    }
    return some(Trunc[u32](acc))
}

ParseDecU64(s: str): ?u64 {
    bs := s.AsBytes()
    if bs.Len() == 0 || bs.Len() > 20 {
        return none
    }
    var acc: u64 = 0
    for b in bs {
        if b < 48 || b > 57 {
            return none
        }
        d := u64(b -% 48)
        if acc > (0xFFFF_FFFF_FFFF_FFFF -% d) / 10 {
            return none
        }
        acc = (acc *% 10) +% d
    }
    return some(acc)
}

NeedsCorruptConfigRoute(name: str): bool {
    var end := 0
    for end < name.Len() && name.Byte(end) != 43 {
        end += 1
    }
    base := name[0..end]
    return base == "glint-first" || base == "helios-o1-forced" || base == "helios-o2-forced"
}

ParseConfigAndStress(name: str, out: mut CheckExtArgs): BadCheckFlag!void {
    var end := 0
    for end < name.Len() && name.Byte(end) != 43 {
        end += 1
    }
    base := name[0..end]
    t := corrupt.ParseCorruptTier(base) else {
        fail BadCheckFlag
    }
    out.tier = t
    out.tier_set = true
    if NeedsCorruptConfigRoute(base) {
        out.use_corrupt_runner = true
    }
    for end < name.Len() {
        start := end + 1
        end = start
        for end < name.Len() && name.Byte(end) != 43 {
            end += 1
        }
        bit := stress.StressOf(name[start..end]) else {
            fail BadCheckFlag
        }
        out.stress = out.stress | bit
    }
}

ApplyTiersFlag(list: str, out: mut CheckExtArgs): BadCheckFlag!void {
    if list.Len() == 0 {
        fail BadCheckFlag
    }
    var has_ray := false
    var has_glint := false
    var has_o1 := false
    var has_o2 := false
    var start := 0
    for i in 0..list.Len() + 1 {
        if i == list.Len() || list.Byte(i) == 44 {
            tok := list[start..i]
            if tok == "ray" {
                has_ray = true
            } else if tok == "glint" {
                has_glint = true
            } else if tok == "helios-o1" {
                has_o1 = true
            } else if tok == "helios-o2" {
                has_o2 = true
            } else {
                fail BadCheckFlag
            }
            start = i + 1
        }
    }
    if !out.tier_set {
        if has_o2 {
            out.tier = corrupt.CorruptTier.HeliosO2Forced
        } else if has_o1 {
            out.tier = corrupt.CorruptTier.HeliosO1Forced
        } else if has_glint {
            out.tier = corrupt.CorruptTier.GlintFirst
        } else if has_ray {
            out.tier = corrupt.CorruptTier.Ray
        }
    }
}

/// Scans `args` to determine whether `--corrupt`, `--planted-cage-fail`, or a live JIT tier
/// configuration (`glint-first`, `helios-o1-forced`, `helios-o2-forced`) was requested.
/// Returns `none` when standard shell handling should run untouched; fails with `BadCheckFlag`
/// only when an extended checking flag is present and malformed.
ParseCheckExtArgs(args: []str): BadCheckFlag!?CheckExtArgs from args {
    var wants_ext := false
    var in_flags := true
    var i := 0
    for i < args.Len() {
        arg := args[i]
        if in_flags && !HasPrefixStr(arg, "-") {
            in_flags = false
        }
        if in_flags {
            if HasPrefixStr(arg, "--corrupt=") || arg == "--corrupt" ||
                HasPrefixStr(arg, "--planted-cage-fail=") || arg == "--planted-cage-fail" {
                wants_ext = true
                break
            }
            if HasPrefixStr(arg, "--config=") && NeedsCorruptConfigRoute(arg[9..arg.Len()]) {
                wants_ext = true
                break
            }
            if arg == "--config" && i + 1 < args.Len() && NeedsCorruptConfigRoute(args[i + 1]) {
                wants_ext = true
                break
            }
        }
        i += 1
    }
    if !wants_ext {
        return none
    }

    var out := CheckExtArgs(
        use_corrupt_runner: true,
        tier: corrupt.CorruptTier.Default,
        tier_set: false,
        corrupt_spec: "",
        has_corrupt: false,
        planted: corrupt.PlantedCageFail.None,
        stress: 0,
        nursery_blocks: 0,
        seed: none,
        timeout_ms: 0,
        proposals: "",
        experimental_structs: false,
        spectre_index_mask: false,
        lockdown: false,
        has_eval: false,
        eval_src: "",
        script: "",
    )

    var j := 0
    for j < args.Len() {
        arg := args[j]
        if HasPrefixStr(arg, "--corrupt=") {
            out.corrupt_spec = arg[10..arg.Len()]
            out.has_corrupt = true
            j += 1
        } else if arg == "--corrupt" {
            if j + 1 >= args.Len() {
                fail BadCheckFlag
            }
            out.corrupt_spec = args[j + 1]
            out.has_corrupt = true
            j += 2
        } else if arg == "--planted-cage-fail" {
            out.planted = corrupt.PlantedCageFail.UpperCanary
            j += 1
        } else if HasPrefixStr(arg, "--planted-cage-fail=") {
            out.planted = corrupt.ParsePlantedCageFail(arg[20..arg.Len()]) else {
                fail BadCheckFlag
            }
            j += 1
        } else if HasPrefixStr(arg, "--config=") {
            try ParseConfigAndStress(arg[9..arg.Len()], mut out)
            j += 1
        } else if arg == "--config" {
            if j + 1 >= args.Len() {
                fail BadCheckFlag
            }
            try ParseConfigAndStress(args[j + 1], mut out)
            j += 2
        } else if HasPrefixStr(arg, "--tiers=") {
            try ApplyTiersFlag(arg[8..arg.Len()], mut out)
            j += 1
        } else if HasPrefixStr(arg, "--stress=") {
            bit := stress.StressOf(arg[9..arg.Len()]) else {
                fail BadCheckFlag
            }
            out.stress = out.stress | bit
            j += 1
        } else if HasPrefixStr(arg, "--seed=") {
            v := ParseDecU64(arg[7..arg.Len()]) else { fail BadCheckFlag }
            out.seed = some(v)
            j += 1
        } else if HasPrefixStr(arg, "--timeout=") {
            ms := ParseDecU32(arg[10..arg.Len()]) else { fail BadCheckFlag }
            out.timeout_ms = ms
            j += 1
        } else if HasPrefixStr(arg, "--nursery=") {
            blks := ParseDecU32(arg[10..arg.Len()]) else { fail BadCheckFlag }
            if blks < 8 || blks > 512 {
                fail BadCheckFlag
            }
            out.nursery_blocks = blks
            j += 1
        } else if HasPrefixStr(arg, "--proposals=") {
            val := arg[12..arg.Len()]
            if !shell.ValidProposals(val) {
                fail BadCheckFlag
            }
            out.proposals = val
            j += 1
        } else if arg == "--lockdown" {
            out.lockdown = true
            out.tier = corrupt.CorruptTier.Lockdown
            out.tier_set = true
            j += 1
        } else if arg == "--experimental-structs" {
            out.experimental_structs = true
            j += 1
        } else if arg == "--spectre-index-mask" {
            out.spectre_index_mask = true
            j += 1
        } else if arg == "--fallback-only" {
            out.tier = corrupt.CorruptTier.RayFallback
            out.tier_set = true
            j += 1
        } else if arg == "-e" || arg == "--eval" {
            if j + 1 >= args.Len() {
                fail BadCheckFlag
            }
            out.has_eval = true
            out.eval_src = args[j + 1]
            j += 2
        } else if HasPrefixStr(arg, "--eval=") {
            out.has_eval = true
            out.eval_src = arg[7..arg.Len()]
            j += 1
        } else if HasPrefixStr(arg, "-") {
            fail BadCheckFlag
        } else {
            out.script = arg
            break
        }
    }
    if out.has_eval && out.script.Len() > 0 {
        fail BadCheckFlag
    }
    return some(out)
}

/// Executes an extended `--corrupt` / `--planted-cage-fail` / live-tier invocation and returns
/// its process exit code (`0`, `1`, `2`, `3`, `4`, `70`, `73`).
RunCheckExt(sys: &System, cfg: &shell.BinConfig, ext: &CheckExtArgs): int {
    seed := ext.seed else { 0x4341_4745_0001 }
    var corrupt_cfg: ?corrupt.CorruptConfig = none
    if ext.has_corrupt {
        cc := corrupt.ParseCorruptFlag(ext.corrupt_spec, seed) else {
            sys.PrintErr("octavian_check: invalid --corrupt spec '{s}' (expected <K1..K7>,<0..1000000>)\n", (s: ext.corrupt_spec)) else {}
            return 2
        }
        corrupt_cfg = some(cc)
    }
    var script_name := ext.script
    var script_src := ""
    if ext.has_eval {
        script_name = "<eval>"
        script_src = ext.eval_src
    } else if ext.script.Len() > 0 {
        script_src = fs.ReadText(sys.arena, sys.io, ext.script) else {
            sys.PrintErr("octavian_check: cannot read '{p}'\n", (p: ext.script)) else {}
            return 2
        }
    } else if ext.planted != corrupt.PlantedCageFail.None || ext.has_corrupt {
        script_name = "<cage-probe>"
        script_src = "var _o = { x: 1, y: 2 }; var _a = [1, 2, 3]; _o.x + _a[2];\n"
    } else {
        sys.PrintErr("octavian_check: script or -e source required\n") else {}
        return 2
    }
    run_opts := corrupt.CorruptRunOptions(
        tier: if ext.lockdown { corrupt.CorruptTier.Lockdown } else { ext.tier },
        corrupt_cfg: corrupt_cfg,
        planted: ext.planted,
        stress: ext.stress,
        nursery_blocks: ext.nursery_blocks,
        seed: ext.seed,
        timeout_ms: ext.timeout_ms,
        proposals: ext.proposals,
        experimental_structs: ext.experimental_structs,
        spectre_index_mask: ext.spectre_index_mask,
        script_name: script_name,
        script_src: script_src,
    )
    return corrupt.RunCorruptScript(
        sys,
        &run_opts,
        cfg.checks_slot,
        cfg.check_stress,
        cfg.fallback_loop,
        cfg.shape_loop,
    )
}
