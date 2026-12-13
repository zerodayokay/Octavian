// Why: Provides shared CLI argument parsing, binary/config tables, exit-status mapping, and execution dispatch for all `octavian*` shell binaries.
// What: `Layer`, `ExitStatus`, `BinKind`, `BinConfig`, `ShapeLoopOf`, `StressOf`, `ShippingConfig`, `NewCheckingConfig`, `DispatchShape`, `ShapeOfConfig`, `CrashTestMode`, `FlagSpec`, `FlagTable`, `ConfigSpec`, `ConfigTable`, `ParsedArgs`, `UsageError`, `IsKnownConfig`, `FormatVersionLine`, `ParseArgs`, `ExecuteWithArgs`, `Execute`, `RunMainWithArgs`, and `RunMain`.
// How: Gates checking-only flags and configurations behind `BinConfig.allow_checking_flags` and per-root registered flag masks, then dispatches `--version`, `--help`, crash-record setup, or `RunMode`.

import octavian
import oct_inspector.inspector
import std.proc
import version

/// Layer witness for workspace dependency checks (uses version.MkCommit and version.MkBuild).
export Layer(): int {
    return 1 + octavian.Layer() + inspector.Layer() + version.MkCommit.Len() + version.MkBuild.Len()
}

/// Shell exit status table.
export enum ExitStatus {
    /// Program ran to the end (0).
    Ok
    /// An uncaught exception (1).
    Uncaught
    /// Usage or unknown flag/configuration error (2).
    Usage
    /// A syntax error in the main script (phase parse, 3).
    Syntax
    /// The watchdog's time limit, `--timeout` (4).
    Timeout
    /// Checking failure reported by `octavian_check` (70).
    CheckFailed
}

/// Returns the numeric process exit code for an ExitStatus.
export ExitStatus.Code(&self): int {
    return match *self {
        .Ok { 0 }
        .Uncaught { 1 }
        .Usage { 2 }
        .Syntax { 3 }
        .Timeout { 4 }
        .CheckFailed { 70 }
    }
}

/// Identifies which shell binary root invoked the shell.
export enum BinKind {
    Shipping
    Check
    Fuzz
}

/// Checking-bin flag bit: `--dispatch=match|t4|t4p|t6`.
const FlagBitDispatch: u32 = 1 << 0

/// Checking-bin flag bit: `--ic=interpret`.
const FlagBitIc: u32 = 1 << 1

/// Checking-bin flag bit: `--fallback-only`.
const FlagBitFallbackOnly: u32 = 1 << 2

/// Checking-bin flag bit: `--loop-guard-fail=<k>`.
const FlagBitLoopGuardFail: u32 = 1 << 3

/// Checking-bin flag bit: `--crash-test=panic|exit70` in `octavian_check` only.
const FlagBitCrashTest: u32 = 1 << 4

/// Checking-bin flag bit: `--stress=<mode>` and `--config=<configuration>+<mode>`.
const FlagBitStress: u32 = 1 << 5

/// Checking-bin flag bit: `--gc-count`, the agent's nursery collections printed on standard error after the run (the
/// moving-collector check's count).
const FlagBitGcCount: u32 = 1 << 6

/// Per-binary configuration passed by `octavian`, `octavian_check`, and `octavian_fuzz` roots.
export struct BinConfig {
    /// Which bin root is running.
    export kind: BinKind
    /// True only for `octavian_check` and `octavian_fuzz` (enables checking-bin configs).
    export allow_checking_flags: bool
    /// Bitmask of checking-bin flags explicitly registered by `octavian_check` / `octavian_fuzz` roots.
    registered_flags: u32
    /// Opaque checking-hooks slot installed into `octavian.Options.checks` (0 in `octavian`).
    export checks_slot: uint
    /// Opaque coverage-table slot installed into `octavian.Options.coverage` (0 outside `octavian_fuzz`).
    export coverage_slot: uint
    /// Coarse-check sentinel string supplied by checking bins (empty in `octavian`).
    export check_sentinel: str
    /// The fallback-only frame loop a checking root links (`oct_checking.dispatch`), none in `octavian`.
    export fallback_loop: ?octavian.FrameLoop
    /// The frame loop of a dispatch shape by oct_front.tuning's id, `oct_checking.dispatch.ShapeLoop`, which
    /// `octavian_check`'s root links for `--dispatch` and `ray-<shape>`; none in `octavian`.
    export shape_loop: ?ShapeLoopOf
    /// The bit of a `--stress` mode or hook by name, `oct_checking.stress.StressOf`, which `octavian_check`'s root links;
    /// none in `octavian`, so every mode name is unknown there.
    export stress_of: ?StressOf
    /// The stress bits a checking root always sets (`oct_checking.stress`'s default, `verify-heap`: verify after every
    /// collection); 0 in `octavian`.
    export check_stress: u32
}

/// A checking root's map from a dispatch shape's oct_front.tuning id to its frame loop (none for an unknown id).
export type ShapeLoopOf = fn(int): ?octavian.FrameLoop

/// A checking root's map from a stress mode's or hook's name to its bit of `cx.stress` (none for an unknown name).
export type StressOf = fn(str): ?u32

/// Returns the default BinConfig for the shipping `octavian` binary (zero checking flags registered).
export ShippingConfig(): BinConfig {
    return BinConfig(
        kind: BinKind.Shipping,
        allow_checking_flags: false,
        registered_flags: 0,
        checks_slot: 0,
        coverage_slot: 0,
        check_sentinel: "",
        fallback_loop: none,
        shape_loop: none,
        stress_of: none,
        check_stress: 0,
    )
}

/// Constructs an initial checking-bin BinConfig before registering its checking flags.
export NewCheckingConfig(
    kind: BinKind,
    checks_slot: uint,
    coverage_slot: uint,
    check_sentinel: str,
): BinConfig {
    return BinConfig(
        kind: kind,
        allow_checking_flags: true,
        registered_flags: 0,
        checks_slot: checks_slot,
        coverage_slot: coverage_slot,
        check_sentinel: check_sentinel,
        fallback_loop: none,
        shape_loop: none,
        stress_of: none,
        check_stress: 0,
    )
}

CheckingFlagBit(name: str): u32 {
    if name == "--dispatch" {
        return FlagBitDispatch
    }
    if name == "--ic" {
        return FlagBitIc
    }
    if name == "--fallback-only" {
        return FlagBitFallbackOnly
    }
    if name == "--loop-guard-fail" {
        return FlagBitLoopGuardFail
    }
    if name == "--crash-test" {
        return FlagBitCrashTest
    }
    if name == "--stress" {
        return FlagBitStress
    }
    if name == "--gc-count" {
        return FlagBitGcCount
    }
    return 0
}

/// Registers a checking-bin run-time flag with `shell` (called by `octavian_check` and `octavian_fuzz` roots).
/// Returns true iff `name` is a known L0 checking-bin flag.
export BinConfig.RegisterCheckingFlag(mut self, name: str): bool {
    bit := CheckingFlagBit(name)
    if bit == 0 {
        return false
    }
    self.registered_flags = self.registered_flags | bit
    return true
}

/// Returns true iff the checking-bin flag `name` was registered on this BinConfig.
export BinConfig.HasCheckingFlag(&self, name: str): bool {
    if !self.allow_checking_flags {
        return false
    }
    bit := CheckingFlagBit(name)
    return bit != 0 && (self.registered_flags & bit) != 0
}

/// Dispatch shape selected by `--dispatch=match|t4|t4p|t6` in checking bins.
export enum DispatchShape {
    Default
    Match
    T4
    T4p
    T6
}

/// The shape's oct_front.tuning id (`DispatchS` 0, `DispatchT4` 1, `DispatchT4p` 2, `DispatchT6` 3), which
/// `ShapeLoopOf` takes; -1 for `Default`, which keeps the cluster's default loop. OCTAVIAN: the ids are spelled here
/// because oct_shell's manifest does not list oct_front; tests_run.mk runs a script in each shape's loop.
export DispatchShape.TuningId(&self): int {
    return match *self {
        .Default { -1 }
        .Match { 0 }
        .T4 { 1 }
        .T4p { 2 }
        .T6 { 3 }
    }
}

/// The dispatch shape a configuration name selects (`ray-match`, `ray-t4`, `ray-t4p`, `ray-t6`), or
/// `Default` for any other name.
export ShapeOfConfig(name: str): DispatchShape {
    return match name {
        "ray-match" { DispatchShape.Match }
        "ray-t4" { DispatchShape.T4 }
        "ray-t4p" { DispatchShape.T4p }
        "ray-t6" { DispatchShape.T6 }
        _ { DispatchShape.Default }
    }
}

/// Crash-test mode selected by `--crash-test=panic|exit70` in `octavian_check`.
export enum CrashTestMode {
    None
    Panic
    Exit70
}

/// Flag table entry describing one shell flag.
export struct FlagSpec {
    /// Canonical flag name (e.g. `--version`, `--dispatch`).
    export name: str
    /// Syntax following the option name, including its separator.
    export suffix: str
    /// Description for --help.
    export description: str
    /// True iff this flag is accepted only in checking bins (`octavian_check`, `octavian_fuzz`).
    export checking_only: bool
}

/// Shell flag table.
export const FlagTable: [29]FlagSpec = [
    FlagSpec(name: "-e", suffix: " <code>", description: "Evaluate an expression or a script.", checking_only: false),
    FlagSpec(name: "--eval", suffix: " <code>", description: "Long form of -e. Also accepts --eval=<code>.", checking_only: false),
    FlagSpec(name: "--module", suffix: "", description: "Run the entry as an ES module.", checking_only: false),
    FlagSpec(name: "--timeout", suffix: "=ms", description: "Stop execution after this many milliseconds.", checking_only: false),
    FlagSpec(name: "--deadline", suffix: "=ms", description: "Use the shorter positive limit if both are set.", checking_only: false),
    FlagSpec(name: "--inspect", suffix: "[=[host:]port]", description: "Wait for a debugger on 127.0.0.1:9229 by default.", checking_only: false),
    FlagSpec(name: "--inspect-brk", suffix: "[=[host:]port]", description: "Pause on entry. Use port 0 for a free port.", checking_only: false),
    FlagSpec(name: "--dump", suffix: "=bytecode", description: "Print the bytecode before running the script.", checking_only: false),
    FlagSpec(name: "--config", suffix: "=name", description: "Choose an engine configuration.", checking_only: false),
    FlagSpec(name: "--tiers", suffix: "=list", description: "Select a tier policy. See the manual for lists.", checking_only: false),
    FlagSpec(name: "--lockdown", suffix: "", description: "Use the interpreter without executable memory.", checking_only: false),
    FlagSpec(name: "--seed", suffix: "=n", description: "Fix the hash seed and job ordering.", checking_only: false),
    FlagSpec(name: "--nursery", suffix: "=blocks", description: "Fix the nursery size at 8 to 512 blocks.", checking_only: false),
    FlagSpec(name: "--spectre-index-mask", suffix: "", description: "Mask array indices after bounds checks.", checking_only: false),
    FlagSpec(name: "--mutex-policy", suffix: "=policy", description: "Choose barging or fifo for Atomics.Mutex.", checking_only: false),
    FlagSpec(name: "--proposals", suffix: "=list", description: "Enable comma-separated language proposals.", checking_only: false),
    FlagSpec(name: "--experimental-structs", suffix: "", description: "Allow experimental shared struct syntax.", checking_only: false),
    FlagSpec(name: "--crash-record", suffix: "=path", description: "Open a file for fatal error reports.", checking_only: false),
    FlagSpec(name: "--test262", suffix: "", description: "Run the Test262 worker protocol over stdio.", checking_only: false),
    FlagSpec(name: "--version", suffix: "", description: "Print the engine and compiler versions.", checking_only: false),
    FlagSpec(name: "--help", suffix: "", description: "Show this help.", checking_only: false),
    FlagSpec(name: "-h", suffix: "", description: "Short form of --help.", checking_only: false),
    FlagSpec(name: "--dispatch", suffix: "=mode", description: "Select a dispatch loop.", checking_only: true),
    FlagSpec(name: "--ic", suffix: "=interpret", description: "Use interpreted inline caches.", checking_only: true),
    FlagSpec(name: "--fallback-only", suffix: "", description: "Use fallback handlers.", checking_only: true),
    FlagSpec(name: "--loop-guard-fail", suffix: "=k", description: "Fail a loop guard.", checking_only: true),
    FlagSpec(name: "--crash-test", suffix: "=mode", description: "Trigger a test failure (panic or exit70).", checking_only: true),
    FlagSpec(name: "--stress", suffix: "=mode", description: "Enable a stress mode.", checking_only: true),
    FlagSpec(name: "--gc-count", suffix: "", description: "Print the number of nursery collections.", checking_only: true),
]

/// Configuration-name table entry.
export struct ConfigSpec {
    /// Configuration name accepted by `--config=<name>`.
    export name: str
    /// True iff this configuration requires a checking bin.
    export checking_only: bool
}

/// Configuration-name table.
export const ConfigTable: [13]ConfigSpec = [
    ConfigSpec(name: "default", checking_only: false),
    // `ray`: Ray only (`--tiers=ray`), shipping Ray-only tiering configuration.
    ConfigSpec(name: "ray", checking_only: false),
    // `lockdown`: Ray only, zero code memory.
    ConfigSpec(name: "lockdown", checking_only: false),
    // `flags-on`: `default` with every `flag`-status Test262 proposal feature enabled.
    ConfigSpec(name: "flags-on", checking_only: false),
    // `glint-first` / `helios-o1-forced` / `helios-o2-forced`: explicit live JIT tier modes.
    ConfigSpec(name: "glint-first", checking_only: false),
    ConfigSpec(name: "helios-o1-forced", checking_only: false),
    ConfigSpec(name: "helios-o2-forced", checking_only: false),
    ConfigSpec(name: "ray-fallback", checking_only: true),
    ConfigSpec(name: "ray-match", checking_only: true),
    ConfigSpec(name: "ray-t4", checking_only: true),
    ConfigSpec(name: "ray-t4p", checking_only: true),
    ConfigSpec(name: "ray-t6", checking_only: true),
    ConfigSpec(name: "ic-interpret", checking_only: true),
]

/// Parsed L0 shell command-line options.
export struct ParsedArgs {
    /// True if `--version` was requested.
    export show_version: bool
    /// True if `-h` or `--help` was requested.
    export show_help: bool
    /// Selected configuration name (empty if omitted).
    export config_name: str
    /// Selected dispatch shape in checking bins.
    export dispatch: DispatchShape
    /// True if `--ic=interpret` was set in checking bins.
    export ic_interpret: bool
    /// True if `--fallback-only` was set in checking bins.
    export fallback_only: bool
    /// True if `--loop-guard-fail=<k>` was set in checking bins.
    export has_loop_guard_fail: bool
    /// Iteration threshold `<k>` for `--loop-guard-fail=<k>`.
    export loop_guard_fail: u32
    /// File path passed to `--crash-record=<file>` / `--crash-record <file>` (empty if omitted).
    export crash_record: str
    /// Checking-only crash-test mode selected by `--crash-test=panic|exit70` in `octavian_check`.
    export crash_test: CrashTestMode
    /// The `cx.stress` word the `--stress=<mode>` flags and a `<configuration>+<mode>` name select; 0 for none.
    export stress: u32
    /// True if `--gc-count` was set in a checking bin.
    export gc_count: bool
    /// Run mode's options (`--seed`, `--timeout`, `--dump`, `--test262`, the script and its arguments).
    export run: RunArgs
}

/// Error returned when CLI parsing fails with a usage error (status 2).
export error UsageError

HasPrefix(s: str, prefix: str): bool {
    sb := s.AsBytes()
    pb := prefix.AsBytes()
    if sb.Len() < pb.Len() {
        return false
    }
    var i := 0
    for i < pb.Len() {
        if sb[i] != pb[i] {
            return false
        }
        i += 1
    }
    return true
}

ParseU32Decimal(s: str): ?u32 {
    bs := s.AsBytes()
    if bs.Len() == 0 {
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

/// Looks up `name` in the configuration table (including parameterized `loop-guard-fail-<k>`);
/// returns true iff valid for this bin.
export IsKnownConfig(name: str, allow_checking: bool): bool {
    for entry in ConfigTable {
        if entry.name == name {
            if entry.checking_only && !allow_checking {
                return false
            }
            return true
        }
    }
    if allow_checking && HasPrefix(name, "loop-guard-fail-") {
        suffix := name[16..name.Len()]
        return ParseU32Decimal(suffix).IsSome()
    }
    return false
}

/// Reads a configuration name, `<configuration>` or `<configuration>+<mode>[+<mode>...]` with each mode a
/// `--stress` name, into `out`'s configuration and stress word.
ParseConfigName(name: str into out, cfg: &BinConfig, out: mut ParsedArgs): UsageError!void {
    var end := 0
    for end < name.Len() && name.Byte(end) != 43 {
        end += 1
    }
    base := name[0..end]
    if !IsKnownConfig(base, cfg.allow_checking_flags) {
        fail UsageError
    }
    out.config_name = base
    for end < name.Len() {
        start := end + 1
        end = start
        for end < name.Len() && name.Byte(end) != 43 {
            end += 1
        }
        out.stress = out.stress | try StressBitOf(name[start..end], cfg)
    }
}

/// The bit of the `--stress` mode or hook `name`: a usage error in a bin that has not registered `--stress`, or for a
/// name its root's table does not hold.
StressBitOf(name: str, cfg: &BinConfig): UsageError!u32 {
    if !cfg.HasCheckingFlag("--stress") {
        fail UsageError
    }
    lookup := cfg.stress_of else {
        fail UsageError
    }
    return lookup(name) else {
        fail UsageError
    }
}

/// Identifies both Octavian and the exact compiler used to build it.
export FormatVersionLine(a: &Arena): OutOfMemory!str from a {
    return try a.Fmt(
        "octavian {release} (mk {commit} build {build})\n",
        (release: octavian.Version, commit: version.MkCommit, build: version.MkBuild),
    )
}

/// Parses shell CLI arguments (excluding argv[0]) against the flag and configuration tables.
export ParseArgs(args: []str, cfg: &BinConfig): UsageError!ParsedArgs from args {
    var out := ParsedArgs(
        show_version: false,
        show_help: false,
        config_name: "",
        dispatch: DispatchShape.Default,
        ic_interpret: false,
        fallback_only: false,
        has_loop_guard_fail: false,
        loop_guard_fail: 0,
        crash_record: "",
        crash_test: CrashTestMode.None,
        stress: 0,
        gc_count: false,
        run: NoRunArgs,
    )

    var i := 0
    for i < args.Len() {
        arg := args[i]
        if arg == "--version" {
            out.show_version = true
            i += 1
        } else if arg == "--help" || arg == "-h" {
            out.show_help = true
            i += 1
        } else if HasPrefix(arg, "--config=") {
            try ParseConfigName(arg[9..arg.Len()], cfg, mut out)
            i += 1
        } else if arg == "--config" {
            if i + 1 >= args.Len() {
                fail UsageError
            }
            try ParseConfigName(args[i + 1], cfg, mut out)
            i += 2
        } else if HasPrefix(arg, "--stress=") {
            out.stress = out.stress | try StressBitOf(arg[9..arg.Len()], cfg)
            i += 1
        } else if arg == "--gc-count" {
            if !cfg.HasCheckingFlag("--gc-count") {
                fail UsageError
            }
            out.gc_count = true
            i += 1
        } else if HasPrefix(arg, "--dispatch=") {
            if !cfg.HasCheckingFlag("--dispatch") {
                fail UsageError
            }
            val := arg[11..arg.Len()]
            if val == "match" {
                out.dispatch = DispatchShape.Match
            } else if val == "t4" {
                out.dispatch = DispatchShape.T4
            } else if val == "t4p" {
                out.dispatch = DispatchShape.T4p
            } else if val == "t6" {
                out.dispatch = DispatchShape.T6
            } else {
                fail UsageError
            }
            i += 1
        } else if HasPrefix(arg, "--ic=") {
            if !cfg.HasCheckingFlag("--ic") {
                fail UsageError
            }
            val := arg[5..arg.Len()]
            if val != "interpret" {
                fail UsageError
            }
            out.ic_interpret = true
            i += 1
        } else if arg == "--fallback-only" {
            if !cfg.HasCheckingFlag("--fallback-only") {
                fail UsageError
            }
            out.fallback_only = true
            i += 1
        } else if HasPrefix(arg, "--loop-guard-fail=") {
            if !cfg.HasCheckingFlag("--loop-guard-fail") {
                fail UsageError
            }
            val := arg[18..arg.Len()]
            k := ParseU32Decimal(val) else {
                fail UsageError
            }
            out.has_loop_guard_fail = true
            out.loop_guard_fail = k
            i += 1
        } else if HasPrefix(arg, "--crash-record=") {
            val := arg[15..arg.Len()]
            if val.Len() == 0 {
                fail UsageError
            }
            out.crash_record = val
            i += 1
        } else if arg == "--crash-record" {
            if i + 1 >= args.Len() || args[i + 1].Len() == 0 {
                fail UsageError
            }
            out.crash_record = args[i + 1]
            i += 2
        } else if HasPrefix(arg, "--crash-test=") {
            if !cfg.HasCheckingFlag("--crash-test") {
                fail UsageError
            }
            val := arg[13..arg.Len()]
            if val == "panic" {
                out.crash_test = CrashTestMode.Panic
            } else if val == "exit70" {
                out.crash_test = CrashTestMode.Exit70
            } else {
                fail UsageError
            }
            i += 1
        } else if arg == "-e" || arg == "--eval" {
            if out.run.has_eval || i + 1 >= args.Len() {
                fail UsageError
            }
            out.run.eval_src = args[i + 1]
            out.run.has_eval = true
            i += 2
        } else if HasPrefix(arg, "--eval=") {
            if out.run.has_eval {
                fail UsageError
            }
            out.run.eval_src = arg[7..arg.Len()]
            out.run.has_eval = true
            i += 1
        } else if arg == "--" {
            // `--` terminates shell flags: with `-e`, forwards all trailing args to `scriptArgs`;
            // otherwise treats the next argument as the script path (even if prefixed with `-`).
            if out.run.has_eval {
                out.run.script_args = args[i + 1..args.Len()]
                break
            }
            if i + 1 >= args.Len() {
                fail UsageError
            }
            out.run.script = args[i + 1]
            out.run.script_args = args[i + 2..args.Len()]
            break
        } else if HasPrefix(arg, "-") {
            if !ParseRunFlag(arg, mut out.run) {
                fail UsageError
            }
            i += 1
        } else {
            // `octavian file.js [args]`: the script, then its own arguments.
            out.run.script = arg
            out.run.script_args = args[i + 1..args.Len()]
            break
        }
    }
    if out.run.test262 && (out.run.script.Len() > 0 || out.run.has_eval) {
        fail UsageError
    }
    if out.run.has_eval && out.run.script.Len() > 0 {
        fail UsageError
    }

    return out
}

const HelpColumn: int = 30

PrintOption(sys: &System, name: str, suffix: str, description: str) {
    sys.Print("  {n}{s}", (n: name, s: suffix)) else {}
    for _ in name.Len() + suffix.Len()..HelpColumn {
        sys.Print(" ") else {}
    }
    sys.Print("{desc}\n", (desc: description)) else {}
}

PrintHelp(sys: &System, cfg: &BinConfig) {
    name := match cfg.kind {
        .Shipping { "octavian" }
        .Check { "octavian_check" }
        .Fuzz { "octavian_fuzz" }
    }
    sys.Print("Octavian {v}\n\n", (v: octavian.Version)) else {}
    sys.Print("  {n} [options] [--] file [args...]\n", (n: name)) else {}
    sys.Print("  {n} [options] -e <code> [-- args...]\n\n", (n: name)) else {}
    sys.Print("Try  {n} -e 'print(6 * 7)'\n\nOptions\n", (n: name)) else {}
    for flag in FlagTable {
        if flag.checking_only && !cfg.HasCheckingFlag(flag.name) {
            continue
        }
        PrintOption(sys, flag.name, flag.suffix, flag.description)
        if flag.name == "--dump" {
            PrintOption(sys, flag.name, "=tier-stats", "Write execution counters to standard error.")
        }
    }
    sys.Print("\nhttps://zerodayokay.github.io/Octavian/cli\n") else {}
}

/// Runs the shell with explicit `args` (excluding argv[0]) and `cfg` and returns its ExitStatus.
export ExecuteWithArgs(sys: &System, cfg: BinConfig, args: []str): ExitStatus {
    parsed := ParseArgs(args, &cfg) else {
        if cfg.allow_checking_flags && cfg.check_sentinel.Len() > 0 {
            sys.PrintErr("octavian: invalid usage ({tag})\n", (tag: cfg.check_sentinel)) else {}
        } else {
            sys.PrintErr("octavian: invalid usage. Run octavian --help for options.\n") else {}
        }
        return ExitStatus.Usage
    }
    if parsed.show_version {
        line := FormatVersionLine(sys.arena) else {
            return ExitStatus.Usage
        }
        sys.Print("{s}", (s: line)) else {}
        return ExitStatus.Ok
    }
    if parsed.show_help || args.Len() == 0 {
        PrintHelp(sys, &cfg)
        return ExitStatus.Ok
    }
    if parsed.crash_record.Len() > 0 {
        if !octavian.InitCrashRecord(parsed.crash_record) {
            sys.PrintErr("octavian: failed to open crash record '{p}'\n", (p: parsed.crash_record)) else {}
            return ExitStatus.Usage
        }
    }
    defer {
        if parsed.crash_record.Len() > 0 {
            _ = octavian.CloseCrashRecord()
        }
    }
    match parsed.crash_test {
        .Panic {
            // INVARIANT TL6: intentional crash-test panic trigger in octavian_check
            Panic("octavian_check intentional crash-test panic")
        }
        .Exit70 {
            octavian.WriteExit70Report("octavian_check intentional crash-test exit70")
            sys.PrintErr("octavian_check: intentional crash-test exit70\n") else {}
            return ExitStatus.CheckFailed
        }
        .None {}
    }
    // The checks slot's record carries the run's stress word, which only a checking root's flags set.
    opts := octavian.Options(
        simulated: false,
        checks: octavian.ChecksRecord(slot: cfg.checks_slot, stress: parsed.stress | cfg.check_stress),
        coverage: cfg.coverage_slot,
        nursery_blocks: parsed.run.nursery_blocks,
        cluster_inbox_slots: 0,
    )
    if parsed.run.test262 || parsed.run.script.Len() > 0 || parsed.run.has_eval {
        return RunMode(sys, &cfg, &parsed, opts)
    }
    sys.PrintErr("octavian: expected a file or -e <code>. Run octavian --help for examples.\n") else {}
    return ExitStatus.Usage
}

/// Runs the shell with `cfg` and returns its exit status.
export Execute(sys: &System, cfg: BinConfig): ExitStatus {
    rest := if sys.args.Len() > 1 {
        sys.args[1..sys.args.Len()]
    } else {
        sys.args[0..0]
    }
    return ExecuteWithArgs(sys, cfg, rest)
}

/// Entry helper running explicit `args` (excluding argv[0]) and exiting non-zero on failure.
export RunMainWithArgs(sys: &System, cfg: BinConfig, args: []str) {
    st := ExecuteWithArgs(sys, cfg, args)
    code := st.Code()
    if code != 0 {
        proc.Exit(code)
    }
}

/// Entry helper called by `octavian`, `octavian_check`, and `octavian_fuzz` Main functions.
export RunMain(sys: &System, cfg: BinConfig) {
    st := Execute(sys, cfg)
    code := st.Code()
    if code != 0 {
        proc.Exit(code)
    }
}
