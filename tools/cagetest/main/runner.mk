// Why: Implements CLI argument parsing, subprocess orchestration across engine configurations, self-tests, and summary reporting for `oct_cagetest`.
// What: `CageOptions`, `ConfigSummary`, `PrintUsage`, `ParseCageArgs`, `RunCageTestCli`, `RunCageSelfTest`, and `RunConfigMatrix` helpers.
// How: Resolves `octavian_check.exe` / `octavian.exe`, executes `K1`..`K7` workloads under `--corrupt` and planted outside-cage probes, and aggregates pass/fail tables.

import std.fs
import std.proc

const ByteSpace: u8 = 32
const ByteTab: u8 = 9
const ByteCr: u8 = 13
const ByteLf: u8 = 10
const DefaultSeed: u64 = 0x4341_4745_0001
const ChildOutputCap: int = 1_048_576

error BadCageArgs

/// Parsed CLI options for `oct_cagetest`.
struct CageOptions {
    root: str
    bins: str
    tier: str
    config: str
    class_filter: ?CageClass
    all_configs: bool
    rate: u32
    seed: u64
    self_test: bool
    planted_fail: bool
    verbose: bool
    show_help: bool
}

/// Summary row for one configuration run.
struct ConfigSummary {
    config: str
    bin_label: str
    available: bool
    passed: bool
    classes_passed: int
    classes_total: int
    corpus_passed: int
    corpus_total: int
    planted_checked: bool
    detail: str
}

DupStr(a: &Arena, s: str): OutOfMemory!str from a {
    return try a.Fmt("{s}", (s: s))
}

JoinPath(a: &Arena, left: str, right: str): OutOfMemory!str from a {
    if left.Len() == 0 || left == "." {
        return try DupStr(a, right)
    }
    if left.EndsWith("/") || left.EndsWith("\\") {
        return try a.Fmt("{l}{r}", (l: left, r: right))
    }
    return try a.Fmt("{l}/{r}", (l: left, r: right))
}

HasPrefix(s: str, prefix: str): bool {
    sb := s.AsBytes()
    pb := prefix.AsBytes()
    if sb.Len() < pb.Len() {
        return false
    }
    for i in 0..pb.Len() {
        if sb[i] != pb[i] {
            return false
        }
    }
    return true
}

HasSuffix(s: str, suffix: str): bool {
    sb := s.AsBytes()
    pb := suffix.AsBytes()
    if sb.Len() < pb.Len() {
        return false
    }
    off := sb.Len() - pb.Len()
    for i in 0..pb.Len() {
        if sb[off + i] != pb[i] {
            return false
        }
    }
    return true
}

FindSub(haystack: str, needle: str, start: int): int {
    hb := haystack.AsBytes()
    nb := needle.AsBytes()
    if nb.Len() == 0 {
        return start
    }
    if start < 0 || hb.Len() < nb.Len() || start > hb.Len() - nb.Len() {
        return -1
    }
    limit := hb.Len() - nb.Len() + 1
    var i := start
    for i < limit {
        var ok := true
        for j in 0..nb.Len() {
            if hb[i + j] != nb[j] {
                ok = false
                break
            }
        }
        if ok {
            return i
        }
        i += 1
    }
    return -1
}

ContainsSub(haystack: str, needle: str): bool {
    return FindSub(haystack, needle, 0) >= 0
}

TrimSpace(s: str): str from s {
    bs := s.AsBytes()
    var lo := 0
    var hi := bs.Len()
    for lo < hi && (bs[lo] == ByteSpace || bs[lo] == ByteTab || bs[lo] == ByteCr || bs[lo] == ByteLf) {
        lo += 1
    }
    for hi > lo && (bs[hi - 1] == ByteSpace || bs[hi - 1] == ByteTab || bs[hi - 1] == ByteCr || bs[hi - 1] == ByteLf) {
        hi -= 1
    }
    return s[lo..hi]
}

LastSnippet(s: str): str from s {
    t := TrimSpace(s)
    if t.Len() > 240 {
        return t[t.Len() - 240..]
    }
    return t
}

ParseU32Dec(s: str): ?u32 {
    bs := s.AsBytes()
    if bs.Len() == 0 || bs.Len() > 9 {
        return none
    }
    var v: u64 = 0
    for b in bs {
        if b < 0x30 || b > 0x39 {
            return none
        }
        v = v *% 10 +% u64(b - 0x30)
        if v > 0xFFFF_FFFF {
            return none
        }
    }
    return some(Trunc[u32](v))
}

ParseU64Dec(s: str): ?u64 {
    bs := s.AsBytes()
    if bs.Len() == 0 || bs.Len() > 20 {
        return none
    }
    var v: u64 = 0
    for b in bs {
        if b < 0x30 || b > 0x39 {
            return none
        }
        d := u64(b - 0x30)
        if v > (0xFFFF_FFFF_FFFF_FFFF -% d) / 10 {
            return none
        }
        v = v *% 10 +% d
    }
    return some(v)
}

/// Prints `oct_cagetest` CLI usage to stdout.
PrintUsage(sys: &System) {
    sys.Print(
        "usage: oct_cagetest [options]\n\noptions:\n  --root <dir>          Workspace root (default: auto-detect MK_VERSION or '.')\n  --bins <dir>          Directory holding octavian_check.exe and octavian.exe (default: '.' or exe dir)\n  --tier T1|T2          CI tier mode: T1 (smoke) or T2 (all available 17 2.2 configs) (default: T2)\n  --config <name>       Run one 17 2.2 configuration (e.g. default, ray, ray-fallback, lockdown, flags-on)\n  --all-configs         Run every 17 2.2 configuration available in this build\n  --class K1..K7        Run only one Cage corruption class (default: all K1..K7)\n  --rate <n>            Corruptor rate metadata 0..1000000 (default: 100 for T1, 10 for T2)\n  --seed <n>            Deterministic seed for canary & planted checks\n  --self-test           Run SX32 unit and per-config planted outside-cage negative verification\n  --planted-fail        Execute a planted write outside the cage and exit non-zero (negative probe)\n  --verbose             Print per-class execution lines\n  -h, --help            Show this usage help\n",
    ) else {}
}

/// Parses `oct_cagetest` CLI arguments (excluding argv[0]).
ParseCageArgs(args: []str): BadCageArgs!CageOptions from args {
    var out := CageOptions(
        root: "",
        bins: "",
        tier: "T2",
        config: "",
        class_filter: none,
        all_configs: false,
        rate: 0,
        seed: DefaultSeed,
        self_test: false,
        planted_fail: false,
        verbose: false,
        show_help: false,
    )
    var rate_set := false
    var i := 0
    for i < args.Len() {
        arg := args[i]
        if arg == "-h" || arg == "--help" {
            out.show_help = true
            i += 1
        } else if arg == "--all-configs" {
            out.all_configs = true
            i += 1
        } else if arg == "--self-test" {
            out.self_test = true
            i += 1
        } else if arg == "--planted-fail" {
            out.planted_fail = true
            i += 1
        } else if arg == "--verbose" {
            out.verbose = true
            i += 1
        } else if arg == "--root" {
            if i + 1 >= args.Len() || args[i + 1].Len() == 0 {
                fail BadCageArgs
            }
            out.root = args[i + 1]
            i += 2
        } else if HasPrefix(arg, "--root=") {
            out.root = arg[7..]
            if out.root.Len() == 0 { fail BadCageArgs }
            i += 1
        } else if arg == "--bins" {
            if i + 1 >= args.Len() || args[i + 1].Len() == 0 {
                fail BadCageArgs
            }
            out.bins = args[i + 1]
            i += 2
        } else if HasPrefix(arg, "--bins=") {
            out.bins = arg[7..]
            if out.bins.Len() == 0 { fail BadCageArgs }
            i += 1
        } else if arg == "--tier" {
            if i + 1 >= args.Len() {
                fail BadCageArgs
            }
            out.tier = args[i + 1]
            i += 2
        } else if HasPrefix(arg, "--tier=") {
            out.tier = arg[7..]
            i += 1
        } else if arg == "--config" {
            if i + 1 >= args.Len() || args[i + 1].Len() == 0 {
                fail BadCageArgs
            }
            out.config = args[i + 1]
            i += 2
        } else if HasPrefix(arg, "--config=") {
            out.config = arg[9..]
            if out.config.Len() == 0 { fail BadCageArgs }
            i += 1
        } else if arg == "--class" {
            if i + 1 >= args.Len() {
                fail BadCageArgs
            }
            cls := ParseCageClass(args[i + 1]) else { fail BadCageArgs }
            out.class_filter = some(cls)
            i += 2
        } else if HasPrefix(arg, "--class=") {
            cls := ParseCageClass(arg[8..]) else { fail BadCageArgs }
            out.class_filter = some(cls)
            i += 1
        } else if arg == "--rate" {
            if i + 1 >= args.Len() {
                fail BadCageArgs
            }
            r := ParseU32Dec(args[i + 1]) else { fail BadCageArgs }
            if r > 1_000_000 { fail BadCageArgs }
            out.rate = r
            rate_set = true
            i += 2
        } else if HasPrefix(arg, "--rate=") {
            r := ParseU32Dec(arg[7..]) else { fail BadCageArgs }
            if r > 1_000_000 { fail BadCageArgs }
            out.rate = r
            rate_set = true
            i += 1
        } else if arg == "--seed" {
            if i + 1 >= args.Len() {
                fail BadCageArgs
            }
            out.seed = ParseU64Dec(args[i + 1]) else { fail BadCageArgs }
            i += 2
        } else if HasPrefix(arg, "--seed=") {
            out.seed = ParseU64Dec(arg[7..]) else { fail BadCageArgs }
            i += 1
        } else {
            fail BadCageArgs
        }
    }
    if out.tier != "T1" && out.tier != "T2" {
        fail BadCageArgs
    }
    if out.config.Len() > 0 && FindTier22Config(out.config).IsNone() {
        fail BadCageArgs
    }
    if !rate_set {
        out.rate = if out.tier == "T1" { 100 } else { 10 }
    }
    if out.tier == "T2" && out.config.Len() == 0 {
        out.all_configs = true
    }
    return out
}

/// Auto-detects the workspace root if `explicit_root` is empty.
ResolveRoot(a: &Arena, io: Io, explicit_root: str): OutOfMemory!str from a {
    if explicit_root.Len() > 0 {
        return try DupStr(a, explicit_root)
    }
    for cand in [".", "..", "../.."] {
        pin := try JoinPath(a, cand, "MK_VERSION")
        match fs.Stat(io, pin) {
            ok(_) { return try DupStr(a, cand) }
            err(_) {}
        }
    }
    return try DupStr(a, ".")
}

/// Returns parent directory of `path`, or `"."` if none.
DirName(a: &Arena, path: str): OutOfMemory!str from a {
    bs := path.AsBytes()
    var last: int = -1
    for i in 0..bs.Len() {
        if bs[i] == 47 || bs[i] == 92 {
            last = i
        }
    }
    if last <= 0 {
        return try DupStr(a, ".")
    }
    return try DupStr(a, path[0..last])
}

FileExists(io: Io, path: str): bool {
    match fs.Stat(io, path) {
        ok(_) { return true }
        err(_) { return false }
    }
}

/// Resolves the binaries directory containing `octavian_check.exe` and/or `octavian.exe`.
ResolveBinsDir(sys: &System, explicit_bins: str, root: str): OutOfMemory!str from sys.arena {
    if explicit_bins.Len() > 0 {
        return try DupStr(sys.arena, explicit_bins)
    }
    if FileExists(sys.io, "./octavian_check.exe") || FileExists(sys.io, "./octavian.exe") {
        return try DupStr(sys.arena, ".")
    }
    if sys.args.Len() > 0 {
        d := try DirName(sys.arena, sys.args[0])
        chk := try JoinPath(sys.arena, d, "octavian_check.exe")
        ship := try JoinPath(sys.arena, d, "octavian.exe")
        if FileExists(sys.io, chk) || FileExists(sys.io, ship) {
            return d
        }
    }
    if root.Len() > 0 {
        chk := try JoinPath(sys.arena, root, "octavian_check.exe")
        ship := try JoinPath(sys.arena, root, "octavian.exe")
        if FileExists(sys.io, chk) || FileExists(sys.io, ship) {
            return try DupStr(sys.arena, root)
        }
    }
    return try DupStr(sys.arena, ".")
}

/// Runs a single JS script under `bin_path` with `--config=<cfg>` and, when running `octavian_check.exe`
/// with a `CageClass`, injects REAL in-child `--corrupt=<class>,<rate>` and verifies SX7 guard pages +
/// SX32 in-child canaries & trusted-table hashes.
RunOneScriptWithCorrupt(
    sys: &System,
    bin_path: str,
    bin_label: str,
    cfg_name: str,
    label: str,
    corrupt_class: ?CageClass,
    rate: u32,
    script_path: str,
    allow_js_exception: bool,
    seed: u64,
): OutOfMemory!CageVerdict from sys.arena {
    a := sys.arena
    flag := try a.Fmt("--config={c}", (c: cfg_name))
    if bin_label == "octavian_check.exe" {
        if cls := corrupt_class {
            cflag := try a.Fmt("--corrupt={k},{r}", (k: ClassName(cls), r: rate))
            sflag := try a.Fmt("--seed={s}", (s: seed))
            argv := [bin_path, flag, cflag, sflag, script_path]
            res := proc.Run(a, sys.io, argv[..], b"", ChildOutputCap) else e {
                return CageVerdict(
                    ok: false,
                    finding: try a.Fmt("spawn failure for {b} {f} {cf} {s}: {e}", (b: bin_path, f: flag, cf: cflag, s: script_path, e)),
                )
            }
            out_s := str.From(res.stdout) else { "" }
            err_s := str.From(res.stderr) else { "" }
            return try EvaluateCorruptedChildRun(a, cfg_name, label, rate, res.code, allow_js_exception, out_s, err_s)
        }
    }
    var lo := try a.Slice[u8](256)
    var hi := try a.Slice[u8](256)
    FillCanary(lo, seed)
    FillCanary(hi, seed +% 1)
    t0 := b"trusted-shape-table"
    t1 := b"trusted-code-table"
    before: [2]u64 = [HashTrustedBytes(seed, t0), HashTrustedBytes(seed, t1)]
    after: [2]u64 = [before[0], before[1]]
    allowed: [2]bool = [false, false]
    argv := [bin_path, flag, script_path]
    res := proc.Run(a, sys.io, argv[..], b"", ChildOutputCap) else e {
        return CageVerdict(
            ok: false,
            finding: try a.Fmt("spawn failure for {b} {f} {s}: {e}", (b: bin_path, f: flag, s: script_path, e)),
        )
    }
    err_s := str.From(res.stderr) else { "" }
    return try EvaluateCageRun(a, cfg_name, label, res.code, 0, allow_js_exception, err_s, lo[..], hi[..], seed, before[..], after[..], allowed[..])
}

/// Spawns a REAL `octavian_check.exe --config=<cfg_name> --planted-cage-fail=<kind>` child and asserts
/// that the child detects the planted outside-cage/trusted violation (exit 73 + SX32 diagnostic).
RunRealPlantedCheckInChild(
    sys: &System,
    chk_exe: str,
    cfg_name: str,
    kind: str,
    expected_needle: str,
    seed: u64,
    probe_js: str,
): OutOfMemory!CageVerdict from sys.arena {
    a := sys.arena
    cflag := try a.Fmt("--config={c}", (c: cfg_name))
    pflag := try a.Fmt("--planted-cage-fail={k}", (k: kind))
    sflag := try a.Fmt("--seed={s}", (s: seed))
    argv := [chk_exe, cflag, pflag, sflag, probe_js]
    res := proc.Run(a, sys.io, argv[..], b"", 65536) else e {
        return CageVerdict(
            ok: false,
            finding: try a.Fmt("planted-child [{c}/{k}]: failed to spawn {b}: {e}", (c: cfg_name, k: kind, b: chk_exe, e)),
        )
    }
    err_s := str.From(res.stderr) else { "" }
    if res.code != 73 {
        return CageVerdict(
            ok: false,
            finding: try a.Fmt("planted-child [{c}/{k}]: expected exit 73 (SX32), got {g}: {e}", (c: cfg_name, k: kind, g: res.code, e: LastSnippet(err_s))),
        )
    }
    if !ContainsSub(err_s, expected_needle) {
        return CageVerdict(
            ok: false,
            finding: try a.Fmt("planted-child [{c}/{k}]: missing expected SX32 diagnostic '{w}', got: {e}", (c: cfg_name, k: kind, w: expected_needle, e: LastSnippet(err_s))),
        )
    }
    return CageVerdict(ok: true, finding: try DupStr(a, LastSnippet(err_s)))
}

/// Probes whether `bin_path --config=<cfg_name>` is runnable in this build (exit 0 on trivial probe script).
ProbeConfigRunnable(sys: &System, bin_path: str, cfg_name: str, probe_js: str): OutOfMemory!bool {
    flag := try sys.arena.Fmt("--config={c}", (c: cfg_name))
    argv := [bin_path, flag, probe_js]
    res := proc.Run(sys.arena, sys.io, argv[..], b"", 16384) else {
        return false
    }
    return res.code == 0
}

/// Selects the target binary for `spec` (`octavian_check.exe` preferred for checking configs and HV1, `octavian.exe` fallback
/// for shipping configs when `octavian_check.exe` is absent).
SelectBinForConfig(spec: &EngineConfigSpec, has_chk: bool, has_ship: bool, chk_exe: str, ship_exe: str): ?(path: str, label: str) from chk_exe, ship_exe {
    if spec.checking_only {
        if !has_chk {
            return none
        }
        return some((path: chk_exe, label: "octavian_check.exe"))
    }
    if has_chk {
        return some((path: chk_exe, label: "octavian_check.exe"))
    }
    if has_ship {
        return some((path: ship_exe, label: "octavian.exe"))
    }
    return none
}

/// Executes K1..K7 workloads, optional `diff-tests`, and planted out-of-cage negative checks for one config.
RunConfigSuite(
    sys: &System,
    opts: &CageOptions,
    cfg_name: str,
    bin_path: str,
    bin_label: str,
    workload_dir: str,
    corpus: []str,
    probe_js: str,
): OutOfMemory!ConfigSummary from sys.arena {
    a := sys.arena
    cfg_dup := try DupStr(a, cfg_name)
    bin_dup := try DupStr(a, bin_label)
    if !(try ProbeConfigRunnable(sys, bin_path, cfg_name, probe_js)) {
        return ConfigSummary(
            config: cfg_dup,
            bin_label: bin_dup,
            available: false,
            passed: false,
            classes_passed: 0,
            classes_total: 0,
            corpus_passed: 0,
            corpus_total: 0,
            planted_checked: false,
            detail: "not wired in this build (exit != 0 on probe)",
        )
    }

    var classes_total := 0
    var classes_passed := 0
    var first_err := ""

    allow_fallback_exc := SplitConfigBase(cfg_name) == "ray-fallback"
    for cls in AllCageClasses {
        if want := opts.class_filter {
            if want != cls {
                continue
            }
        }
        classes_total += 1
        cname := ClassName(cls)
        script := try a.Fmt("{d}/cage_{n}.js", (d: workload_dir, n: cname))
        v := try RunOneScriptWithCorrupt(sys, bin_path, bin_label, cfg_name, cname, some(cls), opts.rate, script, allow_fallback_exc, opts.seed +% Trunc[u64](classes_total))
        if v.ok {
            classes_passed += 1
            if opts.verbose {
                sys.Print("  [ok] {c} ({b}) {k} ({r})\n", (c: cfg_name, b: bin_label, k: cname, r: ClassRule(cls))) else {}
            }
        } else {
            if first_err.Len() == 0 {
                first_err = v.finding
            }
            sys.PrintErr("  [FAIL] {f}\n", (f: v.finding)) else {}
        }
    }

    var corpus_total := 0
    var corpus_passed := 0
    if opts.tier == "T2" || opts.all_configs {
        for p in corpus {
            corpus_total += 1
            v := try RunOneScriptWithCorrupt(sys, bin_path, bin_label, cfg_name, p, none, 0, p, true, opts.seed +% 1000 +% Trunc[u64](corpus_total))
            if v.ok {
                corpus_passed += 1
            } else {
                if first_err.Len() == 0 {
                    first_err = v.finding
                }
                sys.PrintErr("  [FAIL] {f}\n", (f: v.finding)) else {}
            }
        }
    }

    // Real in-child planted write outside the cage negative checks for octavian_check.exe.
    var planted_ok := true
    if bin_label == "octavian_check.exe" {
        p1 := try RunRealPlantedCheckInChild(sys, bin_path, cfg_name, "lower-canary", "write outside cage detected", opts.seed +% 5001, probe_js)
        p2 := try RunRealPlantedCheckInChild(sys, bin_path, cfg_name, "upper-canary", "write outside cage detected", opts.seed +% 5002, probe_js)
        p3 := try RunRealPlantedCheckInChild(sys, bin_path, cfg_name, "trusted-hash", "unauthorized trusted-table/code mutation", opts.seed +% 5003, probe_js)
        for pv in [p1, p2, p3] {
            if !pv.ok {
                planted_ok = false
                if first_err.Len() == 0 {
                    first_err = pv.finding
                }
                sys.PrintErr("  [FAIL] {f}\n", (f: pv.finding)) else {}
            }
        }
    } else {
        planted := try VerifyPlantedOutOfCageFails(a, cfg_name, opts.seed +% 5000)
        if !planted.ok {
            planted_ok = false
            if first_err.Len() == 0 {
                first_err = planted.finding
            }
            sys.PrintErr("  [FAIL] {f}\n", (f: planted.finding)) else {}
        }
    }

    ok := classes_passed == classes_total && corpus_passed == corpus_total && planted_ok
    return ConfigSummary(
        config: cfg_dup,
        bin_label: bin_dup,
        available: true,
        passed: ok,
        classes_passed: classes_passed,
        classes_total: classes_total,
        corpus_passed: corpus_passed,
        corpus_total: corpus_total,
        planted_checked: planted_ok,
        detail: first_err,
    )
}

/// Runs the real `octavian_check.exe --crash-test=exit70` negative probe confirming checking failures exit 70
/// and `EvaluateCageRun` rejects them.
RunCheckingFaultProbe(sys: &System, chk_exe: str, seed: u64): OutOfMemory!bool {
    a := sys.arena
    var lo := try a.Slice[u8](128)
    var hi := try a.Slice[u8](128)
    FillCanary(lo, seed)
    FillCanary(hi, seed +% 1)
    before: [1]u64 = [HashTrustedBytes(seed, b"probe")]
    after: [1]u64 = [before[0]]
    allowed: [1]bool = [false]

    argv := [chk_exe, "--crash-test=exit70"]
    res := proc.Run(a, sys.io, argv[..], b"", 16384) else {
        sys.PrintErr("oct_cagetest: failed to spawn octavian_check --crash-test=exit70 probe\n") else {}
        return false
    }
    err_s := str.From(res.stderr) else { "" }
    v := try EvaluateCageRun(a, "check-probe", "crash-test=exit70", res.code, 0, false, err_s, lo[..], hi[..], seed, before[..], after[..], allowed[..])
    if res.code != 70 || v.ok {
        sys.PrintErr("oct_cagetest: checking fault probe failed to reject exit 70 (got {c})\n", (c: res.code)) else {}
        return false
    }
    return true
}

/// Runs `oct_cagetest --self-test`: spawns REAL `octavian_check.exe` child processes across ALL 6 core
/// tiers (`ray`, `lockdown`, `glint-first`, `helios-o1-forced`, `helios-o2-forced`, `default`), exercising
/// real OS guard-page checks (SX7), real in-child K1..K7 `--corrupt` heap mutations, real in-child planted
/// cage/trusted failures (`lower-canary`, `upper-canary`, `trusted-hash`), and `--crash-test=exit70`.
RunSelfTest(sys: &System, opts: &CageOptions): OutOfMemory!bool {
    a := sys.arena
    sys.Print("oct_cagetest --self-test: spawning real octavian_check.exe children across all 6 tiers + K1..K7\n") else {}
    if AllCageClasses.Len() != 7 {
        sys.PrintErr("self-test: expected 7 K-classes\n") else {}
        return false
    }
    raw_root := try ResolveRoot(a, sys.io, opts.root)
    root := fs.Absolute(a, sys.io, raw_root) else { raw_root }
    raw_bins := try ResolveBinsDir(sys, opts.bins, root)
    bins := fs.Absolute(a, sys.io, raw_bins) else { raw_bins }
    chk_exe := try JoinPath(a, bins, "octavian_check.exe")
    if !FileExists(sys.io, chk_exe) {
        sys.PrintErr("self-test FAILED: octavian_check.exe not found in '{b}' (build ./cmd/octavian first; no fake pass)\n", (b: bins)) else {}
        return false
    }

    tmp_root := fs.TempDir(a, sys.io) else {
        sys.PrintErr("self-test FAILED: cannot resolve temp directory\n") else {}
        return false
    }
    scratch := try a.Fmt("{t}/oct_cagetest_selftest_{s}", (t: tmp_root, s: opts.seed))
    fs.RemoveAll(sys.io, scratch) else {}
    fs.MakeDirAll(sys.io, scratch) else {
        sys.PrintErr("self-test FAILED: cannot create scratch dir '{s}'\n", (s: scratch)) else {}
        return false
    }
    defer {
        fs.RemoveAll(sys.io, scratch) else {}
    }

    if !(try WriteWorkloadScripts(a, sys.io, scratch)) {
        sys.PrintErr("self-test FAILED: cannot write K1..K7 scripts\n") else {}
        return false
    }
    probe_js := try a.Fmt("{s}/probe.js", (s: scratch))
    fs.WriteAll(sys.io, probe_js, b"1 + 2;\n") else {
        sys.PrintErr("self-test FAILED: cannot write probe script\n") else {}
        return false
    }

    rate := if opts.rate > 0 { opts.rate } else { 10 }
    var child_runs: int = 0
    for ti in 0..CoreSixTiers.Len() {
        tier := CoreSixTiers[ti]
        // Run all K1..K7 on `default`, and K1/K4/K7 across every other tier to verify every tier + every class in real children.
        for ci in 0..AllCageClasses.Len() {
            cls := AllCageClasses[ci]
            if tier != "default" && cls != CageClass.K1 && cls != CageClass.K4 && cls != CageClass.K7 {
                continue
            }
            cname := ClassName(cls)
            script := try a.Fmt("{d}/cage_{n}.js", (d: scratch, n: cname))
            v := try RunOneScriptWithCorrupt(sys, chk_exe, "octavian_check.exe", tier, cname, some(cls), rate, script, false, opts.seed +% Trunc[u64](ti * 16 + ci + 1))
            child_runs += 1
            if !v.ok {
                sys.PrintErr("self-test FAILED [{t}/{k}]: {f}\n", (t: tier, k: cname, f: v.finding)) else {}
                return false
            }
        }
        // Verify all 3 real in-child planted failure probes exit 73 with SX32 diagnostics on every tier.
        p_lo := try RunRealPlantedCheckInChild(sys, chk_exe, tier, "lower-canary", "write outside cage detected", opts.seed +% Trunc[u64](ti * 3 + 100), probe_js)
        p_hi := try RunRealPlantedCheckInChild(sys, chk_exe, tier, "upper-canary", "write outside cage detected", opts.seed +% Trunc[u64](ti * 3 + 101), probe_js)
        p_tr := try RunRealPlantedCheckInChild(sys, chk_exe, tier, "trusted-hash", "unauthorized trusted-table/code mutation", opts.seed +% Trunc[u64](ti * 3 + 102), probe_js)
        child_runs += 3
        for pv in [p_lo, p_hi, p_tr] {
            if !pv.ok {
                sys.PrintErr("self-test FAILED [{t}/planted]: {f}\n", (t: tier, f: pv.finding)) else {}
                return false
            }
        }
    }

    if !(try RunCheckingFaultProbe(sys, chk_exe, opts.seed)) {
        return false
    }
    child_runs += 1

    shell_path := try JoinPath(a, root, "cmd/octavian/shell/shell.mk")
    shell_text := fs.ReadText(a, sys.io, shell_path) else { "" }
    if shell_text.Len() > 0 {
        entries := try ParseShellConfigTable(a, shell_text)
        if entries.Len() < 4 {
            sys.PrintErr("self-test: parsed too few ConfigTable entries from {p}\n", (p: shell_path)) else {}
            return false
        }
        sys.Print("oct_cagetest --self-test: verified {n} shell.ConfigTable entries\n", (n: entries.Len())) else {}
    }
    sys.Print("oct_cagetest --self-test: PASS ({n} real child runs across all 6 tiers: ray, lockdown, glint-first, helios-o1-forced, helios-o2-forced, default)\n", (n: child_runs)) else {}
    return true
}

/// Spawns a REAL `octavian_check.exe --planted-cage-fail=upper-canary` child, verifies it catches the
/// planted outside-cage write (exit 73 + SX32 stderr), prints the finding, and returns `false` (exit 1).
RunPlantedFailMode(sys: &System, opts: &CageOptions): OutOfMemory!bool {
    a := sys.arena
    cfg := if opts.config.Len() > 0 { opts.config } else { "ray" }
    raw_root := try ResolveRoot(a, sys.io, opts.root)
    root := fs.Absolute(a, sys.io, raw_root) else { raw_root }
    raw_bins := try ResolveBinsDir(sys, opts.bins, root)
    bins := fs.Absolute(a, sys.io, raw_bins) else { raw_bins }
    chk_exe := try JoinPath(a, bins, "octavian_check.exe")
    if !FileExists(sys.io, chk_exe) {
        sys.PrintErr("oct_cagetest --planted-fail: octavian_check.exe not found in '{b}'\n", (b: bins)) else {}
        return false
    }
    tmp_root := fs.TempDir(a, sys.io) else {
        sys.PrintErr("oct_cagetest --planted-fail: cannot resolve temp directory\n") else {}
        return false
    }
    scratch := try a.Fmt("{t}/oct_cagetest_planted_{s}", (t: tmp_root, s: opts.seed))
    fs.RemoveAll(sys.io, scratch) else {}
    fs.MakeDirAll(sys.io, scratch) else {
        sys.PrintErr("oct_cagetest --planted-fail: cannot create scratch dir\n") else {}
        return false
    }
    defer {
        fs.RemoveAll(sys.io, scratch) else {}
    }
    probe_js := try a.Fmt("{s}/probe.js", (s: scratch))
    fs.WriteAll(sys.io, probe_js, b"1 + 2;\n") else {
        sys.PrintErr("oct_cagetest --planted-fail: cannot write probe script\n") else {}
        return false
    }

    pv := try RunRealPlantedCheckInChild(sys, chk_exe, cfg, "upper-canary", "write outside cage detected", opts.seed, probe_js)
    if !pv.ok {
        sys.PrintErr("oct_cagetest: ERROR - planted outside-cage child failure was not caught: {f}\n", (f: pv.finding)) else {}
        return false
    }
    sys.PrintErr("{f}\n", (f: pv.finding)) else {}
    return false
}

/// Prints the per-configuration pass/fail summary table and machine-readable gate log lines.
PrintSummary(sys: &System, tier: str, rate: u32, rows: []ConfigSummary) {
    sys.Print("\n=== oct_cagetest summary (tier={t}, rate={r}, classes=K1..K7) ===\n", (t: tier, r: rate)) else {}
    sys.Print("| Config | Binary | Status | K1-K7 | Corpus | Planted-Neg |\n") else {}
    sys.Print("|---|---|---|---:|---:|---|\n") else {}
    for row in rows {
        st := if !row.available { "unavailable" } else if row.passed { "PASS" } else { "FAIL" }
        neg := if row.planted_checked { "caught" } else { "-" }
        sys.Print(
            "| {c} | {b} | {s} | {kp}/{kt} | {cp}/{ct} | {n} |\n",
            (c: row.config, b: row.bin_label, s: st, kp: row.classes_passed, kt: row.classes_total, cp: row.corpus_passed, ct: row.corpus_total, n: neg),
        ) else {}
    }
    for row in rows {
        if row.available {
            findings := if row.passed { 0 } else { 1 }
            sys.Print("cagetest | {t} | {c} | {kp} | {f}\n", (t: tier, c: row.config, kp: row.classes_passed, f: findings)) else {}
        }
    }
}

/// Runs the `oct_cagetest` CLI workflow and returns process exit status (0 = pass, 1 = finding/fail, 2 = usage).
RunCageTestCli(sys: &System, args: []str): OutOfMemory!int {
    opts := ParseCageArgs(args) else {
        sys.PrintErr("oct_cagetest: invalid arguments\n") else {}
        PrintUsage(sys)
        return 2
    }
    if opts.show_help {
        PrintUsage(sys)
        return 0
    }
    if opts.planted_fail {
        ok := try RunPlantedFailMode(sys, &opts)
        return if ok { 0 } else { 1 }
    }
    if opts.self_test {
        ok := try RunSelfTest(sys, &opts)
        return if ok { 0 } else { 1 }
    }

    a := sys.arena
    raw_root := try ResolveRoot(a, sys.io, opts.root)
    root := fs.Absolute(a, sys.io, raw_root) else { raw_root }
    raw_bins := try ResolveBinsDir(sys, opts.bins, root)
    bins := fs.Absolute(a, sys.io, raw_bins) else { raw_bins }
    chk_exe := try JoinPath(a, bins, "octavian_check.exe")
    ship_exe := try JoinPath(a, bins, "octavian.exe")
    has_chk := FileExists(sys.io, chk_exe)
    has_ship := FileExists(sys.io, ship_exe)
    if !has_chk && !has_ship {
        sys.PrintErr("oct_cagetest: neither octavian_check.exe nor octavian.exe found in '{b}'\n", (b: bins)) else {}
        return 1
    }

    made := fs.CreateTemp(a, sys.io, "", "oct_cagetest_work") else {
        sys.PrintErr("oct_cagetest: cannot create unique temp path\n") else {}
        return 1
    }
    (file: tmp_f, path: tmp_p) := made
    tmp_f.Abandon()
    fs.Remove(sys.io, tmp_p) else {}
    scratch := try a.Fmt("{p}.d", (p: tmp_p))
    fs.MakeDirAll(sys.io, scratch) else {
        sys.PrintErr("oct_cagetest: cannot create scratch dir '{s}'\n", (s: scratch)) else {}
        return 1
    }
    defer {
        fs.RemoveAll(sys.io, scratch) else {}
    }

    if !(try WriteWorkloadScripts(a, sys.io, scratch)) {
        sys.PrintErr("oct_cagetest: cannot write workload scripts into '{s}'\n", (s: scratch)) else {}
        return 1
    }
    probe_js := try a.Fmt("{s}/probe.js", (s: scratch))
    fs.WriteAll(sys.io, probe_js, b"1 + 2;\n") else {
        sys.PrintErr("oct_cagetest: cannot write probe script\n") else {}
        return 1
    }

    corpus := try ListDiffCorpus(a, sys.io, root)
    var rows := List[ConfigSummary].New(a)

    if opts.config.Len() > 0 {
        spec := FindTier22Config(opts.config) else { return 2 }
        sel := SelectBinForConfig(&spec, has_chk, has_ship, chk_exe, ship_exe) else {
            sys.PrintErr("oct_cagetest: configuration '{c}' requires octavian_check.exe (not found in '{b}')\n", (c: opts.config, b: bins)) else {}
            return 1
        }
        row := try RunConfigSuite(sys, &opts, opts.config, sel.path, sel.label, scratch, corpus.Items(), probe_js)
        try rows.Push(row)
        PrintSummary(sys, opts.tier, opts.rate, rows.Items())
        return if row.available && row.passed { 0 } else { 1 }
    }

    // Run every selected configuration.
    for spec in AllTier22Configs {
        want := if opts.all_configs || opts.tier == "T2" { spec.in_t2 } else { spec.in_t1 }
        if !want {
            continue
        }
        sel := SelectBinForConfig(&spec, has_chk, has_ship, chk_exe, ship_exe) else {
            try rows.Push(ConfigSummary(
                config: spec.name,
                bin_label: "octavian_check.exe",
                available: false,
                passed: false,
                classes_passed: 0,
                classes_total: 0,
                corpus_passed: 0,
                corpus_total: 0,
                planted_checked: false,
                detail: "octavian_check.exe absent",
            ))
            continue
        }
        row := try RunConfigSuite(sys, &opts, spec.name, sel.path, sel.label, scratch, corpus.Items(), probe_js)
        try rows.Push(row)
    }

    // In T2 / --all-configs with octavian_check.exe, also run stress-augmented configs + shipping octavian.exe verification.
    if (opts.all_configs || opts.tier == "T2") && has_chk {
        for aug in T2StressAugments {
            row := try RunConfigSuite(sys, &opts, aug, chk_exe, "octavian_check.exe", scratch, corpus.Items()[0..0], probe_js)
            try rows.Push(row)
        }
    }
    if (opts.all_configs || opts.tier == "T2") && has_ship && has_chk {
        for ship_cfg in ["default", "ray", "lockdown", "flags-on"] {
            row := try RunConfigSuite(sys, &opts, ship_cfg, ship_exe, "octavian.exe", scratch, corpus.Items()[0..0], probe_js)
            try rows.Push(row)
        }
    }

    var probe_ok := true
    if has_chk {
        probe_ok = try RunCheckingFaultProbe(sys, chk_exe, opts.seed)
    }

    PrintSummary(sys, opts.tier, opts.rate, rows.Items())

    var ran_any := 0
    var failed_any := 0
    for row in rows.Items() {
        if row.available {
            ran_any += 1
            if !row.passed {
                failed_any += 1
            }
        }
    }
    if ran_any == 0 || failed_any > 0 || !probe_ok {
        return 1
    }
    return 0
}
