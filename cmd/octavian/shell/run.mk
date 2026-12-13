// Why: Implements script, `-e`/`--eval`, `--inspect`, and `--test262` execution modes on top of the `octavian` public API.
// What: `RunArgs`, `NoRunArgs`, `FlagProposalNames`, `AllFlagProposals`, `ParseRunFlag`, `ValidProposals`, `EffectiveProposals`, `EffectiveTierMode`, `EffectiveTimeoutMs`, `RunClusterOptions`, `RunMode`, `DumpTierStats`, `FlushOutput`, and `ReportFailure`.
// How: Translates CLI flags into `octavian.ClusterOptions`, enters an agent with optional watchdog/deadline timeouts, drains jobs, flushes host output before errors, and maps outcomes to shell exit statuses.

import octavian
import std.atomic
import std.fs
import std.websocket

/// Run mode's options.
export struct RunArgs {
    /// The script `octavian file.js` runs; empty for none.
    export script: str
    /// Inline script text supplied via `-e <code_str>` / `--eval <code_str>`; empty for none.
    export eval_src: str
    /// True when `-e` / `--eval` was supplied.
    export has_eval: bool
    /// The script's own arguments, after its path.
    export script_args: []str
    /// `--seed=<n>`: fixes the cluster secret (hash seeds) and the job order (03 section 9).
    export seed: ?u64
    /// `--timeout=<ms>`: the watchdog's limit for the whole run; 0 for none.
    export timeout_ms: u32
    /// `--deadline=<ms>`: hard execution deadline in milliseconds (0 for none).
    export deadline_ms: u32
    /// `--tiers=<list>`: comma-separated tier names (`ray`, `glint`, `helios-o1`, `helios-o2`).
    export tiers: str
    /// `--dump=bytecode`: print each compiled function's bytecode before running.
    export dump_bytecode: bool
    /// `--dump=tier-stats`: print live Ray/Glint/Helios/OSR/deopt/Regex-JIT stats on stderr.
    export dump_tier_stats: bool
    /// `--module`: evaluate script as an ES module.
    export module_mode: bool
    /// `--test262`: serve the test262 worker protocol on the standard streams.
    export test262: bool
    /// `--nursery=<blocks>`: the agent's nursery fixed at that many 32 KiB blocks; 0 for the adaptive
    /// size.
    export nursery_blocks: u32
    /// `--lockdown`: every cluster the shell creates runs in Ray-only lockdown with zero code memory.
    export lockdown: bool
    /// `--proposals=<list>`: comma-separated `flag`-status Test262 proposal features; empty for none.
    export proposals: str
    /// `--experimental-structs`: enable Stage 2 `shared struct` declarations.
    export experimental_structs: bool
    /// `--mutex-policy=barging|fifo`: `Atomics.Mutex` contended wakeup policy.
    export mutex_policy: octavian.MutexPolicy
    /// `--spectre-index-mask`: mask elements and typed-array indexes after bounds checks.
    export spectre_index_mask: bool
    /// `--inspect[=[host:]port]`: start the CDP WebSocket inspector server.
    export inspect: bool
    /// `--inspect-brk[=[host:]port]`: start the CDP WebSocket inspector and break before user code.
    export inspect_brk: bool
    /// Host bind address for `--inspect` / `--inspect-brk` (default `"127.0.0.1"`).
    export inspect_host: str
    /// TCP port for `--inspect` / `--inspect-brk` (default `9229`; `0` binds an ephemeral port).
    export inspect_port: u16
}

/// No run-mode option given.
export const NoRunArgs: RunArgs = RunArgs(
    script: "",
    eval_src: "",
    has_eval: false,
    script_args: [],
    seed: none,
    timeout_ms: 0,
    deadline_ms: 0,
    tiers: "",
    dump_bytecode: false,
    dump_tier_stats: false,
    module_mode: false,
    test262: false,
    nursery_blocks: 0,
    lockdown: false,
    proposals: "",
    experimental_structs: false,
    mutex_policy: octavian.MutexPolicy.Barging,
    spectre_index_mask: false,
    inspect: false,
    inspect_brk: false,
    inspect_host: "127.0.0.1",
    inspect_port: 9229,
)

/// Bounds of a nursery size in blocks (mirroring `oct_heap.tuning`'s `NurseryMinBlocks` and
/// `NurseryMaxBlocks`, which the shell does not import).
const NurseryMinBlocks: u32 = 8
const NurseryMaxBlocks: u32 = 512

// The tiers `--tiers` may name.
const TierNames: [4]str = ["ray", "glint", "helios-o1", "helios-o2"]

/// The `flag`-status Test262 proposal features.
export const FlagProposalNames: [8]str = [
    "ShadowRealm",
    "decorators",
    "source-phase-imports",
    "source-phase-imports-module-source",
    "import-defer",
    "import-text",
    "nonextensible-applies-to-private",
    "await-dictionary",
]

/// Comma-separated list of every `flag`-status feature for `flags-on`.
export const AllFlagProposals: str = "ShadowRealm,decorators,source-phase-imports,source-phase-imports-module-source,import-defer,import-text,nonextensible-applies-to-private,await-dictionary"

/// Parses one run-mode flag into `run`; false for a flag this table does not hold or a bad value (status 2).
export ParseRunFlag(arg: str into run, run: mut RunArgs): bool {
    if HasPrefix(arg, "--seed=") {
        v := ParseU64Decimal(arg[7..arg.Len()]) else {
            return false
        }
        run.seed = some(v)
        return true
    }
    if HasPrefix(arg, "--timeout=") {
        ms := ParseU32Decimal(arg[10..arg.Len()]) else {
            return false
        }
        run.timeout_ms = ms
        return true
    }
    if HasPrefix(arg, "--deadline=") {
        ms := ParseU32Decimal(arg[11..arg.Len()]) else {
            return false
        }
        run.deadline_ms = ms
        return true
    }
    if HasPrefix(arg, "--tiers=") {
        val := arg[8..arg.Len()]
        if !ValidTiers(val) {
            return false
        }
        run.tiers = val
        return true
    }
    if HasPrefix(arg, "--proposals=") {
        val := arg[12..arg.Len()]
        if !ValidProposals(val) {
            return false
        }
        run.proposals = val
        return true
    }
    if HasPrefix(arg, "--mutex-policy=") {
        val := arg[15..arg.Len()]
        if val == "barging" {
            run.mutex_policy = octavian.MutexPolicy.Barging
            return true
        }
        if val == "fifo" {
            run.mutex_policy = octavian.MutexPolicy.Fifo
            return true
        }
        return false
    }
    if arg == "--dump=bytecode" {
        run.dump_bytecode = true
        return true
    }
    if arg == "--dump=tier-stats" {
        run.dump_tier_stats = true
        return true
    }
    if arg == "--module" {
        run.module_mode = true
        return true
    }
    if arg == "--test262" {
        run.test262 = true
        return true
    }
    if arg == "--lockdown" {
        run.lockdown = true
        return true
    }
    if arg == "--experimental-structs" {
        run.experimental_structs = true
        return true
    }
    if arg == "--spectre-index-mask" {
        run.spectre_index_mask = true
        return true
    }
    if arg == "--inspect" {
        run.inspect = true
        run.inspect_host = "127.0.0.1"
        run.inspect_port = 9229
        return true
    }
    if HasPrefix(arg, "--inspect=") {
        if !ParseInspectEndpoint(arg[10..arg.Len()], run) {
            return false
        }
        run.inspect = true
        return true
    }
    if arg == "--inspect-brk" {
        run.inspect_brk = true
        run.inspect_host = "127.0.0.1"
        run.inspect_port = 9229
        return true
    }
    if HasPrefix(arg, "--inspect-brk=") {
        if !ParseInspectEndpoint(arg[14..arg.Len()], run) {
            return false
        }
        run.inspect_brk = true
        return true
    }
    if HasPrefix(arg, "--nursery=") {
        // Valid range is 8 to 512 blocks; any other count is a usage error, not a silent clamp.
        blocks := ParseU32Decimal(arg[10..arg.Len()]) else {
            return false
        }
        if blocks < NurseryMinBlocks || blocks > NurseryMaxBlocks {
            return false
        }
        run.nursery_blocks = blocks
        return true
    }
    return false
}

// True when `list` is a nonempty comma list of entries in `allowed`.
ValidCommaList(list: str, allowed: []str): bool {
    if list.Len() == 0 {
        return false
    }
    var start := 0
    for i in 0..list.Len() + 1 {
        if i == list.Len() || list.Byte(i) == b',' {
            if !InStrTable(list[start..i], allowed) {
                return false
            }
            start = i + 1
        }
    }
    return true
}

InStrTable(name: str, allowed: []str): bool {
    for item in allowed {
        if item == name {
            return true
        }
    }
    return false
}

// True when `list` is a nonempty comma list of TierNames.
ValidTiers(list: str): bool {
    return ValidCommaList(list, TierNames[..])
}

/// True when `list` is a nonempty comma list of `FlagProposalNames`.
export ValidProposals(list: str): bool {
    return ValidCommaList(list, FlagProposalNames[..])
}

/// Returns the effective comma-separated proposal list for `parsed`: `AllFlagProposals` under `--config=flags-on`,
/// otherwise `parsed.run.proposals` from `--proposals=<list>`.
export EffectiveProposals(parsed: &ParsedArgs): str from parsed {
    if parsed.config_name == "flags-on" {
        return AllFlagProposals
    }
    return parsed.run.proposals
}

ParseU64Decimal(s: str): ?u64 {
    bs := s.AsBytes()
    if bs.Len() == 0 || bs.Len() > 20 {
        return none
    }
    var acc: u64 = 0
    for b in bs {
        if b < b'0' || b > b'9' {
            return none
        }
        d := u64(b -% b'0')
        if acc > (0xFFFF_FFFF_FFFF_FFFF -% d) / 10 {
            return none
        }
        acc = acc *% 10 +% d
    }
    return some(acc)
}

/// Resolves the live `octavian.TierMode` from `--config=<name>` and `--tiers=<list>`.
export EffectiveTierMode(config_name: str, tiers_csv: str): octavian.TierMode {
    if tiers_csv.Len() > 0 {
        var has_glint := false
        var has_o1 := false
        var has_o2 := false
        var start := 0
        for i in 0..tiers_csv.Len() + 1 {
            if i == tiers_csv.Len() || tiers_csv.Byte(i) == b',' {
                tok := tiers_csv[start..i]
                if tok == "glint" {
                    has_glint = true
                } else if tok == "helios-o1" {
                    has_o1 = true
                } else if tok == "helios-o2" {
                    has_o2 = true
                }
                start = i + 1
            }
        }
        if !has_glint && !has_o1 && !has_o2 {
            return octavian.TierMode.RayOnly
        }
        if has_glint && !has_o1 && !has_o2 {
            return octavian.TierMode.GlintFirst
        }
        if has_o1 && !has_o2 {
            return octavian.TierMode.HeliosO1Forced
        }
        if !has_glint && !has_o1 && has_o2 {
            return octavian.TierMode.HeliosO2Forced
        }
        return octavian.TierMode.Default
    }
    if config_name == "ray" {
        return octavian.TierMode.RayOnly
    }
    if config_name == "glint-first" {
        return octavian.TierMode.GlintFirst
    }
    if config_name == "helios-o1-forced" {
        return octavian.TierMode.HeliosO1Forced
    }
    if config_name == "helios-o2-forced" {
        return octavian.TierMode.HeliosO2Forced
    }
    return octavian.TierMode.Default
}

/// Returns the tighter positive execution limit in ms across `--timeout` and `--deadline` (`0` for unlimited).
export EffectiveTimeoutMs(run: &RunArgs): u32 {
    if run.timeout_ms > 0 && run.deadline_ms > 0 {
        return if run.timeout_ms < run.deadline_ms { run.timeout_ms } else { run.deadline_ms }
    }
    if run.timeout_ms > 0 {
        return run.timeout_ms
    }
    return run.deadline_ms
}

/// The cluster options of a run: the frame loop is ray_gen's arms (`default`, `ray`, `glint-first`,
/// `helios-o1-forced`, `helios-o2-forced`, `lockdown`, `flags-on`), the checking root's fallback-only arms under
/// `--fallback-only` or `--config=ray-fallback`, or one dispatch shape's loop under `--dispatch=<shape>` or
/// `--config=ray-<shape>`; none when the run asks for a configuration this
/// bin does not link, or for two loops at once.
export RunClusterOptions(cfg: &BinConfig, parsed: &ParsedArgs): ?octavian.ClusterOptions from cfg {
    var opts := octavian.ClusterOptions.Default()
    opts.shared_memory = true
    name := parsed.config_name
    if parsed.ic_interpret || parsed.has_loop_guard_fail {
        return none
    }
    by_name := ShapeOfConfig(name)
    if parsed.dispatch != DispatchShape.Default && by_name != DispatchShape.Default && by_name != parsed.dispatch {
        return none
    }
    shape := if parsed.dispatch != DispatchShape.Default { parsed.dispatch } else { by_name }
    fallback := parsed.fallback_only || name == "ray-fallback"
    lockdown := parsed.run.lockdown || name == "lockdown"
    known_ship := name.Len() == 0 || name == "default" || name == "ray" || name == "lockdown" || name == "flags-on" ||
        name == "glint-first" || name == "helios-o1-forced" || name == "helios-o2-forced"
    if !known_ship && !fallback && by_name == DispatchShape.Default {
        return none
    }
    opts.lockdown = lockdown
    opts.tier_mode = EffectiveTierMode(name, parsed.run.tiers)
    // Validated proposal flags (`AllFlagProposals` under `--config=flags-on`, else
    // `parsed.run.proposals` from `--proposals=<list>`).
    opts.proposals = octavian.ParseClusterProposals(EffectiveProposals(parsed))
    // `--experimental-structs` enablement for Prism (`ParseOptions.experimental_structs`).
    opts.experimental_structs = parsed.run.experimental_structs
    // `--mutex-policy=barging|fifo` for `Atomics.Mutex`.
    opts.mutex_policy = parsed.run.mutex_policy
    // `--spectre-index-mask` enablement for JIT bounds-check masking.
    opts.spectre_index_mask = parsed.run.spectre_index_mask
    if fallback {
        if shape != DispatchShape.Default {
            return none
        }
        opts.frame_loop = cfg.fallback_loop else {
            return none
        }
        opts.use_env_ray = false
    } else if shape != DispatchShape.Default {
        loop_of := cfg.shape_loop else {
            return none
        }
        opts.frame_loop = loop_of(shape.TuningId()) else {
            return none
        }
        opts.use_env_ray = false
    }
    return some(opts)
}

// What a run's engine body reads and where it writes the run's status.
view struct RunJob {
    heap: &Heap
    fs_mod: &octavian.FsModuleHost
    out: &ScriptOutput
    ws: ?&websocket.Conn
    run: &RunArgs
    cluster: octavian.ClusterOptions
    name: str
    src: str
    /// `--gc-count`: print the agent's nursery collections on standard error after the run.
    gc_count: bool
    status: atomic.Atomic[u32]
}

/// Runs the script or the test262 worker `parsed` names and returns the shell ExitStatus.
export RunMode(sys: &System, cfg: &BinConfig, parsed: &ParsedArgs, opts: octavian.Options): ExitStatus {
    cluster := RunClusterOptions(cfg, parsed) else {
        sys.PrintErr("octavian: this bin does not link the requested configuration\n") else {}
        return ExitStatus.Usage
    }
    if parsed.run.test262 {
        return RunTest262(sys, &parsed.run, cluster, opts)
    }
    var name: str = parsed.run.script
    var src: str = ""
    if parsed.run.has_eval {
        name = "<eval>"
        src = parsed.run.eval_src
    } else {
        src = fs.ReadText(sys.arena, sys.io, parsed.run.script) else {
            sys.PrintErr("octavian: cannot read '{p}'\n", (p: parsed.run.script)) else {}
            return ExitStatus.Usage
        }
    }
    if parsed.run.inspect || parsed.run.inspect_brk {
        return RunInspectServer(sys, &parsed.run, name, src, cluster, opts, parsed.gc_count, none)
    }
    out := ScriptOutput(arena: sys.arena, io: sys.io, sys: some(sys), events: none)
    return RunEntry(&out, sys.heap, &parsed.run, name, src, cluster, opts, parsed.gc_count, none)
}

// The inspector and CLI share the same module loader, time budget,
// arguments, checkpoint and reporting path. Only the frame driver differs.
RunEntry(
    out: &ScriptOutput, heap: &Heap, run: &RunArgs, name: str, src: str,
    cluster: octavian.ClusterOptions, opts: octavian.Options, gc_count: bool, ws: ?&websocket.Conn,
): ExitStatus {
    var fs_mod := octavian.FsModuleHost.New(heap)
    defer fs_mod.Close()
    if !fs_mod.ResetRoot(out.arena, out.io, name) {
        out.Diagnostic("octavian: cannot register module entry '{p}'\n", (p: name))
        return ExitStatus.Usage
    }
    job := RunJob(
        heap: heap, fs_mod: &fs_mod, out: out, ws: ws, run: run,
        cluster: cluster, name: name, src: src, gc_count: gc_count,
        status: atomic.Atomic[u32].New(StatusIndex(ExitStatus.Ok)),
    )
    octavian.Run[&RunJob](out.arena, out.io, opts, &job, RunScriptBody) else {
        return ExitStatus.Usage
    }
    // relaxed; octavian.Run joined the body that stored it
    return StatusOf(job.status.Load(atomic.Relaxed))
}

// ExitStatus through an atomic word.
StatusIndex(st: ExitStatus): u32 {
    return Trunc[u32](Cast[u64](st.Code()))
}

StatusOf(code: u32): ExitStatus {
    return match code {
        0 { ExitStatus.Ok }
        1 { ExitStatus.Uncaught }
        3 { ExitStatus.Syntax }
        4 { ExitStatus.Timeout }
        70 { ExitStatus.CheckFailed }
        _ { ExitStatus.Usage }
    }
}

// octavian.Run's body for a script: one cluster, its agent entered, the cluster closed.
RunScriptBody(e: mut octavian.Engine, sc: &Scope, job: &RunJob into sc) {
    _ = sc
    // The agent and its host hooks live for this entry. Keep their
    // arena separate from HTTP request buffers and the caller's output.
    var a := Arena.New(job.heap) else {
        // relaxed; octavian.Run joins this task before reading the status.
        job.status.Store(StatusIndex(ExitStatus.Usage), atomic.Relaxed)
        return
    }
    defer a.Free()
    var cl := e.NewCluster(&a, job.cluster) else {
        job.out.Error("octavian: cannot create a cluster\n")
        // relaxed; pairs with RunMode's relaxed Load, which octavian.Run's join orders after it
        job.status.Store(StatusIndex(ExitStatus.Usage), atomic.Relaxed)
        return
    }
    var j := job
    eff_to := EffectiveTimeoutMs(job.run)
    var hooks := octavian.NoEnterHooks
    hooks.module_hooks = some(job.fs_mod.Hooks())
    _ = cl.EnterWithHooksAndTimeout(&*e, &a, job.run.seed, hooks, eff_to, mut j, RunScriptInside) else {
        job.out.Error("octavian: cannot enter the agent\n")
        // relaxed; pairs with RunMode's relaxed Load, which octavian.Run's join orders after it
        job.status.Store(StatusIndex(ExitStatus.Usage), atomic.Relaxed)
    }
    cl.Close(e)
}

// Inside the agent: dump if asked, evaluate the script, drain its jobs, then report heap and tier stats.
RunScriptInside(w: mut octavian.Inside, job_ref: mut &RunJob) {
    job := *job_ref
    // relaxed; pairs with RunMode's relaxed Load, which octavian.Run's join orders after it
    job.status.Store(StatusIndex(RunScriptSteps(w, job)), atomic.Relaxed)
    if job.run.dump_tier_stats {
        DumpTierStats(&*w, job.out)
    }
    ReportHeap(w, job)
}

/// Formats and prints live Ray/Glint/Helios/OSR/deopt/Regex-JIT statistics to stderr (`--dump=tier-stats`).
DumpTierStats(w: &octavian.Inside, out: &ScriptOutput) {
    if st := w.TierStats() {
        out.Diagnostic(
            "tier-stats: glint_fns={gf} glint_entries={ge} helios_fns={hf} inlined_calls={inc} inline_resumes={ir} helios_entries={he} osr_entries={osr} deopts={ex} ic_stubs={ic} rx_compiled={rxc} rx_jit_runs={rxr} budget_ticks={bt}\n",
            (
                gf: st.glint_fns,
                ge: st.glint_entries,
                hf: st.helios_fns,
                inc: st.inlined_calls,
                ir: st.inline_resumes,
                he: st.helios_entries,
                osr: st.osr_entries,
                ex: st.exit_calls,
                ic: st.ic_stubs_compiled,
                rxc: st.rx_compiled,
                rxr: st.rx_jit_runs,
                bt: st.on_budget_calls,
            ),
        )
    } else {
        out.Error("tier-stats: mode=lockdown glint_fns=0 glint_entries=0 helios_fns=0 inlined_calls=0 inline_resumes=0 helios_entries=0 osr_entries=0 deopts=0 ic_stubs=0 rx_compiled=0 rx_jit_runs=0 budget_ticks=0\n")
    }
}

// The run's steps and their status (`--timeout`/`--deadline` enforced via `Cluster.EnterWithHooksAndTimeout` -> status 4).
RunScriptSteps(w: mut octavian.Inside, job: &RunJob): ExitStatus {
    w.InstallConsole() else {
        job.out.Error("octavian: cannot initialize the console\n")
        return ExitStatus.CheckFailed
    }
    w.SetScriptArgs(job.run.script_args) else err {
        return ReportFailure(w, job.out, err)
    }
    is_mod := job.run.module_mode || octavian.IsModuleEntry(job.name)
    if job.run.dump_bytecode {
        text := w.DumpBytecode(job.out.arena, job.name, job.src, is_mod) else {
            job.out.Diagnostic("octavian: cannot compile '{p}' for --dump\n", (p: job.name))
            return ExitStatus.Syntax
        }
        job.out.Write(text, false)
    }
    if ws := job.ws {
        status := InspectEntry(w, job, ws, is_mod)
        if status != ExitStatus.Ok {
            return status
        }
    } else {
        _ = (if is_mod {
            w.EvalModule(job.name, job.src, octavian.FsEntryId)
        } else {
            w.Eval(job.name, job.src)
        }) else err {
            FlushOutput(w, job.out)
            return ReportFailure(w, job.out, err)
        }
    }
    FlushOutput(w, job.out)
    w.MicrotaskCheckpoint() else err {
        FlushOutput(w, job.out)
        return ReportFailure(w, job.out, err)
    }
    FlushOutput(w, job.out)
    if is_mod {
        pending := w.ModulePending(octavian.FsEntryId) else err {
            return ReportFailure(w, job.out, err)
        }
        if pending {
            job.out.Diagnostic("octavian: top-level await did not settle in '{path}'\n", (path: job.name))
            return ExitStatus.Uncaught
        }
    }
    return ExitStatus.Ok
}

/// After the run: the nursery collections when `--gc-count` asked for them, and status 70 when a collection found
/// the heap broken or the checking bins' verifier failed after one.
ReportHeap(w: mut octavian.Inside, job: &RunJob) {
    if job.gc_count {
        job.out.Diagnostic("octavian: nursery collections: {n}\n", (n: w.CollectionCount()))
        job.out.Diagnostic("octavian: blocks held back by prototype pins: {n}\n", (n: w.PrototypePinnedBlocks()))
    }
    if w.HeapLost() {
        job.out.Error("octavian: the heap failed a check after a collection\n")
        // relaxed; pairs with RunMode's relaxed Load, which octavian.Run's join orders after it
        job.status.Store(StatusIndex(ExitStatus.CheckFailed), atomic.Relaxed)
    }
}

/// Flush both streams before reporting a failed evaluation. Keep order within each stream.
FlushOutput(w: mut octavian.Inside, dest: &ScriptOutput) {
    out := w.OutputText(dest.arena) else {
        dest.Error("octavian: out of memory formatting output\n")
        return
    }
    if out.Len() > 0 {
        dest.Write(out, false)
    }
    messages := w.DiagnosticText(dest.arena) else {
        dest.Error("octavian: out of memory formatting diagnostics\n")
        return
    }
    if messages.Len() > 0 {
        dest.Write(messages, true)
    }
    w.ClearOutput()
}

/// Reports a failed evaluation on standard error and returns its status: 3 for a throw in phase parse, 1
/// for an uncaught exception or a refused script, 4 for a termination.
ReportFailure(w: mut octavian.Inside, dest: &ScriptOutput, err: octavian.EvalError): ExitStatus {
    f := octavian.FailureOf(err)
    if f == octavian.Failure.ThrewParse || f == octavian.Failure.ThrewResolution || f == octavian.Failure.ThrewRuntime {
        line := w.TakeExceptionReport(dest.arena) else {
            "Uncaught exception\n"
        }
        dest.Error(line)
    } else if f == octavian.Failure.Refused {
        dest.Error("octavian: internal error: the engine refused the script\n")
    } else if f == octavian.Failure.OutOfMemory {
        dest.Error("octavian: out of memory\n")
    }
    return match f {
        .ThrewParse { ExitStatus.Syntax }
        .Terminated { ExitStatus.Timeout }
        _ { ExitStatus.Uncaught }
    }
}
