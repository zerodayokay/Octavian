// Why: Cluster IC stub caching and regex JIT execution need safe non-panicking controllers, yield-state machines, and TierHooks builders.
// What: TierIcMetrics, TierIcCompiled, TierIcCache, TierRxConfig, CompileRegexProgram, TierRxInstallObject, TierInstallRegex, TierRxYieldAction, TierRxSession, BuildTierHooks*, and TierDefaultHooks.
// How: Validates IC stubs before interning to prevent cache poisoning, enforces non-zero regex blinding keys, manages StackFull/Budget/TERM yields in TierRxSession, and wires safe TierHooks.

import icc
import layout
import oct_exec.ic
import oct_exec.regex
import oct_exec.runtime
import oct_heap.cx
import oct_heap.trusted
import oct_heap.word
import oct_platform.cpu
import masm_x64
import rx

/// Counters recorded by `TierIcCache` during IC template interning, compilation, linking, and relocation.
export struct TierIcMetrics {
    /// Total cache interning lookups performed for compiled IC records.
    export lookups: u64
    /// Lookups that reused an existing compiled template in `TemplateCache`.
    export cache_hits: u64
    /// Lookups that inserted a new template below the cluster cap.
    export cache_inserts: u64
    /// Lookups that hit the cluster template cap and fell back to `IcInterpret`.
    export interpret_fallbacks: u64
    /// Total IC templates compiled via `icc.CompileStubWithTargets`.
    export compiled_stubs: u64
    /// Total IC stub compilation failures rejected cleanly via `icc.IccError`.
    export compile_failures: u64
    /// Total stub chains linked via `icc.LinkStubChain`.
    export linked_chains: u64
    /// Total templates relocated into code buffers via `icc.RelocateTemplate`.
    export relocated_templates: u64
}

/// Result of compiling/interning one IC `StubRecord` through `TierIcCache`.
export view struct TierIcCompiled {
    /// Cache intern lookup outcome (`Hit`, `Inserted`, or `InterpretFallback`), or `Hit` at id 0 for generic/mega bailouts.
    export lookup: icc.CacheLookup
    /// Compiled x86-64 template, or `none` when `lookup.kind == CacheLookupKind.InterpretFallback`.
    export template: ?icc.CompiledTemplate
}

/// Per-cluster IC template compilation, interning, linking, and metrics controller over `icc.TemplateCache`.
export view struct TierIcCache {
    a: &Arena
    cache: icc.TemplateCache
    /// Target ABI for compiled IC stub templates.
    export abi: icc.IcAbi
    /// SharedStubs target slots and optional table-chaining configuration.
    export targets: icc.IcTargets
    /// When true, emits Spectre bounds-check index masks on IC `.LoadElem`/`.StoreElem` stubs.
    export spectre_index_mask: bool
    /// Cumulative IC compilation, caching, relocation, and linking metrics.
    export metrics: TierIcMetrics
}

EmptyIcMetrics(): TierIcMetrics {
    return TierIcMetrics(
        lookups: 0,
        cache_hits: 0,
        cache_inserts: 0,
        interpret_fallbacks: 0,
        compiled_stubs: 0,
        compile_failures: 0,
        linked_chains: 0,
        relocated_templates: 0,
    )
}

/// Creates a `TierIcCache` using the default 4,096 cluster template cap (`spectre_index_mask: false`).
export TierIcCache.New(a: &Arena, abi: icc.IcAbi, targets: icc.IcTargets): TierIcCache from a {
    return TierIcCache.NewWithOptions(a, abi, targets, false)
}

/// Creates a `TierIcCache` using the default 4,096 cluster template cap and explicit Spectre masking mode.
export TierIcCache.NewWithOptions(
    a: &Arena,
    abi: icc.IcAbi,
    targets: icc.IcTargets,
    spectre_index_mask: bool,
): TierIcCache from a {
    return TierIcCache(
        a: a,
        cache: icc.TemplateCache.New(a),
        abi: abi,
        targets: targets,
        spectre_index_mask: spectre_index_mask,
        metrics: EmptyIcMetrics(),
    )
}

/// Creates a `TierIcCache` with an explicit cap clamped to `[1, icc.MaxTemplates]` (`spectre_index_mask: false`).
export TierIcCache.NewWithCap(a: &Arena, abi: icc.IcAbi, targets: icc.IcTargets, cap: int): TierIcCache from a {
    return TierIcCache.NewWithCapAndOptions(a, abi, targets, cap, false)
}

/// Creates a `TierIcCache` with an explicit cap clamped to `[1, icc.MaxTemplates]` and Spectre masking mode.
export TierIcCache.NewWithCapAndOptions(
    a: &Arena,
    abi: icc.IcAbi,
    targets: icc.IcTargets,
    cap: int,
    spectre_index_mask: bool,
): TierIcCache from a {
    return TierIcCache(
        a: a,
        cache: icc.TemplateCache.NewWithCap(a, cap),
        abi: abi,
        targets: targets,
        spectre_index_mask: spectre_index_mask,
        metrics: EmptyIcMetrics(),
    )
}

/// Returns the number of interned IC templates currently held in the cache.
export TierIcCache.Len(&self): int {
    return self.cache.Len()
}

/// Returns the configured maximum template capacity of the cache.
export TierIcCache.Cap(&self): int {
    return self.cache.Cap()
}

/// Returns true once the template cache has reached its configured cluster cap.
export TierIcCache.IsFull(&self): bool {
    return self.cache.IsFull()
}

/// Validates, compiles, and interns `rec` from `ops_pool` using `icc.CompileStubWithOptions` and `icc.TemplateCache`.
/// Always validates and compiles BEFORE interning so failing compiles never pollute `TemplateCache` or `cache_inserts`.
/// On `InterpretFallback`, increments `interpret_fallbacks` and returns `template: none` without failing.
export TierIcCache.CompileRecord(
    mut self,
    out_arena: &Arena,
    rec: &ic.StubRecord,
    ops_pool: []u8,
): icc.IccError!TierIcCompiled from out_arena {
    ic_opts := icc.IcCompileOptions(spectre_index_mask: self.spectre_index_mask)
    if rec.case_id == ic.CaseGeneric || rec.case_id == ic.CaseMegamorphic {
        tmpl := icc.CompileStubWithOptions(out_arena, rec, ops_pool, self.abi, &self.targets, ic_opts) else err {
            self.metrics.compile_failures += 1
            fail err
        }
        self.metrics.compiled_stubs += 1
        lookup := icc.CacheLookup(kind: icc.CacheLookupKind.Hit, template_id: 0)
        return TierIcCompiled(lookup: lookup, template: some(tmpl))
    }
    ops := icc.DecodeStubOps(out_arena, rec, ops_pool) else err {
        self.metrics.compile_failures += 1
        fail err
    }
    wire := icc.EncodeStubOps(out_arena, ops.Items()) else err {
        self.metrics.compile_failures += 1
        fail err
    }
    tmpl := icc.CompileStubWithOptions(out_arena, rec, ops_pool, self.abi, &self.targets, ic_opts) else err {
        self.metrics.compile_failures += 1
        fail err
    }
    self.metrics.lookups += 1
    lookup := self.cache.Intern(self.a, self.abi, rec.kind, wire.Items()) else err {
        self.metrics.compile_failures += 1
        fail err
    }
    match lookup.kind {
        .Hit { self.metrics.cache_hits += 1 }
        .Inserted { self.metrics.cache_inserts += 1 }
        .InterpretFallback {
            self.metrics.interpret_fallbacks += 1
            return TierIcCompiled(lookup: lookup, template: none)
        }
    }
    self.metrics.compiled_stubs += 1
    return TierIcCompiled(lookup: lookup, template: some(tmpl))
}

/// Emits the `IcInterpret` bailout stub for fallback when the template cache is full.
export TierIcCache.CompileInterpretFallback(mut self, out_arena: &Arena): icc.IccError!icc.CompiledTemplate from out_arena {
    tmpl := icc.CompileInterpretBailout(out_arena, self.abi, &self.targets) else err {
        self.metrics.compile_failures += 1
        fail err
    }
    self.metrics.compiled_stubs += 1
    return tmpl
}

/// Relocates `tmpl` into `out_code` at `base` and increments `relocated_templates`.
export TierIcCache.Relocate(
    mut self,
    tmpl: &icc.CompiledTemplate,
    out_code: mut []u8,
    base: u64,
    shared_targets: []u64,
    reach: &masm_x64.Reach,
): icc.IccError!void {
    try icc.RelocateTemplate(tmpl, out_code, base, shared_targets, reach)
    self.metrics.relocated_templates += 1
}

/// Links a sequence of IC stubs in `chunk` at `base_addr` ending at `fallback_addr` and increments `linked_chains`.
export TierIcCache.LinkChain(
    mut self,
    chunk: mut []u8,
    base_addr: u64,
    offsets: []u32,
    sites: []u32,
    fallback_addr: u64,
): icc.IccError!void {
    try icc.LinkStubChain(chunk, base_addr, offsets, sites, fallback_addr)
    self.metrics.linked_chains += 1
}

/// Patches a single miss target displacement inside `code` at `site_off`.
export TierIcCache.PatchMiss(&self, code: mut []u8, code_base: u64, site_off: u32, target_addr: u64): icc.IccError!void {
    _ = self
    try icc.PatchMissTarget(code, code_base, site_off, target_addr)
}

/// Builds an `InstallObject` for installing a compiled IC stub template into `ClusterCode`.
export TierIcInstallObject(tmpl: &icc.CompiledTemplate, record_tables: []u64): InstallObject from tmpl, record_tables {
    return InstallObject(
        kind: trusted.CodeKindIcStub,
        code: tmpl.Bytes(),
        relocs: tmpl.Relocs(),
        record_tables: record_tables,
        code_index: InstallNoIndex,
        lead_granules: 0,
    )
}

/// Configuration for regex JIT compilation via `rx.Compile` with constant blinding key and ABI selection.
export struct TierRxConfig {
    /// Target ABI (`Win64` or `SysV`).
    export abi: rx.Abi
    /// Target CPU feature set (`Baseline` SSE2 or `V3` AVX2).
    export features: cpu.FeatureSet
    /// Code-object table index encoded into the frame descriptor relocation.
    export code_index: u32
    /// Emit `endbr64` landing pads when IBT/CET is enabled.
    export ibt: bool
    /// Per-code-object constant-blinding secret key (must be non-zero; `0` is refused with `Internal`).
    export blinding_key: u64
}

/// Constructs a regex JIT configuration for `abi` and explicit `blinding_key`.
export TierRxConfig.Default(abi: rx.Abi, blinding_key: u64): TierRxConfig {
    return TierRxConfig(
        abi: abi,
        features: cpu.FeatureSet.Baseline,
        code_index: 0,
        ibt: false,
        blinding_key: blinding_key,
    )
}

/// Constructs a regex JIT configuration for the host ABI and explicit `blinding_key`.
export TierRxConfig.ForHost(blinding_key: u64): TierRxConfig {
    return TierRxConfig.Default(DefaultRxAbi(), blinding_key)
}

/// Compiles `prog` to x86-64 machine code using `rx.Compile`, enforcing non-zero blinding key and panic-free refusal.
export CompileRegexProgram(
    a: &Arena,
    prog: &regex.Program,
    cfg: &TierRxConfig,
): layout.CompileError!rx.CompiledRegex from a {
    if cfg.blinding_key == 0 || cfg.code_index > layout.DescriptorIndexMask {
        fail layout.CompileError.Internal()
    }
    opts := rx.RxOptions.WithBlinding(cfg.abi, cfg.features, cfg.code_index, cfg.ibt, cfg.blinding_key)
    return try rx.Compile(a, prog, opts)
}

/// Builds an `InstallObject` for installing compiled regex code into `ClusterCode`.
export TierRxInstallObject(compiled: &rx.CompiledRegex, record_tables: []u64): InstallObject from compiled, record_tables {
    return InstallObject(
        kind: trusted.CodeKindRegex,
        code: compiled.bytes,
        relocs: compiled.relocs,
        record_tables: record_tables,
        code_index: InstallNoIndex,
        lead_granules: 0,
    )
}

/// Validates, reserves a `CodeKindRegex` slot, patches the frame descriptor's `Imm32CodeObject` before sealing,
/// and installs `compiled` with exact `code_len` instruction extent (keeping trailing pool/jump tables outside `CodeMap`).
export TierInstallRegex(
    cc: mut ClusterCode,
    inst: &CodeInstaller,
    table: mut trusted.CodeTable,
    compiled: &rx.CompiledRegex,
    record_tables: []u64,
): layout.CompileError!InstallPlaced {
    if cc.st.batch.open {
        fail layout.CompileError.Internal()
    }
    expected_idx := FirstImmCodeObjectArg(compiled.relocs) else {
        fail layout.CompileError.Verify()
    }
    try TierValidateCodeRelocs(
        compiled.bytes,
        compiled.code_len,
        compiled.relocs,
        record_tables,
        true,
        layout.FrameKindRegex,
        expected_idx,
    )
    obj := TierRxInstallObject(compiled, record_tables)
    if !InstFits(obj, cc.st.stubs.granules) {
        fail layout.CompileError.Internal()
    }
    resv := table.ReserveCodeObject(trusted.CodeKindRegex) else {
        fail layout.CompileError.Internal()
    }
    onerr { _ = table.CancelCodeObjectReservation(resv) }
    return try cc.InstallReservedExtent(inst, table, obj, compiled.code_len, resv, true)
}

/// Action returned by `TierRxSession.HandleYield` after handling a compiled regex yield or exit status.
export enum TierRxYieldAction: u8 {
    /// Execution matched cleanly; capture `Loc` values are in `vals`.
    Matched
    /// No match found.
    NoMatch
    /// Stack grew or slice budget refilled; caller should resume with `state.resume = 1`.
    Resume
    /// Host `TERM`/interrupt word (`cx.interrupt != 0`) ended execution.
    Interrupted
    /// Exceeded `regex_step_limit` or `MaxRxStackCap`.
    StepLimit
}

/// Safe state machine managing regex backtrack stack growth (`StackFull`), `Budget`, and `TERM` (`trusted.Agent`) hooks.
export view struct TierRxSession {
    a: &Arena
    /// Backtrack stack buffer managed across `StackFull` yields.
    export stack: List[rx.StackEntry]
    /// Capture + register `Loc` buffer (`nslots + nregs`).
    export vals: List[u64]
    /// Current backtrack stack capacity in `StackEntry` elements.
    export stack_cap: u64
    /// Length of the `vals` buffer (`nslots + nregs`).
    export vals_len: u64
    /// Remaining step budget for the current execution slice.
    export budget: i64
    /// Attempt start `Loc` (`(byte << 1) | odd`).
    export start_loc: u64
    /// Saved `Loc` across yields.
    export resume_loc: u64
    /// Nonzero when resuming after `Budget`, `Interrupted`, or `StackFull`.
    export resume: u32
    /// True for sticky (`y`) searches.
    export sticky: bool
    /// Cumulative steps consumed across yield slices.
    export steps_used: u64
    /// Optional `regex_step_limit` (`0` = unlimited).
    export step_limit: u64
    /// Number of `StackFull` stack expansions performed.
    export stack_grows: int
    /// Number of `Budget` / `Interrupted` polls handled.
    export polls: int
}

/// Initializes a `TierRxSession` for `compiled`, sizing `vals` to `nslots + nregs` and `stack` to `InitialRxStackCap`.
export TierRxSession.New(
    a: &Arena,
    compiled: &rx.CompiledRegex,
    start_loc: u64,
    sticky: bool,
    step_limit: u64,
    slice_budget: i64,
): layout.CompileError!TierRxSession from a {
    if compiled.code_len <= 0 || compiled.code_len > compiled.bytes.Len() {
        fail layout.CompileError.Verify()
    }
    regs := LiveRxRegisters(nslots: compiled.nslots, nregs: compiled.nregs)
    return try TierRxSession.FromRegisters(a, &regs, start_loc, sticky, step_limit, slice_budget)
}

// The caller validated the code extent before installation.
TierRxSession.FromRegisters(
    a: &Arena,
    regs: &LiveRxRegisters,
    start_loc: u64,
    sticky: bool,
    step_limit: u64,
    slice_budget: i64,
): layout.CompileError!TierRxSession from a {
    if slice_budget <= 0 || regs.nslots == 0 || (regs.nslots & 1) != 0 || regs.nslots > rx.MaxJitSlots || regs.nregs > rx.MaxJitRegs {
        fail layout.CompileError.Verify()
    }
    nvals := Cast[int](u64(regs.nslots) + u64(regs.nregs))
    var vals := List[u64].New(a)
    vals.Resize(nvals, regex.NoLoc) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
    var stack := List[rx.StackEntry].New(a)
    stack.Resize(InitialRxStackCap, rx.StackEntry(op: 0, idx: 0, loc: 0)) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    return TierRxSession(
        a: a,
        stack: stack,
        vals: vals,
        stack_cap: Cast[u64](InitialRxStackCap),
        vals_len: Cast[u64](nvals),
        budget: slice_budget,
        start_loc: start_loc,
        resume_loc: start_loc,
        resume: 0,
        sticky: sticky,
        steps_used: 0,
        step_limit: step_limit,
        stack_grows: 0,
        polls: 0,
    )
}

/// Grows the regex backtrack stack on `MatchResult.StackFull`, failing with `Limit` past `MaxRxStackCap`.
export TierRxSession.GrowStack(mut self): layout.CompileError!void {
    cur := self.stack.Len()
    if cur < 0 || cur >= MaxRxStackCap {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    var next := if cur == 0 { InitialRxStackCap } else { cur * 2 }
    if next > MaxRxStackCap {
        next = MaxRxStackCap
    }
    self.stack.Resize(next, rx.StackEntry(op: 0, idx: 0, loc: 0)) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    self.stack_cap = Cast[u64](next)
    self.stack_grows += 1
}

/// Checks whether the agent's sticky `TERM` state or paired pending `TERM` bit (`bit 0 = 1`) is currently raised.
/// Ignores non-`TERM` interrupt bits (`GC`, `DEBUG`, `STEP`, etc.) so regex matching resumes after benign polls.
export TierRxCheckTerm(agent: &trusted.Agent): bool {
    pk := agent.AgentPoke()
    return agent.Tail().Terminated() || (pk.Has(RxTermBit) && pk.Pairs(agent.Cx()))
}

TierRxSession.HandleYieldCore(
    mut self,
    result: rx.MatchResult,
    term: bool,
    slice_budget: i64,
): TierRxYieldAction {
    if slice_budget > self.budget {
        delta := Trunc[u64](slice_budget) -% Trunc[u64](self.budget)
        if self.steps_used > 0xFFFF_FFFF_FFFF_FFFF -% delta {
            self.steps_used = 0xFFFF_FFFF_FFFF_FFFF
        } else {
            self.steps_used += delta
        }
    }
    if self.step_limit != 0 && self.steps_used > self.step_limit {
        return TierRxYieldAction.StepLimit
    }
    return match result {
        .Match { TierRxYieldAction.Matched }
        .NoMatch { TierRxYieldAction.NoMatch }
        .StackFull {
            if term {
                return TierRxYieldAction.Interrupted
            }
            if slice_budget <= 0 {
                return TierRxYieldAction.StepLimit
            }
            self.GrowStack() else { return TierRxYieldAction.StepLimit }
            self.resume = 1
            self.budget = slice_budget
            TierRxYieldAction.Resume
        }
        .Interrupted | .Budget {
            self.polls += 1
            if term {
                return TierRxYieldAction.Interrupted
            }
            if slice_budget <= 0 {
                return TierRxYieldAction.StepLimit
            }
            self.resume = 1
            self.budget = slice_budget
            TierRxYieldAction.Resume
        }
    }
}

/// Handles one `rx.MatchResult` exit/yield from compiled regex code, servicing `StackFull`, `Budget`, and `TERM`.
export TierRxSession.HandleYield(
    mut self,
    result: rx.MatchResult,
    agent: &trusted.Agent,
    slice_budget: i64,
): TierRxYieldAction {
    return self.HandleYieldCore(result, TierRxCheckTerm(agent), slice_budget)
}

/// Variant of `HandleYield` for callers holding `trusted.AgentPoke` (outside `agent.Cx` borrows).
export TierRxSession.HandleYieldPoke(
    mut self,
    result: rx.MatchResult,
    pk: trusted.AgentPoke,
    slice_budget: i64,
): TierRxYieldAction {
    return self.HandleYieldCore(result, pk.Has(RxTermBit), slice_budget)
}

/// Builds a `runtime.TierHooks` table from typed safe callbacks and an opaque `ctx` token without `unsafe`.
export BuildTierHooks(
    ctx: uint,
    on_budget_fn: fn(uint, mut cx.Cx, u32): void,
    enter_fn: fn(uint, mut runtime.Env, uint, u64): word.Value,
    osr_entry_fn: fn(uint, &cx.Cx, u32, u32): uint,
    compile_regex_fn: fn(uint, u32): bool,
    run_regex_fn: fn(uint, u32, uint, i32): i32,
    worker_step_fn: fn(uint): bool,
): runtime.TierHooks {
    return runtime.TierHooks(
        ctx: ctx,
        entry_route_addr: 0,
        on_budget_fn: on_budget_fn,
        enter_fn: enter_fn,
        osr_entry_fn: osr_entry_fn,
        compile_regex_fn: compile_regex_fn,
        run_regex_fn: run_regex_fn,
        exec_regex_fn: runtime.NoOpExecRegex,
        sample_call_fn: none,
        sampled_natives: runtime.NoSampledNatives,
        on_hot_fn: runtime.NoOpOnHot,
        worker_step_fn: worker_step_fn,
        snapshot_native_roots_fn: runtime.NoOpSnapshotNativeRoots,
        writeback_native_roots_fn: runtime.NoOpWriteBackNativeRoots,
        on_shape_sweep_fn: none,
    )
}

/// Builds a full `runtime.TierHooks` table including `jit/rx` direct WTF-8 RegExp execution, live tier-up/OSR,
/// and moving-GC native Helios stack-map walking.
export BuildTierHooksFull(
    ctx: uint,
    entry_route_addr: uint,
    on_budget_fn: fn(uint, mut cx.Cx, u32): void,
    enter_fn: fn(uint, mut runtime.Env, uint, u64): word.Value,
    osr_entry_fn: fn(uint, &cx.Cx, u32, u32): uint,
    compile_regex_fn: fn(uint, u32): bool,
    run_regex_fn: fn(uint, u32, uint, i32): i32,
    exec_regex_fn: fn(uint, mut trusted.CodeTable, []u8, u32, []u8, u64, bool, u64, bool, u64, mut []u32): u8,
    on_hot_fn: fn(uint, mut runtime.Env, u32, u32, u32): uint,
    worker_step_fn: fn(uint): bool,
    snapshot_native_roots_fn: fn(uint, &cx.Cx, &trusted.CodeTable, mut List[u64]): bool,
    writeback_native_roots_fn: fn(uint, &cx.Cx, &trusted.CodeTable, []u64): bool,
): runtime.TierHooks {
    return runtime.TierHooks(
        ctx: ctx,
        entry_route_addr: entry_route_addr,
        on_budget_fn: on_budget_fn,
        enter_fn: enter_fn,
        osr_entry_fn: osr_entry_fn,
        compile_regex_fn: compile_regex_fn,
        run_regex_fn: run_regex_fn,
        exec_regex_fn: exec_regex_fn,
        sample_call_fn: none,
        sampled_natives: runtime.NoSampledNatives,
        on_hot_fn: on_hot_fn,
        worker_step_fn: worker_step_fn,
        snapshot_native_roots_fn: snapshot_native_roots_fn,
        writeback_native_roots_fn: writeback_native_roots_fn,
        on_shape_sweep_fn: none,
    )
}

/// Returns the safe default `runtime.TierHooks` table for `oct_jit.rt`.
export TierDefaultHooks(): runtime.TierHooks {
    return runtime.TierHooks.Default()
}
