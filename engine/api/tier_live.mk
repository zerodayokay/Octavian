import oct_exec.regex
import oct_exec.runtime
import oct_heap.trusted
import oct_heap.word
import oct_jit.helios
import oct_jit.layout
import oct_jit.rt
import oct_object.cell
import oct_object.closure
import oct_object.exotic
import oct_object.shape
import oct_platform.cpu

/// Constructs a cluster's lazy `LiveTierRuntime` bound to `pk`, cluster CPU features, and cluster blinding seed.
export NewLiveTierRuntime(
    a: &Arena,
    pk: trusted.AgentPoke,
    features: cpu.FeatureSet,
    cluster_id: u32,
    blinding_seed: u64,
    spectre_index_mask: bool,
): rt.LiveTierRuntime from a, pk {
    cfg := rt.LiveTierConfig(
        features: features,
        cluster_id: cluster_id,
        blinding_seed: blinding_seed,
        step_budget: 0,
        spectre_index_mask: spectre_index_mask,
    )
    return rt.LiveTierRuntime.New(a, a.Alloc(), pk, cfg)
}

/// Runs a `Cluster.EnterWith` body with live `TierHooks` and `WasmHooks` installed unless `lockdown` is true (`L4-01`),
/// then tears down any installed native code, hardware trap sites, OS unwind registrations, and code objects cleanly before exit.
export RunWithLiveTier[C](
    w: mut Inside,
    pk: trusted.AgentPoke,
    lockdown: bool,
    tier_mode: rt.TierMode,
    features: cpu.FeatureSet,
    cluster_id: u32,
    blinding_seed: u64,
    spectre_index_mask: bool,
    shared_code: ?&rt.LiveSharedCode,
    ctx: mut C,
    body: InsideBody[C],
) {
    if lockdown {
        w.env.tier = none
        w.env.SetWasmHooks(none)
        body(w, ctx)
        return
    }
    var tier_rt := NewLiveTierRuntime(w.a, pk, features, cluster_id, blinding_seed, spectre_index_mask)
    // one process-wide installer, so this agent and every other live one can JIT.
    if sc := shared_code {
        tier_rt.ShareCode(sc)
    }
    tier_rt.SetTierMode(tier_mode)
    var budget := rt.LiveAgentBudget.New(pk, &*w.env.code)
    _ = budget.Attach(mut *w.env.s.agent_cx, mut *w.env.code)
    w.env.tier = some(tier_rt.Hooks())
    w.env.SetWasmHooks(some(tier_rt.WasmHooks()))
    body(w, ctx)
    w.env.SetWasmHooks(none)
    w.env.tier = none
    budget.Close(mut *w.env.s.agent_cx, mut *w.env.code)
    tier_rt.Close(mut *w.env.code, mut *w.env.realm)
}

// Wraps `install.Natives` entries so exported WebAssembly functions execute natively when `WasmHooks` are attached.
WrapNative(f: runtime.NativeFn): runtime.NativeFn {
    return rt.WrapBuiltinNative(f)
}

/// Reads live WebAssembly JIT compilation/execution/tier-up counters for this entered agent, or `none` in lockdown.
export Inside.WasmStats(&self): ?rt.LiveWasmStats {
    return rt.LiveWasmStatsOf(&self.env)
}

/// Reads live WebAssembly JIT statistics for `env`, or `none` in lockdown / non-tier clusters.
export WasmStats(env: &runtime.Env): ?rt.LiveWasmStats {
    return rt.LiveWasmStatsOf(env)
}

/// Configures the per-function call threshold before `Glint-Wasm` functions trigger automatic Tier-2 promotion.
export WasmSetTierUpBudget(env: &runtime.Env, budget: i32): bool {
    return rt.LiveWasmSetTierUpBudget(env, budget)
}

/// Reads live JIT tier statistics for this entered agent, or `none` in lockdown (`O16`).
export Inside.TierStats(&self): ?LiveTierStats {
    return TierStats(&self.env)
}

/// Configures the live tiering policy mode (`Default`, `RayOnly`, `GlintFirst`, `HeliosO1Forced`, `HeliosO2Forced`; `O11`).
export TierSetMode(env: &runtime.Env, mode: rt.TierMode): bool {
    return rt.LiveTierSetMode(env, mode)
}

/// Explicitly compiles verified JS function `fn_index` through Tier 1 Glint (`CompileGlintFull`) and installs it live (`O11`).
export TierUpGlint(env: mut runtime.Env, fn_index: u32): layout.CompileError!u32 {
    return try rt.LiveTierUpGlint(env, fn_index)
}

/// Resolves a global JavaScript function's verified `CodeTable` function index by name.
export FindGlobalJsFn(env: mut runtime.Env, name: str): ?u32 {
    atom := Atom(mut *env, name) else { return none }
    binding := env.realm.GetGlobalBinding(atom)
    if binding.status != exotic.GlobalReadStatus.Ok || binding.binding != exotic.GlobalBindingKind.GlobalProperty ||
        !word.IsObject(binding.val) {
        return none
    }
    idx := word.RefIndex(binding.val)
    h := runtime.HeapOf(mut *env.s)
    shape_ref := env.ss.Table().RefExact(h.ShapeId(idx)) else { return none }
    rec := shape_ref.Record()
    if rec.instance_type != cell.InstanceFunction || (rec.flags & shape.ShapeFlagCallable) == 0 ||
        u32(rec.internal_words) != closure.FunctionFixedWords {
        return none
    }
    fn_index := closure.FunctionIndex(&h, idx)
    if fn_index >= env.code.AllocatedCount() || fn_index > trusted.CodeIndexMask {
        return none
    }
    _ = env.code.GetFunction(fn_index) else { return none }
    return some(fn_index)
}

/// Compiles `fn_index` through `CompileBytecodePipeline` (`O1` or `O2`) and installs it via `env.tier`.
export TierUpJsFn(
    env: mut runtime.Env,
    fn_index: u32,
    mode: helios.PipelineMode,
    profiles: []helios.SiteProfile,
    dep_cell: u32,
): layout.CompileError!u32 {
    return try rt.LiveTierUpHelios(env, fn_index, mode, profiles, dep_cell)
}

/// Compiles an explicit Helios graph through `CompileGraphPipeline` (`O1` or `O2`) for verified `fn_index`.
export TierUpJsGraph(
    env: mut runtime.Env,
    fn_index: u32,
    mode: helios.PipelineMode,
    build: rt.LiveGraphBuildFn,
    dep_cell: u32,
): layout.CompileError!u32 {
    return try rt.LiveTierUpHeliosGraph(env, fn_index, mode, build, dep_cell)
}

/// Configures optional moving nursery GC checks inside live `Validate` and `Exit` shims.
export TierSetGcPolicy(env: &runtime.Env, on_validate: bool, on_exit: bool): bool {
    return rt.LiveTierSetGcPolicy(env, rt.LiveTierGcPolicy(on_validate: on_validate, on_exit: on_exit))
}

/// Reads current `LiveTierStats` for `env`, or `none` in lockdown / non-tier clusters.
export TierStats(env: &runtime.Env): ?rt.LiveTierStats {
    return rt.LiveTierStatsOf(env)
}

/// Returns the installed Helios code index for `fn_index`, or `none`.
export TierCodeIndexOf(env: &runtime.Env, fn_index: u32): ?u32 {
    return rt.LiveTierCodeIndexOf(env, fn_index)
}

/// Compiles `&prog` via `CompileRegexProgram` (with SX15 per-code-index blinding) and installs it under `pat_id`.
export TierInstallRegex(
    env: mut runtime.Env,
    pat_id: u32,
    prog: &regex.Program,
    sticky: bool,
    step_limit: u64,
    slice_budget: i64,
): layout.CompileError!void {
    try rt.LiveTierCompileAndInstallRegex(env, pat_id, prog, sticky, step_limit, slice_budget)
}

/// Copies `bytes` into the attached tier runtime and returns its token for `TierHooks.RunRegex`.
export TierStageRxInput(env: &runtime.Env, bytes: []u8): uint {
    return rt.LiveTierStageRxInput(env, bytes)
}

/// Stages a background worker job step plan driven by `TierHooks.WorkerStep`.
export TierStageWorkerJob(env: &runtime.Env, fn_index: u32, mode: helios.PipelineMode, dep_cell: u32): bool {
    return rt.LiveTierStageWorkerJob(env, fn_index, mode, dep_cell)
}

/// True once the staged worker job finished via `TierHooks.WorkerStep`.
export TierWorkerJobDone(env: &runtime.Env): bool {
    return rt.LiveTierWorkerJobDone(env)
}

/// Returns the number of function indexes queued via `TierHooks.OnBudget`.
export TierBudgetQueueLen(env: &runtime.Env): int {
    return rt.LiveTierBudgetQueueLen(env)
}

/// `L8-16` JIT debug-copy invalidation: retires Glint/Helios code for `fn_index`, clears OSR/overlay,
/// resets `CodeTable` entry to Ray, suppresses re-tiering, and pokes `InterruptDebugBit` (`O13`).
export TierInvalidateForDebug(env: mut runtime.Env, fn_index: u32): bool {
    return rt.LiveTierInvalidateForDebug(env, fn_index)
}

/// Restores re-tiering eligibility for `fn_index` once its last breakpoint and debug copy retire (`L8-16`, `O13`).
export TierRestoreNoDebug(env: mut runtime.Env, fn_index: u32): bool {
    return rt.LiveTierRestoreNoDebug(env, fn_index)
}

/// Enqueues a background Glint compile request for `fn_index` (for `L8-16` / `[B-6]` stale-queue testing).
export TierEnqueueBgForTest(env: mut runtime.Env, fn_index: u32): bool {
    return rt.LiveTierEnqueueBgForTest(env, fn_index)
}

/// Returns whether `fn_index` is marked debug-disabled in the live tier runtime (`[B-6]`).
export TierIsDebugDisabled(env: mut runtime.Env, fn_index: u32): bool {
    return rt.LiveTierIsDebugDisabled(env, fn_index)
}
