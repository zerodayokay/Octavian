// Why: oct_exec invokes JIT compilation, OSR, RegExp JIT, hotness tracking, and native
// stack-map root walking without creating an upward dependency on oct_jit.
// What: Layer, TierHooks (with Default and forwarding methods), NoOpExecRegex, NoOpOnHot,
// NoOpSnapshotNativeRoots, and NoOpWriteBackNativeRoots.
// How: provides a hook table of function pointers and context words populated at cluster
// creation, defaulting to safe no-op stubs when no JIT runtime is attached.

import ic
import oct_front.lumen
import oct_front.lumen.verify
import oct_front.prism
import oct_heap.cx
import oct_heap.trusted
import oct_heap.word
import oct_object.bigint
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.prop
import oct_object.realm
import oct_object.symbol
import tuning

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + ic.Layer() + lumen.Layer() + verify.Layer() + prism.Layer() + bigint.Layer() + closure.Layer() + elements.Layer() + exotic.Layer() + prop.Layer() + realm.Layer() + symbol.Layer() + tuning.Layer()
}

/// How many builtin natives a tier's call sampling can name (`TierHooks.sampled_natives`).
export const SampledNativeCount: int = 8

/// An unused `TierHooks.sampled_natives` entry (no native has this ordinal).
export const NoSampledNative: u32 = 0xFFFF_FFFF

/// `TierHooks.sampled_natives` naming no builtin.
export const NoSampledNatives: [SampledNativeCount]u32 = [NoSampledNative; SampledNativeCount]

/// True when native `ordinal` (`NativeTable.OrdinalOf`) is one of `hooks`' sampled builtin natives.
export TierHooks.SamplesNative(&self, ordinal: u32): bool {
    for n in self.sampled_natives {
        if n == ordinal && n != NoSampledNative {
            return true
        }
    }
    return false
}

/// Compiler/tier hook table reached from oct_exec without importing oct_jit.
/// Filled by octavian at cluster creation; defaults to safe no-op stubs.
export struct TierHooks {
    /// Opaque tier/cluster context word passed as the first argument to every hook.
    export ctx: uint
    /// Installed `EntryRoute` trampoline machine-code address (`0` when no JIT entry route is installed).
    export entry_route_addr: uint
    /// Budget exhaustion policy callback called by Ray at calls and Loop back-edges (03 4.1.5).
    export on_budget_fn: fn(uint, mut cx.Cx, u32): void
    /// Enters compiled JIT code for a native-tier function entry (CT2 route 3, 03 4.1.2).
    export enter_fn: fn(uint, mut Env, uint, u64): word.Value
    /// Looks up a compiled OSR entry address for (fn_idx, pc), or 0 if none (03 4.1.5).
    export osr_entry_fn: fn(uint, &cx.Cx, u32, u32): uint
    /// Requests background compilation of a hot RegExp pattern.
    export compile_regex_fn: fn(uint, u32): bool
    /// Executes compiled JIT RegExp code, or returns -1 to fall back to interpreter.
    export run_regex_fn: fn(uint, u32, uint, i32): i32
    /// Compiles/executes a RegExp via `jit/rx` directly over flattened WTF-8 bytes.
    /// Returns: 0 = Match, 1 = NoMatch, 2 = Fallback to interpreter, 3 = Interrupted (TERM), 4 = StepLimit.
    export exec_regex_fn: fn(uint, mut trusted.CodeTable, []u8, u32, []u8, u64, bool, u64, bool, u64, mut []u32): u8
    /// Evaluates hotness & triggers live Glint/Helios tier-up when a Ray invocation or Loop backedge reaches budget.
    /// Returns the compiled OSR entry address when `loop_pc != 0xFFFF_FFFF` and OSR is ready, else 0.
    export on_hot_fn: fn(uint, mut Env, u32, u32, u32): uint
    /// Samples one call: the caller's function index, its feedback slot and the same-realm target's function index.
    /// The target is a JavaScript function, a bound `fast_ok` host function, or a builtin `sampled_natives` names
    ///; calls to other natives are not sampled.
    export sample_call_fn: ?fn(uint, u32, u32, u32): void
    /// Native ordinals (indexes in the cluster's `NativeTable`) of the builtins whose call sites `sample_call_fn` also
    /// samples, as it samples bound `fast_ok` host functions, because the optimizing tier lowers their calls by name
    ///; `NoSampledNative` in unused entries.
    export sampled_natives: [SampledNativeCount]u32
    /// Runs one step of a background compile worker loop.
    export worker_step_fn: fn(uint): bool
    /// Snapshots live native Helios stack-map GC roots across `cx.entry_top` into `out` before moving GC.
    export snapshot_native_roots_fn: fn(uint, &cx.Cx, &trusted.CodeTable, mut List[u64]): bool
    /// Writes relocated native Helios stack-map GC roots back into live stack slots after moving GC.
    export writeback_native_roots_fn: fn(uint, &cx.Cx, &trusted.CodeTable, []u64): bool
    /// Optional callback invoked when quiescent cluster shape reclamation frees shape IDs so compiled
    /// JIT functions with embedded shape guards are retired cleanly back to Ray.
    export on_shape_sweep_fn: ?fn(uint, mut Env): void
}

NoOpEnter(ctx: uint, env: mut Env, code_addr: uint, fp: u64): word.Value {
    _ = ctx
    _ = code_addr
    _ = fp
    return InternalIn(env)
}

NoOpOnBudget(ctx: uint, cx_ref: mut cx.Cx, fn_idx: u32) {
    _ = ctx
    _ = cx_ref
    _ = fn_idx
}

NoOpOsrEntry(ctx: uint, cx_ref: &cx.Cx, fn_idx: u32, pc: u32): uint {
    _ = ctx
    _ = cx_ref
    _ = fn_idx
    _ = pc
    return 0
}

NoOpCompileRegex(ctx: uint, pat_id: u32): bool {
    _ = ctx
    _ = pat_id
    return false
}

NoOpRunRegex(ctx: uint, pat_id: u32, input_ptr: uint, start_pos: i32): i32 {
    _ = ctx
    _ = pat_id
    _ = input_ptr
    _ = start_pos
    return -1
}

NoOpWorkerStep(ctx: uint): bool {
    _ = ctx
    return false
}

/// Default no-op RegExp JIT execution hook: returns `2` (fall back to `oct_exec.regex` interpreter).
export NoOpExecRegex(
    ctx: uint,
    table: mut trusted.CodeTable,
    pat: []u8,
    flags_mask: u32,
    subject: []u8,
    start_byte: u64,
    start_odd: bool,
    start_unit: u64,
    sticky: bool,
    step_limit: u64,
    out_caps: mut []u32,
): u8 {
    _ = ctx
    _ = table
    _ = pat
    _ = flags_mask
    _ = subject
    _ = start_byte
    _ = start_odd
    _ = start_unit
    _ = sticky
    _ = step_limit
    _ = out_caps
    return 2
}

/// Default no-op hot-function tier-up hook: returns `0` (stay in Ray).
export NoOpOnHot(ctx: uint, env: mut Env, fn_idx: u32, ticks: u32, loop_pc: u32): uint {
    _ = ctx
    _ = env
    _ = fn_idx
    _ = ticks
    _ = loop_pc
    return 0
}

/// Default no-op native-root snapshot hook when no JIT tier runtime is attached.
export NoOpSnapshotNativeRoots(
    ctx: uint,
    c: &cx.Cx,
    table: &trusted.CodeTable,
    out: mut List[u64],
): bool {
    _ = ctx
    _ = c
    _ = table
    out.Clear()
    return true
}

/// Default no-op native-root writeback hook when no JIT tier runtime is attached.
export NoOpWriteBackNativeRoots(
    ctx: uint,
    c: &cx.Cx,
    table: &trusted.CodeTable,
    words: []u64,
): bool {
    _ = ctx
    _ = c
    _ = table
    _ = words
    return true
}

/// Returns a TierHooks table populated with default no-op stubs.
export TierHooks.Default(): TierHooks {
    return TierHooks(
        ctx: 0,
        entry_route_addr: 0,
        on_budget_fn: NoOpOnBudget,
        enter_fn: NoOpEnter,
        osr_entry_fn: NoOpOsrEntry,
        compile_regex_fn: NoOpCompileRegex,
        run_regex_fn: NoOpRunRegex,
        exec_regex_fn: NoOpExecRegex,
        sample_call_fn: none,
        sampled_natives: NoSampledNatives,
        on_hot_fn: NoOpOnHot,
        worker_step_fn: NoOpWorkerStep,
        snapshot_native_roots_fn: NoOpSnapshotNativeRoots,
        writeback_native_roots_fn: NoOpWriteBackNativeRoots,
        on_shape_sweep_fn: none,
    )
}

/// Invokes the budget exhaustion hook for function index fn_idx.
export TierHooks.OnBudget(&self, cx_ref: mut cx.Cx, fn_idx: u32) {
    self.on_budget_fn(self.ctx, cx_ref, fn_idx)
}

/// Invokes the JIT code entry hook at code_addr for frame offset fp, a VM-stack byte offset as every frame offset is
/// (u64, as `cx.lumen_fp`). The table is independent of the Env lent to the hook.
export TierHooks.Enter(&self, env: mut Env, code_addr: uint, fp: u64): word.Value {
    enter_fn := self.enter_fn
    ctx := self.ctx
    return enter_fn(ctx, env, code_addr, fp)
}

/// Queries an OSR entry address for (fn_idx, pc), returning 0 when unavailable.
export TierHooks.OsrEntry(&self, cx_ref: &cx.Cx, fn_idx: u32, pc: u32): uint {
    return self.osr_entry_fn(self.ctx, cx_ref, fn_idx, pc)
}

/// Requests background RegExp compilation for pattern id pat_id.
export TierHooks.CompileRegex(&self, pat_id: u32): bool {
    return self.compile_regex_fn(self.ctx, pat_id)
}

/// Runs compiled RegExp code for pat_id, returning -1 if interpreter fallback is required.
export TierHooks.RunRegex(&self, pat_id: u32, input_ptr: uint, start_pos: i32): i32 {
    return self.run_regex_fn(self.ctx, pat_id, input_ptr, start_pos)
}

/// Executes a RegExp directly via `jit/rx` over flattened WTF-8 bytes.
/// Returns: 0 = Match, 1 = NoMatch, 2 = Fallback, 3 = Interrupted (TERM), 4 = StepLimit.
export TierHooks.ExecRegex(
    &self,
    table: mut trusted.CodeTable,
    pat: []u8,
    flags_mask: u32,
    subject: []u8,
    start_byte: u64,
    start_odd: bool,
    start_unit: u64,
    sticky: bool,
    step_limit: u64,
    out_caps: mut []u32,
): u8 {
    f := self.exec_regex_fn
    ctx := self.ctx
    return f(ctx, table, pat, flags_mask, subject, start_byte, start_odd, start_unit, sticky, step_limit, out_caps)
}

/// Records `ticks` of Ray execution for `fn_idx` and triggers live tier-up / OSR when hot.
export TierHooks.OnHot(&self, env: mut Env, fn_idx: u32, ticks: u32, loop_pc: u32): uint {
    f := self.on_hot_fn
    ctx := self.ctx
    return f(ctx, env, fn_idx, ticks, loop_pc)
}

/// Advances the background compile worker by one bounded step.
export TierHooks.WorkerStep(&self): bool {
    return self.worker_step_fn(self.ctx)
}

/// Snapshots live native Helios stack-map GC roots across `cx.entry_top` into `out`.
export TierHooks.SnapshotNativeRoots(
    &self,
    c: &cx.Cx,
    table: &trusted.CodeTable,
    out: mut List[u64],
): bool {
    f := self.snapshot_native_roots_fn
    ctx := self.ctx
    return f(ctx, c, table, out)
}

/// Writes relocated native Helios stack-map GC roots from `words` back into live stack slots.
export TierHooks.WriteBackNativeRoots(
    &self,
    c: &cx.Cx,
    table: &trusted.CodeTable,
    words: []u64,
): bool {
    f := self.writeback_native_roots_fn
    ctx := self.ctx
    return f(ctx, c, table, words)
}

/// Retires compiled JIT code referencing cluster shapes after quiescent shape reclamation.
export TierHooks.OnShapeSweep(&self, env: mut Env) {
    if f := self.on_shape_sweep_fn {
        ctx := self.ctx
        f(ctx, env)
    }
}
