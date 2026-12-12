// WebAssembly `runtime.WasmHooks` callbacks, fast direct pure-Wasm JS dispatch (`TryExecPureWasmDirect`,
// `LiveWasmLookupFastTarget`, `ThrowWasmDirectTrap`), `WrapBuiltinNative`, and `LiveWasmStatsOf` (`W1K`/`W1L`).
// Split from `wasm_js.mk` to keep every `.mk` file `<= 1,000` LOC. 100% pure safe Mk (zero unsafe).

import bwasm = oct_exec.builtins.wasm
import oct_exec.runtime
import oct_heap.cage
import oct_heap.word
import oct_object.cell
import oct_object.closure
import std.atomic
import std.raw
import wasm_jit = wasm

// ---- `runtime.WasmHooks` Callbacks & Builtin Wrapper ----

struct LiveWasmCompileArg {
    bytes: []u8
}

LiveWasmCompileModule(ctx: uint, env: mut runtime.Env, bytes: []u8): runtime.WasmCompileResult {
    if !IsWasmJitSupported() || ctx == 0 || (ctx & 7) != 0 {
        return runtime.WasmCompileResult(ok: false, handle: 0)
    }
    arg := LiveWasmCompileArg(bytes: bytes)
    out := WithLiveTierRuntimeEnv[LiveWasmCompileArg](ctx, env, &arg,
        fn(e: mut runtime.Env, st: mut LiveTierState, a: &LiveWasmCompileArg): LiveHookOut {
            // Compile JS modules with 10 GiB hardware guard pages (`guarded_mem0: true`, zero bounds-check branches);
            // non-guarded DataStore/SAB memories lazily compile an explicit-bounds variant in `EnsureJsNativeInstId`.
            if h := st.CompileWasmModuleInternal(mut *e.code, a.bytes, true) {
                return LiveHookOut.U32(v: h)
            }
            return LiveHookOut.U32(v: 0)
    }) else {
        return runtime.WasmCompileResult(ok: false, handle: 0)
    }
    h := match out {
        .U32(v) { v }
        _ { u32(0) }
    }
    return runtime.WasmCompileResult(ok: h != 0, handle: h)
}

LiveWasmCallHook(ctx: uint, env: mut runtime.Env, fn_index: u32, instance_id: u32, fp: u64): word.Value {
    if ctx == 0 || (ctx & 7) != 0 {
        return runtime.InternalIn(env)
    }
    // Check if callee is a JS exported Wasm function (standard `WebAssembly.Instance` path).
    if dec := JsDecodeExportedWasmFn(&*env, runtime.CalleeArg(&*env, fp)) {
        if res := JsExecWasmExportNative(env, fp, ctx, dec.inst_obj, dec.func_idx) {
            return res
        }
        return bwasm.WebAssemblyInstanceConstructor(env, fp)
    }
    // Direct `CodeKindFnWasm` invocation against standalone `instance_id`.
    st_ro := RtRef[LiveTierState](ctx)
    // acquire; pairs with the release in LiveTierRuntime.Close
    if st_ro.magic != LiveTierMagic || st_ro.self_addr != ctx || st_ro.closed_atomic.Load(atomic.Acquire) != 0 {
        return runtime.InternalIn(env)
    }
    inst_ro := st_ro.FindWasmInstRef(instance_id) else {
        return runtime.InternalIn(env)
    }
    mref := st_ro.FindWasmModuleRef(inst_ro.module_handle) else {
        return runtime.InternalIn(env)
    }
    ft := mref.mod.FuncTypeOf(fn_index) else {
        return runtime.InternalIn(env)
    }
    pn := ft.params.Len()
    rn := ft.results.Len()
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    var wargs := sc.Slice[wasm_jit.WasmArgSlot](pn) else {
        return runtime.InternalIn(env)
    }
    var wres := sc.Slice[wasm_jit.WasmArgSlot](rn) else {
        return runtime.InternalIn(env)
    }
    t := runtime.ReserveTop(env, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, word.Undefined)
    t.Store(mut *env.vs, 1, word.Undefined)
    ref_tbl := JsAllocAnyHolder(env) else {
        return runtime.InternalIn(env)
    }
    t.Store(mut *env.vs, 1, ref_tbl)
    var frame := JsWasmCallFrame(t: &t, inst_slot: 0, ref_tbl_slot: 1, tmp_slot: 0, prev_addr: 0)
    for i in 0..pn {
        t.Store(mut *env.vs, 0, runtime.Arg(&*env, fp, Trunc[u32](i)))
        slot := JsConvertToWasmSlot(env, &frame, &t, 0, ft.params[i]) else {
            return word.Exc
        }
        wargs[i] = slot
    }
    trap := st_ro.CallWasmStandalone(mut *env.code, instance_id, fn_index, wargs[..], mut wres[..])
    if trap != wasm_jit.TrapNone {
        return ThrowNativeWasmTrap(env, u64(trap))
    }
    if rn == 0 {
        return word.Undefined
    }
    return JsSlotToJsVal(env, &frame, ft.results[0], wres[0])
}

// Intercepts exported WebAssembly function calls when `env.WasmHooks()` is active, routing them through
// compiled native x86-64 code; delegates constructor calls, lockdown mode, and uncompiled modules straight to Tier 0.
LiveWasmInstanceOrCall(env: mut runtime.Env, fp: u64): word.Value {
    if hooks := env.WasmHooks() {
        if hooks.ctx != 0 {
            if dec := JsDecodeExportedWasmFn(&*env, runtime.CalleeArg(&*env, fp)) {
                if res := JsExecWasmExportNative(env, fp, hooks.ctx, dec.inst_obj, dec.func_idx) {
                    return res
                }
            }
        }
    }
    return bwasm.WebAssemblyInstanceConstructor(env, fp)
}

/// Resolved direct-call descriptor for a JS Exported WebAssembly Function eligible for fast native dispatch (`W1K`/`W1L`).
export struct FastWasmDirectTarget {
    /// Pinned native `WasmVmCtx*` / `NativeWasmInst*` address.
    export ctx_addr: uint
    /// Live RX entry PC of the target Wasm function (Tier 1 Liftoff or promoted Tier 2 Helios O2).
    export target_pc: u64
    /// Live RX entry PC of the specialized fast JS->Wasm wrapper (`EmitFastJsToWasmWrapper`).
    export fast_pc: u64
    /// Module-level Wasm function index.
    export fn_index: u32
    /// True when the instance has zero memories, tables, globals, and imports (zero-sync pure call).
    export is_pure: bool
}

/// Resolves `callee_w` to its pinned native `WasmVmCtx*`, live function entry PC, and fast JS wrapper PC
/// when `callee_w` is an Exported Wasm Function backed by a live `NativeWasmInst` with exact arity `expected_arity`.
export LiveWasmLookupFastTarget(env: &runtime.Env, callee_w: word.Value, expected_arity: int): ?FastWasmDirectTarget {
    hooks := env.WasmHooks() else { return none }
    if hooks.ctx == 0 || (hooks.ctx & 7) != 0 {
        return none
    }
    dec := JsDecodeExportedWasmFn(env, callee_w) else {
        return none
    }
    inst_idx := word.RefIndex(dec.inst_obj)
    inst_id := Trunc[u32](env.s.bt.CellLoadValue(env.s.c, inst_idx, JsWasmInstCellBytes, cell.OffWasmHandle))
    if inst_id == 0 {
        return none
    }
    st_ro := RtRef[LiveTierState](hooks.ctx)
    // acquire; pairs with the release in LiveTierRuntime.Close
    if st_ro.magic != LiveTierMagic || st_ro.self_addr != hooks.ctx || st_ro.closed_atomic.Load(atomic.Acquire) != 0 {
        return none
    }
    inst_addr := st_ro.FindWasmInstAddr(inst_id)
    if inst_addr == 0 {
        return none
    }
    inst_ro := RtRef[NativeWasmInst](inst_addr)
    mref := st_ro.FindWasmModuleRef(inst_ro.module_handle) else {
        return none
    }
    type_idx := mref.mod.FuncTypeIdxOf(dec.func_idx) else {
        return none
    }
    ft := &mref.mod.types[Cast[int](type_idx)]
    if ft.params.Len() != expected_arity {
        return none
    }
    fast_pc := mref.fast_js_pcs[Cast[int](type_idx)]
    if fast_pc == 0 {
        return none
    }
    target_pc := LoadWasmFuncPc(inst_ro, dec.func_idx)
    if target_pc == 0 {
        return none
    }
    return some(FastWasmDirectTarget(
        ctx_addr: inst_addr,
        target_pc: target_pc,
        fast_pc: fast_pc,
        fn_index: dec.func_idx,
        is_pure: inst_ro.is_pure_fast,
    ))
}

// Strictly non-collecting, zero-alloc pure-Wasm fast dispatch for `HeliosLeafWasmDirect` (`W1L`).
// Decodes `callee_w` via two Hv4-checked `ReadCell`s, validates `is_pure_fast`, `fast_pc != 0`,
// `argc >= params.Len()`, and matching `(code_table_addr, stack_limit)`, and invokes `CallWasmFastJsWrapper`
// directly over the Helios caller's staged argument buffer (`argv_addr`).
TryExecPureWasmDirect(
    env_ro: &runtime.Env,
    callee_w: word.Value,
    argv_addr: uint,
    argc: u32,
): (status: u8, val: word.Value, inst_addr: uint) {
    miss := (status: WasmDirectFallback, val: word.Fallback, inst_addr: uint(0))
    if !word.IsObject(callee_w) {
        return miss
    }
    hooks := env_ro.WasmHooks() else { return miss }
    if hooks.ctx == 0 || (hooks.ctx & 7) != 0 {
        return miss
    }
    callee_idx := word.RefIndex(callee_w)
    chdr := env_ro.s.bt.ReadCell(env_ro.s.c, callee_idx, cage.ObjectHeaderBytes) else {
        return miss
    }
    csid := chdr.U32(cage.OffShapeId)
    if env_ro.ss.GetShape(csid).instance_type != cell.InstanceMethodFunction {
        return miss
    }
    cr := chdr.Resize(closure.CaptureOffset(2)) else {
        return miss
    }
    wasm_fn_idx := ResolveLiveWasmExportFnIndex(env_ro)
    if wasm_fn_idx == 0 || cr.U32(closure.OffFunctionIndex) != wasm_fn_idx || cr.U32(closure.OffCaptureCount) != 2 {
        return miss
    }
    cap0 := cr.Value(closure.OffFirstCapture)
    if !word.IsObject(cap0) {
        return miss
    }
    inst_obj_idx := word.RefIndex(cap0)
    cap1 := cr.Value(closure.OffFirstCapture +% 8)
    if !word.IsInt32(cap1) {
        return miss
    }
    func_idx := Trunc[u32](word.UnboxInt32(cap1))
    ihdr := env_ro.s.bt.ReadCell(env_ro.s.c, inst_obj_idx, cage.ObjectHeaderBytes) else {
        return miss
    }
    isid := ihdr.U32(cage.OffShapeId)
    if env_ro.ss.GetShape(isid).instance_type != cell.InstanceWasmInstance {
        return miss
    }
    ir := ihdr.Resize(JsWasmInstCellBytes) else {
        return miss
    }
    inst_id := Trunc[u32](ir.Value(cell.OffWasmHandle))
    if inst_id == 0 {
        return miss
    }
    st_ro := RtRef[LiveTierState](hooks.ctx)
    // acquire; pairs with the release in LiveTierRuntime.Close
    if st_ro.magic != LiveTierMagic || st_ro.self_addr != hooks.ctx || st_ro.closed_atomic.Load(atomic.Acquire) != 0 {
        return miss
    }
    inst_addr := st_ro.FindWasmInstAddr(inst_id)
    if inst_addr == 0 {
        return miss
    }
    inst_ro := RtRef[NativeWasmInst](inst_addr)
    if !inst_ro.is_pure_fast {
        return miss
    }
    tbl_addr := raw.Addr(raw.Of(&*env_ro.code))
    if inst_ro.code_table_addr != tbl_addr || inst_ro.vm_ctx.stack_limit != env_ro.s.agent_cx.stack_limit {
        return miss
    }
    mref := st_ro.FindWasmModuleRef(inst_ro.module_handle) else {
        return miss
    }
    if mref.dropped {
        return miss
    }
    type_idx := mref.mod.FuncTypeIdxOf(func_idx) else {
        return miss
    }
    ft := &mref.mod.types[Cast[int](type_idx)]
    if Cast[int](argc) < ft.params.Len() {
        return miss
    }
    fast_pc := mref.fast_js_pcs[Cast[int](type_idx)]
    if fast_pc == 0 {
        return miss
    }
    target_pc := LoadWasmFuncPc(inst_ro, func_idx)
    if target_pc == 0 {
        return miss
    }
    fast_res := CallWasmFastJsWrapper(Trunc[uint](fast_pc), inst_addr, target_pc, u64(argc), argv_addr)
    if fast_res == word.Fallback {
        return miss
    }
    BumpWasmFastTelemetry(st_ro)
    if fast_res == word.Exc {
        return (status: WasmDirectTrap, val: word.Exc, inst_addr: inst_addr)
    }
    return (status: WasmDirectOk, val: fast_res, inst_addr: inst_addr)
}

// Consumes `NativeWasmInst.vm_ctx.trap_code` after a trapped direct Wasm call (`W1L`), optionally bumps
// telemetry (when called from the inline x64 `trap_shim`), and throws exact `WebAssembly.RuntimeError`.
ThrowWasmDirectTrap(env: mut runtime.Env, inst_addr: uint, bump_telemetry: bool): word.Value {
    if inst_addr == 0 || (inst_addr & 7) != 0 {
        return runtime.InternalIn(env)
    }
    inst_ro := RtRef[NativeWasmInst](inst_addr)
    if inst_ro.magic != NativeWasmInstMagic {
        return runtime.InternalIn(env)
    }
    trap_c := inst_ro.vm_ctx.trap_code
    RtWithMut[NativeWasmInst, u64](inst_addr, 0, fn(im: mut NativeWasmInst, z: u64) {
        im.vm_ctx.trap_code = z
    })
    if bump_telemetry {
        if hooks := env.WasmHooks() {
            if hooks.ctx != 0 && (hooks.ctx & 7) == 0 {
                st_ro := RtRef[LiveTierState](hooks.ctx)
                if st_ro.magic == LiveTierMagic && st_ro.self_addr == hooks.ctx {
                    BumpWasmFastTelemetry(st_ro)
                }
            }
        }
    }
    return ThrowNativeWasmTrap(env, trap_c)
}

/// Wraps `install.Natives` builtin entries so `WebAssemblyInstanceConstructor` dispatches exported Wasm calls
/// through `LiveWasmState` when `env.WasmHooks()` is installed, preserving exact `NativeTable` indices and
/// falling back seamlessly to Tier 0 in `--lockdown` mode.
export WrapBuiltinNative(f: runtime.NativeFn): runtime.NativeFn {
    target: runtime.NativeFn = bwasm.WebAssemblyInstanceConstructor
    if EntBodyAddr(&f) == EntBodyAddr(&target) {
        return LiveWasmInstanceOrCall
    }
    return f
}

/// Reads current `LiveWasmStats` through `env.WasmHooks()` / `env.tier`, or `none` in lockdown.
export LiveWasmStatsOf(env: &runtime.Env): ?LiveWasmStats {
    hooks := env.WasmHooks() else { return none }
    if hooks.ctx == 0 || (hooks.ctx & 7) != 0 {
        return none
    }
    st := RtRef[LiveTierState](hooks.ctx)
    // acquire; pairs with the release in LiveTierRuntime.Close
    if st.magic != LiveTierMagic || st.self_addr != hooks.ctx || st.closed_atomic.Load(atomic.Acquire) != 0 {
        return none
    }
    return some(st.WasmStats())
}

/// Sets the automatic Tier-1 -> Tier-2 tier-up budget on the live Wasm runtime attached to `env`.
export LiveWasmSetTierUpBudget(env: &runtime.Env, budget: i32): bool {
    if budget <= 0 {
        return false
    }
    out := WithLiveTierRuntimeEnvRead[i32](env, &budget, fn(st: mut LiveTierState, b: &i32): LiveHookOut {
        st.wasm.tier_up_budget = *b
        return LiveHookOut.Ok(v: true)
    }) else { return false }
    return match out {
        .Ok(v) { v }
        _ { false }
    }
}
