// JavaScript `WebAssembly.Instance` native JIT integration (`WasmHooks` callbacks, `WrapBuiltinNative`,
// `LiveWasmInstanceOrCall`, fast JS->Wasm wrapper dispatch, JS <-> Native state synchronization,
// and GC-safe Wasm -> JS import invocation; `plan/W1.md`, `L-677`).
// 100% pure safe Mk (zero unsafe); strict CS38 moving-GC rooting throughout.

import bwasm = oct_exec.builtins.wasm
import front_wasm = oct_front.wasm
import oct_exec.builtins.errors
import oct_exec.runtime
import oct_heap.cage
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.prop
import oct_object.realm
import oct_object.shape
import std.atomic
import std.raw
import wasm_jit = wasm

const WasmCallSiteTagBit: u32 = 0x8000_0000
const WasmDirectOk: u8 = 0
const WasmDirectTrap: u8 = 1
const WasmDirectFallback: u8 = 2

// Non-RMW relaxed telemetry bump for hot Wasm fast-wrapper calls (matches `tier_live_rx.mk`, avoiding ~18-cycle `lock xadd`).
BumpWasmFastTelemetry(st_ro: &LiveTierState) {
    // relaxed; monotonic telemetry counters read by LiveWasmStats
    nc := st_ro.wasm.native_calls.Load(atomic.Relaxed)
    // relaxed; monotonic telemetry counters read by LiveWasmStats
    st_ro.wasm.native_calls.Store(nc +% 1, atomic.Relaxed)
    // relaxed; monotonic telemetry counters read by LiveWasmStats
    fw := st_ro.wasm.fast_wrapper_calls.Load(atomic.Relaxed)
    // relaxed; monotonic telemetry counters read by LiveWasmStats
    st_ro.wasm.fast_wrapper_calls.Store(fw +% 1, atomic.Relaxed)
}

struct WasmSiteSampleArg {
    caller_fn: u32
    call_pc: u32
    inst_id: u32
    func_idx: u32
}

// Records a Wasm Exported Function `(inst_id, func_idx)` call sample keyed by `(caller_fn, WasmCallSiteTagBit | call_pc)`
// so Helios JS O2 can lower monomorphic `0..4`-arg sites directly to inline Wasm calls (`W1L`).
RecordWasmCallSite(st_addr: uint, caller_fn: u32, call_pc: u32, inst_id: u32, func_idx: u32) {
    if st_addr == 0 || (st_addr & 7) != 0 || inst_id == 0 || call_pc >= WasmCallSiteTagBit {
        return
    }
    arg := WasmSiteSampleArg(caller_fn: caller_fn, call_pc: call_pc, inst_id: inst_id, func_idx: func_idx)
    _ = WithLiveTierRuntime[WasmSiteSampleArg](st_addr, &arg, fn(st: mut LiveTierState, a: &WasmSiteSampleArg): LiveHookOut {
        hi := st.FindOrAddHot(a.caller_fn) else { return LiveHookOut.Ok(v: false) }
        tagged := WasmCallSiteTagBit | a.call_pc
        calls := mut st.hot_fns.ItemsMut()[hi].calls
        for i in 0..calls.Len() {
            if calls[i].slot == tagged {
                if !calls[i].megamorphic &&
                    (calls[i].targets[0] != a.inst_id || calls[i].targets[1] != a.func_idx) {
                    calls[i].megamorphic = true
                }
                return LiveHookOut.Ok(v: true)
            }
        }
        if calls.Len() < 64 {
            calls.Push(LiveCallSite(
                slot: tagged,
                targets: [a.inst_id, a.func_idx],
                ntargets: 1,
                megamorphic: false,
            )) else {}
        }
        return LiveHookOut.Ok(v: true)
    })
}

SampleWasmCallerSite(env: &runtime.Env, fp: u64, st_addr: uint, st_ro: &LiveTierState, inst_id: u32, func_idx: u32) {
    // relaxed; sampling throttle counter (always samples cold calls 0..15, then 1 in 64)
    nc := st_ro.wasm.native_calls.Load(atomic.Relaxed)
    if nc >= 16 && (nc & 63) != 0 {
        return
    }
    if fp == 0 {
        return
    }
    caller_fp := env.vs.ReadFrameCell(fp, stack.CellCallerVmSp)
    if caller_fp == 0 || caller_fp >= fp {
        return
    }
    caller_cc := env.vs.ReadFrameCell(caller_fp, stack.CellCodeRecord)
    if stack.IsNativeMarkerCell(caller_cc) {
        return
    }
    caller_fn := stack.DecodeFrameFnIndex(caller_cc)
    call_pc := env.s.agent_cx.lumen_pc
    RecordWasmCallSite(st_addr, caller_fn, call_pc, inst_id, func_idx)
}

// ---- Trap -> JS Error Mapping ----

ThrowNativeWasmTrap(env: mut runtime.Env, trap_code: u64): word.Value {
    if trap_code == WasmTrapHostException {
        return word.Exc
    }
    if trap_code == WasmTrapTerminated {
        return word.Term
    }
    if trap_code == WasmTrapOutOfMemory {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "WebAssembly out of memory")
    }
    if trap_code == u64(wasm_jit.TrapStackOverflow) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Maximum call stack size exceeded")
    }
    msg := match Trunc[u8](trap_code) {
        wasm_jit.TrapOutOfBounds { "out of bounds memory access" }
        wasm_jit.TrapUnreachable { "unreachable" }
        wasm_jit.TrapIntDivByZero { "integer divide by zero" }
        wasm_jit.TrapIntOverflow { "integer overflow" }
        wasm_jit.TrapInvalidConversion { "invalid conversion to integer" }
        wasm_jit.TrapIndirectCallTypeMismatch { "indirect call type mismatch" }
        wasm_jit.TrapIndirectCallNull { "uninitialized element" }
        wasm_jit.TrapTableOutOfBounds { "out of bounds table access" }
        _ { "WebAssembly runtime error" }
    }
    return errors.ThrowNative(env, realm.IntrinsicId.WebAssemblyRuntimeErrorProto, msg)
}

// ---- JS <-> Native Instance Sync (Memory 0, Globals, Table 0) ----

SyncJsMem0ToNative(env: &runtime.Env, inst: mut NativeWasmInst, fr: &JsWasmCallFrame): bool {
    mref := inst.ModuleRef() else { return false }
    if mref.mod.TotalMemories() == 0 {
        inst.vm_ctx.mem0_base = 0
        inst.vm_ctx.mem0_size = 0
        inst.guarded_mem_id = 0
        return true
    }
    mi := JsInstMemObj(env, fr.t.Load(&*env.vs, fr.inst_slot), 0) else { return false }
    flags := JsReadMemMetaU32(env, mi, JsMemMetaFlags)
    if (flags & JsMemFlagGuardedExternal) != 0 {
        mem_id := JsReadMemMetaU32(env, mi, JsMemMetaStoreId)
        if mem_id == 0 {
            return false
        }
        if inst.guarded_mem_id == mem_id && inst.vm_ctx.mem0_base != 0 {
            pages := JsReadMemMetaU32(env, mi, JsMemMetaPages)
            inst.vm_ctx.mem0_size = u64(pages) << 16
            return true
        }
        info := LiveWasmLookupGuardedMem(inst.tier_state_addr, mem_id) else {
            return false
        }
        inst.vm_ctx.mem0_base = info.base
        inst.vm_ctx.mem0_size = info.size
        inst.guarded_mem_id = mem_id
        return true
    }
    // CRITICAL SAFETY CHECK: NEVER run guarded_mem0-compiled code against a non-guarded DataStore/SAB memory!
    if mref.guarded_mem0 {
        return false
    }
    if (flags & JsMemFlagDataStore) == 0 {
        // Heap-fallback memory (minimal test fixtures without DataStores): fall back cleanly to Tier 0.
        return false
    }
    pages := JsReadMemMetaU32(env, mi, JsMemMetaPages)
    store_idx := trusted.StoreIndex(raw: JsReadMemMetaU32(env, mi, JsMemMetaStoreId))
    sv := env.realm.SharedStoreView(store_idx)
    inst.vm_ctx.mem0_base = env.s.c.DataBase() +% sv.offset
    inst.vm_ctx.mem0_size = u64(pages) << 16
    inst.guarded_mem_id = 0
    return true
}

SyncOneJsGlobalToNative(env: mut runtime.Env, inst: mut NativeWasmInst, fr: &JsWasmCallFrame, gi: int) {
    g_idx := JsInstGlobalObj(&*env, fr.t.Load(&*env.vs, fr.inst_slot), Trunc[u32](gi)) else { return }
    gt := JsGlobalTypeOf(&*env, g_idx)
    if gt.val_type.IsRef() {
        h := JsInternRef(env, fr, JsLoadAnySlot(&*env, g_idx, 0))
        inst.global_slots[gi] = wasm_jit.WasmArgSlot(lo: h, hi: 0)
        return
    }
    bits := JsLoadGlobalBits(&*env, g_idx)
    inst.global_slots[gi] = wasm_jit.WasmArgSlot(lo: bits.lo, hi: bits.hi)
}

SyncJsGlobalsToNative(env: mut runtime.Env, inst: mut NativeWasmInst, fr: &JsWasmCallFrame) {
    ng := inst.global_slots.Len()
    for gi in 0..ng {
        SyncOneJsGlobalToNative(env, inst, fr, gi)
    }
}

SyncOneNativeGlobalToJs(env: mut runtime.Env, inst: &NativeWasmInst, fr: &JsWasmCallFrame, gi: int) {
    g_idx := JsInstGlobalObj(&*env, fr.t.Load(&*env.vs, fr.inst_slot), Trunc[u32](gi)) else { return }
    gt := JsGlobalTypeOf(&*env, g_idx)
    if !gt.mutable {
        return
    }
    slot := inst.global_slots[gi]
    if gt.val_type.IsRef() {
        js_v := JsResolveRef(&*env, fr, slot.lo)
        _ = JsStoreAnySlot(env, g_idx, 0, js_v)
        return
    }
    JsStoreGlobalBits(env, g_idx, slot.lo, slot.hi)
}

SyncNativeGlobalsToJs(env: mut runtime.Env, inst: &NativeWasmInst, fr: &JsWasmCallFrame) {
    ng := inst.global_slots.Len()
    for gi in 0..ng {
        SyncOneNativeGlobalToJs(env, inst, fr, gi)
    }
}

view struct EnsureJsInstReq {
    mh: u32
    need_explicit: bool
    mod_bytes: []u8
    code: mut trusted.CodeTable
    tbl_addr: uint
    stk_lim: u64
    out: mut u32
}

// Resolves or lazily materializes the `NativeWasmInst` bound to JS `InstanceWasmInstance` `inst_obj`.
// If mem0 is a non-guarded DataStore/SAB memory while the primary module was compiled `guarded_mem0: true`,
// lazily compiles and caches an explicit-bounds (`guarded_mem0: false`) variant so guarded code NEVER runs
// against unguarded backing while preserving full native JIT speed for shared / >16-cap memories.
EnsureJsNativeInstId(env: mut runtime.Env, st_addr: uint, inst_obj: word.Value): ?u32 {
    inst_idx := word.RefIndex(inst_obj)
    existing := Trunc[u32](env.s.bt.CellLoadValue(env.s.c, inst_idx, JsWasmInstCellBytes, cell.OffWasmHandle))
    if existing != 0 {
        return some(existing)
    }
    mod_w := JsLoadAnySlot(&*env, inst_idx, JsInstSlotModule)
    if !JsIsWasmObjType(&*env, mod_w, cell.InstanceWasmModule) {
        return none
    }
    mod_idx := word.RefIndex(mod_w)
    mod_handle := Trunc[u32](env.s.bt.CellLoadValue(env.s.c, mod_idx, JsWasmModCellBytes, cell.OffWasmHandle) >> 32)
    if mod_handle == 0 {
        return none
    }
    var need_explicit := false
    if mi := JsInstMemObj(&*env, inst_obj, 0) {
        mflags := JsReadMemMetaU32(&*env, mi, JsMemMetaFlags)
        if (mflags & JsMemFlagGuardedExternal) == 0 {
            if (mflags & JsMemFlagDataStore) != 0 {
                need_explicit = true
            } else {
                return none
            }
        }
    }
    st_ro := RtRef[LiveTierState](st_addr)
    // acquire; pairs with the release in LiveTierRuntime.Close
    if st_ro.magic != LiveTierMagic || st_ro.self_addr != st_addr || st_ro.closed_atomic.Load(atomic.Acquire) != 0 {
        return none
    }
    var sc := env.scratch.Sub() else {
        return none
    }
    defer sc.Free()
    sc_alloc := sc.Alloc()
    var mod_bytes := HeapList[u8].New(sc_alloc)
    defer mod_bytes.Free(sc_alloc)
    if need_explicit {
        var loaded := JsReadWasmModuleBytes(&*env, sc_alloc, mod_idx) else {
            return none
        }
        Swap(mut mod_bytes, mut loaded)
        loaded.Free(sc_alloc)
    }

    lock_ref := RtRef[atomic.Spin[u32]](raw.Addr(raw.Of(&st_ro.state_lock)))
    var g := lock_ref.Lock()
    defer g.Unlock()
    // Re-check under lock in case another path materialized it first.
    again := Trunc[u32](env.s.bt.CellLoadValue(env.s.c, inst_idx, JsWasmInstCellBytes, cell.OffWasmHandle))
    if again != 0 {
        return some(again)
    }
    tbl_addr := raw.Addr(raw.OfMut(mut *env.code))
    stk_lim := env.s.agent_cx.stack_limit
    var out_id: u32 = 0
    req := EnsureJsInstReq(
        mh: mod_handle,
        need_explicit: need_explicit,
        mod_bytes: mod_bytes.Items(),
        code: mut *env.code,
        tbl_addr: tbl_addr,
        stk_lim: stk_lim,
        out: mut out_id,
    )
    RtWithMut[LiveTierState, EnsureJsInstReq](st_addr, req, fn(st: mut LiveTierState, a: EnsureJsInstReq) {
        EnsureJsInstReq(mh, need_explicit: need_exp, mod_bytes: mb, code: tbl, tbl_addr: ta, stk_lim: lim, out: out_p) := a
        if st.closed {
            return
        }
        var eff_mh := mh
        if need_exp {
            mref := st.FindWasmModuleRef(mh) else { return }
            if mref.guarded_mem0 {
                if mref.explicit_bounds_handle != 0 {
                    eff_mh = mref.explicit_bounds_handle
                } else {
                    alt := st.CompileWasmModuleInternal(tbl, mb, false) else { return }
                    if b := mut st.wasm.modules.ItemsMut()[Cast[int](mh -% 1)] {
                        b.Mut().explicit_bounds_handle = alt
                    }
                    eff_mh = alt
                }
            }
        }
        if id := st.AllocNativeWasmInstBase(eff_mh, true, none, 0) {
            if im := st.FindWasmInstMut(id) {
                im.code_table_addr = ta
                im.vm_ctx.stack_limit = lim
            }
            *out_p = id
        }
    })
    if out_id == 0 {
        return none
    }
    _ = env.s.bt.CellStoreValue(env.s.c, inst_idx, JsWasmInstCellBytes, cell.OffWasmHandle, u64(out_id))
    return some(out_id)
}

// Synchronizes slot `elem_idx` of table 0 from JS `InstanceWasmTable` into `inst.table0_slots[elem_idx]`.
// Always zeroes `inst.table0_slots[elem_idx]` first so any failure path leaves no stale native target.
// Returns false if a funcref slot points to a foreign Wasm instance (caller falls back to Tier 0).
SyncJsTable0SlotToNative(env: mut runtime.Env, inst: mut NativeWasmInst, fr: &JsWasmCallFrame, elem_idx: u32): bool {
    ti := JsInstTableObj(&*env, fr.t.Load(&*env.vs, fr.inst_slot), 0) else { return true }
    if Cast[int](elem_idx) >= inst.table0_slots.Len() {
        return false
    }
    zero := wasm_jit.WasmTableSlot(sig_id: 0, target_pc: 0, target_ctx: 0, ref_word: 0)
    inst.table0_slots[Cast[int](elem_idx)] = zero
    v := JsLoadAnySlot(&*env, ti, elem_idx)
    if word.IsNull(v) || word.IsUndefined(v) {
        return true
    }
    meta := env.s.bt.CellLoadValue(env.s.c, ti, JsWasmSingleCellBytes, cell.OffWasmHandle)
    if (meta & JsTableFlagExternRef) != 0 {
        h := JsInternRef(env, fr, v)
        inst.table0_slots[Cast[int](elem_idx)] = wasm_jit.WasmTableSlot(sig_id: 0, target_pc: 0, target_ctx: 0, ref_word: h)
        return true
    }
    dec := JsDecodeExportedWasmFn(&*env, v) else {
        return true
    }
    self_inst_obj := fr.t.Load(&*env.vs, fr.inst_slot)
    if dec.inst_obj != self_inst_obj {
        // Cross-instance funcref in table 0: foreign NativeWasmInst is unsynced; keep slot zeroed and fall back to Tier 0.
        return false
    }
    mref := inst.ModuleRef() else { return false }
    ft := mref.mod.FuncTypeOf(dec.func_idx) else { return false }
    target_pc := LoadWasmFuncPc(&*inst, dec.func_idx)
    if target_pc == 0 {
        return false
    }
    target_ctx := u64(raw.Addr(raw.Of(&inst.vm_ctx)))
    sig_id := wasm_jit.CanonicalSigId(ft)
    h := JsInternRef(env, fr, v)
    inst.table0_slots[Cast[int](elem_idx)] = wasm_jit.WasmTableSlot(
        sig_id: sig_id,
        target_pc: target_pc,
        target_ctx: target_ctx,
        ref_word: h,
    )
    return true
}

SyncJsTable0AllToNative(env: mut runtime.Env, inst: mut NativeWasmInst, fr: &JsWasmCallFrame): bool {
    ti := JsInstTableObj(&*env, fr.t.Load(&*env.vs, fr.inst_slot), 0) else {
        inst.table0_slots.Clear()
        inst.RefreshTable0Ptrs()
        return true
    }
    n := Cast[int](JsAnySlotLen(&*env, ti))
    alloc := inst.alloc
    zero := wasm_jit.WasmTableSlot(sig_id: 0, target_pc: 0, target_ctx: 0, ref_word: 0)
    inst.table0_slots.Clear()
    inst.table0_slots.Reserve(alloc, n) else { return false }
    for _ in 0..n {
        inst.table0_slots.Push(alloc, zero) else { return false }
    }
    inst.RefreshTable0Ptrs()
    var all_ok := true
    for i in 0..n {
        if !SyncJsTable0SlotToNative(env, inst, fr, Trunc[u32](i)) {
            all_ok = false
        }
    }
    return all_ok
}

// ---- JS Import Bridge & `ref.func` Helpers Called from Native Wasm ----

view struct JsCallImportReq {
    inst: mut NativeWasmInst
    frame: &JsWasmCallFrame
    import_idx: u32
    ft: &front_wasm.FuncType
    args: []wasm_jit.WasmArgSlot
    results: mut []wasm_jit.WasmArgSlot
    out: mut u64
}

JsWasmHelperCallImport(
    inst: mut NativeWasmInst,
    import_idx: u32,
    ft: &front_wasm.FuncType,
    args: []wasm_jit.WasmArgSlot,
    results: mut []wasm_jit.WasmArgSlot,
): u64 {
    env_addr := Trunc[uint](inst.vm_ctx.env_ptr)
    frame_addr := inst.js_frame_addr
    if env_addr == 0 || (env_addr & 7) != 0 || frame_addr == 0 || (frame_addr & 7) != 0 {
        return u64(wasm_jit.TrapUnreachable)
    }
    frame := RtRef[JsWasmCallFrame](frame_addr)
    var out: u64 = u64(wasm_jit.TrapUnreachable)
    req := JsCallImportReq(
        inst: inst,
        frame: frame,
        import_idx: import_idx,
        ft: ft,
        args: args,
        results: results,
        out: mut out,
    )
    RtWithMut[runtime.Env, JsCallImportReq](env_addr, req, fn(env: mut runtime.Env, c: JsCallImportReq) {
        JsCallImportReq(inst: im, frame: fr, import_idx: imp_i, ft: sig, args: a_in, results: r_out, out: out_p) := c
        // 1. Flush mutable native globals out to JS `WebAssembly.Global` objects before calling JS import.
        SyncNativeGlobalsToJs(env, &*im, fr)

        // 2. Reserve GC-rooted slots on `env.vs` BEFORE loading JS import callable (CS38!).
        pn := sig.params.Len()
        rn := sig.results.Len()
        ct := runtime.ReserveTop(env, 3 +% Cast[u64](pn)) else {
            *out_p = WasmTrapOutOfMemory
            return
        }
        defer runtime.Release(env, ct)
        ct.Store(mut *env.vs, 0, word.Undefined)
        ct.Store(mut *env.vs, 1, word.Undefined)
        ct.Store(mut *env.vs, 2, word.Undefined)

        imp_holder := JsLoadAnySlot(&*env, word.RefIndex(fr.t.Load(&*env.vs, fr.inst_slot)), JsInstSlotImportFuncs)
        if !word.IsObject(imp_holder) {
            *out_p = u64(wasm_jit.TrapIndirectCallNull)
            return
        }
        callee := JsLoadAnySlot(&*env, word.RefIndex(imp_holder), imp_i)
        if !word.IsObject(callee) {
            *out_p = u64(wasm_jit.TrapIndirectCallNull)
            return
        }
        ct.Store(mut *env.vs, 0, callee)

        for i in 0..pn {
            js_a := JsSlotToJsVal(env, fr, sig.params[i], a_in[i])
            if word.IsSentinel(js_a) {
                *out_p = if js_a == word.Term { WasmTrapTerminated } else { WasmTrapHostException }
                return
            }
            ct.Store(mut *env.vs, 3 +% Cast[u64](i), js_a)
        }

        var sc := env.scratch.Sub() else {
            *out_p = WasmTrapOutOfMemory
            return
        }
        defer sc.Free()
        js_args := sc.Slice[word.Value](pn) else {
            *out_p = WasmTrapOutOfMemory
            return
        }
        for i in 0..pn {
            js_args[i] = ct.Load(&*env.vs, 3 +% Cast[u64](i))
        }

        // 3. Invoke JS import (may trigger moving Halo GC, mutate memory/globals/tables, or re-enter Wasm!).
        // Root `res` in `ct[1]` immediately BEFORE post-import resync (which may allocate via `JsInternRef`)!
        res := runtime.Call(env, ct.Load(&*env.vs, 0), word.Undefined, js_args[..])
        ct.Store(mut *env.vs, 1, res)
        // Always resync memory 0, globals, and table 0 back from JS even before checking return error!
        _ = SyncJsMem0ToNative(&*env, im, fr)
        SyncJsGlobalsToNative(env, im, fr)
        _ = SyncJsTable0AllToNative(env, im, fr)

        res_now := ct.Load(&*env.vs, 1)
        if res_now == word.Term {
            *out_p = WasmTrapTerminated
            return
        }
        if res_now == word.Exc {
            *out_p = WasmTrapHostException
            return
        }
        if rn == 0 {
            *out_p = 0
            return
        }
        if rn == 1 {
            ct.Store(mut *env.vs, 2, ct.Load(&*env.vs, 1))
            slot := JsConvertToWasmSlot(env, fr, &ct, 2, sig.results[0]) else {
                *out_p = WasmTrapHostException
                return
            }
            r_out[0] = slot
            *out_p = 0
            return
        }
        if !word.IsObject(ct.Load(&*env.vs, 1)) {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Multi-value WebAssembly import must return an iterable object")
            *out_p = WasmTrapHostException
            return
        }
        for i in 0..rn {
            key := prop.PropertyKey.Index(i: Trunc[u32](i))
            ev := runtime.GetProperty(env, word.RefIndex(ct.Load(&*env.vs, 1)), key, ct.Load(&*env.vs, 1))
            if word.IsSentinel(ev) {
                *out_p = if ev == word.Term { WasmTrapTerminated } else { WasmTrapHostException }
                return
            }
            ct.Store(mut *env.vs, 2, ev)
            slot := JsConvertToWasmSlot(env, fr, &ct, 2, sig.results[i]) else {
                *out_p = WasmTrapHostException
                return
            }
            r_out[i] = slot
        }
        *out_p = 0
    })
    return out
}

JsWasmHelperRefFunc(inst: mut NativeWasmInst, func_idx: u32): u64 {
    return WithJsWasmEnv[u32](inst, &func_idx, WasmOutFail(), fn(env: mut runtime.Env, im: mut NativeWasmInst, fr: &JsWasmCallFrame, fi: &u32): WasmHelperOut {
        _ = im
        funcs := JsLoadAnySlot(&*env, word.RefIndex(fr.t.Load(&*env.vs, fr.inst_slot)), JsInstSlotFuncs)
        if !word.IsObject(funcs) {
            return WasmOutOk(0)
        }
        f := JsLoadAnySlot(&*env, word.RefIndex(funcs), *fi)
        return WasmOutOk(JsInternRef(env, fr, f))
    }).v
}

// ---- JS Exported Wasm Function Native Execution Driver ----

JsExecWasmExportNative(
    env: mut runtime.Env,
    fp: u64,
    st_addr: uint,
    inst_obj: word.Value,
    func_idx: u32,
): ?word.Value {
    // Reject `new exportedFn(...)` immediately per WebAssembly JS API spec.
    if !word.IsUndefined(runtime.NewTargetArg(&*env, fp)) {
        return some(runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "WebAssembly exported function is not a constructor"))
    }
    inst_id := EnsureJsNativeInstId(env, st_addr, inst_obj) else {
        return none
    }
    st_ro := RtRef[LiveTierState](st_addr)
    // acquire; pairs with the release in LiveTierRuntime.Close
    if st_ro.magic != LiveTierMagic || st_ro.self_addr != st_addr || st_ro.closed_atomic.Load(atomic.Acquire) != 0 {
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
    type_idx := mref.mod.FuncTypeIdxOf(func_idx) else {
        return none
    }
    ft := &mref.mod.types[Cast[int](type_idx)]
    pn := ft.params.Len()
    rn := ft.results.Len()
    entry_pc := mref.entry_stub_pcs[Cast[int](type_idx)]
    fast_pc := mref.fast_js_pcs[Cast[int](type_idx)]
    if entry_pc == 0 || Cast[int](func_idx) >= inst_ro.func_table.Len() {
        return none
    }
    // Reject v128 boundary types cleanly before entering native code (skipped when `fast_pc != 0`, which is scalar-only).
    if fast_pc == 0 {
        for i in 0..pn {
            if ft.params[i] == front_wasm.ValType.V128 {
                return some(runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "v128 values cannot cross the JavaScript/WebAssembly boundary"))
            }
        }
        for i in 0..rn {
            if ft.results[i] == front_wasm.ValType.V128 {
                return some(runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "v128 values cannot cross the JavaScript/WebAssembly boundary"))
            }
        }
    }

    argc := runtime.ArgCount(&*env, fp)
    SampleWasmCallerSite(&*env, fp, st_addr, st_ro, inst_id, func_idx)

    // Ultra-fast zero-alloc pure path: no memories/tables/globals/imports -> skip ReserveTop, JsAllocAnyHolder,
    // and all JS <-> Native state syncs, calling `EmitFastJsToWasmWrapper` directly!
    if inst_ro.is_pure_fast && fast_pc != 0 && Cast[int](argc) >= pn {
        target_pc := LoadWasmFuncPc(inst_ro, func_idx)
        if target_pc == 0 {
            return none
        }
        tbl_addr := raw.Addr(raw.OfMut(mut *env.code))
        stk_lim := env.s.agent_cx.stack_limit
        if inst_ro.code_table_addr != tbl_addr || inst_ro.vm_ctx.stack_limit != stk_lim {
            RtWithMut[NativeWasmInst, (ta: uint, lim: u64)](inst_addr, (ta: tbl_addr, lim: stk_lim), fn(im: mut NativeWasmInst, a: (ta: uint, lim: u64)) {
                im.code_table_addr = a.ta
                im.vm_ctx.stack_limit = a.lim
            })
        }
        var fast_args: [4]word.Value = [word.Undefined; 4]
        for i in 0..pn {
            fast_args[i] = runtime.Arg(&*env, fp, Trunc[u32](i))
        }
        fast_res := CallWasmFastJsWrapper(Trunc[uint](fast_pc), inst_addr, target_pc, u64(argc), raw.Addr(raw.Of(&fast_args[0])))
        if fast_res != word.Fallback {
            BumpWasmFastTelemetry(st_ro)
            if fast_res == word.Exc {
                trap_c := RtRef[NativeWasmInst](inst_addr).vm_ctx.trap_code
                RtWithMut[NativeWasmInst, u64](inst_addr, 0, fn(im: mut NativeWasmInst, z: u64) { im.vm_ctx.trap_code = z })
                return some(ThrowNativeWasmTrap(env, trap_c))
            }
            return some(fast_res)
        }
    }

    // Reserve GC-rooted temps on `env.vs`: 0=inst_obj, 1=ref_tbl, 2=tmp, 3=result_arr, 4=elem_tmp.
    t := runtime.ReserveTop(env, 5) else {
        return some(word.Exc)
    }
    defer runtime.Release(env, t)
    dec_live := JsDecodeExportedWasmFn(&*env, runtime.CalleeArg(&*env, fp)) else {
        return none
    }
    t.Store(mut *env.vs, 0, dec_live.inst_obj)
    t.Store(mut *env.vs, 1, word.Undefined)
    t.Store(mut *env.vs, 2, word.Undefined)
    t.Store(mut *env.vs, 3, word.Undefined)
    t.Store(mut *env.vs, 4, word.Undefined)
    // Non-ref stateful path skips `JsAllocAnyHolder` (0 GC allocs per call); `JsInternRef` allocates lazily if ever needed.
    if inst_ro.needs_ref_tbl {
        ref_tbl := JsAllocAnyHolder(env) else {
            return some(runtime.InternalIn(env))
        }
        t.Store(mut *env.vs, 1, ref_tbl)
    }

    var frame := JsWasmCallFrame(t: &t, inst_slot: 0, ref_tbl_slot: 1, tmp_slot: 2, prev_addr: 0)
    frame_addr := raw.Addr(raw.Of(&frame))
    env_addr := raw.Addr(raw.OfMut(env))
    tbl_addr := raw.Addr(raw.OfMut(mut *env.code))
    stk_lim := env.s.agent_cx.stack_limit
    has_mems := mref.mod.TotalMemories() > 0
    has_tbls := mref.mod.TotalTables() > 0
    has_globs := inst_ro.global_slots.Len() > 0

    var prev_env: u64 = 0
    var prev_tbl: uint = 0
    var prev_lim: u64 = 0
    var prev_fr: uint = 0
    var sync_ok := true
    RtWithMut[NativeWasmInst, (e: mut runtime.Env, fr: &JsWasmCallFrame, fr_a: uint, ea: uint, ta: uint, lim: u64, hm: bool, ht: bool, hg: bool, pe: mut u64, pt: mut uint, pl: mut u64, pfr: mut uint, ok: mut bool)](
        inst_addr,
        (e: mut *env, fr: &frame, fr_a: frame_addr, ea: env_addr, ta: tbl_addr, lim: stk_lim, hm: has_mems, ht: has_tbls, hg: has_globs, pe: mut prev_env, pt: mut prev_tbl, pl: mut prev_lim, pfr: mut prev_fr, ok: mut sync_ok),
        fn(im: mut NativeWasmInst, a: (e: mut runtime.Env, fr: &JsWasmCallFrame, fr_a: uint, ea: uint, ta: uint, lim: u64, hm: bool, ht: bool, hg: bool, pe: mut u64, pt: mut uint, pl: mut u64, pfr: mut uint, ok: mut bool)) {
            (e: e_m, fr: fr_r, fr_a: fra, ea: ea_v, ta: ta_v, lim: lim_v, hm, ht, hg, pe: pe_p, pt: pt_p, pl: pl_p, pfr: pfr_p, ok: ok_p) := a
            *pe_p = im.vm_ctx.env_ptr
            *pt_p = im.code_table_addr
            *pl_p = im.vm_ctx.stack_limit
            *pfr_p = im.js_frame_addr
            im.vm_ctx.env_ptr = u64(ea_v)
            im.code_table_addr = ta_v
            im.vm_ctx.stack_limit = lim_v
            im.js_frame_addr = fra
            if hm && !SyncJsMem0ToNative(&*e_m, im, fr_r) {
                *ok_p = false
                return
            }
            if ht && !SyncJsTable0AllToNative(e_m, im, fr_r) {
                *ok_p = false
                return
            }
            if hg {
                SyncJsGlobalsToNative(e_m, im, fr_r)
            }
        },
    )
    defer {
        RtWithMut[NativeWasmInst, (pe: u64, pt: uint, pl: u64, pfr: uint)](
            inst_addr,
            (pe: prev_env, pt: prev_tbl, pl: prev_lim, pfr: prev_fr),
            fn(im: mut NativeWasmInst, a: (pe: u64, pt: uint, pl: u64, pfr: uint)) {
                im.vm_ctx.env_ptr = a.pe
                im.code_table_addr = a.pt
                im.vm_ctx.stack_limit = a.pl
                im.js_frame_addr = a.pfr
            },
        )
    }
    if !sync_ok {
        return none
    }

    target_pc := LoadWasmFuncPc(inst_ro, func_idx)
    if target_pc == 0 {
        return none
    }

    // Fast path: 0..4 scalar (`i32`/`f32`/`f64`) signature -> `EmitFastJsToWasmWrapper`!
    if !inst_ro.is_pure_fast && fast_pc != 0 && Cast[int](argc) >= pn {
        var fast_args: [4]word.Value = [word.Undefined; 4]
        for i in 0..pn {
            fast_args[i] = runtime.Arg(&*env, fp, Trunc[u32](i))
        }
        argv_addr := raw.Addr(raw.Of(&fast_args[0]))
        fast_res := CallWasmFastJsWrapper(Trunc[uint](fast_pc), inst_addr, target_pc, u64(argc), argv_addr)
        if fast_res != word.Fallback {
            t.Store(mut *env.vs, 2, fast_res)
            // relaxed; monotonic telemetry counters read by LiveWasmStats
            _ = st_ro.wasm.native_calls.FetchAdd(1, atomic.Relaxed)
            // relaxed; monotonic telemetry counters read by LiveWasmStats
            _ = st_ro.wasm.fast_wrapper_calls.FetchAdd(1, atomic.Relaxed)
            if has_globs {
                SyncNativeGlobalsToJs(env, RtRef[NativeWasmInst](inst_addr), &frame)
            }
            fast_now := t.Load(&*env.vs, 2)
            if fast_now == word.Exc {
                trap_c := RtRef[NativeWasmInst](inst_addr).vm_ctx.trap_code
                RtWithMut[NativeWasmInst, u64](inst_addr, 0, fn(im: mut NativeWasmInst, z: u64) { im.vm_ctx.trap_code = z })
                return some(ThrowNativeWasmTrap(env, trap_c))
            }
            return some(fast_now)
        }
    }

    // Universal path: full WebIDL JS -> Wasm conversion + `EmitWasmEntryStub`!
    var io_len := pn
    if rn > io_len {
        io_len = rn
    }
    if io_len == 0 {
        io_len = 1
    }
    var sc := env.scratch.Sub() else {
        return some(runtime.InternalIn(env))
    }
    defer sc.Free()
    var io_buf := sc.Slice[wasm_jit.WasmArgSlot](io_len) else {
        return some(runtime.InternalIn(env))
    }
    for i in 0..io_len {
        io_buf[i] = wasm_jit.WasmArgSlot(lo: 0, hi: 0)
    }
    for i in 0..pn {
        t.Store(mut *env.vs, 2, runtime.Arg(&*env, fp, Trunc[u32](i)))
        slot := JsConvertToWasmSlot(env, &frame, &t, 2, ft.params[i]) else {
            return some(word.Exc)
        }
        io_buf[i] = slot
    }
    // Re-sync mem0, table0, and globals after JS argument `valueOf()` coercion (which may mutate
    // memory, globals, tables, or re-enter Wasm). If sync fails (e.g. foreign table0 entry), fall back to Tier 0.
    if has_mems || has_tbls || has_globs {
        var post_sync_ok := true
        RtWithMut[NativeWasmInst, (e: mut runtime.Env, fr: &JsWasmCallFrame, hm: bool, ht: bool, hg: bool, ok: mut bool)](
            inst_addr,
            (e: mut *env, fr: &frame, hm: has_mems, ht: has_tbls, hg: has_globs, ok: mut post_sync_ok),
            fn(im: mut NativeWasmInst, a: (e: mut runtime.Env, fr: &JsWasmCallFrame, hm: bool, ht: bool, hg: bool, ok: mut bool)) {
                (e: e_m, fr: fr_r, hm, ht, hg, ok: ok_p) := a
                if hm && !SyncJsMem0ToNative(&*e_m, im, fr_r) {
                    *ok_p = false
                    return
                }
                if ht && !SyncJsTable0AllToNative(e_m, im, fr_r) {
                    *ok_p = false
                    return
                }
                if hg {
                    SyncJsGlobalsToNative(e_m, im, fr_r)
                }
            },
        )
        if !post_sync_ok {
            return none
        }
    }

    // relaxed; monotonic telemetry counter read by LiveWasmStats
    _ = st_ro.wasm.native_calls.FetchAdd(1, atomic.Relaxed)
    // Reload latest target_pc (may have been promoted by tier-up during JS coercion).
    live_pc := LoadWasmFuncPc(RtRef[NativeWasmInst](inst_addr), func_idx)
    if live_pc == 0 {
        return none
    }
    trap := CallWasmEntryStub(Trunc[uint](entry_pc), inst_addr, live_pc, raw.Addr(raw.OfMut(mut io_buf[0])))
    if has_globs {
        SyncNativeGlobalsToJs(env, RtRef[NativeWasmInst](inst_addr), &frame)
    }
    if trap != 0 {
        return some(ThrowNativeWasmTrap(env, trap))
    }

    if rn == 0 {
        return some(word.Undefined)
    }
    if rn == 1 {
        return some(JsSlotToJsVal(env, &frame, ft.results[0], io_buf[0]))
    }
    arr := runtime.NewArrayIn(env)
    if word.IsSentinel(arr) {
        return some(arr)
    }
    t.Store(mut *env.vs, 3, arr)
    for i in 0..rn {
        js_v := JsSlotToJsVal(env, &frame, ft.results[i], io_buf[i])
        if word.IsSentinel(js_v) {
            return some(js_v)
        }
        t.Store(mut *env.vs, 4, js_v)
        key := prop.PropertyKey.Index(i: Trunc[u32](i))
        r := runtime.DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, 3)), key, &runtime.DataDescriptor(t.Load(&*env.vs, 4), shape.AttrDefaultData))
        if word.IsSentinel(r) {
            return some(word.Exc)
        }
    }
    return some(t.Load(&*env.vs, 3))
}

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
/// falling back seamlessly to Tier 0 in `--lockdown` mode (`plan/W1.md`, `L-677`).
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
