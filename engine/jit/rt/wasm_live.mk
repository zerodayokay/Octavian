// Live WebAssembly Native Compilation, Instantiation, Execution, & Lifecycle State (`LiveWasmState`,
// `LiveWasmModule`, `NativeWasmInst`, standalone `CompileWasmNative`/`InstantiateWasmNative`/`CallWasmNative`,
// and `LiveTierRuntime.WasmHooks`; `plan/W1.md`).
// 100% pure safe Mk (zero unsafe).

import front_wasm = oct_front.wasm
import oct_heap.cage
import oct_heap.trusted
import oct_platform.fault
import oct_platform.vm
import std.atomic
import std.raw
import wasm_jit = wasm

const NativeWasmInstMagic: u64 = 0x4F43_5457_4153_4D31

/// Default call-count threshold before a hot `Glint-Wasm` function automatically tiers up via `WasmHelperTierUp`.
export const WasmDefaultTierUpBudget: i32 = 100

/// Maximum number of 10 GiB hardware-guarded `WasmLinearRegion` memories allocated per cluster via JS `WebAssembly.Memory`.
const MaxGuardedWasmMemories: int = 16

// Extended `WasmVmCtx.trap_code` values beyond Core 2.0 `Trap*` (1..9) for JS/host propagation.
const WasmTrapHostException: u64 = 10
const WasmTrapTerminated: u64 = 11
const WasmTrapOutOfMemory: u64 = 12

/// Telemetry counters for live native WebAssembly JIT execution.
export struct LiveWasmStats {
    /// Total validated Wasm modules natively compiled.
    export modules_compiled: u32
    /// Total native Wasm code objects compiled (Tier 1 Liftoff + Tier 2 tier-ups).
    export funcs_compiled: u32
    /// Total automatic Tier 1 -> Tier 2 tier-ups completed via `WasmHelperTierUp`.
    export tier_up_count: u32
    /// Total native Wasm invocations executed through compiled x86-64 code.
    export native_calls: u64
    /// Total JS-to-Wasm calls dispatched through `EmitFastJsToWasmWrapper`.
    export fast_wrapper_calls: u64
    /// Total hardware guard-page trap sites registered into `oct_platform.fault`.
    export trap_sites_registered: u32
    /// Total 10 GiB hardware-guarded `WasmLinearRegion` memories allocated.
    export guarded_memories: u32
    /// Total tiny pure Wasm leaf call sites inlined directly into Helios JS O2 IR.
    export inlined_sites: u32
}

/// Host import callback signature for standalone native Wasm instantiation (`InstantiateWasmNative`).
/// Arguments are `(host_ctx, import_idx, args, results) -> trap_code` (`0` = ok, non-zero = `Trap*`).
export type NativeWasmHostFn = fn(uint, u32, []wasm_jit.WasmArgSlot, mut []wasm_jit.WasmArgSlot): u8

linear struct NativeWasmTable {
    elem_type: front_wasm.RefType
    has_max: bool
    max_len: u32
    slots: HeapList[wasm_jit.WasmTableSlot]
}

FreeNativeWasmTable(t: NativeWasmTable, alloc: &Alloc) {
    NativeWasmTable(elem_type: _, has_max: _, max_len: _, slots) := t
    slots.Free(alloc)
}

linear struct NativeWasmElemSeg {
    dropped: bool
    refs: HeapList[u64]
}

FreeNativeWasmElemSeg(e: NativeWasmElemSeg, alloc: &Alloc) {
    NativeWasmElemSeg(dropped: _, refs) := e
    refs.Free(alloc)
}

linear view struct LiveWasmModule {
    handle: u32
    alloc: &Alloc
    mod: front_wasm.WasmModule
    guarded_mem0: bool
    explicit_bounds_handle: u32
    def_tier1_pcs: []u64
    def_tier2_pcs: []atomic.Atomic[u64]
    import_bridge_pcs: []u64
    entry_stub_pcs: []u64
    fast_js_pcs: []u64
    code_start_idx: int
    code_end_idx: int
    dropped: bool
}

FreeLiveWasmModule(m: LiveWasmModule) {
    LiveWasmModule(
        handle: _,
        alloc,
        mod,
        guarded_mem0: _,
        explicit_bounds_handle: _,
        def_tier1_pcs: _,
        def_tier2_pcs: _,
        import_bridge_pcs: _,
        entry_stub_pcs: _,
        fast_js_pcs: _,
        code_start_idx: _,
        code_end_idx: _,
        dropped: _,
    ) := m
    mod.Free(alloc)
}

linear view struct NativeWasmInst {
    // MUST BE FIRST FIELD (offset 0) so `r12` (`WasmVmCtx*`) directly addresses `NativeWasmInst`!
    vm_ctx: wasm_jit.WasmVmCtx
    magic: u64
    inst_id: u32
    module_handle: u32
    guarded_mem_id: u32
    is_pure_fast: bool
    needs_ref_tbl: bool
    tier_state_addr: uint
    code_table_addr: uint
    is_js_backed: bool
    js_frame_addr: uint
    alloc: &Alloc
    helpers: wasm_jit.WasmHelperTable
    global_slots: List[wasm_jit.WasmArgSlot]
    global_ptrs: List[u64]
    func_table: []atomic.Atomic[u64]
    func_ctxs: List[u64]
    tier_budgets: List[i32]
    ret_buf_slots: List[wasm_jit.WasmArgSlot]
    data_dropped: List[u8]
    table0_elem_type: front_wasm.RefType
    table0_has_max: bool
    table0_max_len: u32
    table0_slots: HeapList[wasm_jit.WasmTableSlot]
    mem0_region: ?cage.WasmLinearRegion
    extra_tables: HeapList[NativeWasmTable]
    elem_segs: HeapList[NativeWasmElemSeg]
    host_fn: ?NativeWasmHostFn
    host_ctx: uint
}

FreeNativeWasmInst(inst: NativeWasmInst) {
    NativeWasmInst(
        vm_ctx: _,
        magic: _,
        inst_id: _,
        module_handle: _,
        guarded_mem_id: _,
        is_pure_fast: _,
        needs_ref_tbl: _,
        tier_state_addr: _,
        code_table_addr: _,
        is_js_backed: _,
        js_frame_addr: _,
        alloc,
        helpers: _,
        global_slots: _,
        global_ptrs: _,
        func_table: _,
        func_ctxs: _,
        tier_budgets: _,
        ret_buf_slots: _,
        data_dropped: _,
        table0_elem_type: _,
        table0_has_max: _,
        table0_max_len: _,
        table0_slots,
        mem0_region,
        extra_tables,
        elem_segs,
        host_fn: _,
        host_ctx: _,
    ) := inst
    if reg := mem0_region {
        reg.Release()
    }
    table0_slots.Free(alloc)
    var et := extra_tables
    for et.Len() > 0 {
        if tbl := et.Pop() {
            FreeNativeWasmTable(tbl, alloc)
        }
    }
    et.FreeEmpty(alloc)
    var es := elem_segs
    for es.Len() > 0 {
        if seg := es.Pop() {
            FreeNativeWasmElemSeg(seg, alloc)
        }
    }
    es.FreeEmpty(alloc)
}

linear view struct LiveWasmState {
    cur_chunk: ?vm.Chunk
    next_page: int
    tier_up_budget: i32
    code_objects: List[LiveWasmCodeObject]
    modules: HeapList[?Box[LiveWasmModule]]
    instances: HeapList[?Box[NativeWasmInst]]
    ext_memories: HeapList[?cage.WasmLinearRegion]
    modules_compiled: atomic.Atomic[u32]
    funcs_compiled: atomic.Atomic[u32]
    tier_up_count: atomic.Atomic[u32]
    native_calls: atomic.Atomic[u64]
    fast_wrapper_calls: atomic.Atomic[u64]
    trap_sites_registered: atomic.Atomic[u32]
    guarded_memories: atomic.Atomic[u32]
    inlined_sites: atomic.Atomic[u32]
}

NewLiveWasmState(a: &Arena, alloc: &Alloc): LiveWasmState from a, alloc {
    return LiveWasmState(
        cur_chunk: none,
        next_page: 0,
        tier_up_budget: WasmDefaultTierUpBudget,
        code_objects: List[LiveWasmCodeObject].New(a),
        modules: HeapList[?Box[LiveWasmModule]].New(alloc),
        instances: HeapList[?Box[NativeWasmInst]].New(alloc),
        ext_memories: HeapList[?cage.WasmLinearRegion].New(alloc),
        modules_compiled: atomic.Atomic[u32].New(0),
        funcs_compiled: atomic.Atomic[u32].New(0),
        tier_up_count: atomic.Atomic[u32].New(0),
        native_calls: atomic.Atomic[u64].New(0),
        fast_wrapper_calls: atomic.Atomic[u64].New(0),
        trap_sites_registered: atomic.Atomic[u32].New(0),
        guarded_memories: atomic.Atomic[u32].New(0),
        inlined_sites: atomic.Atomic[u32].New(0),
    )
}

FreeEmptyWasmState(w: LiveWasmState, alloc: &Alloc) {
    LiveWasmState(
        cur_chunk: _,
        next_page: _,
        tier_up_budget: _,
        code_objects: _,
        modules,
        instances,
        ext_memories,
        modules_compiled: _,
        funcs_compiled: _,
        tier_up_count: _,
        native_calls: _,
        fast_wrapper_calls: _,
        trap_sites_registered: _,
        guarded_memories: _,
        inlined_sites: _,
    ) := w
    var insts := instances
    for insts.Len() > 0 {
        if slot := insts.Pop() {
            if b := slot {
                FreeNativeWasmInst(b.Take(alloc))
            }
        }
    }
    insts.FreeEmpty(alloc)
    var mods := modules
    for mods.Len() > 0 {
        if slot := mods.Pop() {
            if b := slot {
                FreeLiveWasmModule(b.Take(alloc))
            }
        }
    }
    mods.FreeEmpty(alloc)
    var mems := ext_memories
    for mems.Len() > 0 {
        if slot := mems.Pop() {
            if reg := slot {
                reg.Release()
            }
        }
    }
    mems.FreeEmpty(alloc)
}

LiveTierState.WasmStats(&self): LiveWasmStats {
    // relaxed; monotonic telemetry counters read for observability
    mc := self.wasm.modules_compiled.Load(atomic.Relaxed)
    // relaxed; monotonic telemetry counters read for observability
    fc := self.wasm.funcs_compiled.Load(atomic.Relaxed)
    // relaxed; monotonic telemetry counters read for observability
    tu := self.wasm.tier_up_count.Load(atomic.Relaxed)
    // relaxed; monotonic telemetry counters read for observability
    nc := self.wasm.native_calls.Load(atomic.Relaxed)
    // relaxed; monotonic telemetry counters read for observability
    fw := self.wasm.fast_wrapper_calls.Load(atomic.Relaxed)
    // relaxed; monotonic telemetry counters read for observability
    ts := self.wasm.trap_sites_registered.Load(atomic.Relaxed)
    // relaxed; monotonic telemetry counters read for observability
    gm := self.wasm.guarded_memories.Load(atomic.Relaxed)
    // relaxed; monotonic telemetry counters read for observability
    inl_sites := self.wasm.inlined_sites.Load(atomic.Relaxed)
    return LiveWasmStats(
        modules_compiled: mc,
        funcs_compiled: fc,
        tier_up_count: tu,
        native_calls: nc,
        fast_wrapper_calls: fw,
        trap_sites_registered: ts,
        guarded_memories: gm,
        inlined_sites: inl_sites,
    )
}

LiveTierState.FindWasmModuleRef(&self, handle: u32): ?&LiveWasmModule from self {
    if handle == 0 || Cast[int](handle) > self.wasm.modules.Len() {
        return none
    }
    if b := &self.wasm.modules[Cast[int](handle -% 1)] {
        m := b.Ref()
        if !m.dropped {
            return some(m)
        }
    }
    return none
}

LiveTierState.FindWasmInstRef(&self, inst_id: u32): ?&NativeWasmInst from self {
    if inst_id == 0 || Cast[int](inst_id) > self.wasm.instances.Len() {
        return none
    }
    if b := &self.wasm.instances[Cast[int](inst_id -% 1)] {
        return some(b.Ref())
    }
    return none
}

LiveTierState.FindWasmInstMut(mut self, inst_id: u32): ?mut NativeWasmInst from self {
    if inst_id == 0 || Cast[int](inst_id) > self.wasm.instances.Len() {
        return none
    }
    if b := mut self.wasm.instances.ItemsMut()[Cast[int](inst_id -% 1)] {
        return some(b.Mut())
    }
    return none
}

LiveTierState.FindWasmInstAddr(&self, inst_id: u32): uint {
    inst := self.FindWasmInstRef(inst_id) else { return 0 }
    return raw.Addr(raw.Of(inst))
}

LiveTierState.RollbackWasmCodeObjects(mut self, start_idx: int) {
    for i in start_idx..self.wasm.code_objects.Len() {
        co := mut self.wasm.code_objects[i]
        if co.has_traps {
            _ = fault.UnregisterTrapRange(co.range.start, co.range.end)
            co.has_traps = false
        }
        co.retired = true
    }
}

// Validates and compiles a WebAssembly binary via Tier 1 `Glint-Wasm` Liftoff, installing all defined functions,
// import bridges, entry stubs, and eligible fast JS wrappers into `CodeSpace` as `CodeKindWasmFn` objects.
LiveTierState.CompileWasmModuleInternal(
    mut self,
    table: mut trusted.CodeTable,
    bytes: []u8,
    guarded_mem0: bool,
): ?u32 {
    if !IsWasmJitSupported() || self.closed {
        return none
    }
    alloc := self.alloc
    var m := front_wasm.ValidateModule(alloc, bytes) else {
        return none
    }
    self.EnsureCodeSpaceForWasm(table) else {
        m.Free(alloc)
        return none
    }

    code_start := self.wasm.code_objects.Len()
    n_def := m.codes.Len()
    n_imp := Cast[int](m.num_imported_funcs)
    n_types := m.types.Len()

    def_t1 := self.a.Slice[u64](n_def) else {
        m.Free(alloc)
        return none
    }
    def_t2 := NewAtomicU64Slice(self.a, n_def)
    imp_pcs := self.a.Slice[u64](n_imp) else {
        m.Free(alloc)
        return none
    }
    entry_pcs := self.a.Slice[u64](n_types) else {
        m.Free(alloc)
        return none
    }
    fast_pcs := self.a.Slice[u64](n_types) else {
        m.Free(alloc)
        return none
    }
    def_t1.Fill(0)
    imp_pcs.Fill(0)
    entry_pcs.Fill(0)
    fast_pcs.Fill(0)

    target_os := wasm_jit.HostTargetOs()
    var compiled_count: u32 = 0

    var empty_smap: [0]u32 = []

    // 1. Compile and install all defined functions with Tier 1 `Glint-Wasm` (`CompileLiftoff`).
    for di in 0..n_def {
        var sc := self.a.Sub() else {
            self.RollbackWasmCodeObjects(code_start)
            m.Free(alloc)
            return none
        }
        opts := wasm_jit.CompileOptions(
            features: self.cfg.features,
            target_os: target_os,
            code_index: 0,
            guarded_mem0: guarded_mem0,
            emit_tier_budget: true,
            emit_stack_check: true,
        )
        compiled := wasm_jit.CompileLiftoff(&sc, &m, Trunc[u32](di), opts) else {
            sc.Free()
            self.RollbackWasmCodeObjects(code_start)
            m.Free(alloc)
            return none
        }
        fidx := m.num_imported_funcs +% Trunc[u32](di)
        obj := self.InstallWasmCodeObject(table, &compiled, &empty_smap, fidx, "oct:wasm:liftoff") else {
            sc.Free()
            self.RollbackWasmCodeObjects(code_start)
            m.Free(alloc)
            return none
        }
        def_t1[di] = obj.range.start
        compiled_count = compiled_count +% 1
        sc.Free()
    }

    // 2. Compile and install import bridges for all imported functions (`0..num_imported_funcs`).
    for ii in 0..n_imp {
        ft := m.FuncTypeOf(Trunc[u32](ii)) else {
            self.RollbackWasmCodeObjects(code_start)
            m.Free(alloc)
            return none
        }
        var sc := self.a.Sub() else {
            self.RollbackWasmCodeObjects(code_start)
            m.Free(alloc)
            return none
        }
        sopts := wasm_jit.StubOptions(features: self.cfg.features, target_os: target_os, code_index: 0)
        bridge := wasm_jit.EmitWasmImportBridge(&sc, ft, Trunc[u32](ii), sopts) else {
            sc.Free()
            self.RollbackWasmCodeObjects(code_start)
            m.Free(alloc)
            return none
        }
        obj := self.InstallWasmCodeObject(table, &bridge, &empty_smap, Trunc[u32](ii), "oct:wasm:import") else {
            sc.Free()
            self.RollbackWasmCodeObjects(code_start)
            m.Free(alloc)
            return none
        }
        imp_pcs[ii] = obj.range.start
        sc.Free()
    }

    // 3. Compile and install universal entry stub and eligible fast JS wrapper per signature type.
    for ti in 0..n_types {
        ft := &m.types[ti]
        var sc := self.a.Sub() else {
            self.RollbackWasmCodeObjects(code_start)
            m.Free(alloc)
            return none
        }
        sopts := wasm_jit.StubOptions(features: self.cfg.features, target_os: target_os, code_index: 0)
        entry := wasm_jit.EmitWasmEntryStub(&sc, ft, sopts) else {
            sc.Free()
            self.RollbackWasmCodeObjects(code_start)
            m.Free(alloc)
            return none
        }
        eobj := self.InstallWasmCodeObject(table, &entry, &empty_smap, Trunc[u32](ti), "oct:wasm:entry") else {
            sc.Free()
            self.RollbackWasmCodeObjects(code_start)
            m.Free(alloc)
            return none
        }
        entry_pcs[ti] = eobj.range.start
        if wasm_jit.IsFastJsWrapperEligible(ft) {
            fast := wasm_jit.EmitFastJsToWasmWrapper(&sc, ft, sopts) else {
                sc.Free()
                self.RollbackWasmCodeObjects(code_start)
                m.Free(alloc)
                return none
            }
            fobj := self.InstallWasmCodeObject(table, &fast, &empty_smap, Trunc[u32](ti), "oct:wasm:fastjs") else {
                sc.Free()
                self.RollbackWasmCodeObjects(code_start)
                m.Free(alloc)
                return none
            }
            fast_pcs[ti] = fobj.range.start
        }
        sc.Free()
    }

    code_end := self.wasm.code_objects.Len()
    handle := Trunc[u32](self.wasm.modules.Len() + 1)
    lmod := LiveWasmModule(
        handle: handle,
        alloc: alloc,
        mod: m,
        guarded_mem0: guarded_mem0,
        explicit_bounds_handle: 0,
        def_tier1_pcs: def_t1[..],
        def_tier2_pcs: def_t2,
        import_bridge_pcs: imp_pcs[..],
        entry_stub_pcs: entry_pcs[..],
        fast_js_pcs: fast_pcs[..],
        code_start_idx: code_start,
        code_end_idx: code_end,
        dropped: false,
    )
    box := Box[LiveWasmModule].New(alloc, lmod) else {
        FreeLiveWasmModule(lmod)
        self.RollbackWasmCodeObjects(code_start)
        return none
    }
    var opt_box: ?Box[LiveWasmModule] = some(box)
    self.wasm.modules.Push(alloc, opt_box) else {
        if b2 := opt_box {
            FreeLiveWasmModule(b2.Take(alloc))
        }
        self.RollbackWasmCodeObjects(code_start)
        return none
    }
    // relaxed; monotonic telemetry counters read by LiveWasmStats
    _ = self.wasm.modules_compiled.FetchAdd(1, atomic.Relaxed)
    // relaxed; monotonic telemetry counters read by LiveWasmStats
    _ = self.wasm.funcs_compiled.FetchAdd(compiled_count, atomic.Relaxed)
    return some(handle)
}

// Finalizes internal raw self-pointers in a pinned `NativeWasmInst` after `Box[NativeWasmInst].New`.
NativeWasmInst.FinalizePointers(mut self) {
    self_addr := u64(raw.Addr(raw.Of(&self.vm_ctx)))
    self.vm_ctx.helpers_ptr = u64(raw.Addr(raw.Of(&self.helpers)))
    ng := self.global_slots.Len()
    for i in 0..ng {
        self.global_ptrs[i] = u64(raw.Addr(raw.Of(&self.global_slots[i])))
    }
    self.vm_ctx.globals_ptr = if ng > 0 { u64(raw.Addr(raw.Of(&self.global_ptrs[0]))) } else { 0 }
    nf := self.func_table.Len()
    for i in 0..nf {
        self.func_ctxs[i] = self_addr
    }
    self.vm_ctx.func_table_ptr = if nf > 0 { u64(raw.Addr(raw.Of(&self.func_table[0]))) } else { 0 }
    self.vm_ctx.func_ctx_ptr = if nf > 0 { u64(raw.Addr(raw.Of(&self.func_ctxs[0]))) } else { 0 }
    self.vm_ctx.tier_budgets_ptr = if self.tier_budgets.Len() > 0 { u64(raw.Addr(raw.Of(&self.tier_budgets[0]))) } else { 0 }
    self.vm_ctx.ret_buf = if self.ret_buf_slots.Len() > 0 { u64(raw.Addr(raw.Of(&self.ret_buf_slots[0]))) } else { 0 }
    self.RefreshTable0Ptrs()
    if reg := &self.mem0_region {
        self.vm_ctx.mem0_base = u64(reg.Base())
        self.vm_ctx.mem0_size = reg.ByteLen()
    }
}

// Computes the required `ret_buf` slot count covering all signatures in `m`.
ModuleRetBufCap(m: &front_wasm.WasmModule): int {
    var cap := 64
    for i in 0..m.types.Len() {
        ft := &m.types[i]
        if ft.params.Len() > cap {
            cap = ft.params.Len()
        }
        if ft.results.Len() > cap {
            cap = ft.results.Len()
        }
    }
    return cap
}

// Computes whether `m` uses any reference type (`externref`/`funcref`) in tables, globals, or function signatures.
ModuleNeedsRefTbl(m: &front_wasm.WasmModule): bool {
    if m.TotalTables() > 0 {
        return true
    }
    for i in 0..m.imports.Len() {
        match m.imports[i].desc {
            .Global(global: gt) {
                if gt.val_type.IsRef() {
                    return true
                }
            }
            _ {}
        }
    }
    for i in 0..m.globals.Len() {
        if m.globals[i].global_type.val_type.IsRef() {
            return true
        }
    }
    for i in 0..m.types.Len() {
        ft := &m.types[i]
        for pt in ft.params.Items() {
            if pt.IsRef() {
                return true
            }
        }
        for rt in ft.results.Items() {
            if rt.IsRef() {
                return true
            }
        }
    }
    return false
}

// Allocates and pins a `NativeWasmInst` for `module_handle` inside `self.wasm.instances`, returning its 1-based `inst_id`.
LiveTierState.AllocNativeWasmInstBase(
    mut self,
    module_handle: u32,
    is_js_backed: bool,
    host_fn: ?NativeWasmHostFn,
    host_ctx: uint,
): ?u32 {
    mref := self.FindWasmModuleRef(module_handle) else { return none }
    m := &mref.mod
    is_pure_fast := m.TotalMemories() == 0 && m.TotalTables() == 0 && m.TotalGlobals() == 0 && m.num_imported_funcs == 0
    needs_ref_tbl := ModuleNeedsRefTbl(m)
    total_funcs := Cast[int](m.TotalFuncs())
    n_imp := Cast[int](m.num_imported_funcs)
    n_def := m.codes.Len()
    total_globals := Cast[int](m.TotalGlobals())
    n_data := m.data_segments.Len()
    ret_cap := ModuleRetBufCap(m)
    guarded := mref.guarded_mem0
    budget_init := if self.wasm.tier_up_budget > 0 { self.wasm.tier_up_budget } else { WasmDefaultTierUpBudget }

    var global_slots := List[wasm_jit.WasmArgSlot].New(self.a)
    global_slots.Resize(total_globals, wasm_jit.WasmArgSlot(lo: 0, hi: 0)) else { return none }
    var global_ptrs := List[u64].New(self.a)
    global_ptrs.Resize(total_globals, 0) else { return none }

    func_table := NewAtomicU64Slice(self.a, total_funcs)
    for i in 0..n_imp {
        // release; pairs with the acquire in CallWasmStandalone and JsExecWasmExportNative
        func_table[i].Store(mref.import_bridge_pcs[i], atomic.Release)
    }
    for d in 0..n_def {
        // acquire; pairs with the release store in WasmHelperTierUp
        t2 := mref.def_tier2_pcs[d].Load(atomic.Acquire)
        pc := if t2 != 0 { t2 } else { mref.def_tier1_pcs[d] }
        // release; pairs with the acquire in CallWasmStandalone and JsExecWasmExportNative
        func_table[n_imp + d].Store(pc, atomic.Release)
    }

    var func_ctxs := List[u64].New(self.a)
    func_ctxs.Resize(total_funcs, 0) else { return none }
    var tier_budgets := List[i32].New(self.a)
    tier_budgets.Resize(n_def, budget_init) else { return none }
    for d in 0..n_def {
        // acquire; pairs with the release store in WasmHelperTierUp
        if mref.def_tier2_pcs[d].Load(atomic.Acquire) != 0 {
            tier_budgets[d] = 0x7FFF_FFFF
        }
    }
    var ret_buf_slots := List[wasm_jit.WasmArgSlot].New(self.a)
    ret_buf_slots.Resize(ret_cap, wasm_jit.WasmArgSlot(lo: 0, hi: 0)) else { return none }
    var data_dropped := List[u8].New(self.a)
    data_dropped.Resize(n_data, 0) else { return none }

    inst_id := Trunc[u32](self.wasm.instances.Len() + 1)
    id_flags := u64(inst_id) | (if guarded { u64(1) << 32 } else { u64(0) })
    alloc := self.alloc

    var t0_et := front_wasm.RefType.FuncRef
    var t0_has_max := false
    var t0_max: u32 = 0
    if tt0 := m.TableTypeOf(0) {
        t0_et = tt0.elem_type
        if mx := tt0.limits.max {
            t0_has_max = true
            t0_max = mx
        }
    }

    inst := NativeWasmInst(
        vm_ctx: wasm_jit.WasmVmCtx(
            mem0_base: 0,
            mem0_size: 0,
            globals_ptr: 0,
            func_table_ptr: 0,
            func_ctx_ptr: 0,
            table0_base: 0,
            table0_len: 0,
            tier_budgets_ptr: 0,
            helpers_ptr: 0,
            stack_limit: 0,
            trap_code: 0,
            instance_id_flags: id_flags,
            env_ptr: 0,
            ret_buf: 0,
            mem_table_ptr: 0,
            reserved120: 0,
        ),
        magic: NativeWasmInstMagic,
        inst_id: inst_id,
        module_handle: module_handle,
        guarded_mem_id: 0,
        is_pure_fast: is_pure_fast,
        needs_ref_tbl: needs_ref_tbl,
        tier_state_addr: self.self_addr,
        code_table_addr: 0,
        is_js_backed: is_js_backed,
        js_frame_addr: 0,
        alloc: alloc,
        helpers: BuildWasmHelperTable(),
        global_slots: global_slots,
        global_ptrs: global_ptrs,
        func_table: func_table,
        func_ctxs: func_ctxs,
        tier_budgets: tier_budgets,
        ret_buf_slots: ret_buf_slots,
        data_dropped: data_dropped,
        table0_elem_type: t0_et,
        table0_has_max: t0_has_max,
        table0_max_len: t0_max,
        table0_slots: HeapList[wasm_jit.WasmTableSlot].New(alloc),
        mem0_region: none,
        extra_tables: HeapList[NativeWasmTable].New(alloc),
        elem_segs: HeapList[NativeWasmElemSeg].New(alloc),
        host_fn: host_fn,
        host_ctx: host_ctx,
    )
    var box := Box[NativeWasmInst].New(alloc, inst) else {
        FreeNativeWasmInst(inst)
        return none
    }
    box.Mut().FinalizePointers()
    var opt_box: ?Box[NativeWasmInst] = some(box)
    self.wasm.instances.Push(alloc, opt_box) else {
        if b2 := opt_box {
            FreeNativeWasmInst(b2.Take(alloc))
        }
        return none
    }
    return some(inst_id)
}
