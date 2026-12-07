// Standalone native WebAssembly instantiation, execution, and public `LiveTierRuntime` Wasm API
// (`InstantiateWasmNative`, `CallWasmNative`, `CompileWasmNative`, `WasmHooks`, `WasmStats`; `plan/W1.md`, `L-677`).
// 100% pure safe Mk (zero unsafe).

import exec_wasm = oct_exec.wasm
import front_wasm = oct_front.wasm
import oct_exec.runtime
import oct_heap.cage
import oct_heap.trusted
import oct_platform.fault
import std.atomic
import std.raw
import wasm_jit = wasm

// Standalone constant-expression evaluation context for `InstantiateWasmStandalone`.
view struct StandaloneConstCtx {
    globals: &List[wasm_jit.WasmArgSlot]
    mod: &front_wasm.WasmModule
}

impl exec_wasm.ConstEvalCtx for StandaloneConstCtx {
    GetConstGlobal(mut self, global_idx: u32): exec_wasm.WasmVal {
        gi := Cast[int](global_idx)
        gt := self.mod.GlobalTypeOf(global_idx) else { return exec_wasm.WasmVal.I32(0) }
        if gi < 0 || gi >= self.globals.Len() {
            return exec_wasm.WasmVal.DefaultFor(gt.val_type)
        }
        s := self.globals[gi]
        if gt.val_type.IsRef() {
            if s.lo == 0 {
                return if gt.val_type == front_wasm.ValType.ExternRef {
                    exec_wasm.WasmVal.NullExternRef()
                } else {
                    exec_wasm.WasmVal.NullFuncRef()
                }
            }
            return if gt.val_type == front_wasm.ValType.ExternRef {
                exec_wasm.WasmVal.ExternRef(s.lo)
            } else {
                exec_wasm.WasmVal.FuncRef(s.lo)
            }
        }
        return exec_wasm.WasmVal(kind: gt.val_type, lo: s.lo, hi: s.hi)
    }

    GetConstFuncRef(mut self, func_idx: u32): exec_wasm.WasmVal {
        return exec_wasm.WasmVal.FuncRef(u64(func_idx) +% 1)
    }
}

// Instantiates compiled module `module_handle` for standalone native execution (including 10 GiB guarded
// `WasmLinearRegion` when `guarded_mem0 == true`), applies active elem/data segments, and executes `start`.
LiveTierState.InstantiateWasmStandalone(
    mut self,
    table: mut trusted.CodeTable,
    module_handle: u32,
    host_fn: ?NativeWasmHostFn,
    host_ctx: uint,
): ?u32 {
    inst_id := self.AllocNativeWasmInstBase(module_handle, false, host_fn, host_ctx) else {
        return none
    }
    inst_addr := self.FindWasmInstAddr(inst_id)
    if inst_addr == 0 {
        return none
    }
    mref := self.FindWasmModuleRef(module_handle) else { return none }
    m := &mref.mod
    guarded := mref.guarded_mem0

    var init_ok := true
    RtWithMut[NativeWasmInst, (mod_ptr: &front_wasm.WasmModule, guarded: bool, ok: mut bool)](
        inst_addr,
        (mod_ptr: m, guarded: guarded, ok: mut init_ok),
        fn(inst: mut NativeWasmInst, arg: (mod_ptr: &front_wasm.WasmModule, guarded: bool, ok: mut bool)) {
            mod := arg.mod_ptr
            al := inst.alloc
            // 1. Allocate linear memory 0 (if declared).
            if mod.memories.Len() > 0 {
                mt := mod.memories[0]
                eff_max := mt.limits.max else { cage.WasmMaxPages }
                reg := cage.NewWasmLinearRegion(mt.limits.min, eff_max, arg.guarded) else {
                    *arg.ok = false
                    return
                }
                inst.vm_ctx.mem0_base = u64(reg.Base())
                inst.vm_ctx.mem0_size = reg.ByteLen()
                var new_reg: ?cage.WasmLinearRegion = some(reg)
                Swap(mut inst.mem0_region, mut new_reg)
                if old_r := new_reg {
                    old_r.Release()
                }
            }
            // 2. Allocate tables (`table0_slots` + `extra_tables`).
            zero_slot := wasm_jit.WasmTableSlot(sig_id: 0, target_pc: 0, target_ctx: 0, ref_word: 0)
            for ti in 0..mod.tables.Len() {
                tt := mod.tables[ti]
                min_n := Cast[int](tt.limits.min)
                if ti == 0 && mod.num_imported_tables == 0 {
                    inst.table0_slots.Reserve(al, min_n) else {
                        *arg.ok = false
                        return
                    }
                    for _ in 0..min_n {
                        inst.table0_slots.Push(al, zero_slot) else {
                            *arg.ok = false
                            return
                        }
                    }
                    inst.RefreshTable0Ptrs()
                } else {
                    var slots := HeapList[wasm_jit.WasmTableSlot].New(al)
                    slots.Reserve(al, min_n) else {
                        slots.Free(al)
                        *arg.ok = false
                        return
                    }
                    for _ in 0..min_n {
                        slots.Push(al, zero_slot) else {
                            slots.Free(al)
                            *arg.ok = false
                            return
                        }
                    }
                    var hm := false
                    var ml: u32 = 0
                    if mx := tt.limits.max {
                        hm = true
                        ml = mx
                    }
                    var nt := NativeWasmTable(elem_type: tt.elem_type, has_max: hm, max_len: ml, slots: slots)
                    inst.extra_tables.Push(al, nt) else {
                        FreeNativeWasmTable(nt, al)
                        *arg.ok = false
                        return
                    }
                }
            }
            // 3. Evaluate defined globals.
            n_imp_g := Cast[int](mod.num_imported_globals)
            for gi in 0..mod.globals.Len() {
                var cctx := StandaloneConstCtx(globals: &inst.global_slots, mod: mod)
                v := exec_wasm.EvalConstExpr(al, mut cctx, &mod.globals[gi].init) else {
                    *arg.ok = false
                    return
                }
                inst.global_slots[n_imp_g + gi] = wasm_jit.WasmArgSlot(lo: v.lo, hi: v.hi)
            }
            // 4. Evaluate all element segments.
            for ei in 0..mod.elements.Len() {
                seg := &mod.elements[ei]
                var refs := HeapList[u64].New(al)
                refs.Reserve(al, seg.init_exprs.Len()) else {
                    refs.Free(al)
                    *arg.ok = false
                    return
                }
                for j in 0..seg.init_exprs.Len() {
                    var cctx := StandaloneConstCtx(globals: &inst.global_slots, mod: mod)
                    ev := exec_wasm.EvalConstExpr(al, mut cctx, &seg.init_exprs[j]) else {
                        refs.Free(al)
                        *arg.ok = false
                        return
                    }
                    rw := if ev.IsNullRef() { u64(0) } else { ev.lo }
                    refs.Push(al, rw) else {
                        refs.Free(al)
                        *arg.ok = false
                        return
                    }
                }
                var es := NativeWasmElemSeg(dropped: seg.mode == front_wasm.ElemModeKind.Declarative, refs: refs)
                inst.elem_segs.Push(al, es) else {
                    FreeNativeWasmElemSeg(es, al)
                    *arg.ok = false
                    return
                }
            }
            // 5. Apply active element segments.
            for ei in 0..mod.elements.Len() {
                seg := &mod.elements[ei]
                if seg.mode == front_wasm.ElemModeKind.Active {
                    var cctx := StandaloneConstCtx(globals: &inst.global_slots, mod: mod)
                    off_v := exec_wasm.EvalConstExpr(al, mut cctx, &seg.offset_expr) else {
                        *arg.ok = false
                        return
                    }
                    off := off_v.AsU32()
                    n := Trunc[u32](inst.elem_segs[ei].refs.Len())
                    sz := inst.StandaloneTableLen(seg.table_idx) else {
                        *arg.ok = false
                        return
                    }
                    if u64(off) > u64(sz) || u64(n) > (u64(sz) -% u64(off)) {
                        *arg.ok = false
                        return
                    }
                    et := inst.StandaloneTableElemType(seg.table_idx)
                    var k: u32 = 0
                    for k < n {
                        slot := inst.MakeStandaloneSlot(et, inst.elem_segs[ei].refs[Cast[int](k)])
                        _ = inst.StandaloneTableWrite(seg.table_idx, off +% k, slot)
                        k = k +% 1
                    }
                    inst.elem_segs[ei].dropped = true
                }
            }
            // 6. Apply active data segments.
            for di in 0..mod.data_segments.Len() {
                seg := &mod.data_segments[di]
                if seg.mode == front_wasm.DataModeKind.Active {
                    var cctx := StandaloneConstCtx(globals: &inst.global_slots, mod: mod)
                    off_v := exec_wasm.EvalConstExpr(al, mut cctx, &seg.offset_expr) else {
                        *arg.ok = false
                        return
                    }
                    off := u64(off_v.AsU32())
                    if reg := mut inst.mem0_region {
                        if !reg.CopyFromSlice(off, seg.data.Items()) {
                            *arg.ok = false
                            return
                        }
                    } else {
                        *arg.ok = false
                        return
                    }
                    inst.data_dropped[di] = 1
                }
            }
        },
    )
    if !init_ok {
        return none
    }
    if guarded && m.memories.Len() > 0 {
        // relaxed; monotonic telemetry counter read by LiveWasmStats
        _ = self.wasm.guarded_memories.FetchAdd(1, atomic.Relaxed)
    }
    // 7. Execute start function natively if declared.
    if start_idx := m.start_func {
        var empty_a: [0]wasm_jit.WasmArgSlot = []
        var empty_r: [0]wasm_jit.WasmArgSlot = []
        trap := self.CallWasmStandalone(table, inst_id, start_idx, empty_a[..], mut empty_r[..])
        if trap != wasm_jit.TrapNone {
            return none
        }
    }
    return some(inst_id)
}

LoadWasmFuncPc(inst: &NativeWasmInst, func_idx: u32): u64 {
    if Cast[int](func_idx) >= inst.func_table.Len() {
        return 0
    }
    // acquire; pairs with the release store in WasmHelperTierUp and AllocNativeWasmInstBase
    return inst.func_table[Cast[int](func_idx)].Load(atomic.Acquire)
}

// Invokes function `func_idx` on standalone `NativeWasmInst` `inst_id` via its compiled `EmitWasmEntryStub`.
LiveTierState.CallWasmStandalone(
    &self,
    table: mut trusted.CodeTable,
    inst_id: u32,
    func_idx: u32,
    args: []wasm_jit.WasmArgSlot,
    results: mut []wasm_jit.WasmArgSlot,
): u8 {
    inst_addr := self.FindWasmInstAddr(inst_id)
    if inst_addr == 0 {
        return wasm_jit.TrapIndirectCallNull
    }
    inst_ro := RtRef[NativeWasmInst](inst_addr)
    mref := self.FindWasmModuleRef(inst_ro.module_handle) else {
        return wasm_jit.TrapIndirectCallNull
    }
    type_idx := mref.mod.FuncTypeIdxOf(func_idx) else {
        return wasm_jit.TrapIndirectCallNull
    }
    ft := &mref.mod.types[Cast[int](type_idx)]
    if args.Len() != ft.params.Len() || results.Len() != ft.results.Len() {
        return wasm_jit.TrapIndirectCallTypeMismatch
    }
    entry_pc := mref.entry_stub_pcs[Cast[int](type_idx)]
    if entry_pc == 0 || Cast[int](func_idx) >= inst_ro.func_table.Len() {
        return wasm_jit.TrapIndirectCallNull
    }
    target_pc := LoadWasmFuncPc(inst_ro, func_idx)
    if target_pc == 0 {
        return wasm_jit.TrapIndirectCallNull
    }

    var buf_len := args.Len()
    if results.Len() > buf_len {
        buf_len = results.Len()
    }
    if buf_len == 0 {
        buf_len = 1
    }
    alloc := self.alloc
    var io_buf := HeapList[wasm_jit.WasmArgSlot].New(alloc)
    defer io_buf.Free(alloc)
    io_buf.Reserve(alloc, buf_len) else { return wasm_jit.TrapStackOverflow }
    for i in 0..buf_len {
        slot := if i < args.Len() { args[i] } else { wasm_jit.WasmArgSlot(lo: 0, hi: 0) }
        io_buf.Push(alloc, slot) else { return wasm_jit.TrapStackOverflow }
    }

    // Bind live `CodeTable` address and conservative native stack limit for this call (restored on exit).
    var stack_probe: u64 = 0
    sp_now := u64(raw.Addr(raw.Of(&stack_probe)))
    stk_lim := if sp_now > 131_072 { sp_now -% 131_072 } else { u64(0) }
    tbl_addr := raw.Addr(raw.OfMut(table))
    var prev_tbl: uint = 0
    var prev_lim: u64 = 0
    RtWithMut[NativeWasmInst, (tbl: uint, lim: u64, pt: mut uint, pl: mut u64)](
        inst_addr,
        (tbl: tbl_addr, lim: stk_lim, pt: mut prev_tbl, pl: mut prev_lim),
        fn(im: mut NativeWasmInst, a: (tbl: uint, lim: u64, pt: mut uint, pl: mut u64)) {
            *a.pt = im.code_table_addr
            *a.pl = im.vm_ctx.stack_limit
            im.code_table_addr = a.tbl
            im.vm_ctx.stack_limit = a.lim
        },
    )
    defer {
        RtWithMut[NativeWasmInst, (pt: uint, pl: u64)](inst_addr, (pt: prev_tbl, pl: prev_lim), fn(im: mut NativeWasmInst, a: (pt: uint, pl: u64)) {
            im.code_table_addr = a.pt
            im.vm_ctx.stack_limit = a.pl
        })
    }

    // relaxed; monotonic telemetry counter read by LiveWasmStats
    _ = self.wasm.native_calls.FetchAdd(1, atomic.Relaxed)
    buf_addr := raw.Addr(raw.OfMut(mut io_buf.ItemsMut()[0]))
    trap := CallWasmEntryStub(Trunc[uint](entry_pc), inst_addr, target_pc, buf_addr)
    if trap != 0 {
        return Trunc[u8](trap)
    }
    for i in 0..results.Len() {
        results[i] = io_buf[i]
    }
    return wasm_jit.TrapNone
}

// ---- `runtime.WasmHooks` Guarded Memory & Module Lifecycle Callbacks ----

view struct LiveWasmMemReadCall {
    mem_id: u32
    offset: u64
    dst: mut []u8
    ok: mut bool
}

LiveWasmMemRead(ctx: uint, mem_id: u32, offset: u64, dst: mut []u8): bool {
    if ctx == 0 || (ctx & 7) != 0 {
        return false
    }
    st_ro := RtRef[LiveTierState](ctx)
    // acquire; pairs with the release in LiveTierRuntime.Close
    if st_ro.magic != LiveTierMagic || st_ro.self_addr != ctx || st_ro.closed_atomic.Load(atomic.Acquire) != 0 {
        return false
    }
    lock_ref := RtRef[atomic.Spin[u32]](raw.Addr(raw.Of(&st_ro.state_lock)))
    var g := lock_ref.Lock()
    defer g.Unlock()
    var ok := false
    call := LiveWasmMemReadCall(mem_id: mem_id, offset: offset, dst: dst, ok: mut ok)
    RtWithMut[LiveTierState, LiveWasmMemReadCall](ctx, call, fn(st: mut LiveTierState, c: LiveWasmMemReadCall) {
        LiveWasmMemReadCall(mem_id: mid, offset: off, dst: d, ok: out_ok) := c
        if st.closed || mid == 0 || Cast[int](mid) > st.wasm.ext_memories.Len() {
            return
        }
        if reg := &st.wasm.ext_memories[Cast[int](mid -% 1)] {
            *out_ok = reg.CopyToSlice(off, d)
        }
    })
    return ok
}

view struct LiveWasmMemWriteArg {
    mem_id: u32
    offset: u64
    src: []u8
}

LiveWasmMemWrite(ctx: uint, mem_id: u32, offset: u64, src: []u8): bool {
    arg := LiveWasmMemWriteArg(mem_id: mem_id, offset: offset, src: src)
    out := WithLiveTierRuntime[LiveWasmMemWriteArg](ctx, &arg, fn(st: mut LiveTierState, a: &LiveWasmMemWriteArg): LiveHookOut {
        if a.mem_id == 0 || Cast[int](a.mem_id) > st.wasm.ext_memories.Len() {
            return LiveHookOut.Ok(v: false)
        }
        if reg := mut st.wasm.ext_memories.ItemsMut()[Cast[int](a.mem_id -% 1)] {
            return LiveHookOut.Ok(v: reg.CopyFromSlice(a.offset, a.src))
        }
        return LiveHookOut.Ok(v: false)
    }) else { return false }
    return match out {
        .Ok(v) { v }
        _ { false }
    }
}

struct LiveWasmAllocMemArg {
    initial_pages: u32
    max_pages: u32
}

LiveWasmAllocMem(ctx: uint, initial_pages: u32, max_pages: u32): u32 {
    if !IsWasmJitSupported() || ctx == 0 || (ctx & 7) != 0 {
        return 0
    }
    arg := LiveWasmAllocMemArg(initial_pages: initial_pages, max_pages: max_pages)
    out := WithLiveTierRuntime[LiveWasmAllocMemArg](ctx, &arg, fn(st: mut LiveTierState, a: &LiveWasmAllocMemArg): LiveHookOut {
        if st.wasm.ext_memories.Len() >= MaxGuardedWasmMemories {
            return LiveHookOut.U32(v: 0)
        }
        reg := cage.NewWasmLinearRegion(a.initial_pages, a.max_pages, true) else {
            return LiveHookOut.U32(v: 0)
        }
        var opt_reg: ?cage.WasmLinearRegion = some(reg)
        st.wasm.ext_memories.Push(st.alloc, opt_reg) else {
            if r2 := opt_reg {
                r2.Release()
            }
            return LiveHookOut.U32(v: 0)
        }
        // relaxed; monotonic telemetry counter read by LiveWasmStats
        _ = st.wasm.guarded_memories.FetchAdd(1, atomic.Relaxed)
        return LiveHookOut.U32(v: Trunc[u32](st.wasm.ext_memories.Len()))
    }) else { return 0 }
    return match out {
        .U32(v) { v }
        _ { u32(0) }
    }
}

LiveWasmGrowMem(ctx: uint, mem_id: u32, delta_pages: u32): i64 {
    if ctx == 0 || (ctx & 7) != 0 || mem_id == 0 {
        return -1
    }
    st_ro := RtRef[LiveTierState](ctx)
    // acquire; pairs with the release in LiveTierRuntime.Close
    if st_ro.magic != LiveTierMagic || st_ro.self_addr != ctx || st_ro.closed_atomic.Load(atomic.Acquire) != 0 {
        return -1
    }
    lock_ref := RtRef[atomic.Spin[u32]](raw.Addr(raw.Of(&st_ro.state_lock)))
    var g := lock_ref.Lock()
    defer g.Unlock()
    var out: i64 = -1
    RtWithMut[LiveTierState, (mid: u32, delta: u32, res: mut i64)](
        ctx,
        (mid: mem_id, delta: delta_pages, res: mut out),
        fn(st: mut LiveTierState, a: (mid: u32, delta: u32, res: mut i64)) {
            if st.closed || a.mid == 0 || Cast[int](a.mid) > st.wasm.ext_memories.Len() {
                return
            }
            if reg := mut st.wasm.ext_memories.ItemsMut()[Cast[int](a.mid -% 1)] {
                if old_pages := reg.Grow(a.delta) {
                    *a.res = i64(old_pages)
                }
            }
        },
    )
    return out
}

LiveWasmMemByteLen(ctx: uint, mem_id: u32): u64 {
    if ctx == 0 || (ctx & 7) != 0 || mem_id == 0 {
        return 0
    }
    st_ro := RtRef[LiveTierState](ctx)
    // acquire; pairs with the release in LiveTierRuntime.Close
    if st_ro.magic != LiveTierMagic || st_ro.self_addr != ctx || st_ro.closed_atomic.Load(atomic.Acquire) != 0 {
        return 0
    }
    lock_ref := RtRef[atomic.Spin[u32]](raw.Addr(raw.Of(&st_ro.state_lock)))
    var g := lock_ref.Lock()
    defer g.Unlock()
    var out: u64 = 0
    RtWithMut[LiveTierState, (mid: u32, res: mut u64)](
        ctx,
        (mid: mem_id, res: mut out),
        fn(st: mut LiveTierState, a: (mid: u32, res: mut u64)) {
            if st.closed || a.mid == 0 || Cast[int](a.mid) > st.wasm.ext_memories.Len() {
                return
            }
            if reg := &st.wasm.ext_memories[Cast[int](a.mid -% 1)] {
                *a.res = reg.ByteLen()
            }
        },
    )
    return out
}

RetireWasmModuleHandle(st: mut LiveTierState, handle: u32): u32 {
    if handle == 0 || Cast[int](handle) > st.wasm.modules.Len() {
        return 0
    }
    var alt: u32 = 0
    var c_start := 0
    var c_end := 0
    if b := mut st.wasm.modules.ItemsMut()[Cast[int](handle -% 1)] {
        m := b.Mut()
        if !m.dropped {
            m.dropped = true
            alt = m.explicit_bounds_handle
            c_start = m.code_start_idx
            c_end = m.code_end_idx
        }
    }
    for ci in c_start..c_end {
        if ci >= 0 && ci < st.wasm.code_objects.Len() {
            co := mut st.wasm.code_objects[ci]
            if co.has_traps {
                _ = fault.UnregisterTrapRange(co.range.start, co.range.end)
                co.has_traps = false
            }
            co.retired = true
        }
    }
    return alt
}

LiveWasmDropModule(ctx: uint, handle: u32) {
    _ = WithLiveTierRuntime[u32](ctx, &handle, fn(st: mut LiveTierState, h: &u32): LiveHookOut {
        alt := RetireWasmModuleHandle(st, *h)
        if alt != 0 {
            _ = RetireWasmModuleHandle(st, alt)
        }
        return LiveHookOut.Ok(v: true)
    })
}

// ---- Public `LiveTierRuntime` WebAssembly API ----

/// Builds the live `runtime.WasmHooks` table bound to this pinned `LiveTierRuntime` (`plan/W1.md`, `CS41`).
export LiveTierRuntime.WasmHooks(mut self): runtime.WasmHooks {
    s := self.State() else { return runtime.WasmHooks.Default() }
    if s.closed || s.magic != LiveTierMagic || s.self_addr == 0 || s.self_addr != raw.Addr(raw.Of(s)) {
        return runtime.WasmHooks.Default()
    }
    return runtime.WasmHooks(
        ctx: s.self_addr,
        compile_module_fn: LiveWasmCompileModule,
        call_wasm_fn: LiveWasmCallHook,
        mem_read_fn: LiveWasmMemRead,
        mem_write_fn: LiveWasmMemWrite,
        drop_module_fn: LiveWasmDropModule,
        alloc_mem_fn: LiveWasmAllocMem,
        grow_mem_fn: LiveWasmGrowMem,
        mem_byte_len_fn: LiveWasmMemByteLen,
    )
}

/// Returns live WebAssembly JIT compilation, execution, trap-site, and tier-up statistics.
export LiveTierRuntime.WasmStats(&self): LiveWasmStats {
    s := self.State() else {
        return LiveWasmStats(
            modules_compiled: 0,
            funcs_compiled: 0,
            tier_up_count: 0,
            native_calls: 0,
            fast_wrapper_calls: 0,
            trap_sites_registered: 0,
            guarded_memories: 0,
        )
    }
    return s.WasmStats()
}

/// Sets the per-function call threshold before `Glint-Wasm` functions trigger automatic Tier-2 promotion.
export LiveTierRuntime.SetWasmTierUpBudget(mut self, budget: i32) {
    s := self.StateMut() else { return }
    if budget > 0 {
        s.wasm.tier_up_budget = budget
    }
}

/// Compiles validated WebAssembly binary `bytes` into `CodeSpace` (`CodeKindWasmFn`), returning a 1-based module handle.
export LiveTierRuntime.CompileWasmNative(mut self, table: mut trusted.CodeTable, bytes: []u8, guarded_mem0: bool): ?u32 {
    s := self.StateMut() else { return none }
    return s.CompileWasmModuleInternal(table, bytes, guarded_mem0)
}

/// Instantiates a compiled native Wasm module for standalone execution (allocating 10 GiB guarded memory when compiled guarded).
export LiveTierRuntime.InstantiateWasmNative(
    mut self,
    table: mut trusted.CodeTable,
    module_handle: u32,
    host_fn: ?NativeWasmHostFn,
    host_ctx: uint,
): ?u32 {
    s := self.StateMut() else { return none }
    return s.InstantiateWasmStandalone(table, module_handle, host_fn, host_ctx)
}

/// Calls function `func_idx` on standalone native Wasm instance `inst_id`, returning `0` on success or a non-zero `Trap*` code.
export LiveTierRuntime.CallWasmNative(
    mut self,
    table: mut trusted.CodeTable,
    inst_id: u32,
    func_idx: u32,
    args: []wasm_jit.WasmArgSlot,
    results: mut []wasm_jit.WasmArgSlot,
): u8 {
    s := self.State() else { return wasm_jit.TrapIndirectCallNull }
    return s.CallWasmStandalone(table, inst_id, func_idx, args, results)
}

/// Resolves an exported function's module-level `func_idx` on standalone native Wasm instance `inst_id`.
export LiveTierRuntime.FindWasmExportFunc(&self, inst_id: u32, name: str): ?u32 {
    s := self.State() else { return none }
    inst := s.FindWasmInstRef(inst_id) else { return none }
    mref := s.FindWasmModuleRef(inst.module_handle) else { return none }
    for i in 0..mref.mod.exports.Len() {
        ex := &mref.mod.exports[i]
        if ex.kind == front_wasm.ExportKind.Func && ex.name.Str() == name {
            return some(ex.index)
        }
    }
    return none
}

/// Returns the current live RX entry PC in `func_table[func_idx]` for standalone native Wasm instance `inst_id`.
export LiveTierRuntime.WasmInstFuncPc(&self, inst_id: u32, func_idx: u32): u64 {
    s := self.State() else { return 0 }
    inst := s.FindWasmInstRef(inst_id) else { return 0 }
    fi := Cast[int](func_idx)
    if fi < 0 || fi >= inst.func_table.Len() {
        return 0
    }
    // acquire; pairs with the release store in WasmHelperTierUp
    return inst.func_table[fi].Load(atomic.Acquire)
}

/// Bounds-checked byte read from standalone native Wasm instance `inst_id`'s linear memory 0.
export LiveTierRuntime.WasmInstMemRead(&self, inst_id: u32, off: u64, dst: mut []u8): bool {
    s := self.State() else { return false }
    inst := s.FindWasmInstRef(inst_id) else { return false }
    if reg := &inst.mem0_region {
        return reg.CopyToSlice(off, dst)
    }
    return false
}

/// Allocates a standalone 10 GiB guarded `WasmLinearRegion` tracked by `LiveWasmState` and returns its 1-based `mem_id`
/// for `WasmHooks.MemRead` / `WasmHooks.MemWrite`.
export LiveTierRuntime.AllocGuardedWasmMemory(mut self, initial_pages: u32, max_pages: u32): ?u32 {
    s := self.StateMut() else { return none }
    reg := cage.NewWasmLinearRegion(initial_pages, max_pages, true) else {
        return none
    }
    var opt_reg: ?cage.WasmLinearRegion = some(reg)
    s.wasm.ext_memories.Push(s.alloc, opt_reg) else {
        if r2 := opt_reg {
            r2.Release()
        }
        return none
    }
    // relaxed; monotonic telemetry counter read by LiveWasmStats
    _ = s.wasm.guarded_memories.FetchAdd(1, atomic.Relaxed)
    return some(Trunc[u32](s.wasm.ext_memories.Len()))
}

/// Closes a standalone `LiveTierRuntime` without requiring a JS `realm.Realm`: unregisters all Wasm hardware
/// trap ranges FIRST, frees owned `CodeTable` entries, unregisters OS unwind tables, and releases `CodeSpace`.
export LiveTierRuntime.CloseStandalone(self, table: mut trusted.CodeTable) {
    LiveTierRuntime(alloc, state, empty_queue: _) := self
    if box := state {
        var s := box.Take(alloc)
        s.magic = 0
        s.self_addr = 0
        if !s.closed {
            s.closed = true
            s.UnregisterAllWasmTraps()
            // release; pairs with the acquire in LiveTierEnter and LiveWasmStatsOf
            s.closed_atomic.Store(1, atomic.Release)
            for idx in s.owned_codes.Items() {
                _ = table.FreeEntry(idx)
            }
        }
        FreeEmptyTierState(s, alloc)
    }
}
