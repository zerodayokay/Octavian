// C-ABI runtime helper shims for compiled native WebAssembly code (`WasmHelperTable`, `plan/W1.md`, `L-677`).
// Every helper is a plain safe Mk function (standard C calling convention, 0 `extern`, 0 new `unsafe`),
// addressed via `EntBodyAddr` and routed through `RtRef` / `RtWithMut` (`shim.mk`).

import front_wasm = oct_front.wasm
import oct_exec.wasm
import oct_heap.trusted
import std.atomic
import std.raw
import wasm_jit = wasm

// Exact scalar-only C-ABI function signatures matching `WasmHelperTable` and `Liftoff.EmitHelperCall*`.
type WasmH2Void = fn(uint, u64): void
type WasmH2U32 = fn(uint, u64): u32
type WasmH2U64 = fn(uint, u64): u64
type WasmH3I32 = fn(uint, u64, u64): i32
type WasmH3U64 = fn(uint, u64, u64): u64
type WasmH4Void = fn(uint, u64, u64, u64): void
type WasmH4I32 = fn(uint, u64, u64, u64): i32
type WasmH4Import = fn(uint, u64, uint, uint): void
type WasmH5Void = fn(uint, u64, u64, u64, u64): void
type WasmH6Void = fn(uint, u64, u64, u64, u64, u64): void

// Builds the 17-entry C-ABI `WasmHelperTable` using `EntBodyAddr` (zero `unsafe`, zero `extern`).
BuildWasmHelperTable(): wasm_jit.WasmHelperTable {
    f_mem_grow: WasmH3I32 = WasmHelperMemGrow
    f_mem_copy: WasmH6Void = WasmHelperMemCopy
    f_mem_fill: WasmH5Void = WasmHelperMemFill
    f_mem_init: WasmH6Void = WasmHelperMemInit
    f_data_drop: WasmH2Void = WasmHelperDataDrop
    f_table_get: WasmH3U64 = WasmHelperTableGet
    f_table_set: WasmH4Void = WasmHelperTableSet
    f_table_size: WasmH2U32 = WasmHelperTableSize
    f_table_grow: WasmH4I32 = WasmHelperTableGrow
    f_table_fill: WasmH5Void = WasmHelperTableFill
    f_table_copy: WasmH6Void = WasmHelperTableCopy
    f_table_init: WasmH6Void = WasmHelperTableInit
    f_elem_drop: WasmH2Void = WasmHelperElemDrop
    f_tier_up: WasmH2Void = WasmHelperTierUp
    f_call_import: WasmH4Import = WasmHelperCallImport
    f_trap_report: WasmH2Void = WasmHelperTrapReport
    f_ref_func: WasmH2U64 = WasmHelperRefFunc
    return wasm_jit.WasmHelperTable(
        mem_grow: EntBodyAddr(&f_mem_grow),
        mem_copy: EntBodyAddr(&f_mem_copy),
        mem_fill: EntBodyAddr(&f_mem_fill),
        mem_init: EntBodyAddr(&f_mem_init),
        data_drop: EntBodyAddr(&f_data_drop),
        table_get: EntBodyAddr(&f_table_get),
        table_set: EntBodyAddr(&f_table_set),
        table_size: EntBodyAddr(&f_table_size),
        table_grow: EntBodyAddr(&f_table_grow),
        table_fill: EntBodyAddr(&f_table_fill),
        table_copy: EntBodyAddr(&f_table_copy),
        table_init: EntBodyAddr(&f_table_init),
        elem_drop: EntBodyAddr(&f_elem_drop),
        tier_up: EntBodyAddr(&f_tier_up),
        call_import: EntBodyAddr(&f_call_import),
        trap_report: EntBodyAddr(&f_trap_report),
        ref_func: EntBodyAddr(&f_ref_func),
    )
}

struct WasmHelperOut {
    ok: bool
    v: u64
}

WasmOutOk(v: u64): WasmHelperOut { return WasmHelperOut(ok: true, v: v) }
WasmOutFail(): WasmHelperOut { return WasmHelperOut(ok: false, v: 0) }
WasmOutBool(b: bool): WasmHelperOut { return WasmHelperOut(ok: b, v: 0) }
WasmOutI32(v: i32): WasmHelperOut { return WasmHelperOut(ok: true, v: Trunc[u64](i64(v))) }

// Validates `ctx_addr` points to a live pinned `NativeWasmInst` and dispatches `body` mutably via `RtWithMut`.
view struct WasmInstCall[A] {
    arg: &A
    out: mut WasmHelperOut
    body: fn(mut NativeWasmInst, &A): WasmHelperOut
}

WithNativeWasmInst[A](ctx_addr: uint, arg: &A, def_out: WasmHelperOut, body: fn(mut NativeWasmInst, &A): WasmHelperOut): WasmHelperOut {
    if ctx_addr == 0 || (ctx_addr & 7) != 0 {
        return def_out
    }
    ro := RtRef[NativeWasmInst](ctx_addr)
    if ro.magic != NativeWasmInstMagic {
        return def_out
    }
    var out := def_out
    call := WasmInstCall[A](arg: arg, out: mut out, body: body)
    RtWithMut[NativeWasmInst, WasmInstCall[A]](ctx_addr, call, fn(inst: mut NativeWasmInst, c: WasmInstCall[A]) {
        WasmInstCall(arg: a, out: o, body: f) := c
        *o = f(inst, a)
    })
    return out
}

// Helper to look up a `LiveWasmModule` read-only from `(tier_state_addr, handle)` without borrowing `NativeWasmInst`.
FindWasmModuleByAddr(tier_state_addr: uint, module_handle: u32): ?&LiveWasmModule {
    if tier_state_addr == 0 || module_handle == 0 {
        return none
    }
    st := RtRef[LiveTierState](tier_state_addr)
    if st.magic != LiveTierMagic {
        return none
    }
    return st.FindWasmModuleRef(module_handle)
}

NativeWasmInst.ModuleRef(&self): ?&LiveWasmModule {
    return FindWasmModuleByAddr(self.tier_state_addr, self.module_handle)
}

// Builds a `WasmTableSlot` for standalone `ref_word` in a table of `elem_type`.
NativeWasmInst.MakeStandaloneSlot(&self, elem_type: front_wasm.RefType, ref_word: u64): wasm_jit.WasmTableSlot {
    if ref_word == 0 {
        return wasm_jit.WasmTableSlot(sig_id: 0, target_pc: 0, target_ctx: 0, ref_word: 0)
    }
    if elem_type == front_wasm.RefType.ExternRef {
        return wasm_jit.WasmTableSlot(sig_id: 0, target_pc: 0, target_ctx: 0, ref_word: ref_word)
    }
    fidx := Trunc[u32](ref_word -% 1)
    fi := Cast[int](fidx)
    if fi < 0 || fi >= self.func_table.Len() {
        return wasm_jit.WasmTableSlot(sig_id: 0, target_pc: 0, target_ctx: 0, ref_word: ref_word)
    }
    mref := self.ModuleRef() else {
        return wasm_jit.WasmTableSlot(sig_id: 0, target_pc: 0, target_ctx: 0, ref_word: ref_word)
    }
    ft := mref.mod.FuncTypeOf(fidx) else {
        return wasm_jit.WasmTableSlot(sig_id: 0, target_pc: 0, target_ctx: 0, ref_word: ref_word)
    }
    // acquire; pairs with the release store in WasmHelperTierUp
    pc := self.func_table[fi].Load(atomic.Acquire)
    return wasm_jit.WasmTableSlot(
        sig_id: wasm_jit.CanonicalSigId(ft),
        target_pc: pc,
        target_ctx: self.func_ctxs[fi],
        ref_word: ref_word,
    )
}

NativeWasmInst.RefreshTable0Ptrs(mut self) {
    n := self.table0_slots.Len()
    self.vm_ctx.table0_len = Cast[u64](n)
    self.vm_ctx.table0_base = if n > 0 { u64(raw.Addr(raw.Of(&self.table0_slots[0]))) } else { 0 }
}

NativeWasmInst.StandaloneTableLen(&self, tbl_idx: u32): ?u32 {
    if tbl_idx == 0 {
        mref := self.ModuleRef() else { return none }
        if mref.mod.TotalTables() == 0 {
            return none
        }
        return some(Trunc[u32](self.table0_slots.Len()))
    }
    ei := Cast[int](tbl_idx -% 1)
    if ei < 0 || ei >= self.extra_tables.Len() {
        return none
    }
    return some(Trunc[u32](self.extra_tables[ei].slots.Len()))
}

NativeWasmInst.StandaloneTableElemType(&self, tbl_idx: u32): front_wasm.RefType {
    if tbl_idx == 0 {
        return self.table0_elem_type
    }
    ei := Cast[int](tbl_idx -% 1)
    if ei >= 0 && ei < self.extra_tables.Len() {
        return self.extra_tables[ei].elem_type
    }
    return front_wasm.RefType.FuncRef
}

NativeWasmInst.StandaloneTableRead(&self, tbl_idx: u32, elem_idx: u32): ?wasm_jit.WasmTableSlot {
    if tbl_idx == 0 {
        if Cast[int](elem_idx) >= self.table0_slots.Len() {
            return none
        }
        return some(self.table0_slots[Cast[int](elem_idx)])
    }
    ei := Cast[int](tbl_idx -% 1)
    if ei < 0 || ei >= self.extra_tables.Len() || Cast[int](elem_idx) >= self.extra_tables[ei].slots.Len() {
        return none
    }
    return some(self.extra_tables[ei].slots[Cast[int](elem_idx)])
}

NativeWasmInst.StandaloneTableWrite(mut self, tbl_idx: u32, elem_idx: u32, slot: wasm_jit.WasmTableSlot): bool {
    if tbl_idx == 0 {
        if Cast[int](elem_idx) >= self.table0_slots.Len() {
            return false
        }
        self.table0_slots[Cast[int](elem_idx)] = slot
        return true
    }
    ei := Cast[int](tbl_idx -% 1)
    if ei < 0 || ei >= self.extra_tables.Len() || Cast[int](elem_idx) >= self.extra_tables[ei].slots.Len() {
        return false
    }
    self.extra_tables[ei].slots[Cast[int](elem_idx)] = slot
    return true
}

// ---- 1..5: Linear Memory Helpers ----

struct WasmMemGrowArg {
    mem_idx: u32
    delta: u32
}

WasmHelperMemGrow(ctx_addr: uint, mem_idx: u64, delta: u64): i32 {
    arg := WasmMemGrowArg(mem_idx: Trunc[u32](mem_idx), delta: Trunc[u32](delta))
    out := WithNativeWasmInst[WasmMemGrowArg](ctx_addr, &arg, WasmOutI32(-1), fn(inst: mut NativeWasmInst, a: &WasmMemGrowArg): WasmHelperOut {
        if inst.is_js_backed {
            return WasmOutI32(JsWasmHelperMemGrow(inst, a.mem_idx, a.delta))
        }
        if a.mem_idx != 0 {
            return WasmOutI32(-1)
        }
        if reg := mut inst.mem0_region {
            old_pages := reg.Grow(a.delta) else { return WasmOutI32(-1) }
            inst.vm_ctx.mem0_base = u64(reg.Base())
            inst.vm_ctx.mem0_size = reg.ByteLen()
            return WasmOutI32(Trunc[i32](old_pages))
        }
        return WasmOutI32(-1)
    })
    return Trunc[i32](out.v)
}

struct WasmMemCopyArg {
    dst_mem: u32
    src_mem: u32
    dst: u64
    src: u64
    len: u64
}

WasmHelperMemCopy(ctx_addr: uint, dst_mem: u64, src_mem: u64, dst: u64, src: u64, len: u64) {
    arg := WasmMemCopyArg(dst_mem: Trunc[u32](dst_mem), src_mem: Trunc[u32](src_mem), dst: dst, src: src, len: len)
    _ = WithNativeWasmInst[WasmMemCopyArg](ctx_addr, &arg, WasmOutFail(), fn(inst: mut NativeWasmInst, a: &WasmMemCopyArg): WasmHelperOut {
        if inst.is_js_backed {
            if !JsWasmHelperMemCopy(inst, a.dst_mem, a.src_mem, a.dst, a.src, a.len) {
                inst.vm_ctx.trap_code = u64(wasm_jit.TrapOutOfBounds)
            }
            return WasmOutOk(0)
        }
        if a.dst_mem != 0 || a.src_mem != 0 {
            inst.vm_ctx.trap_code = u64(wasm_jit.TrapOutOfBounds)
            return WasmOutFail()
        }
        if reg := mut inst.mem0_region {
            if !reg.CopyWithin(a.dst, a.src, a.len) {
                inst.vm_ctx.trap_code = u64(wasm_jit.TrapOutOfBounds)
            }
            return WasmOutOk(0)
        }
        inst.vm_ctx.trap_code = u64(wasm_jit.TrapOutOfBounds)
        return WasmOutFail()
    })
}

struct WasmMemFillArg {
    mem_idx: u32
    dst: u64
    val: u8
    len: u64
}

WasmHelperMemFill(ctx_addr: uint, mem_idx: u64, dst: u64, val: u64, len: u64) {
    arg := WasmMemFillArg(mem_idx: Trunc[u32](mem_idx), dst: dst, val: Trunc[u8](val), len: len)
    _ = WithNativeWasmInst[WasmMemFillArg](ctx_addr, &arg, WasmOutFail(), fn(inst: mut NativeWasmInst, a: &WasmMemFillArg): WasmHelperOut {
        if inst.is_js_backed {
            if !JsWasmHelperMemFill(inst, a.mem_idx, a.dst, a.val, a.len) {
                inst.vm_ctx.trap_code = u64(wasm_jit.TrapOutOfBounds)
            }
            return WasmOutOk(0)
        }
        if a.mem_idx != 0 {
            inst.vm_ctx.trap_code = u64(wasm_jit.TrapOutOfBounds)
            return WasmOutFail()
        }
        if reg := mut inst.mem0_region {
            if !reg.Fill(a.dst, a.val, a.len) {
                inst.vm_ctx.trap_code = u64(wasm_jit.TrapOutOfBounds)
            }
            return WasmOutOk(0)
        }
        inst.vm_ctx.trap_code = u64(wasm_jit.TrapOutOfBounds)
        return WasmOutFail()
    })
}

struct WasmMemInitArg {
    mem_idx: u32
    data_idx: u32
    dst: u64
    src: u64
    len: u64
}

WasmHelperMemInit(ctx_addr: uint, mem_idx: u64, data_idx: u64, dst: u64, src: u64, len: u64) {
    arg := WasmMemInitArg(mem_idx: Trunc[u32](mem_idx), data_idx: Trunc[u32](data_idx), dst: dst, src: src, len: len)
    _ = WithNativeWasmInst[WasmMemInitArg](ctx_addr, &arg, WasmOutFail(), fn(inst: mut NativeWasmInst, a: &WasmMemInitArg): WasmHelperOut {
        if inst.is_js_backed {
            if !JsWasmHelperMemInit(inst, a.mem_idx, a.data_idx, a.dst, a.src, a.len) {
                inst.vm_ctx.trap_code = u64(wasm_jit.TrapOutOfBounds)
            }
            return WasmOutOk(0)
        }
        if a.mem_idx != 0 {
            inst.vm_ctx.trap_code = u64(wasm_jit.TrapOutOfBounds)
            return WasmOutFail()
        }
        di := Cast[int](a.data_idx)
        mref := inst.ModuleRef() else {
            inst.vm_ctx.trap_code = u64(wasm_jit.TrapOutOfBounds)
            return WasmOutFail()
        }
        if di < 0 || di >= mref.mod.data_segments.Len() || di >= inst.data_dropped.Len() {
            inst.vm_ctx.trap_code = u64(wasm_jit.TrapOutOfBounds)
            return WasmOutFail()
        }
        seg_bytes := mref.mod.data_segments[di].data.Items()
        seg_len := if inst.data_dropped[di] != 0 { u64(0) } else { Cast[u64](seg_bytes.Len()) }
        if a.src > seg_len || a.len > (seg_len -% a.src) {
            inst.vm_ctx.trap_code = u64(wasm_jit.TrapOutOfBounds)
            return WasmOutFail()
        }
        if reg := mut inst.mem0_region {
            if a.len == 0 {
                if a.dst > reg.ByteLen() {
                    inst.vm_ctx.trap_code = u64(wasm_jit.TrapOutOfBounds)
                }
                return WasmOutOk(0)
            }
            s0 := Cast[int](a.src)
            s1 := s0 + Cast[int](a.len)
            if !reg.CopyFromSlice(a.dst, seg_bytes[s0..s1]) {
                inst.vm_ctx.trap_code = u64(wasm_jit.TrapOutOfBounds)
            }
            return WasmOutOk(0)
        }
        inst.vm_ctx.trap_code = u64(wasm_jit.TrapOutOfBounds)
        return WasmOutFail()
    })
}

WasmHelperDataDrop(ctx_addr: uint, data_idx: u64) {
    di := Trunc[u32](data_idx)
    _ = WithNativeWasmInst[u32](ctx_addr, &di, WasmOutFail(), fn(inst: mut NativeWasmInst, d: &u32): WasmHelperOut {
        if inst.is_js_backed {
            JsWasmHelperDataDrop(inst, *d)
            return WasmOutOk(0)
        }
        idx := Cast[int](*d)
        if idx >= 0 && idx < inst.data_dropped.Len() {
            inst.data_dropped[idx] = 1
        }
        return WasmOutOk(0)
    })
}

// ---- 6..13: Table & Element Helpers ----

struct WasmTableGetArg {
    tbl_idx: u32
    elem_idx: u32
}

WasmHelperTableGet(ctx_addr: uint, table_idx: u64, elem_idx: u64): u64 {
    arg := WasmTableGetArg(tbl_idx: Trunc[u32](table_idx), elem_idx: Trunc[u32](elem_idx))
    out := WithNativeWasmInst[WasmTableGetArg](ctx_addr, &arg, WasmOutFail(), fn(inst: mut NativeWasmInst, a: &WasmTableGetArg): WasmHelperOut {
        if inst.is_js_backed {
            if v := JsWasmHelperTableGet(inst, a.tbl_idx, a.elem_idx) {
                return WasmOutOk(v)
            }
            inst.vm_ctx.trap_code = u64(wasm_jit.TrapTableOutOfBounds)
            return WasmOutFail()
        }
        slot := inst.StandaloneTableRead(a.tbl_idx, a.elem_idx) else {
            inst.vm_ctx.trap_code = u64(wasm_jit.TrapTableOutOfBounds)
            return WasmOutFail()
        }
        return WasmOutOk(slot.ref_word)
    })
    return out.v
}

struct WasmTableSetArg {
    tbl_idx: u32
    elem_idx: u32
    ref_word: u64
}

WasmHelperTableSet(ctx_addr: uint, table_idx: u64, elem_idx: u64, ref_word: u64) {
    arg := WasmTableSetArg(tbl_idx: Trunc[u32](table_idx), elem_idx: Trunc[u32](elem_idx), ref_word: ref_word)
    _ = WithNativeWasmInst[WasmTableSetArg](ctx_addr, &arg, WasmOutFail(), fn(inst: mut NativeWasmInst, a: &WasmTableSetArg): WasmHelperOut {
        if inst.is_js_backed {
            if !JsWasmHelperTableSet(inst, a.tbl_idx, a.elem_idx, a.ref_word) {
                inst.vm_ctx.trap_code = u64(wasm_jit.TrapTableOutOfBounds)
            }
            return WasmOutOk(0)
        }
        et := inst.StandaloneTableElemType(a.tbl_idx)
        slot := inst.MakeStandaloneSlot(et, a.ref_word)
        if !inst.StandaloneTableWrite(a.tbl_idx, a.elem_idx, slot) {
            inst.vm_ctx.trap_code = u64(wasm_jit.TrapTableOutOfBounds)
        }
        return WasmOutOk(0)
    })
}

WasmHelperTableSize(ctx_addr: uint, table_idx: u64): u32 {
    ti := Trunc[u32](table_idx)
    out := WithNativeWasmInst[u32](ctx_addr, &ti, WasmOutFail(), fn(inst: mut NativeWasmInst, t: &u32): WasmHelperOut {
        if inst.is_js_backed {
            return WasmOutOk(u64(JsWasmHelperTableSize(inst, *t)))
        }
        sz := inst.StandaloneTableLen(*t) else { u32(0) }
        return WasmOutOk(u64(sz))
    })
    return Trunc[u32](out.v)
}

struct WasmTableGrowArg {
    tbl_idx: u32
    init_ref: u64
    delta: u32
}

WasmHelperTableGrow(ctx_addr: uint, table_idx: u64, init_ref: u64, delta: u64): i32 {
    arg := WasmTableGrowArg(tbl_idx: Trunc[u32](table_idx), init_ref: init_ref, delta: Trunc[u32](delta))
    out := WithNativeWasmInst[WasmTableGrowArg](ctx_addr, &arg, WasmOutI32(-1), fn(inst: mut NativeWasmInst, a: &WasmTableGrowArg): WasmHelperOut {
        if inst.is_js_backed {
            return WasmOutI32(JsWasmHelperTableGrow(inst, a.tbl_idx, a.init_ref, a.delta))
        }
        old_len := inst.StandaloneTableLen(a.tbl_idx) else { return WasmOutI32(-1) }
        if a.delta > wasm.MaxTableSize || old_len > wasm.MaxTableSize -% a.delta {
            return WasmOutI32(-1)
        }
        new_len := old_len +% a.delta
        if a.tbl_idx == 0 {
            if inst.table0_has_max && new_len > inst.table0_max_len {
                return WasmOutI32(-1)
            }
            slot := inst.MakeStandaloneSlot(inst.table0_elem_type, a.init_ref)
            alloc := inst.alloc
            inst.table0_slots.Reserve(alloc, Cast[int](new_len)) else { return WasmOutI32(-1) }
            var k: u32 = 0
            for k < a.delta {
                inst.table0_slots.Push(alloc, slot) else { return WasmOutI32(-1) }
                k = k +% 1
            }
            inst.RefreshTable0Ptrs()
            return WasmOutI32(Trunc[i32](old_len))
        }
        ei := Cast[int](a.tbl_idx -% 1)
        if ei < 0 || ei >= inst.extra_tables.Len() {
            return WasmOutI32(-1)
        }
        if inst.extra_tables[ei].has_max && new_len > inst.extra_tables[ei].max_len {
            return WasmOutI32(-1)
        }
        slot := inst.MakeStandaloneSlot(inst.extra_tables[ei].elem_type, a.init_ref)
        alloc := inst.alloc
        inst.extra_tables[ei].slots.Reserve(alloc, Cast[int](new_len)) else { return WasmOutI32(-1) }
        var k: u32 = 0
        for k < a.delta {
            inst.extra_tables[ei].slots.Push(alloc, slot) else { return WasmOutI32(-1) }
            k = k +% 1
        }
        return WasmOutI32(Trunc[i32](old_len))
    })
    return Trunc[i32](out.v)
}

struct WasmTableFillArg {
    tbl_idx: u32
    dst: u32
    val_ref: u64
    len: u32
}

WasmHelperTableFill(ctx_addr: uint, table_idx: u64, dst: u64, val_ref: u64, len: u64) {
    arg := WasmTableFillArg(tbl_idx: Trunc[u32](table_idx), dst: Trunc[u32](dst), val_ref: val_ref, len: Trunc[u32](len))
    _ = WithNativeWasmInst[WasmTableFillArg](ctx_addr, &arg, WasmOutFail(), fn(inst: mut NativeWasmInst, a: &WasmTableFillArg): WasmHelperOut {
        if inst.is_js_backed {
            if !JsWasmHelperTableFill(inst, a.tbl_idx, a.dst, a.val_ref, a.len) {
                inst.vm_ctx.trap_code = u64(wasm_jit.TrapTableOutOfBounds)
            }
            return WasmOutOk(0)
        }
        sz := inst.StandaloneTableLen(a.tbl_idx) else {
            inst.vm_ctx.trap_code = u64(wasm_jit.TrapTableOutOfBounds)
            return WasmOutFail()
        }
        if u64(a.dst) > u64(sz) || u64(a.len) > (u64(sz) -% u64(a.dst)) {
            inst.vm_ctx.trap_code = u64(wasm_jit.TrapTableOutOfBounds)
            return WasmOutFail()
        }
        slot := inst.MakeStandaloneSlot(inst.StandaloneTableElemType(a.tbl_idx), a.val_ref)
        var i: u32 = 0
        for i < a.len {
            _ = inst.StandaloneTableWrite(a.tbl_idx, a.dst +% i, slot)
            i = i +% 1
        }
        return WasmOutOk(0)
    })
}

struct WasmTableCopyArg {
    dst_tbl: u32
    src_tbl: u32
    dst: u32
    src: u32
    len: u32
}

WasmHelperTableCopy(ctx_addr: uint, dst_table: u64, src_table: u64, dst: u64, src: u64, len: u64) {
    arg := WasmTableCopyArg(
        dst_tbl: Trunc[u32](dst_table),
        src_tbl: Trunc[u32](src_table),
        dst: Trunc[u32](dst),
        src: Trunc[u32](src),
        len: Trunc[u32](len),
    )
    _ = WithNativeWasmInst[WasmTableCopyArg](ctx_addr, &arg, WasmOutFail(), fn(inst: mut NativeWasmInst, a: &WasmTableCopyArg): WasmHelperOut {
        if inst.is_js_backed {
            if !JsWasmHelperTableCopy(inst, a.dst_tbl, a.src_tbl, a.dst, a.src, a.len) {
                inst.vm_ctx.trap_code = u64(wasm_jit.TrapTableOutOfBounds)
            }
            return WasmOutOk(0)
        }
        dsz := inst.StandaloneTableLen(a.dst_tbl) else {
            inst.vm_ctx.trap_code = u64(wasm_jit.TrapTableOutOfBounds)
            return WasmOutFail()
        }
        ssz := inst.StandaloneTableLen(a.src_tbl) else {
            inst.vm_ctx.trap_code = u64(wasm_jit.TrapTableOutOfBounds)
            return WasmOutFail()
        }
        if u64(a.dst) > u64(dsz) || u64(a.len) > (u64(dsz) -% u64(a.dst)) ||
            u64(a.src) > u64(ssz) || u64(a.len) > (u64(ssz) -% u64(a.src)) {
            inst.vm_ctx.trap_code = u64(wasm_jit.TrapTableOutOfBounds)
            return WasmOutFail()
        }
        if a.len == 0 || (a.dst_tbl == a.src_tbl && a.dst == a.src) {
            return WasmOutOk(0)
        }
        if a.dst_tbl == a.src_tbl && a.dst > a.src && (a.dst -% a.src) < a.len {
            var rem := a.len
            for rem > 0 {
                rem = rem -% 1
                if s := inst.StandaloneTableRead(a.src_tbl, a.src +% rem) {
                    _ = inst.StandaloneTableWrite(a.dst_tbl, a.dst +% rem, s)
                }
            }
            return WasmOutOk(0)
        }
        var i: u32 = 0
        for i < a.len {
            if s := inst.StandaloneTableRead(a.src_tbl, a.src +% i) {
                _ = inst.StandaloneTableWrite(a.dst_tbl, a.dst +% i, s)
            }
            i = i +% 1
        }
        return WasmOutOk(0)
    })
}

struct WasmTableInitArg {
    tbl_idx: u32
    elem_idx: u32
    dst: u32
    src: u32
    len: u32
}

WasmHelperTableInit(ctx_addr: uint, table_idx: u64, elem_idx: u64, dst: u64, src: u64, len: u64) {
    arg := WasmTableInitArg(
        tbl_idx: Trunc[u32](table_idx),
        elem_idx: Trunc[u32](elem_idx),
        dst: Trunc[u32](dst),
        src: Trunc[u32](src),
        len: Trunc[u32](len),
    )
    _ = WithNativeWasmInst[WasmTableInitArg](ctx_addr, &arg, WasmOutFail(), fn(inst: mut NativeWasmInst, a: &WasmTableInitArg): WasmHelperOut {
        if inst.is_js_backed {
            if !JsWasmHelperTableInit(inst, a.tbl_idx, a.elem_idx, a.dst, a.src, a.len) {
                inst.vm_ctx.trap_code = u64(wasm_jit.TrapTableOutOfBounds)
            }
            return WasmOutOk(0)
        }
        sz := inst.StandaloneTableLen(a.tbl_idx) else {
            inst.vm_ctx.trap_code = u64(wasm_jit.TrapTableOutOfBounds)
            return WasmOutFail()
        }
        ei := Cast[int](a.elem_idx)
        if ei < 0 || ei >= inst.elem_segs.Len() {
            inst.vm_ctx.trap_code = u64(wasm_jit.TrapTableOutOfBounds)
            return WasmOutFail()
        }
        seg_len := if inst.elem_segs[ei].dropped { u64(0) } else { Cast[u64](inst.elem_segs[ei].refs.Len()) }
        if u64(a.src) > seg_len || u64(a.len) > (seg_len -% u64(a.src)) ||
            u64(a.dst) > u64(sz) || u64(a.len) > (u64(sz) -% u64(a.dst)) {
            inst.vm_ctx.trap_code = u64(wasm_jit.TrapTableOutOfBounds)
            return WasmOutFail()
        }
        et := inst.StandaloneTableElemType(a.tbl_idx)
        var i: u32 = 0
        for i < a.len {
            rw := inst.elem_segs[ei].refs[Cast[int](a.src +% i)]
            slot := inst.MakeStandaloneSlot(et, rw)
            _ = inst.StandaloneTableWrite(a.tbl_idx, a.dst +% i, slot)
            i = i +% 1
        }
        return WasmOutOk(0)
    })
}

WasmHelperElemDrop(ctx_addr: uint, elem_idx: u64) {
    ei := Trunc[u32](elem_idx)
    _ = WithNativeWasmInst[u32](ctx_addr, &ei, WasmOutFail(), fn(inst: mut NativeWasmInst, e: &u32): WasmHelperOut {
        if inst.is_js_backed {
            JsWasmHelperElemDrop(inst, *e)
            return WasmOutOk(0)
        }
        idx := Cast[int](*e)
        if idx >= 0 && idx < inst.elem_segs.Len() {
            inst.elem_segs[idx].dropped = true
        }
        return WasmOutOk(0)
    })
}

// ---- 14: Automatic Tier-Up (Glint-Wasm Liftoff -> Tier 2) ----

struct WasmTierUpReq {
    module_handle: u32
    def_func_idx: u32
    code_table_addr: uint
    out_pc: u64
    old_pc: u64
}

view struct WasmTierUpInstallArg {
    st: mut LiveTierState
    comp: &wasm_jit.CompiledWasmFunc
    fidx: u32
    pc_out: mut u64
}

WasmHelperTierUp(ctx_addr: uint, def_func_idx: u64) {
    dfi := Trunc[u32](def_func_idx)
    _ = WithNativeWasmInst[u32](ctx_addr, &dfi, WasmOutFail(), fn(inst: mut NativeWasmInst, d: &u32): WasmHelperOut {
        def_i := Cast[int](*d)
        if def_i < 0 || def_i >= inst.tier_budgets.Len() {
            return WasmOutFail()
        }
        // Immediately disarm countdown so recursive or concurrent re-entry does not re-trigger tier-up.
        inst.tier_budgets[def_i] = 0x7FFF_FFFF
        if inst.tier_state_addr == 0 || inst.code_table_addr == 0 || inst.module_handle == 0 {
            return WasmOutFail()
        }
        st_ro := RtRef[LiveTierState](inst.tier_state_addr)
        // acquire; pairs with the release in LiveTierRuntime.Close
        if st_ro.magic != LiveTierMagic || st_ro.self_addr != inst.tier_state_addr || st_ro.closed_atomic.Load(atomic.Acquire) != 0 {
            return WasmOutFail()
        }
        lock_ref := RtRef[atomic.Spin[u32]](raw.Addr(raw.Of(&st_ro.state_lock)))
        var g := lock_ref.Lock()
        defer g.Unlock()

        var req := WasmTierUpReq(
            module_handle: inst.module_handle,
            def_func_idx: *d,
            code_table_addr: inst.code_table_addr,
            out_pc: 0,
            old_pc: 0,
        )
        RtWithMut[LiveTierState, mut WasmTierUpReq](inst.tier_state_addr, mut req, fn(st: mut LiveTierState, r: mut WasmTierUpReq) {
            if st.closed {
                return
            }
            mref := st.FindWasmModuleRef(r.module_handle) else { return }
            di := Cast[int](r.def_func_idx)
            if di < 0 || di >= mref.def_tier1_pcs.Len() || di >= mref.def_tier2_pcs.Len() {
                return
            }
            r.old_pc = mref.def_tier1_pcs[di]
            // acquire; pairs with the release store below
            existing := mref.def_tier2_pcs[di].Load(atomic.Acquire)
            if existing != 0 {
                r.out_pc = existing
                return
            }
            guarded := mref.guarded_mem0
            func_idx := mref.mod.num_imported_funcs +% r.def_func_idx
            var sc := st.a.Sub() else { return }
            defer sc.Free()
            opts := wasm_jit.CompileOptions(
                features: st.cfg.features,
                target_os: wasm_jit.HostTargetOs(),
                code_index: 0,
                guarded_mem0: guarded,
                emit_tier_budget: false,
                emit_stack_check: true,
            )
            compiled := CompileWasmTier2(&sc, &mref.mod, r.def_func_idx, opts) else {
                return
            }
            var installed_pc: u64 = 0
            iarg := WasmTierUpInstallArg(st: mut *st, comp: &compiled, fidx: func_idx, pc_out: mut installed_pc)
            RtWithMut[trusted.CodeTable, WasmTierUpInstallArg](r.code_table_addr, iarg, fn(tbl: mut trusted.CodeTable, arg: WasmTierUpInstallArg) {
                WasmTierUpInstallArg(st: st_m, comp: c, fidx: fi, pc_out: po) := arg
                var empty_smap: [0]u32 = []
                obj := st_m.InstallWasmCodeObject(tbl, c, empty_smap[..], fi, "oct:wasm:tier2") else {
                    return
                }
                *po = obj.range.start
            })
            if installed_pc == 0 {
                return
            }
            if mref2 := st.FindWasmModuleRef(r.module_handle) {
                // release; pairs with the acquire load above and in InstantiateWasmNative / Sync
                mref2.def_tier2_pcs[di].Store(installed_pc, atomic.Release)
            }
            // relaxed; monotonic telemetry counter read by LiveWasmStats
            _ = st.wasm.tier_up_count.FetchAdd(1, atomic.Relaxed)
            // relaxed; monotonic telemetry counter read by LiveWasmStats
            _ = st.wasm.funcs_compiled.FetchAdd(1, atomic.Relaxed)
            r.out_pc = installed_pc
        })

        if req.out_pc == 0 {
            return WasmOutFail()
        }
        mref_post := inst.ModuleRef() else { return WasmOutFail() }
        fidx := Cast[int](mref_post.mod.num_imported_funcs +% *d)
        if fidx >= 0 && fidx < inst.func_table.Len() {
            // release; pairs with direct Wasm calls and acquire loads in MakeStandaloneSlot / WasmInstFuncPc
            inst.func_table[fidx].Store(req.out_pc, atomic.Release)
        }
        self_ctx_u64 := u64(raw.Addr(raw.Of(&inst.vm_ctx)))
        for si in 0..inst.table0_slots.Len() {
            if inst.table0_slots[si].target_ctx == self_ctx_u64 && inst.table0_slots[si].target_pc == req.old_pc {
                inst.table0_slots[si].target_pc = req.out_pc
            }
        }
        return WasmOutOk(0)
    })
}

// ---- 15..17: Import Bridge, Trap Report, & RefFunc ----

struct WasmCallImportArg {
    import_idx: u32
    arg_buf: uint
    ret_buf: uint
}

WasmHelperCallImport(ctx_addr: uint, import_idx: u64, arg_buf: uint, ret_buf: uint) {
    arg := WasmCallImportArg(import_idx: Trunc[u32](import_idx), arg_buf: arg_buf, ret_buf: ret_buf)
    _ = WithNativeWasmInst[WasmCallImportArg](ctx_addr, &arg, WasmOutFail(), fn(inst: mut NativeWasmInst, a: &WasmCallImportArg): WasmHelperOut {
        mref := inst.ModuleRef() else {
            inst.vm_ctx.trap_code = u64(wasm_jit.TrapUnreachable)
            return WasmOutFail()
        }
        ft := mref.mod.FuncTypeOf(a.import_idx) else {
            inst.vm_ctx.trap_code = u64(wasm_jit.TrapUnreachable)
            return WasmOutFail()
        }
        pn := ft.params.Len()
        rn := ft.results.Len()
        if (pn > 0 && a.arg_buf == 0) || (rn > 0 && a.ret_buf == 0) {
            inst.vm_ctx.trap_code = u64(wasm_jit.TrapUnreachable)
            return WasmOutFail()
        }
        // Copy incoming args OUT of `arg_buf` before invoking host/JS import so re-entrant Wasm calls
        // on this same instance can safely reuse `inst.vm_ctx.ret_buf`!
        alloc := inst.alloc
        var args_copy := HeapList[wasm_jit.WasmArgSlot].New(alloc)
        defer args_copy.Free(alloc)
        args_copy.Reserve(alloc, pn) else {
            inst.vm_ctx.trap_code = WasmTrapOutOfMemory
            return WasmOutFail()
        }
        for i in 0..pn {
            slot := *RtRef[wasm_jit.WasmArgSlot](a.arg_buf +% Cast[uint](i * Cast[int](wasm_jit.WasmArgSlotBytes)))
            args_copy.Push(alloc, slot) else {
                inst.vm_ctx.trap_code = WasmTrapOutOfMemory
                return WasmOutFail()
            }
        }
        var res_copy := HeapList[wasm_jit.WasmArgSlot].New(alloc)
        defer res_copy.Free(alloc)
        res_copy.Reserve(alloc, rn) else {
            inst.vm_ctx.trap_code = WasmTrapOutOfMemory
            return WasmOutFail()
        }
        for _ in 0..rn {
            res_copy.Push(alloc, wasm_jit.WasmArgSlot(lo: 0, hi: 0)) else {
                inst.vm_ctx.trap_code = WasmTrapOutOfMemory
                return WasmOutFail()
            }
        }
        inst.vm_ctx.trap_code = 0
        var trap: u64 = 0
        if inst.is_js_backed {
            trap = JsWasmHelperCallImport(inst, a.import_idx, ft, args_copy.Items(), res_copy.ItemsMut())
        } else if hfn := inst.host_fn {
            trap = u64(hfn(inst.host_ctx, a.import_idx, args_copy.Items(), res_copy.ItemsMut()))
        } else {
            trap = u64(wasm_jit.TrapUnreachable)
        }
        if trap != 0 {
            inst.vm_ctx.trap_code = trap
            return WasmOutFail()
        }
        inst.vm_ctx.trap_code = 0
        for i in 0..rn {
            dst_addr := a.ret_buf +% Cast[uint](i * Cast[int](wasm_jit.WasmArgSlotBytes))
            RtWithMut[wasm_jit.WasmArgSlot, wasm_jit.WasmArgSlot](dst_addr, res_copy[i], fn(slot: mut wasm_jit.WasmArgSlot, v: wasm_jit.WasmArgSlot) {
                *slot = v
            })
        }
        return WasmOutOk(0)
    })
}

WasmHelperTrapReport(ctx_addr: uint, trap_kind: u64) {
    _ = WithNativeWasmInst[u64](ctx_addr, &trap_kind, WasmOutFail(), fn(inst: mut NativeWasmInst, k: &u64): WasmHelperOut {
        if *k != 0 {
            inst.vm_ctx.trap_code = *k
        }
        return WasmOutOk(0)
    })
}

WasmHelperRefFunc(ctx_addr: uint, func_idx: u64): u64 {
    fi := Trunc[u32](func_idx)
    out := WithNativeWasmInst[u32](ctx_addr, &fi, WasmOutFail(), fn(inst: mut NativeWasmInst, f: &u32): WasmHelperOut {
        if inst.is_js_backed && inst.js_frame_addr != 0 {
            return WasmOutOk(JsWasmHelperRefFunc(inst, *f))
        }
        return WasmOutOk(u64(*f) +% 1)
    })
    return out.v
}
