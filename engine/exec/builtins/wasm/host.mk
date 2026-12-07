// `JsWasmHost`, `InvokeJsHostFunc`, `CallWasmExportDirect`, and `JsConstEvalCtx`:
// live GC-rooted `wasm.WasmHost` implementation over JS WebAssembly objects.
// 100% pure safe Mk (zero unsafe); strict CS38 moving-GC rooting across every JS/GC boundary.

import front_wasm = oct_front.wasm
import oct_heap.word
import oct_object.prop
import runtime
import wasm

view struct JsWasmHost {
    env: mut runtime.Env
    t: &runtime.Temps
    inst_slot: u64
    ref_tbl_slot: u64
    tmp_slot: u64
    mod: &front_wasm.WasmModule
}

JsWasmHost.InstIdx(&self): u32 {
    return word.RefIndex(self.t.Load(&*self.env.vs, self.inst_slot))
}

JsWasmHost.MemIdxOf(&self, mem_idx: u32): ?u32 {
    mems := LoadAnySlot(&*self.env, self.InstIdx(), InstSlotMems)
    if !word.IsObject(mems) {
        return none
    }
    m := LoadAnySlot(&*self.env, word.RefIndex(mems), mem_idx)
    if !IsWasmMemoryObj(&*self.env, m) {
        return none
    }
    return some(word.RefIndex(m))
}

JsWasmHost.TableIdxOf(&self, tbl_idx: u32): ?u32 {
    tbls := LoadAnySlot(&*self.env, self.InstIdx(), InstSlotTables)
    if !word.IsObject(tbls) {
        return none
    }
    tb := LoadAnySlot(&*self.env, word.RefIndex(tbls), tbl_idx)
    if !IsWasmTableObj(&*self.env, tb) {
        return none
    }
    return some(word.RefIndex(tb))
}

JsWasmHost.GlobalIdxOf(&self, glob_idx: u32): ?u32 {
    globs := LoadAnySlot(&*self.env, self.InstIdx(), InstSlotGlobals)
    if !word.IsObject(globs) {
        return none
    }
    g := LoadAnySlot(&*self.env, word.RefIndex(globs), glob_idx)
    if !IsWasmGlobalObj(&*self.env, g) {
        return none
    }
    return some(word.RefIndex(g))
}

// Roots a non-null JS value into `ref_tbl_slot` and returns its 1-based handle (`WasmVal.lo`).
JsWasmHost.InternRef(mut self, v: word.Value): u64 {
    self.t.Store(mut *self.env.vs, self.tmp_slot, v)
    slot := PushAnySlot(mut *self.env, self.t, self.ref_tbl_slot, self.tmp_slot) else {
        return 0
    }
    return u64(slot) +% 1
}

// Resolves a 1-based handle from `ref_tbl_slot` back to its live GC-updated `word.Value`.
JsWasmHost.ResolveRef(&self, handle: u64): word.Value {
    if handle == 0 {
        return word.Null
    }
    return LoadAnySlot(&*self.env, word.RefIndex(self.t.Load(&*self.env.vs, self.ref_tbl_slot)), Trunc[u32](handle -% 1))
}

JsWasmHost.JsToWasmRef(mut self, ty: front_wasm.ValType, v: word.Value): wasm.WasmVal {
    if word.IsNull(v) {
        return if ty == front_wasm.ValType.ExternRef { wasm.WasmVal.NullExternRef() } else { wasm.WasmVal.NullFuncRef() }
    }
    h := self.InternRef(v)
    return if ty == front_wasm.ValType.ExternRef { wasm.WasmVal.ExternRef(h) } else { wasm.WasmVal.FuncRef(h) }
}

JsWasmHost.WasmRefToJs(&self, v: wasm.WasmVal): word.Value {
    if v.IsNullRef() {
        return word.Null
    }
    return self.ResolveRef(v.lo)
}

impl wasm.WasmHost for JsWasmHost {
    MemSize(mut self, inst_id: u32, mem_idx: u32): u32 {
        _ = inst_id
        mi := self.MemIdxOf(mem_idx) else { return 0 }
        return Trunc[u32](WasmMemByteLen(&*self.env, mi) >> 16)
    }

    MemGrow(mut self, inst_id: u32, mem_idx: u32, delta: u32): i32 {
        _ = inst_id
        mems := LoadAnySlot(&*self.env, self.InstIdx(), InstSlotMems)
        if !word.IsObject(mems) {
            return -1
        }
        m := LoadAnySlot(&*self.env, word.RefIndex(mems), mem_idx)
        if !IsWasmMemoryObj(&*self.env, m) {
            return -1
        }
        self.t.Store(mut *self.env.vs, self.tmp_slot, m)
        old := GrowWasmMemoryObj(mut *self.env, self.t, self.tmp_slot, delta) else {
            return -1
        }
        return Trunc[i32](old)
    }

    MemLoadU8(mut self, inst_id: u32, mem_idx: u32, addr: u64): ?u8 {
        _ = inst_id
        mi := self.MemIdxOf(mem_idx) else { return none }
        return WasmMemLoadU8(&*self.env, mi, addr)
    }

    MemLoadU16(mut self, inst_id: u32, mem_idx: u32, addr: u64): ?u16 {
        _ = inst_id
        mi := self.MemIdxOf(mem_idx) else { return none }
        return WasmMemLoadU16(&*self.env, mi, addr)
    }

    MemLoadU32(mut self, inst_id: u32, mem_idx: u32, addr: u64): ?u32 {
        _ = inst_id
        mi := self.MemIdxOf(mem_idx) else { return none }
        return WasmMemLoadU32(&*self.env, mi, addr)
    }

    MemLoadU64(mut self, inst_id: u32, mem_idx: u32, addr: u64): ?u64 {
        _ = inst_id
        mi := self.MemIdxOf(mem_idx) else { return none }
        return WasmMemLoadU64(&*self.env, mi, addr)
    }

    MemLoadV128(mut self, inst_id: u32, mem_idx: u32, addr: u64): ?(lo: u64, hi: u64) {
        _ = inst_id
        mi := self.MemIdxOf(mem_idx) else { return none }
        blen := WasmMemByteLen(&*self.env, mi)
        if addr > blen || 16 > (blen -% addr) {
            return none
        }
        lo := WasmMemLoadU64(&*self.env, mi, addr) else { return none }
        hi := WasmMemLoadU64(&*self.env, mi, addr +% 8) else { return none }
        return some((lo: lo, hi: hi))
    }

    MemStoreU8(mut self, inst_id: u32, mem_idx: u32, addr: u64, v: u8): bool {
        _ = inst_id
        mi := self.MemIdxOf(mem_idx) else { return false }
        return WasmMemStoreU8(&*self.env, mi, addr, v)
    }

    MemStoreU16(mut self, inst_id: u32, mem_idx: u32, addr: u64, v: u16): bool {
        _ = inst_id
        mi := self.MemIdxOf(mem_idx) else { return false }
        return WasmMemStoreU16(&*self.env, mi, addr, v)
    }

    MemStoreU32(mut self, inst_id: u32, mem_idx: u32, addr: u64, v: u32): bool {
        _ = inst_id
        mi := self.MemIdxOf(mem_idx) else { return false }
        return WasmMemStoreU32(&*self.env, mi, addr, v)
    }

    MemStoreU64(mut self, inst_id: u32, mem_idx: u32, addr: u64, v: u64): bool {
        _ = inst_id
        mi := self.MemIdxOf(mem_idx) else { return false }
        return WasmMemStoreU64(&*self.env, mi, addr, v)
    }

    MemStoreV128(mut self, inst_id: u32, mem_idx: u32, addr: u64, lo: u64, hi: u64): bool {
        _ = inst_id
        mi := self.MemIdxOf(mem_idx) else { return false }
        blen := WasmMemByteLen(&*self.env, mi)
        if addr > blen || 16 > (blen -% addr) {
            return false
        }
        return WasmMemStoreU64(&*self.env, mi, addr, lo) && WasmMemStoreU64(&*self.env, mi, addr +% 8, hi)
    }

    MemCopy(mut self, inst_id: u32, dst_mem: u32, src_mem: u32, dst: u64, src: u64, len: u64): bool {
        _ = inst_id
        di := self.MemIdxOf(dst_mem) else { return false }
        si := self.MemIdxOf(src_mem) else { return false }
        return WasmMemCopyBytes(&*self.env, di, si, dst, src, len)
    }

    MemFill(mut self, inst_id: u32, mem_idx: u32, dst: u64, val: u8, len: u64): bool {
        _ = inst_id
        mi := self.MemIdxOf(mem_idx) else { return false }
        return WasmMemFillBytes(&*self.env, mi, dst, val, len)
    }

    MemInit(mut self, inst_id: u32, mem_idx: u32, data_idx: u32, dst: u64, src: u64, len: u64): bool {
        _ = inst_id
        mi := self.MemIdxOf(mem_idx) else { return false }
        di := Cast[int](data_idx)
        if di >= self.mod.data_segments.Len() {
            return false
        }
        dd_holder := LoadAnySlot(&*self.env, self.InstIdx(), InstSlotDataDropped)
        dropped := word.IsObject(dd_holder) && LoadAnySlot(&*self.env, word.RefIndex(dd_holder), data_idx) == word.True
        seg_bytes := self.mod.data_segments[di].data.Items()
        seg_len := if dropped { u64(0) } else { Cast[u64](seg_bytes.Len()) }
        if src > seg_len || len > (seg_len -% src) {
            return false
        }
        if len == 0 {
            blen := WasmMemByteLen(&*self.env, mi)
            return dst <= blen
        }
        s0 := Cast[int](src)
        s1 := s0 + Cast[int](len)
        return WasmMemCopyFromSlice(&*self.env, mi, dst, seg_bytes[s0..s1])
    }

    DataDrop(mut self, inst_id: u32, data_idx: u32) {
        _ = inst_id
        dd_holder := LoadAnySlot(&*self.env, self.InstIdx(), InstSlotDataDropped)
        if word.IsObject(dd_holder) {
            _ = StoreAnySlot(mut *self.env, word.RefIndex(dd_holder), data_idx, word.True)
        }
    }

    TableSize(mut self, inst_id: u32, tbl_idx: u32): u32 {
        _ = inst_id
        ti := self.TableIdxOf(tbl_idx) else { return 0 }
        return AnySlotLen(&*self.env, ti)
    }

    TableGet(mut self, inst_id: u32, tbl_idx: u32, idx: u32): ?wasm.WasmVal {
        _ = inst_id
        ti := self.TableIdxOf(tbl_idx) else { return none }
        if idx >= AnySlotLen(&*self.env, ti) {
            return none
        }
        et := WasmTableElemType(&*self.env, ti).ToValType()
        v := LoadAnySlot(&*self.env, ti, idx)
        return some(self.JsToWasmRef(et, v))
    }

    TableSet(mut self, inst_id: u32, tbl_idx: u32, idx: u32, val: wasm.WasmVal): bool {
        _ = inst_id
        ti := self.TableIdxOf(tbl_idx) else { return false }
        if idx >= AnySlotLen(&*self.env, ti) {
            return false
        }
        js_v := self.WasmRefToJs(val)
        return StoreAnySlot(mut *self.env, ti, idx, js_v)
    }

    TableGrow(mut self, inst_id: u32, tbl_idx: u32, delta: u32, init: wasm.WasmVal): i32 {
        _ = inst_id
        tbls := LoadAnySlot(&*self.env, self.InstIdx(), InstSlotTables)
        if !word.IsObject(tbls) {
            return -1
        }
        tb := LoadAnySlot(&*self.env, word.RefIndex(tbls), tbl_idx)
        if !IsWasmTableObj(&*self.env, tb) {
            return -1
        }
        init_js := self.WasmRefToJs(init)
        gt := runtime.ReserveTopWith(mut *self.env, [tb, init_js][..]) else {
            return -1
        }
        defer runtime.Release(mut *self.env, gt)
        old := GrowWasmTableObj(mut *self.env, &gt, 0, 1, delta) else {
            return -1
        }
        return Trunc[i32](old)
    }

    TableFill(mut self, inst_id: u32, tbl_idx: u32, dst: u32, val: wasm.WasmVal, n: u32): bool {
        _ = inst_id
        ti := self.TableIdxOf(tbl_idx) else { return false }
        sz := u64(AnySlotLen(&*self.env, ti))
        if u64(dst) > sz || u64(n) > (sz -% u64(dst)) {
            return false
        }
        var i: u32 = 0
        for i < n {
            js_v := self.WasmRefToJs(val)
            _ = StoreAnySlot(mut *self.env, ti, dst +% i, js_v)
            i = i +% 1
        }
        return true
    }

    TableCopy(mut self, inst_id: u32, dst_tbl: u32, src_tbl: u32, dst: u32, src: u32, n: u32): bool {
        _ = inst_id
        di := self.TableIdxOf(dst_tbl) else { return false }
        si := self.TableIdxOf(src_tbl) else { return false }
        dsz := u64(AnySlotLen(&*self.env, di))
        ssz := u64(AnySlotLen(&*self.env, si))
        if u64(dst) > dsz || u64(n) > (dsz -% u64(dst)) || u64(src) > ssz || u64(n) > (ssz -% u64(src)) {
            return false
        }
        if n == 0 || (di == si && dst == src) {
            return true
        }
        if di == si && dst > src && (dst -% src) < n {
            var rem := n
            for rem > 0 {
                rem = rem -% 1
                v := LoadAnySlot(&*self.env, si, src +% rem)
                _ = StoreAnySlot(mut *self.env, di, dst +% rem, v)
            }
            return true
        }
        var i: u32 = 0
        for i < n {
            v := LoadAnySlot(&*self.env, si, src +% i)
            _ = StoreAnySlot(mut *self.env, di, dst +% i, v)
            i = i +% 1
        }
        return true
    }

    TableInit(mut self, inst_id: u32, tbl_idx: u32, elem_idx: u32, dst: u32, src: u32, n: u32): bool {
        _ = inst_id
        ti := self.TableIdxOf(tbl_idx) else { return false }
        elems := LoadAnySlot(&*self.env, self.InstIdx(), InstSlotElems)
        if !word.IsObject(elems) {
            return false
        }
        seg_w := LoadAnySlot(&*self.env, word.RefIndex(elems), elem_idx)
        seg_len := if word.IsObject(seg_w) { u64(AnySlotLen(&*self.env, word.RefIndex(seg_w))) } else { u64(0) }
        if u64(src) > seg_len || u64(n) > (seg_len -% u64(src)) {
            return false
        }
        tbl_len := u64(AnySlotLen(&*self.env, ti))
        if u64(dst) > tbl_len || u64(n) > (tbl_len -% u64(dst)) {
            return false
        }
        if n == 0 {
            return true
        }
        seg_idx := word.RefIndex(seg_w)
        var i: u32 = 0
        for i < n {
            v := LoadAnySlot(&*self.env, seg_idx, src +% i)
            _ = StoreAnySlot(mut *self.env, ti, dst +% i, v)
            i = i +% 1
        }
        return true
    }

    ElemDrop(mut self, inst_id: u32, elem_idx: u32) {
        _ = inst_id
        elems := LoadAnySlot(&*self.env, self.InstIdx(), InstSlotElems)
        if word.IsObject(elems) {
            _ = StoreAnySlot(mut *self.env, word.RefIndex(elems), elem_idx, word.Undefined)
        }
    }

    GlobalGet(mut self, inst_id: u32, glob_idx: u32): wasm.WasmVal {
        _ = inst_id
        gi := self.GlobalIdxOf(glob_idx) else { return wasm.WasmVal.I32(0) }
        gt := WasmGlobalTypeOf(&*self.env, gi)
        if gt.val_type.IsRef() {
            return self.JsToWasmRef(gt.val_type, LoadAnySlot(&*self.env, gi, 0))
        }
        bits := LoadGlobalBits(&*self.env, gi)
        return wasm.WasmVal(kind: gt.val_type, lo: bits.lo, hi: bits.hi)
    }

    GlobalSet(mut self, inst_id: u32, glob_idx: u32, val: wasm.WasmVal) {
        _ = inst_id
        gi := self.GlobalIdxOf(glob_idx) else { return }
        gt := WasmGlobalTypeOf(&*self.env, gi)
        if gt.val_type.IsRef() {
            js_v := self.WasmRefToJs(val)
            _ = StoreAnySlot(mut *self.env, gi, 0, js_v)
        } else {
            StoreGlobalBits(mut *self.env, gi, val.lo, val.hi)
        }
    }

    MakeFuncRef(mut self, inst_id: u32, func_idx: u32): wasm.WasmVal {
        _ = inst_id
        funcs := LoadAnySlot(&*self.env, self.InstIdx(), InstSlotFuncs)
        if !word.IsObject(funcs) {
            return wasm.WasmVal.NullFuncRef()
        }
        f := LoadAnySlot(&*self.env, word.RefIndex(funcs), func_idx)
        return self.JsToWasmRef(front_wasm.ValType.FuncRef, f)
    }

    ClassifyDirectCall(mut self, inst_id: u32, func_idx: u32): wasm.CallDispatch {
        _ = inst_id
        if func_idx >= self.mod.num_imported_funcs {
            def_idx := func_idx -% self.mod.num_imported_funcs
            ti := self.mod.FuncTypeIdxOf(func_idx) else { return wasm.CallDispatch.Invalid }
            return wasm.CallDispatch.SameInstance(def_idx: def_idx, type_idx: ti)
        }
        // Imported function: encode `func_idx` directly into ref_id high bit so `InvokeExternal` reads `InstSlotImportFuncs`.
        ft := self.mod.FuncTypeOf(func_idx) else { return wasm.CallDispatch.Invalid }
        return wasm.CallDispatch.External(
            ref_id: (u64(1) << 63) | u64(func_idx),
            param_count: Trunc[u32](ft.params.Len()),
            result_count: Trunc[u32](ft.results.Len()),
        )
    }

    ResolveIndirectCall(mut self, inst_id: u32, table_idx: u32, type_idx: u32, elem_idx: u32): wasm.WasmTrapError!wasm.CallDispatch {
        _ = inst_id
        ti := self.TableIdxOf(table_idx) else {
            fail wasm.WasmTrapError(trap: wasm.WasmTrap.OutOfBoundsTable)
        }
        if elem_idx >= AnySlotLen(&*self.env, ti) {
            fail wasm.WasmTrapError(trap: wasm.WasmTrap.OutOfBoundsTable)
        }
        if Cast[int](type_idx) >= self.mod.types.Len() {
            fail wasm.WasmTrapError(trap: wasm.WasmTrap.IndirectCallTypeMismatch)
        }
        fn_w := LoadAnySlot(&*self.env, ti, elem_idx)
        if word.IsNull(fn_w) || !word.IsObject(fn_w) {
            fail wasm.WasmTrapError(trap: wasm.WasmTrap.IndirectCallNull)
        }
        dec := DecodeExportedWasmFn(&*self.env, fn_w) else {
            fail wasm.WasmTrapError(trap: wasm.WasmTrap.IndirectCallTypeMismatch)
        }
        want_ft := &self.mod.types[Cast[int](type_idx)]
        if dec.inst_obj == self.t.Load(&*self.env.vs, self.inst_slot) {
            got_ft := self.mod.FuncTypeOf(dec.func_idx) else {
                fail wasm.WasmTrapError(trap: wasm.WasmTrap.IndirectCallTypeMismatch)
            }
            if !wasm.FuncTypesEqual(want_ft, got_ft) {
                fail wasm.WasmTrapError(trap: wasm.WasmTrap.IndirectCallTypeMismatch)
            }
            if dec.func_idx >= self.mod.num_imported_funcs {
                def_idx := dec.func_idx -% self.mod.num_imported_funcs
                c_ti := self.mod.FuncTypeIdxOf(dec.func_idx) else {
                    fail wasm.WasmTrapError(trap: wasm.WasmTrap.IndirectCallTypeMismatch)
                }
                return wasm.CallDispatch.SameInstance(def_idx: def_idx, type_idx: c_ti)
            }
            return wasm.CallDispatch.External(
                ref_id: (u64(1) << 63) | u64(dec.func_idx),
                param_count: Trunc[u32](want_ft.params.Len()),
                result_count: Trunc[u32](want_ft.results.Len()),
            )
        }
        // Cross-instance Exported Wasm Function in table: verify signature and intern handle.
        var sc := self.env.scratch.Sub() else {
            fail wasm.WasmTrapError(trap: wasm.WasmTrap.OutOfMemory)
        }
        defer sc.Free()
        if !ExportedFuncMatchesSig(&*self.env, sc.Alloc(), fn_w, want_ft) {
            fail wasm.WasmTrapError(trap: wasm.WasmTrap.IndirectCallTypeMismatch)
        }
        h := self.InternRef(fn_w)
        return wasm.CallDispatch.External(
            ref_id: h,
            param_count: Trunc[u32](want_ft.params.Len()),
            result_count: Trunc[u32](want_ft.results.Len()),
        )
    }

    InvokeExternal(mut self, alloc: &Alloc, ref_id: u64, args: []wasm.WasmVal, results: mut []wasm.WasmVal, depth: u32): ?wasm.WasmTrap {
        _ = alloc
        if depth >= wasm.MaxCallDepth {
            return some(wasm.WasmTrap.CallStackExhausted)
        }
        is_import_idx := (ref_id & (u64(1) << 63)) != 0
        var fn_w := word.Undefined
        var imp_func_idx: u32 = 0
        if is_import_idx {
            imp_func_idx = Trunc[u32](ref_id & 0xFFFF_FFFF)
            imp_funcs := LoadAnySlot(&*self.env, self.InstIdx(), InstSlotImportFuncs)
            if !word.IsObject(imp_funcs) {
                return some(wasm.WasmTrap.IndirectCallNull)
            }
            fn_w = LoadAnySlot(&*self.env, word.RefIndex(imp_funcs), imp_func_idx)
        } else {
            fn_w = self.ResolveRef(ref_id)
        }

        // Case 1: Exported Wasm Function (cross-instance Wasm-to-Wasm direct call, preserving v128/i64/multi-value!).
        if dec := DecodeExportedWasmFn(&*self.env, fn_w) {
            self.t.Store(mut *self.env.vs, self.tmp_slot, dec.inst_obj)
            return CallWasmExportDirect(mut *self.env, self.t, self.ref_tbl_slot, self.tmp_slot, dec.func_idx, args, results, depth)
        }

        // Case 2: JS host function import call!
        ft := self.mod.FuncTypeOf(imp_func_idx) else {
            return some(wasm.WasmTrap.IndirectCallNull)
        }
        self.t.Store(mut *self.env.vs, self.tmp_slot, fn_w)
        return InvokeJsHostFunc(mut *self.env, self.t, self.ref_tbl_slot, self.tmp_slot, ft, args, results)
    }

    PollInterrupt(mut self): bool {
        return runtime.TermPending(&*self.env)
    }
}

/// Appends `src_t[src_slot]` into `tbl_t[ref_tbl_slot]`, returning its 1-based handle.
InternJsRefFromTemps(env: mut runtime.Env, tbl_t: &runtime.Temps, ref_tbl_slot: u64, src_t: &runtime.Temps, src_slot: u64): ?u64 {
    nt := runtime.ReserveTop(env, 2) else {
        return none
    }
    defer runtime.Release(env, nt)
    nt.Store(mut *env.vs, 0, tbl_t.Load(&*env.vs, ref_tbl_slot))
    nt.Store(mut *env.vs, 1, src_t.Load(&*env.vs, src_slot))
    slot := PushAnySlot(env, &nt, 0, 1) else {
        return none
    }
    return some(u64(slot) +% 1)
}

/// Invokes a JS callable rooted at `outer_t[callee_slot]` as a WebAssembly host import with signature `ft`,
/// converting `args` -> JS (rooted across moving GC) and JS return value -> `results`.
InvokeJsHostFunc(
    env: mut runtime.Env,
    outer_t: &runtime.Temps,
    ref_tbl_slot: u64,
    callee_slot: u64,
    ft: &front_wasm.FuncType,
    args: []wasm.WasmVal,
    results: mut []wasm.WasmVal,
): ?wasm.WasmTrap {
    // Reject v128 crossing JS boundary.
    for pt in ft.params.Items() {
        if pt == front_wasm.ValType.V128 {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "v128 values cannot cross the JavaScript/WebAssembly boundary")
            return some(wasm.WasmTrap.HostError)
        }
    }
    for rt in ft.results.Items() {
        if rt == front_wasm.ValType.V128 {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "v128 values cannot cross the JavaScript/WebAssembly boundary")
            return some(wasm.WasmTrap.HostError)
        }
    }

    pn := ft.params.Len()
    rn := ft.results.Len()
    // Reserve temps: 0 = callee, 1 = call result, 2 = temp val, 3..3+pn = converted JS args.
    ct := runtime.ReserveTop(env, 3 +% Cast[u64](pn)) else {
        return some(wasm.WasmTrap.HostError)
    }
    defer runtime.Release(env, ct)
    ct.Store(mut *env.vs, 0, outer_t.Load(&*env.vs, callee_slot))

    for i in 0..pn {
        pt := ft.params[i]
        av := args[i]
        js_a := if pt.IsRef() {
            if av.IsNullRef() {
                word.Null
            } else {
                LoadAnySlot(&*env, word.RefIndex(outer_t.Load(&*env.vs, ref_tbl_slot)), Trunc[u32](av.lo -% 1))
            }
        } else {
            ScalarBitsToJs(env, pt, av.lo)
        }
        if word.IsSentinel(js_a) {
            return some(if js_a == word.Term { wasm.WasmTrap.Terminated } else { wasm.WasmTrap.HostError })
        }
        ct.Store(mut *env.vs, 3 +% Cast[u64](i), js_a)
    }

    var sc := env.scratch.Sub() else {
        return some(wasm.WasmTrap.OutOfMemory)
    }
    defer sc.Free()
    js_args := sc.Slice[word.Value](pn) else {
        return some(wasm.WasmTrap.OutOfMemory)
    }
    for i in 0..pn {
        js_args[i] = ct.Load(&*env.vs, 3 +% Cast[u64](i))
    }

    res := runtime.Call(env, ct.Load(&*env.vs, 0), word.Undefined, js_args[..])
    if res == word.Term {
        return some(wasm.WasmTrap.Terminated)
    }
    if res == word.Exc {
        return some(wasm.WasmTrap.HostError)
    }
    if rn == 0 {
        return none
    }
    ct.Store(mut *env.vs, 1, res)
    if rn == 1 {
        rt := ft.results[0]
        ct.Store(mut *env.vs, 2, ct.Load(&*env.vs, 1))
        pair := ConvertJsToWasmScalarOrRef(env, &ct, 2, rt) else {
            return some(wasm.WasmTrap.HostError)
        }
        if rt.IsRef() {
            rv := ct.Load(&*env.vs, 2)
            if word.IsNull(rv) {
                results[0] = if rt == front_wasm.ValType.ExternRef { wasm.WasmVal.NullExternRef() } else { wasm.WasmVal.NullFuncRef() }
            } else if h := InternJsRefFromTemps(env, outer_t, ref_tbl_slot, &ct, 2) {
                results[0] = if rt == front_wasm.ValType.ExternRef { wasm.WasmVal.ExternRef(h) } else { wasm.WasmVal.FuncRef(h) }
            } else {
                return some(wasm.WasmTrap.OutOfMemory)
            }
        } else {
            results[0] = wasm.WasmVal(kind: rt, lo: pair.lo, hi: pair.hi)
        }
        return none
    }

    // Multi-value JS host return (`rn >= 2`): read indexed elements 0..rn from returned array/object.
    if !word.IsObject(ct.Load(&*env.vs, 1)) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Multi-value WebAssembly import must return an iterable object")
        return some(wasm.WasmTrap.HostError)
    }
    for i in 0..rn {
        key := prop.PropertyKey.Index(i: Trunc[u32](i))
        ev := runtime.GetProperty(env, word.RefIndex(ct.Load(&*env.vs, 1)), key, ct.Load(&*env.vs, 1))
        if word.IsSentinel(ev) {
            return some(if ev == word.Term { wasm.WasmTrap.Terminated } else { wasm.WasmTrap.HostError })
        }
        ct.Store(mut *env.vs, 2, ev)
        rt := ft.results[i]
        pair := ConvertJsToWasmScalarOrRef(env, &ct, 2, rt) else {
            return some(wasm.WasmTrap.HostError)
        }
        if rt.IsRef() {
            rv := ct.Load(&*env.vs, 2)
            if word.IsNull(rv) {
                results[i] = if rt == front_wasm.ValType.ExternRef { wasm.WasmVal.NullExternRef() } else { wasm.WasmVal.NullFuncRef() }
            } else if h := InternJsRefFromTemps(env, outer_t, ref_tbl_slot, &ct, 2) {
                results[i] = if rt == front_wasm.ValType.ExternRef { wasm.WasmVal.ExternRef(h) } else { wasm.WasmVal.FuncRef(h) }
            } else {
                return some(wasm.WasmTrap.OutOfMemory)
            }
        } else {
            results[i] = wasm.WasmVal(kind: rt, lo: pair.lo, hi: pair.hi)
        }
    }
    return none
}

/// Directly invokes Wasm function `func_idx` on `outer_t[inst_slot]` (preserving all Wasm types across instances).
CallWasmExportDirect(
    env: mut runtime.Env,
    outer_t: &runtime.Temps,
    ref_tbl_slot: u64,
    inst_slot: u64,
    func_idx: u32,
    args: []wasm.WasmVal,
    results: mut []wasm.WasmVal,
    depth: u32,
): ?wasm.WasmTrap {
    // Reserve temps: 0 inst_obj, 1 ref_tbl (aliased from outer_t), 2 tmp_slot.
    nt := runtime.ReserveTop(env, 3) else {
        return some(wasm.WasmTrap.OutOfMemory)
    }
    defer runtime.Release(env, nt)
    nt.Store(mut *env.vs, 0, outer_t.Load(&*env.vs, inst_slot))
    nt.Store(mut *env.vs, 1, outer_t.Load(&*env.vs, ref_tbl_slot))
    nt.Store(mut *env.vs, 2, word.Undefined)

    var sc := env.scratch.Sub() else {
        return some(wasm.WasmTrap.OutOfMemory)
    }
    defer sc.Free()
    alloc := sc.Alloc()
    mod_w := LoadAnySlot(&*env, word.RefIndex(nt.Load(&*env.vs, 0)), InstSlotModule)
    if !IsWasmModuleObj(&*env, mod_w) {
        return some(wasm.WasmTrap.IndirectCallNull)
    }
    var bytes := ReadWasmModuleBytes(&*env, alloc, word.RefIndex(mod_w)) else {
        return some(wasm.WasmTrap.OutOfMemory)
    }
    defer bytes.Free(alloc)
    var m := front_wasm.DecodeModule(alloc, bytes.Items()) else {
        return some(wasm.WasmTrap.OutOfMemory)
    }
    defer m.Free(alloc)

    if func_idx < m.num_imported_funcs {
        var host := JsWasmHost(env: mut *env, t: &nt, inst_slot: 0, ref_tbl_slot: 1, tmp_slot: 2, mod: &m)
        return host.InvokeExternal(alloc, (u64(1) << 63) | u64(func_idx), args, results, depth)
    }
    var cmaps := wasm.BuildModuleControlMaps(alloc, &m) else {
        return some(wasm.WasmTrap.OutOfMemory)
    }
    defer cmaps.Free(alloc)
    def_idx := func_idx -% m.num_imported_funcs
    ti := m.FuncTypeIdxOf(func_idx) else {
        return some(wasm.WasmTrap.IndirectCallNull)
    }
    var host := JsWasmHost(env: mut *env, t: &nt, inst_slot: 0, ref_tbl_slot: 1, tmp_slot: 2, mod: &m)
    return wasm.ExecDefinedFunc(alloc, mut host, 1, &m, cmaps.Items(), def_idx, ti, args, results, depth)
}

// ---- Constant-Expression Evaluation Context during `WebAssembly.Instance` Instantiation ----

view struct JsConstEvalCtx {
    env: mut runtime.Env
    t: &runtime.Temps
    globals_slot: u64
    funcs_slot: u64
    ref_tbl_slot: u64
    tmp_slot: u64
}

impl wasm.ConstEvalCtx for JsConstEvalCtx {
    GetConstGlobal(mut self, global_idx: u32): wasm.WasmVal {
        globs := self.t.Load(&*self.env.vs, self.globals_slot)
        if !word.IsObject(globs) {
            return wasm.WasmVal.I32(0)
        }
        g := LoadAnySlot(&*self.env, word.RefIndex(globs), global_idx)
        if !IsWasmGlobalObj(&*self.env, g) {
            return wasm.WasmVal.I32(0)
        }
        gi := word.RefIndex(g)
        gt := WasmGlobalTypeOf(&*self.env, gi)
        if gt.val_type.IsRef() {
            rv := LoadAnySlot(&*self.env, gi, 0)
            if word.IsNull(rv) {
                return if gt.val_type == front_wasm.ValType.ExternRef { wasm.WasmVal.NullExternRef() } else { wasm.WasmVal.NullFuncRef() }
            }
            self.t.Store(mut *self.env.vs, self.tmp_slot, rv)
            slot := PushAnySlot(mut *self.env, self.t, self.ref_tbl_slot, self.tmp_slot) else { return wasm.WasmVal.NullFuncRef() }
            h := u64(slot) +% 1
            return if gt.val_type == front_wasm.ValType.ExternRef { wasm.WasmVal.ExternRef(h) } else { wasm.WasmVal.FuncRef(h) }
        }
        bits := LoadGlobalBits(&*self.env, gi)
        return wasm.WasmVal(kind: gt.val_type, lo: bits.lo, hi: bits.hi)
    }

    GetConstFuncRef(mut self, func_idx: u32): wasm.WasmVal {
        funcs := self.t.Load(&*self.env.vs, self.funcs_slot)
        if !word.IsObject(funcs) {
            return wasm.WasmVal.NullFuncRef()
        }
        f := LoadAnySlot(&*self.env, word.RefIndex(funcs), func_idx)
        if !word.IsObject(f) {
            return wasm.WasmVal.NullFuncRef()
        }
        self.t.Store(mut *self.env.vs, self.tmp_slot, f)
        slot := PushAnySlot(mut *self.env, self.t, self.ref_tbl_slot, self.tmp_slot) else { return wasm.WasmVal.NullFuncRef() }
        return wasm.WasmVal.FuncRef(u64(slot) +% 1)
    }
}
