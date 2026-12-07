// Store-backed `WasmHost` implementation shared by standalone `WasmStore` and W1I differential oracle.
// 100% pure safe Mk (zero unsafe).

StoreMemAddr(rt: &WasmRuntimeState, inst_id: u32, mem_idx: u32): ?u32 {
    if inst_id == 0 || Cast[int](inst_id) > rt.instances.Len() {
        return none
    }
    inst := &rt.instances[Cast[int](inst_id -% 1)]
    if Cast[int](mem_idx) >= inst.mem_addrs.Len() {
        return none
    }
    addr := inst.mem_addrs[Cast[int](mem_idx)]
    if addr == 0 || Cast[int](addr) > rt.memories.Len() {
        return none
    }
    return some(addr -% 1)
}

StoreTableAddr(rt: &WasmRuntimeState, inst_id: u32, tbl_idx: u32): ?u32 {
    if inst_id == 0 || Cast[int](inst_id) > rt.instances.Len() {
        return none
    }
    inst := &rt.instances[Cast[int](inst_id -% 1)]
    if Cast[int](tbl_idx) >= inst.table_addrs.Len() {
        return none
    }
    addr := inst.table_addrs[Cast[int](tbl_idx)]
    if addr == 0 || Cast[int](addr) > rt.tables.Len() {
        return none
    }
    return some(addr -% 1)
}

StoreMemInit(modules: &HeapList[WasmCompiledModule], rt: mut WasmRuntimeState, inst_id: u32, mem_idx: u32, data_idx: u32, dst: u64, src: u64, len: u64): bool {
    mi := StoreMemAddr(&*rt, inst_id, mem_idx) else {
        return false
    }
    inst := &rt.instances[Cast[int](inst_id -% 1)]
    di := Cast[int](data_idx)
    if di >= inst.data_dropped.Len() || inst.module_id == 0 || Cast[int](inst.module_id) > modules.Len() {
        return false
    }
    m := &modules[Cast[int](inst.module_id -% 1)].module
    if di >= m.data_segments.Len() {
        return false
    }
    dropped := inst.data_dropped[di]
    seg_bytes := m.data_segments[di].data.Items()
    seg_len := if dropped { u64(0) } else { Cast[u64](seg_bytes.Len()) }
    if src > seg_len || len > (seg_len -% src) {
        return false
    }
    mem := mut rt.memories[Cast[int](mi)]
    mem_len := mem.ByteLen()
    if dst > mem_len || len > (mem_len -% dst) {
        return false
    }
    if len == 0 {
        return true
    }
    s0 := Cast[int](src)
    s1 := s0 + Cast[int](len)
    return mem.region.CopyFromSlice(dst, seg_bytes[s0..s1])
}

StoreTableInit(rt: mut WasmRuntimeState, inst_id: u32, tbl_idx: u32, elem_idx: u32, dst: u32, src: u32, n: u32): bool {
    ti := StoreTableAddr(&*rt, inst_id, tbl_idx) else {
        return false
    }
    inst := &rt.instances[Cast[int](inst_id -% 1)]
    ei := Cast[int](elem_idx)
    if ei >= inst.elem_dropped.Len() || ei >= inst.elem_vals.Len() {
        return false
    }
    seg_len := if inst.elem_dropped[ei] { u64(0) } else { Cast[u64](inst.elem_vals[ei].Len()) }
    if u64(src) > seg_len || u64(n) > (seg_len -% u64(src)) {
        return false
    }
    tbl_len := u64(rt.tables[Cast[int](ti)].Size())
    if u64(dst) > tbl_len || u64(n) > (tbl_len -% u64(dst)) {
        return false
    }
    var i: u32 = 0
    for i < n {
        v := rt.instances[Cast[int](inst_id -% 1)].elem_vals[ei][Cast[int](src +% i)]
        rt.tables[Cast[int](ti)].elems[Cast[int](dst +% i)] = v
        i = i +% 1
    }
    return true
}

/// Host adapter binding a `WasmStore`'s `&modules` and `mut rt` to the shared Tier 0 interpreter.
export view struct StoreExecHost {
    modules: &HeapList[WasmCompiledModule]
    rt: mut WasmRuntimeState
    alloc: &Alloc
}

impl WasmHost for StoreExecHost {
    MemSize(mut self, inst_id: u32, mem_idx: u32): u32 {
        mi := StoreMemAddr(&*self.rt, inst_id, mem_idx) else {
            return 0
        }
        return self.rt.memories[Cast[int](mi)].Pages()
    }

    MemGrow(mut self, inst_id: u32, mem_idx: u32, delta: u32): i32 {
        mi := StoreMemAddr(&*self.rt, inst_id, mem_idx) else {
            return -1
        }
        old := self.rt.memories[Cast[int](mi)].Grow(delta) else {
            return -1
        }
        return Trunc[i32](old)
    }

    MemLoadU8(mut self, inst_id: u32, mem_idx: u32, addr: u64): ?u8 {
        mi := StoreMemAddr(&*self.rt, inst_id, mem_idx) else {
            return none
        }
        return self.rt.memories[Cast[int](mi)].region.LoadU8(addr)
    }

    MemLoadU16(mut self, inst_id: u32, mem_idx: u32, addr: u64): ?u16 {
        mi := StoreMemAddr(&*self.rt, inst_id, mem_idx) else {
            return none
        }
        return self.rt.memories[Cast[int](mi)].region.LoadU16(addr)
    }

    MemLoadU32(mut self, inst_id: u32, mem_idx: u32, addr: u64): ?u32 {
        mi := StoreMemAddr(&*self.rt, inst_id, mem_idx) else {
            return none
        }
        return self.rt.memories[Cast[int](mi)].region.LoadU32(addr)
    }

    MemLoadU64(mut self, inst_id: u32, mem_idx: u32, addr: u64): ?u64 {
        mi := StoreMemAddr(&*self.rt, inst_id, mem_idx) else {
            return none
        }
        return self.rt.memories[Cast[int](mi)].region.LoadU64(addr)
    }

    MemLoadV128(mut self, inst_id: u32, mem_idx: u32, addr: u64): ?(lo: u64, hi: u64) {
        mi := StoreMemAddr(&*self.rt, inst_id, mem_idx) else {
            return none
        }
        return self.rt.memories[Cast[int](mi)].region.LoadV128(addr)
    }

    MemStoreU8(mut self, inst_id: u32, mem_idx: u32, addr: u64, v: u8): bool {
        mi := StoreMemAddr(&*self.rt, inst_id, mem_idx) else {
            return false
        }
        return self.rt.memories[Cast[int](mi)].region.StoreU8(addr, v)
    }

    MemStoreU16(mut self, inst_id: u32, mem_idx: u32, addr: u64, v: u16): bool {
        mi := StoreMemAddr(&*self.rt, inst_id, mem_idx) else {
            return false
        }
        return self.rt.memories[Cast[int](mi)].region.StoreU16(addr, v)
    }

    MemStoreU32(mut self, inst_id: u32, mem_idx: u32, addr: u64, v: u32): bool {
        mi := StoreMemAddr(&*self.rt, inst_id, mem_idx) else {
            return false
        }
        return self.rt.memories[Cast[int](mi)].region.StoreU32(addr, v)
    }

    MemStoreU64(mut self, inst_id: u32, mem_idx: u32, addr: u64, v: u64): bool {
        mi := StoreMemAddr(&*self.rt, inst_id, mem_idx) else {
            return false
        }
        return self.rt.memories[Cast[int](mi)].region.StoreU64(addr, v)
    }

    MemStoreV128(mut self, inst_id: u32, mem_idx: u32, addr: u64, lo: u64, hi: u64): bool {
        mi := StoreMemAddr(&*self.rt, inst_id, mem_idx) else {
            return false
        }
        return self.rt.memories[Cast[int](mi)].region.StoreV128(addr, lo, hi)
    }

    MemCopy(mut self, inst_id: u32, dst_mem: u32, src_mem: u32, dst: u64, src: u64, len: u64): bool {
        di := StoreMemAddr(&*self.rt, inst_id, dst_mem) else {
            return false
        }
        si := StoreMemAddr(&*self.rt, inst_id, src_mem) else {
            return false
        }
        if di == si {
            return self.rt.memories[Cast[int](di)].region.CopyWithin(dst, src, len)
        }
        dlen := self.rt.memories[Cast[int](di)].ByteLen()
        slen := self.rt.memories[Cast[int](si)].ByteLen()
        if dst > dlen || len > (dlen -% dst) || src > slen || len > (slen -% src) {
            return false
        }
        var buf: [256]u8 = [0; 256]
        var done: u64 = 0
        for done < len {
            rem := len -% done
            step := if rem > 256 { u64(256) } else { rem }
            n := Cast[int](step)
            if !self.rt.memories[Cast[int](si)].region.CopyToSlice(src +% done, mut buf[0..n]) {
                return false
            }
            if !self.rt.memories[Cast[int](di)].region.CopyFromSlice(dst +% done, buf[0..n]) {
                return false
            }
            done = done +% step
        }
        return true
    }

    MemFill(mut self, inst_id: u32, mem_idx: u32, dst: u64, val: u8, len: u64): bool {
        mi := StoreMemAddr(&*self.rt, inst_id, mem_idx) else {
            return false
        }
        return self.rt.memories[Cast[int](mi)].region.Fill(dst, val, len)
    }

    MemInit(mut self, inst_id: u32, mem_idx: u32, data_idx: u32, dst: u64, src: u64, len: u64): bool {
        return StoreMemInit(self.modules, mut *self.rt, inst_id, mem_idx, data_idx, dst, src, len)
    }

    DataDrop(mut self, inst_id: u32, data_idx: u32) {
        if inst_id == 0 || Cast[int](inst_id) > self.rt.instances.Len() {
            return
        }
        inst := mut self.rt.instances[Cast[int](inst_id -% 1)]
        if Cast[int](data_idx) < inst.data_dropped.Len() {
            inst.data_dropped[Cast[int](data_idx)] = true
        }
    }

    TableSize(mut self, inst_id: u32, tbl_idx: u32): u32 {
        ti := StoreTableAddr(&*self.rt, inst_id, tbl_idx) else {
            return 0
        }
        return self.rt.tables[Cast[int](ti)].Size()
    }

    TableGet(mut self, inst_id: u32, tbl_idx: u32, idx: u32): ?WasmVal {
        ti := StoreTableAddr(&*self.rt, inst_id, tbl_idx) else {
            return none
        }
        return self.rt.tables[Cast[int](ti)].GetElem(idx)
    }

    TableSet(mut self, inst_id: u32, tbl_idx: u32, idx: u32, val: WasmVal): bool {
        ti := StoreTableAddr(&*self.rt, inst_id, tbl_idx) else {
            return false
        }
        return self.rt.tables[Cast[int](ti)].SetElem(idx, val)
    }

    TableGrow(mut self, inst_id: u32, tbl_idx: u32, delta: u32, init: WasmVal): i32 {
        ti := StoreTableAddr(&*self.rt, inst_id, tbl_idx) else {
            return -1
        }
        old := self.rt.tables[Cast[int](ti)].Grow(self.alloc, delta, init) else {
            return -1
        }
        return Trunc[i32](old)
    }

    TableFill(mut self, inst_id: u32, tbl_idx: u32, dst: u32, val: WasmVal, n: u32): bool {
        ti := StoreTableAddr(&*self.rt, inst_id, tbl_idx) else {
            return false
        }
        return self.rt.tables[Cast[int](ti)].Fill(dst, val, n)
    }

    TableCopy(mut self, inst_id: u32, dst_tbl: u32, src_tbl: u32, dst: u32, src: u32, n: u32): bool {
        di := StoreTableAddr(&*self.rt, inst_id, dst_tbl) else {
            return false
        }
        si := StoreTableAddr(&*self.rt, inst_id, src_tbl) else {
            return false
        }
        if di == si {
            return self.rt.tables[Cast[int](di)].CopyWithin(dst, src, n)
        }
        dsz := u64(self.rt.tables[Cast[int](di)].Size())
        ssz := u64(self.rt.tables[Cast[int](si)].Size())
        if u64(dst) > dsz || u64(n) > (dsz -% u64(dst)) || u64(src) > ssz || u64(n) > (ssz -% u64(src)) {
            return false
        }
        var i: u32 = 0
        for i < n {
            v := self.rt.tables[Cast[int](si)].elems[Cast[int](src +% i)]
            self.rt.tables[Cast[int](di)].elems[Cast[int](dst +% i)] = v
            i = i +% 1
        }
        return true
    }

    TableInit(mut self, inst_id: u32, tbl_idx: u32, elem_idx: u32, dst: u32, src: u32, n: u32): bool {
        return StoreTableInit(mut *self.rt, inst_id, tbl_idx, elem_idx, dst, src, n)
    }

    ElemDrop(mut self, inst_id: u32, elem_idx: u32) {
        if inst_id == 0 || Cast[int](inst_id) > self.rt.instances.Len() {
            return
        }
        inst := mut self.rt.instances[Cast[int](inst_id -% 1)]
        if Cast[int](elem_idx) < inst.elem_dropped.Len() {
            inst.elem_dropped[Cast[int](elem_idx)] = true
        }
    }

    GlobalGet(mut self, inst_id: u32, glob_idx: u32): WasmVal {
        if inst_id == 0 || Cast[int](inst_id) > self.rt.instances.Len() {
            return WasmVal.I32(0)
        }
        inst := &self.rt.instances[Cast[int](inst_id -% 1)]
        if Cast[int](glob_idx) >= inst.global_addrs.Len() {
            return WasmVal.I32(0)
        }
        addr := inst.global_addrs[Cast[int](glob_idx)]
        if addr == 0 || Cast[int](addr) > self.rt.globals.Len() {
            return WasmVal.I32(0)
        }
        return self.rt.globals[Cast[int](addr -% 1)].val
    }

    GlobalSet(mut self, inst_id: u32, glob_idx: u32, val: WasmVal) {
        if inst_id == 0 || Cast[int](inst_id) > self.rt.instances.Len() {
            return
        }
        inst := &self.rt.instances[Cast[int](inst_id -% 1)]
        if Cast[int](glob_idx) >= inst.global_addrs.Len() {
            return
        }
        addr := inst.global_addrs[Cast[int](glob_idx)]
        if addr == 0 || Cast[int](addr) > self.rt.globals.Len() {
            return
        }
        self.rt.globals[Cast[int](addr -% 1)].val = val
    }

    MakeFuncRef(mut self, inst_id: u32, func_idx: u32): WasmVal {
        if inst_id == 0 || Cast[int](inst_id) > self.rt.instances.Len() {
            return WasmVal.NullFuncRef()
        }
        inst := &self.rt.instances[Cast[int](inst_id -% 1)]
        if Cast[int](func_idx) >= inst.func_addrs.Len() {
            return WasmVal.NullFuncRef()
        }
        return WasmVal.FuncRef(u64(inst.func_addrs[Cast[int](func_idx)]))
    }

    ClassifyDirectCall(mut self, inst_id: u32, func_idx: u32): CallDispatch {
        if inst_id == 0 || Cast[int](inst_id) > self.rt.instances.Len() {
            return CallDispatch.Invalid
        }
        inst := &self.rt.instances[Cast[int](inst_id -% 1)]
        if Cast[int](func_idx) >= inst.func_addrs.Len() {
            return CallDispatch.Invalid
        }
        faddr := inst.func_addrs[Cast[int](func_idx)]
        if faddr == 0 || Cast[int](faddr) > self.rt.funcs.Len() {
            return CallDispatch.Invalid
        }
        wf := &self.rt.funcs[Cast[int](faddr -% 1)]
        return match wf.kind {
            .Defined(inst_id: callee_inst, mod_id: _, def_idx, type_idx) {
                if callee_inst == inst_id {
                    CallDispatch.SameInstance(def_idx: def_idx, type_idx: type_idx)
                } else {
                    CallDispatch.External(
                        ref_id: u64(faddr),
                        param_count: Trunc[u32](wf.sig.params.Len()),
                        result_count: Trunc[u32](wf.sig.results.Len()),
                    )
                }
            }
            .Host(cb: _, ctx: _) {
                CallDispatch.External(
                    ref_id: u64(faddr),
                    param_count: Trunc[u32](wf.sig.params.Len()),
                    result_count: Trunc[u32](wf.sig.results.Len()),
                )
            }
        }
    }

    ResolveIndirectCall(mut self, inst_id: u32, table_idx: u32, type_idx: u32, elem_idx: u32): WasmTrapError!CallDispatch {
        ti := StoreTableAddr(&*self.rt, inst_id, table_idx) else {
            fail WasmTrapError(trap: WasmTrap.OutOfBoundsTable)
        }
        elem := self.rt.tables[Cast[int](ti)].GetElem(elem_idx) else {
            fail WasmTrapError(trap: WasmTrap.OutOfBoundsTable)
        }
        faddr_u64 := elem.FuncRefAddr() else {
            fail WasmTrapError(trap: WasmTrap.IndirectCallNull)
        }
        faddr := Trunc[u32](faddr_u64)
        if faddr == 0 || Cast[int](faddr) > self.rt.funcs.Len() {
            fail WasmTrapError(trap: WasmTrap.IndirectCallNull)
        }
        inst := &self.rt.instances[Cast[int](inst_id -% 1)]
        m := &self.modules[Cast[int](inst.module_id -% 1)].module
        if Cast[int](type_idx) >= m.types.Len() {
            fail WasmTrapError(trap: WasmTrap.IndirectCallTypeMismatch)
        }
        wf := &self.rt.funcs[Cast[int](faddr -% 1)]
        if !FuncTypesEqual(&m.types[Cast[int](type_idx)], &wf.sig) {
            fail WasmTrapError(trap: WasmTrap.IndirectCallTypeMismatch)
        }
        return match wf.kind {
            .Defined(inst_id: callee_inst, mod_id: _, def_idx, type_idx: callee_ti) {
                if callee_inst == inst_id {
                    CallDispatch.SameInstance(def_idx: def_idx, type_idx: callee_ti)
                } else {
                    CallDispatch.External(
                        ref_id: u64(faddr),
                        param_count: Trunc[u32](wf.sig.params.Len()),
                        result_count: Trunc[u32](wf.sig.results.Len()),
                    )
                }
            }
            .Host(cb: _, ctx: _) {
                CallDispatch.External(
                    ref_id: u64(faddr),
                    param_count: Trunc[u32](wf.sig.params.Len()),
                    result_count: Trunc[u32](wf.sig.results.Len()),
                )
            }
        }
    }

    InvokeExternal(mut self, alloc: &Alloc, ref_id: u64, args: []WasmVal, results: mut []WasmVal, depth: u32): ?WasmTrap {
        faddr := Trunc[u32](ref_id)
        if faddr == 0 || Cast[int](faddr) > self.rt.funcs.Len() {
            return some(WasmTrap.IndirectCallNull)
        }
        kind := self.rt.funcs[Cast[int](faddr -% 1)].kind
        return match kind {
            .Host(cb, ctx) {
                cb(ctx, args, results)
            }
            .Defined(inst_id, mod_id, def_idx, type_idx) {
                if mod_id == 0 || Cast[int](mod_id) > self.modules.Len() {
                    return some(WasmTrap.IndirectCallNull)
                }
                mods := self.modules
                cm := &mods[Cast[int](mod_id -% 1)]
                var sub := StoreExecHost(modules: mods, rt: mut *self.rt, alloc: alloc)
                ExecDefinedFunc(alloc, mut sub, inst_id, &cm.module, cm.control_maps.Items(), def_idx, type_idx, args, results, depth)
            }
        }
    }

    PollInterrupt(mut self): bool {
        return false
    }
}
