// WebAssembly Core 2.0 scalar memory (`0x28..0x40`) and `0xFC` prefixed (saturating trunc, bulk memory, bulk table) execution.
// 100% pure safe Mk; uses 64-bit effective address addition (`u64(base) + u64(offset)`) so 32-bit wrap never aliases low memory.

import front_wasm = oct_front.wasm

/// Decodes a WebAssembly `memarg` immediate (`align`, optional multi-memory `mem_idx`, `offset`).
ReadMemArg(r: mut front_wasm.BinaryReader): (mem_idx: u32, offset: u32) {
    align := r.ReadU32() else { 0 }
    var mem_idx: u32 = 0
    if (align & 0x40) != 0 {
        mem_idx = r.ReadU32() else { 0 }
    }
    offset := r.ReadU32() else { 0 }
    return (mem_idx: mem_idx, offset: offset)
}

/// Computes the 64-bit effective byte address `u64(base) + u64(offset)` (never wraps at 2^32).
EffAddr(base: u32, offset: u32): u64 {
    return u64(base) +% u64(offset)
}

/// Executes scalar memory load/store/size/grow instructions (`0x28..0x40`) against `host`.
ExecMemOp[H: WasmHost](
    alloc: &Alloc,
    host: mut H,
    inst_id: u32,
    op: u8,
    r: mut front_wasm.BinaryReader,
    stk: mut HeapList[WasmVal],
): ?WasmTrap {
    if op == front_wasm.OpMemorySize {
        mem_idx := r.ReadU32() else { 0 }
        pages := host.MemSize(inst_id, mem_idx)
        return PushVal(alloc, stk, WasmVal.U32(pages))
    }
    if op == front_wasm.OpMemoryGrow {
        mem_idx := r.ReadU32() else { 0 }
        delta := PopVal(stk).AsU32()
        old := host.MemGrow(inst_id, mem_idx, delta)
        return PushVal(alloc, stk, WasmVal.I32(old))
    }

    ma := ReadMemArg(r)

    // --- Loads (0x28..0x35) ---
    if op <= front_wasm.OpI64Load32U {
        base := PopVal(stk).AsU32()
        addr := EffAddr(base, ma.offset)
        match op {
            front_wasm.OpI32Load {
                v := host.MemLoadU32(inst_id, ma.mem_idx, addr) else { return some(WasmTrap.OutOfBoundsMemory) }
                return PushVal(alloc, stk, WasmVal.U32(v))
            }
            front_wasm.OpI64Load {
                v := host.MemLoadU64(inst_id, ma.mem_idx, addr) else { return some(WasmTrap.OutOfBoundsMemory) }
                return PushVal(alloc, stk, WasmVal.U64(v))
            }
            front_wasm.OpF32Load {
                v := host.MemLoadU32(inst_id, ma.mem_idx, addr) else { return some(WasmTrap.OutOfBoundsMemory) }
                return PushVal(alloc, stk, WasmVal.F32Bits(v))
            }
            front_wasm.OpF64Load {
                v := host.MemLoadU64(inst_id, ma.mem_idx, addr) else { return some(WasmTrap.OutOfBoundsMemory) }
                return PushVal(alloc, stk, WasmVal.F64Bits(v))
            }
            front_wasm.OpI32Load8S {
                v := host.MemLoadU8(inst_id, ma.mem_idx, addr) else { return some(WasmTrap.OutOfBoundsMemory) }
                return PushVal(alloc, stk, WasmVal.I32(i32(Trunc[i8](v))))
            }
            front_wasm.OpI32Load8U {
                v := host.MemLoadU8(inst_id, ma.mem_idx, addr) else { return some(WasmTrap.OutOfBoundsMemory) }
                return PushVal(alloc, stk, WasmVal.U32(u32(v)))
            }
            front_wasm.OpI32Load16S {
                v := host.MemLoadU16(inst_id, ma.mem_idx, addr) else { return some(WasmTrap.OutOfBoundsMemory) }
                return PushVal(alloc, stk, WasmVal.I32(i32(Trunc[i16](v))))
            }
            front_wasm.OpI32Load16U {
                v := host.MemLoadU16(inst_id, ma.mem_idx, addr) else { return some(WasmTrap.OutOfBoundsMemory) }
                return PushVal(alloc, stk, WasmVal.U32(u32(v)))
            }
            front_wasm.OpI64Load8S {
                v := host.MemLoadU8(inst_id, ma.mem_idx, addr) else { return some(WasmTrap.OutOfBoundsMemory) }
                return PushVal(alloc, stk, WasmVal.I64(i64(Trunc[i8](v))))
            }
            front_wasm.OpI64Load8U {
                v := host.MemLoadU8(inst_id, ma.mem_idx, addr) else { return some(WasmTrap.OutOfBoundsMemory) }
                return PushVal(alloc, stk, WasmVal.U64(u64(v)))
            }
            front_wasm.OpI64Load16S {
                v := host.MemLoadU16(inst_id, ma.mem_idx, addr) else { return some(WasmTrap.OutOfBoundsMemory) }
                return PushVal(alloc, stk, WasmVal.I64(i64(Trunc[i16](v))))
            }
            front_wasm.OpI64Load16U {
                v := host.MemLoadU16(inst_id, ma.mem_idx, addr) else { return some(WasmTrap.OutOfBoundsMemory) }
                return PushVal(alloc, stk, WasmVal.U64(u64(v)))
            }
            front_wasm.OpI64Load32S {
                v := host.MemLoadU32(inst_id, ma.mem_idx, addr) else { return some(WasmTrap.OutOfBoundsMemory) }
                return PushVal(alloc, stk, WasmVal.I64(i64(Trunc[i32](v))))
            }
            _ {
                v := host.MemLoadU32(inst_id, ma.mem_idx, addr) else { return some(WasmTrap.OutOfBoundsMemory) }
                return PushVal(alloc, stk, WasmVal.U64(u64(v)))
            }
        }
    }

    // --- Stores (0x36..0x3E) ---
    val := PopVal(stk)
    base := PopVal(stk).AsU32()
    addr := EffAddr(base, ma.offset)
    ok := match op {
        front_wasm.OpI32Store { host.MemStoreU32(inst_id, ma.mem_idx, addr, val.AsU32()) }
        front_wasm.OpI64Store { host.MemStoreU64(inst_id, ma.mem_idx, addr, val.AsU64()) }
        front_wasm.OpF32Store { host.MemStoreU32(inst_id, ma.mem_idx, addr, val.AsF32Bits()) }
        front_wasm.OpF64Store { host.MemStoreU64(inst_id, ma.mem_idx, addr, val.AsF64Bits()) }
        front_wasm.OpI32Store8 { host.MemStoreU8(inst_id, ma.mem_idx, addr, Trunc[u8](val.AsU32())) }
        front_wasm.OpI32Store16 { host.MemStoreU16(inst_id, ma.mem_idx, addr, Trunc[u16](val.AsU32())) }
        front_wasm.OpI64Store8 { host.MemStoreU8(inst_id, ma.mem_idx, addr, Trunc[u8](val.AsU64())) }
        front_wasm.OpI64Store16 { host.MemStoreU16(inst_id, ma.mem_idx, addr, Trunc[u16](val.AsU64())) }
        front_wasm.OpI64Store32 { host.MemStoreU32(inst_id, ma.mem_idx, addr, Trunc[u32](val.AsU64())) }
        _ { false }
    }
    if !ok {
        return some(WasmTrap.OutOfBoundsMemory)
    }
    return none
}

/// Executes all `0xFC` prefixed instructions (`0..17`: saturating truncations, bulk memory, and bulk table operations).
ExecFcOp[H: WasmHost](
    alloc: &Alloc,
    host: mut H,
    inst_id: u32,
    r: mut front_wasm.BinaryReader,
    stk: mut HeapList[WasmVal],
): ?WasmTrap {
    sub := r.ReadU32() else {
        return some(WasmTrap.Unreachable)
    }
    match sub {
        front_wasm.FcI32TruncSatF32S {
            x := PopVal(stk).AsF32()
            return PushVal(alloc, stk, WasmVal.I32(TruncSatF32ToI32S(x)))
        }
        front_wasm.FcI32TruncSatF32U {
            x := PopVal(stk).AsF32()
            return PushVal(alloc, stk, WasmVal.U32(TruncSatF32ToI32U(x)))
        }
        front_wasm.FcI32TruncSatF64S {
            x := PopVal(stk).AsF64()
            return PushVal(alloc, stk, WasmVal.I32(TruncSatF64ToI32S(x)))
        }
        front_wasm.FcI32TruncSatF64U {
            x := PopVal(stk).AsF64()
            return PushVal(alloc, stk, WasmVal.U32(TruncSatF64ToI32U(x)))
        }
        front_wasm.FcI64TruncSatF32S {
            x := PopVal(stk).AsF32()
            return PushVal(alloc, stk, WasmVal.I64(TruncSatF32ToI64S(x)))
        }
        front_wasm.FcI64TruncSatF32U {
            x := PopVal(stk).AsF32()
            return PushVal(alloc, stk, WasmVal.U64(TruncSatF32ToI64U(x)))
        }
        front_wasm.FcI64TruncSatF64S {
            x := PopVal(stk).AsF64()
            return PushVal(alloc, stk, WasmVal.I64(TruncSatF64ToI64S(x)))
        }
        front_wasm.FcI64TruncSatF64U {
            x := PopVal(stk).AsF64()
            return PushVal(alloc, stk, WasmVal.U64(TruncSatF64ToI64U(x)))
        }
        front_wasm.FcMemoryInit {
            data_idx := r.ReadU32() else { 0 }
            mem_idx := r.ReadU32() else { 0 }
            n := u64(PopVal(stk).AsU32())
            src := u64(PopVal(stk).AsU32())
            dst := u64(PopVal(stk).AsU32())
            if !host.MemInit(inst_id, mem_idx, data_idx, dst, src, n) {
                return some(WasmTrap.OutOfBoundsMemory)
            }
            return none
        }
        front_wasm.FcDataDrop {
            data_idx := r.ReadU32() else { 0 }
            host.DataDrop(inst_id, data_idx)
            return none
        }
        front_wasm.FcMemoryCopy {
            dst_mem := r.ReadU32() else { 0 }
            src_mem := r.ReadU32() else { 0 }
            n := u64(PopVal(stk).AsU32())
            src := u64(PopVal(stk).AsU32())
            dst := u64(PopVal(stk).AsU32())
            if !host.MemCopy(inst_id, dst_mem, src_mem, dst, src, n) {
                return some(WasmTrap.OutOfBoundsMemory)
            }
            return none
        }
        front_wasm.FcMemoryFill {
            mem_idx := r.ReadU32() else { 0 }
            n := u64(PopVal(stk).AsU32())
            val := Trunc[u8](PopVal(stk).AsU32())
            dst := u64(PopVal(stk).AsU32())
            if !host.MemFill(inst_id, mem_idx, dst, val, n) {
                return some(WasmTrap.OutOfBoundsMemory)
            }
            return none
        }
        front_wasm.FcTableInit {
            elem_idx := r.ReadU32() else { 0 }
            tbl_idx := r.ReadU32() else { 0 }
            n := PopVal(stk).AsU32()
            src := PopVal(stk).AsU32()
            dst := PopVal(stk).AsU32()
            if !host.TableInit(inst_id, tbl_idx, elem_idx, dst, src, n) {
                return some(WasmTrap.OutOfBoundsTable)
            }
            return none
        }
        front_wasm.FcElemDrop {
            elem_idx := r.ReadU32() else { 0 }
            host.ElemDrop(inst_id, elem_idx)
            return none
        }
        front_wasm.FcTableCopy {
            dst_tbl := r.ReadU32() else { 0 }
            src_tbl := r.ReadU32() else { 0 }
            n := PopVal(stk).AsU32()
            src := PopVal(stk).AsU32()
            dst := PopVal(stk).AsU32()
            if !host.TableCopy(inst_id, dst_tbl, src_tbl, dst, src, n) {
                return some(WasmTrap.OutOfBoundsTable)
            }
            return none
        }
        front_wasm.FcTableGrow {
            tbl_idx := r.ReadU32() else { 0 }
            delta := PopVal(stk).AsU32()
            init_val := PopVal(stk)
            old := host.TableGrow(inst_id, tbl_idx, delta, init_val)
            return PushVal(alloc, stk, WasmVal.I32(old))
        }
        front_wasm.FcTableSize {
            tbl_idx := r.ReadU32() else { 0 }
            sz := host.TableSize(inst_id, tbl_idx)
            return PushVal(alloc, stk, WasmVal.U32(sz))
        }
        front_wasm.FcTableFill {
            tbl_idx := r.ReadU32() else { 0 }
            n := PopVal(stk).AsU32()
            val := PopVal(stk)
            dst := PopVal(stk).AsU32()
            if !host.TableFill(inst_id, tbl_idx, dst, val, n) {
                return some(WasmTrap.OutOfBoundsTable)
            }
            return none
        }
        _ {
            return some(WasmTrap.Unreachable)
        }
    }
}
