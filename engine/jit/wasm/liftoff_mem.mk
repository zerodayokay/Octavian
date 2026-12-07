// Tier 1 `Glint-Wasm` linear memory loads/stores (zero-branch guard-page mode with `TrapSiteOffset`
// recording AND compact explicit-bounds mode), `memory.size`/`memory.grow`, bulk memory (`0xFC 8..11`),
// and table instructions (`table.get/set`, `0xFC 12..17`).

import masm_x64
import oct_front.wasm

// --- Unified Linear Memory Effective-Address & Bounds Emitter (Shared by Scalar & SIMD128!) ---
// Computes a `masm_x64.Mem` operand addressing `mem0_base + zext32(idx_reg) + u64(offset)`.
// - When `opts.guarded_mem0 == true`:
//   * Zero bounds-check branches!
//   * Zero-extends `idx_reg` (`mov r32, r32`).
//   * If `offset <= 0x7FFF_FFFF`: returns `[rbx + idx_reg + offset]` directly (single x86 instruction!).
//   * If `offset >= 0x8000_0000`: zero-extends `offset` into 64-bit `r11`, adds `idx_reg` (never wraps 32-bit,
//     always lands inside the 6 GiB uncommitted guard region!), and returns `[rbx + r11]`.
//   * Caller MUST call `self.RecordHardwareTrap(TrapOutOfBounds)` immediately before emitting the load/store!
// - When `opts.guarded_mem0 == false`:
//   * Computes 64-bit `r11 = zext32(idx_reg) + u64(offset)`, compares `r11 + access_bytes` against
//     `[r12 + OffVmMem0Size]`, jumps to `UseTrap(TrapOutOfBounds)` if `ja`, and returns `[rbx + r11]`.
Liftoff.EmitMemAddr(mut self, idx_reg: masm_x64.Gpr, offset: u32, access_bytes: u32): masm_x64.Mem {
    // Zero-extend 32-bit Wasm address to 64 bits (clears upper 32 bits cleanly).
    self.code.enc.MovRR(masm_x64.Width.W32, idx_reg, idx_reg)
    if self.opts.guarded_mem0 {
        if offset <= 0x7FFF_FFFF {
            off_i32 := Trunc[i32](offset)
            return MemIdx(RegMem0Base, idx_reg, masm_x64.Scale.S1, off_i32)
        }
        // Large unsigned offset (`>= 2 GiB`): zero-extend to 64 bits in `r11` so `idx + offset` is in `[2GiB..8GiB)`
        // and faults deterministically in the 6 GiB guard region (10 GiB total guard window).
        self.code.enc.MovImm64(RegScratch, Cast[i64](offset))
        self.code.enc.AluRR(masm_x64.AluOp.Add, masm_x64.Width.W64, RegScratch, idx_reg)
        return MemIdx(RegMem0Base, RegScratch, masm_x64.Scale.S1, OffZero)
    }
    // Explicit-bounds (Compact) mode: compute 64-bit `eff = zext32(idx) + u64(offset)` in `r11`,
    // check `eff + access_bytes <= mem0_size` using a second register (`eff_end` via `lea` or `add`/`sub`).
    self.code.enc.MovImm64(RegScratch, Cast[i64](offset))
    self.code.enc.AluRR(masm_x64.AluOp.Add, masm_x64.Width.W64, RegScratch, idx_reg)
    // Compute `end = eff + access_bytes` in `idx_reg` (idx_reg is exclusively owned or pinned scratch; save eff in r11!).
    // Note: since `eff <= 2^33 - 2` and `access_bytes <= 16`, `eff + access_bytes` NEVER overflows 64-bit u64!
    // Use `idx_reg` ONLY if caller passed a writable reg; to be 100% safe even if idx_reg is read-only, compute via
    // `add r11, access_bytes; cmp r11, [r12 + OffVmMem0Size]; ja trap_oob; sub r11, access_bytes`!
    ab_i32 := Trunc[i32](access_bytes)
    self.code.enc.AluRI(masm_x64.AluOp.Add, masm_x64.Width.W64, RegScratch, ab_i32)
    self.code.enc.AluRM(masm_x64.AluOp.Cmp, masm_x64.Width.W64, RegScratch, MemOff(RegVmCtx, OffVmMem0Size))
    self.code.enc.Jcc(masm_x64.Cond.A, self.UseTrap(TrapOutOfBounds))
    self.code.enc.AluRI(masm_x64.AluOp.Sub, masm_x64.Width.W64, RegScratch, ab_i32)
    return MemIdx(RegMem0Base, RegScratch, masm_x64.Scale.S1, OffZero)
}

// --- Scalar Linear Memory Loads & Stores (0x28..0x3E) ---

Liftoff.EmitScalarMemOp(mut self, r: mut wasm.BinaryReader, op: u8): WasmCompileError!void {
    _ = r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad memarg align") }
    offset := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad memarg offset") }

    if op <= wasm.OpI64Load32U {
        // Loads: pop address (`i32`), emit effective address, record hardware trap if guarded, load result.
        width := ScalarMemAccessBytes(op)
        idx := try self.PopToGprMut()
        mem_op := self.EmitMemAddr(idx, offset, width)
        if op == wasm.OpF32Load {
            dst := self.AllocXmm()
            if self.opts.guarded_mem0 {
                try self.RecordHardwareTrap(TrapOutOfBounds)
            }
            self.code.enc.SseLoad(masm_x64.VecMove.Movss, dst, mem_op)
            try self.PushXmm(wasm.ValType.F32, dst)
            return
        }
        if op == wasm.OpF64Load {
            dst := self.AllocXmm()
            if self.opts.guarded_mem0 {
                try self.RecordHardwareTrap(TrapOutOfBounds)
            }
            self.code.enc.SseLoad(masm_x64.VecMove.Movsd, dst, mem_op)
            try self.PushXmm(wasm.ValType.F64, dst)
            return
        }
        // Integer loads reuse `idx` as destination register cleanly!
        if self.opts.guarded_mem0 {
            try self.RecordHardwareTrap(TrapOutOfBounds)
        }
        res_vt := match op {
            wasm.OpI32Load {
                self.code.enc.MovRM(masm_x64.Width.W32, idx, mem_op)
                wasm.ValType.I32
            }
            wasm.OpI64Load {
                self.code.enc.MovRM(masm_x64.Width.W64, idx, mem_op)
                wasm.ValType.I64
            }
            wasm.OpI32Load8S {
                self.code.enc.MovsxRM(masm_x64.Width.W32, idx, masm_x64.Width.W8, mem_op)
                wasm.ValType.I32
            }
            wasm.OpI32Load8U {
                self.code.enc.MovzxRM(masm_x64.Width.W32, idx, masm_x64.Width.W8, mem_op)
                wasm.ValType.I32
            }
            wasm.OpI32Load16S {
                self.code.enc.MovsxRM(masm_x64.Width.W32, idx, masm_x64.Width.W16, mem_op)
                wasm.ValType.I32
            }
            wasm.OpI32Load16U {
                self.code.enc.MovzxRM(masm_x64.Width.W32, idx, masm_x64.Width.W16, mem_op)
                wasm.ValType.I32
            }
            wasm.OpI64Load8S {
                self.code.enc.MovsxRM(masm_x64.Width.W64, idx, masm_x64.Width.W8, mem_op)
                wasm.ValType.I64
            }
            wasm.OpI64Load8U {
                self.code.enc.MovzxRM(masm_x64.Width.W64, idx, masm_x64.Width.W8, mem_op)
                wasm.ValType.I64
            }
            wasm.OpI64Load16S {
                self.code.enc.MovsxRM(masm_x64.Width.W64, idx, masm_x64.Width.W16, mem_op)
                wasm.ValType.I64
            }
            wasm.OpI64Load16U {
                self.code.enc.MovzxRM(masm_x64.Width.W64, idx, masm_x64.Width.W16, mem_op)
                wasm.ValType.I64
            }
            wasm.OpI64Load32S {
                self.code.enc.MovsxdRM(idx, mem_op)
                wasm.ValType.I64
            }
            _ {
                // OpI64Load32U: 32-bit mov automatically zero-extends into 64-bit GPR!
                self.code.enc.MovRM(masm_x64.Width.W32, idx, mem_op)
                wasm.ValType.I64
            }
        }
        try self.PushGpr(res_vt, idx)
        return
    }

    // Stores (`0x36..0x3E`): pop value first, then address (`i32`).
    width := ScalarMemAccessBytes(op)
    if op == wasm.OpF32Store || op == wasm.OpF64Store {
        val := try self.PopToXmmRead()
        idx := try self.PopToGprMut()
        mem_op := self.EmitMemAddr(idx, offset, width)
        if self.opts.guarded_mem0 {
            try self.RecordHardwareTrap(TrapOutOfBounds)
        }
        mv := if op == wasm.OpF32Store { masm_x64.VecMove.Movss } else { masm_x64.VecMove.Movsd }
        self.code.enc.SseStore(mv, mem_op, val)
        return
    }
    val := try self.PopToGprRead()
    idx := try self.PopToGprMut()
    mem_op := self.EmitMemAddr(idx, offset, width)
    if self.opts.guarded_mem0 {
        try self.RecordHardwareTrap(TrapOutOfBounds)
    }
    store_w := match op {
        wasm.OpI32Store8 | wasm.OpI64Store8 { masm_x64.Width.W8 }
        wasm.OpI32Store16 | wasm.OpI64Store16 { masm_x64.Width.W16 }
        wasm.OpI32Store | wasm.OpI64Store32 { masm_x64.Width.W32 }
        _ { masm_x64.Width.W64 }
    }
    self.code.enc.MovMR(store_w, mem_op, val)
}

ScalarMemAccessBytes(op: u8): u32 {
    return match op {
        wasm.OpI32Load8S | wasm.OpI32Load8U | wasm.OpI64Load8S | wasm.OpI64Load8U | wasm.OpI32Store8 | wasm.OpI64Store8 { 1 }
        wasm.OpI32Load16S | wasm.OpI32Load16U | wasm.OpI64Load16S | wasm.OpI64Load16U | wasm.OpI32Store16 | wasm.OpI64Store16 { 2 }
        wasm.OpI32Load | wasm.OpF32Load | wasm.OpI64Load32S | wasm.OpI64Load32U | wasm.OpI32Store | wasm.OpF32Store | wasm.OpI64Store32 { 4 }
        _ { 8 }
    }
}

// --- `memory.size`, `memory.grow`, and Bulk Memory (`0xFC 8..11`) ---

Liftoff.EmitMemorySize(mut self, mem_idx: u32): WasmCompileError!void {
    _ = mem_idx
    // Inline fast path: `mem0_size >> 16` (64 KiB pages).
    dst := self.AllocGpr()
    self.code.enc.MovRM(masm_x64.Width.W64, dst, MemOff(RegVmCtx, OffVmMem0Size))
    self.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, dst, 16)
    try self.PushGpr(wasm.ValType.I32, dst)
}

Liftoff.EmitMemoryGrow(mut self, mem_idx: u32): WasmCompileError!void {
    delta := try self.PopToGprRead()
    off1 := OffFrameTempC + 8
    self.code.enc.MovRR(masm_x64.Width.W32, RegScratch, delta)
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off1), RegScratch)
    self.ClearPins()
    self.SpillAll()
    // Store `mem_idx` into TempC[0] (delta already saved in TempC[1]) and call `helpers.mem_grow(ctx, mem_idx, delta)`.
    self.code.enc.MovImm64(RegScratch, Cast[i64](mem_idx))
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, OffFrameTempC), RegScratch)
    self.EmitHelperCallFromTempC(OffHelperMemGrow, 2, true)
    // ALWAYS reload `rbx = [r12 + OffVmMem0Base]` after `memory.grow`!
    self.code.enc.MovRM(masm_x64.Width.W64, RegMem0Base, MemOff(RegVmCtx, OffVmMem0Base))
    try self.PushGpr(wasm.ValType.I32, masm_x64.Gpr.Rax)
}

Liftoff.EmitMemoryInit(mut self, r: mut wasm.BinaryReader): WasmCompileError!void {
    data_idx := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad memory.init data idx") }
    mem_idx := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad memory.init mem idx") }
    // Pop `(len, src, dst)` in reverse push order.
    len_r := try self.PopToGprRead()
    src_r := try self.PopToGprRead()
    dst_r := try self.PopToGprRead()
    off2 := OffFrameTempC + 16
    off3 := OffFrameTempC + 24
    off4 := OffFrameTempC + 32
    self.code.enc.MovRR(masm_x64.Width.W32, RegScratch, dst_r)
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off2), RegScratch)
    self.code.enc.MovRR(masm_x64.Width.W32, RegScratch, src_r)
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off3), RegScratch)
    self.code.enc.MovRR(masm_x64.Width.W32, RegScratch, len_r)
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off4), RegScratch)
    self.ClearPins()
    self.SpillAll()
    self.code.enc.MovImm64(RegScratch, i64(mem_idx))
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, OffFrameTempC), RegScratch)
    off1 := OffFrameTempC + 8
    self.code.enc.MovImm64(RegScratch, i64(data_idx))
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off1), RegScratch)
    self.EmitHelperCallFromTempC(OffHelperMemInit, 5, true)
}

Liftoff.EmitDataDrop(mut self, r: mut wasm.BinaryReader): WasmCompileError!void {
    data_idx := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad data.drop idx") }
    self.SpillAll()
    self.EmitHelperCall2Imm(OffHelperDataDrop, i64(data_idx))
}

Liftoff.EmitMemoryCopy(mut self, r: mut wasm.BinaryReader): WasmCompileError!void {
    dst_mem := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad memory.copy dst mem") }
    src_mem := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad memory.copy src mem") }
    len_r := try self.PopToGprRead()
    src_r := try self.PopToGprRead()
    dst_r := try self.PopToGprRead()
    off2 := OffFrameTempC + 16
    off3 := OffFrameTempC + 24
    off4 := OffFrameTempC + 32
    self.code.enc.MovRR(masm_x64.Width.W32, RegScratch, dst_r)
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off2), RegScratch)
    self.code.enc.MovRR(masm_x64.Width.W32, RegScratch, src_r)
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off3), RegScratch)
    self.code.enc.MovRR(masm_x64.Width.W32, RegScratch, len_r)
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off4), RegScratch)
    self.ClearPins()
    self.SpillAll()
    self.code.enc.MovImm64(RegScratch, i64(dst_mem))
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, OffFrameTempC), RegScratch)
    off1 := OffFrameTempC + 8
    self.code.enc.MovImm64(RegScratch, i64(src_mem))
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off1), RegScratch)
    self.EmitHelperCallFromTempC(OffHelperMemCopy, 5, true)
}

Liftoff.EmitMemoryFill(mut self, r: mut wasm.BinaryReader): WasmCompileError!void {
    mem_idx := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad memory.fill mem idx") }
    len_r := try self.PopToGprRead()
    val_r := try self.PopToGprRead()
    dst_r := try self.PopToGprRead()
    off1 := OffFrameTempC + 8
    off2 := OffFrameTempC + 16
    off3 := OffFrameTempC + 24
    self.code.enc.MovRR(masm_x64.Width.W32, RegScratch, dst_r)
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off1), RegScratch)
    self.code.enc.MovRR(masm_x64.Width.W32, RegScratch, val_r)
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off2), RegScratch)
    self.code.enc.MovRR(masm_x64.Width.W32, RegScratch, len_r)
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off3), RegScratch)
    self.ClearPins()
    self.SpillAll()
    self.code.enc.MovImm64(RegScratch, i64(mem_idx))
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, OffFrameTempC), RegScratch)
    self.EmitHelperCallFromTempC(OffHelperMemFill, 4, true)
}

// --- Table Instructions (`table.get/set`, `0xFC 12..17`) ---

Liftoff.EmitTableGet(mut self, table_idx: u32): WasmCompileError!void {
    tt := self.m.TableTypeOf(table_idx) else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "table.get index out of bounds") }
    idx_r := try self.PopToGprRead()
    off1 := OffFrameTempC + 8
    self.code.enc.MovRR(masm_x64.Width.W32, RegScratch, idx_r)
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off1), RegScratch)
    self.ClearPins()
    self.SpillAll()
    self.code.enc.MovImm64(RegScratch, i64(table_idx))
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, OffFrameTempC), RegScratch)
    self.EmitHelperCallFromTempC(OffHelperTableGet, 2, true)
    try self.PushGpr(tt.elem_type.ToValType(), masm_x64.Gpr.Rax)
}

Liftoff.EmitTableSet(mut self, table_idx: u32): WasmCompileError!void {
    val_r := try self.PopToGprRead()
    idx_r := try self.PopToGprRead()
    off1 := OffFrameTempC + 8
    off2 := OffFrameTempC + 16
    self.code.enc.MovRR(masm_x64.Width.W32, RegScratch, idx_r)
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off1), RegScratch)
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off2), val_r)
    self.ClearPins()
    self.SpillAll()
    self.code.enc.MovImm64(RegScratch, i64(table_idx))
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, OffFrameTempC), RegScratch)
    self.EmitHelperCallFromTempC(OffHelperTableSet, 3, true)
}

Liftoff.EmitTableInit(mut self, r: mut wasm.BinaryReader): WasmCompileError!void {
    elem_idx := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad table.init elem idx") }
    table_idx := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad table.init table idx") }
    len_r := try self.PopToGprRead()
    src_r := try self.PopToGprRead()
    dst_r := try self.PopToGprRead()
    off2 := OffFrameTempC + 16
    off3 := OffFrameTempC + 24
    off4 := OffFrameTempC + 32
    self.code.enc.MovRR(masm_x64.Width.W32, RegScratch, dst_r)
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off2), RegScratch)
    self.code.enc.MovRR(masm_x64.Width.W32, RegScratch, src_r)
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off3), RegScratch)
    self.code.enc.MovRR(masm_x64.Width.W32, RegScratch, len_r)
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off4), RegScratch)
    self.ClearPins()
    self.SpillAll()
    self.code.enc.MovImm64(RegScratch, i64(table_idx))
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, OffFrameTempC), RegScratch)
    off1 := OffFrameTempC + 8
    self.code.enc.MovImm64(RegScratch, i64(elem_idx))
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off1), RegScratch)
    self.EmitHelperCallFromTempC(OffHelperTableInit, 5, true)
}

Liftoff.EmitElemDrop(mut self, r: mut wasm.BinaryReader): WasmCompileError!void {
    elem_idx := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad elem.drop idx") }
    self.SpillAll()
    self.EmitHelperCall2Imm(OffHelperElemDrop, i64(elem_idx))
}

Liftoff.EmitTableCopy(mut self, r: mut wasm.BinaryReader): WasmCompileError!void {
    dst_table := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad table.copy dst table") }
    src_table := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad table.copy src table") }
    len_r := try self.PopToGprRead()
    src_r := try self.PopToGprRead()
    dst_r := try self.PopToGprRead()
    off2 := OffFrameTempC + 16
    off3 := OffFrameTempC + 24
    off4 := OffFrameTempC + 32
    self.code.enc.MovRR(masm_x64.Width.W32, RegScratch, dst_r)
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off2), RegScratch)
    self.code.enc.MovRR(masm_x64.Width.W32, RegScratch, src_r)
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off3), RegScratch)
    self.code.enc.MovRR(masm_x64.Width.W32, RegScratch, len_r)
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off4), RegScratch)
    self.ClearPins()
    self.SpillAll()
    self.code.enc.MovImm64(RegScratch, i64(dst_table))
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, OffFrameTempC), RegScratch)
    off1 := OffFrameTempC + 8
    self.code.enc.MovImm64(RegScratch, i64(src_table))
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off1), RegScratch)
    self.EmitHelperCallFromTempC(OffHelperTableCopy, 5, true)
}

Liftoff.EmitTableGrow(mut self, r: mut wasm.BinaryReader): WasmCompileError!void {
    table_idx := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad table.grow idx") }
    delta_r := try self.PopToGprRead()
    init_r := try self.PopToGprRead()
    off1 := OffFrameTempC + 8
    off2 := OffFrameTempC + 16
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off1), init_r)
    self.code.enc.MovRR(masm_x64.Width.W32, RegScratch, delta_r)
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off2), RegScratch)
    self.ClearPins()
    self.SpillAll()
    self.code.enc.MovImm64(RegScratch, i64(table_idx))
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, OffFrameTempC), RegScratch)
    self.EmitHelperCallFromTempC(OffHelperTableGrow, 3, true)
    try self.PushGpr(wasm.ValType.I32, masm_x64.Gpr.Rax)
}

Liftoff.EmitTableSize(mut self, r: mut wasm.BinaryReader): WasmCompileError!void {
    table_idx := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad table.size idx") }
    self.SpillAll()
    self.EmitHelperCall2Imm(OffHelperTableSize, i64(table_idx))
    try self.PushGpr(wasm.ValType.I32, masm_x64.Gpr.Rax)
}

Liftoff.EmitTableFill(mut self, r: mut wasm.BinaryReader): WasmCompileError!void {
    table_idx := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad table.fill idx") }
    len_r := try self.PopToGprRead()
    val_r := try self.PopToGprRead()
    dst_r := try self.PopToGprRead()
    off1 := OffFrameTempC + 8
    off2 := OffFrameTempC + 16
    off3 := OffFrameTempC + 24
    self.code.enc.MovRR(masm_x64.Width.W32, RegScratch, dst_r)
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off1), RegScratch)
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off2), val_r)
    self.code.enc.MovRR(masm_x64.Width.W32, RegScratch, len_r)
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off3), RegScratch)
    self.ClearPins()
    self.SpillAll()
    self.code.enc.MovImm64(RegScratch, i64(table_idx))
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, OffFrameTempC), RegScratch)
    self.EmitHelperCallFromTempC(OffHelperTableFill, 4, true)
}
