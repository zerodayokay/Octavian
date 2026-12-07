// Tier 2 `Helios-Wasm O2` linear-memory, `BoundsCheck`, scalar loads/stores,
// scaled `LoadIndexed`/`StoreIndexed`, bulk memory, tables, globals, and `ref.func` lowering.
// 100% pure safe Mk (zero unsafe).

import masm_x64
import oct_front.wasm
import wasm_ir

// --- Linear Memory Base, Size & Explicit `BoundsCheck` ---

O2.EmitLoadMemBase(mut self, id: wasm_ir.InstId): WasmCompileError!void {
    inst := &self.f.insts[Cast[int](id)]
    if inst.imm != 0 {
        fail WasmCompileError(kind: WasmCompileErrorKind.Unsupported, message: "multi-memory (mem_idx > 0) not yet supported in Helios-Wasm O2")
    }
    loc := self.ValLoc(inst.result)
    if loc.kind == O2LocKind.None || loc.kind == O2LocKind.PinnedMem0Base {
        // Zero instructions emitted when pinned directly to `rbx`!
        return
    }
    // Value crossed a call or was allocated a GPR/spill: load `[r12 + OffVmMem0Base]` cleanly.
    dst := self.DstGprOr(inst.result, RegScratch)
    self.code.enc.MovRM(masm_x64.Width.W64, dst, MemOff(RegVmCtx, OffVmMem0Base))
    self.StoreGpr(inst.result, masm_x64.Width.W64, dst)
}

O2.EmitLoadMemSize(mut self, id: wasm_ir.InstId): WasmCompileError!void {
    inst := &self.f.insts[Cast[int](id)]
    if inst.imm != 0 {
        fail WasmCompileError(kind: WasmCompileErrorKind.Unsupported, message: "multi-memory (mem_idx > 0) not yet supported in Helios-Wasm O2")
    }
    if self.ValLoc(inst.result).kind == O2LocKind.None {
        return
    }
    dst := self.DstGprOr(inst.result, RegScratch)
    self.code.enc.MovRM(masm_x64.Width.W64, dst, MemOff(RegVmCtx, OffVmMem0Size))
    self.StoreGpr(inst.result, masm_x64.Width.W64, dst)
}

O2.EmitBoundsCheck(mut self, id: wasm_ir.InstId): WasmCompileError!void {
    inst := &self.f.insts[Cast[int](id)]
    if (inst.flags & wasm_ir.InstFlagNoBoundsCheck) != 0 {
        // Proven safe by BCE: emit zero instructions!
        return
    }
    if inst.imm2 != 0 {
        fail WasmCompileError(kind: WasmCompileErrorKind.Unsupported, message: "multi-memory BoundsCheck not yet supported")
    }
    args := self.f.InstArgs(id)
    if args.Len() != 2 {
        fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "BoundsCheck expects 2 args")
    }
    idx_v := args[0]
    size_v := args[1]
    end_off := inst.imm

    // Compute 64-bit `end_addr = zext32(idx) + end_off` (no 64-bit overflow since `idx <= 2^32-1` and `end_off <= 2^32+16`).
    var cmp_reg := RegScratch
    iloc := self.ValLoc(idx_v)
    idx_is_zext := iloc.kind == O2LocKind.Gpr &&
        Cast[int](idx_v) < self.ra.val_is_zext32.Len() && self.ra.val_is_zext32[Cast[int](idx_v)]
    if idx_is_zext && end_off == 0 {
        cmp_reg = iloc.gpr
    } else if idx_is_zext && end_off <= 0x7FFF_FFFF {
        self.code.enc.Lea(masm_x64.Width.W64, RegScratch, MemOff(iloc.gpr, Trunc[i32](end_off)))
    } else {
        self.LoadI32ZeroExt(RegScratch, idx_v)
        if end_off > 0 {
            if end_off <= 0x7FFF_FFFF {
                self.code.enc.AluRI(masm_x64.AluOp.Add, masm_x64.Width.W64, RegScratch, Trunc[i32](end_off))
            } else {
                // Large unsigned offset (`>= 2 GiB`): compute via `[rbp + OffO2ScratchE]` without clobbering any GPR!
                self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, OffO2ScratchE), RegScratch)
                self.code.enc.MovImm64(RegScratch, Trunc[i64](end_off))
                self.code.enc.AluRM(masm_x64.AluOp.Add, masm_x64.Width.W64, RegScratch, MemOff(RegFp, OffO2ScratchE))
            }
        }
    }
    sloc := self.ValLoc(size_v)
    match sloc.kind {
        .Gpr { self.code.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, cmp_reg, sloc.gpr) }
        .Spill8 { self.code.enc.AluRM(masm_x64.AluOp.Cmp, masm_x64.Width.W64, cmp_reg, MemOff(RegFp, sloc.rbp_off)) }
        _ { self.code.enc.AluRM(masm_x64.AluOp.Cmp, masm_x64.Width.W64, cmp_reg, MemOff(RegVmCtx, OffVmMem0Size)) }
    }
    self.code.enc.Jcc(masm_x64.Cond.A, self.UseTrap(TrapOutOfBounds))
}

// Picks a temporary GPR disjoint from both `m.base` and `m.index` (never `RegScratch`).
PickTempGprDisjointFromMem(m: masm_x64.Mem): masm_x64.Gpr {
    cands: [3]masm_x64.Gpr = [masm_x64.Gpr.Rax, masm_x64.Gpr.Rdx, masm_x64.Gpr.Rcx]
    for c in cands {
        var used := false
        if mb := m.base {
            if mb == c {
                used = true
            }
        }
        if mi := m.index {
            if mi == c {
                used = true
            }
        }
        if !used {
            return c
        }
    }
    return masm_x64.Gpr.Rax
}

// --- Unified Effective-Address Builder for Scalar, Indexed & SIMD128 Linear Memory Ops ---
// Returns a `masm_x64.Mem` addressing `base_val + zext32(idx_val) * (1 << scale_log2) + u64(offset)`.
// Fast paths (ZERO extra instructions):
//   1. Constant `idx_val` + GPR/Pinned `base_val` with `total_off <= 2 GiB - 1` -> `[base + total_off]`.
//   2. GPR `idx_val` proven zero-extended (`val_is_zext32[idx_val]`) + GPR/Pinned `base_val` + `offset <= 2 GiB - 1`
//      -> `[base + idx*scale + offset]` directly without `mov r11d, idx`!
O2.EmitEffectiveAddr(
    mut self,
    base_val: wasm_ir.ValId,
    idx_val: wasm_ir.ValId,
    scale_log2: u32,
    offset: u64,
): masm_x64.Mem {
    scale := match scale_log2 {
        1 { masm_x64.Scale.S2 }
        2 { masm_x64.Scale.S4 }
        3 { masm_x64.Scale.S8 }
        _ { masm_x64.Scale.S1 }
    }
    bloc := self.ValLoc(base_val)
    var base_gpr: ?masm_x64.Gpr = match bloc.kind {
        .PinnedMem0Base { some(RegMem0Base) }
        .Gpr { some(bloc.gpr) }
        _ { none }
    }
    if bg := base_gpr {
        if c := self.TryConstI32(idx_val) {
            total_off := (u64(c) << scale_log2) + offset
            if total_off <= 0x7FFF_FFFF {
                return MemOff(bg, Trunc[i32](total_off))
            }
        }
        iloc := self.ValLoc(idx_val)
        if iloc.kind == O2LocKind.Gpr && iloc.gpr != masm_x64.Gpr.Rsp && iloc.gpr != RegFp &&
            Cast[int](idx_val) < self.ra.val_is_zext32.Len() && self.ra.val_is_zext32[Cast[int](idx_val)] &&
            offset <= 0x7FFF_FFFF {
            return MemIdx(bg, iloc.gpr, scale, Trunc[i32](offset))
        }
    }
    self.LoadI32ZeroExt(RegScratch, idx_val)
    if bg := base_gpr {
        if offset <= 0x7FFF_FFFF {
            return MemIdx(bg, RegScratch, scale, Trunc[i32](offset))
        }
        // Large offset (`>= 2 GiB`): scale `r11` in place, add `offset` via `OffO2ScratchE`, address `[bg + r11]`.
        if scale_log2 > 0 {
            self.code.enc.ShiftRI(masm_x64.ShiftOp.Shl, masm_x64.Width.W64, RegScratch, Trunc[u8](scale_log2))
        }
        self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, OffO2ScratchE), RegScratch)
        self.code.enc.MovImm64(RegScratch, Trunc[i64](offset))
        self.code.enc.AluRM(masm_x64.AluOp.Add, masm_x64.Width.W64, RegScratch, MemOff(RegFp, OffO2ScratchE))
        return MemIdx(bg, RegScratch, masm_x64.Scale.S1, OffZero)
    }
    // Spilled `base_val`: fold `scale` and `base` into `r11`.
    if scale_log2 > 0 {
        self.code.enc.ShiftRI(masm_x64.ShiftOp.Shl, masm_x64.Width.W64, RegScratch, Trunc[u8](scale_log2))
    }
    if bloc.kind == O2LocKind.Spill8 {
        self.code.enc.AluRM(masm_x64.AluOp.Add, masm_x64.Width.W64, RegScratch, MemOff(RegFp, bloc.rbp_off))
    } else {
        self.code.enc.AluRM(masm_x64.AluOp.Add, masm_x64.Width.W64, RegScratch, MemOff(RegVmCtx, OffVmMem0Base))
    }
    if offset <= 0x7FFF_FFFF {
        return MemOff(RegScratch, Trunc[i32](offset))
    }
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, OffO2ScratchE), RegScratch)
    self.code.enc.MovImm64(RegScratch, Trunc[i64](offset))
    self.code.enc.AluRM(masm_x64.AluOp.Add, masm_x64.Width.W64, RegScratch, MemOff(RegFp, OffO2ScratchE))
    return masm_x64.Mem.At(RegScratch)
}

// --- Scalar Loads & `LoadIndexed` ---

O2.EmitScalarLoad(mut self, id: wasm_ir.InstId): WasmCompileError!void {
    inst := &self.f.insts[Cast[int](id)]
    if wasm_ir.UnpackMemIdx(inst.imm2) != 0 {
        fail WasmCompileError(kind: WasmCompileErrorKind.Unsupported, message: "multi-memory load not yet supported")
    }
    args := self.f.InstArgs(id)
    mem_op := self.EmitEffectiveAddr(args[0], args[1], 0, inst.imm)
    kind := wasm_ir.ScalarLoadToIndexedKind(inst.op) else {
        fail WasmCompileError(kind: WasmCompileErrorKind.Internal, message: "unexpected scalar load op")
    }
    try self.EmitLoadByKind(inst.result, kind, mem_op, (inst.flags & wasm_ir.InstFlagGuardedMem) != 0)
}

O2.EmitLoadIndexed(mut self, id: wasm_ir.InstId): WasmCompileError!void {
    inst := &self.f.insts[Cast[int](id)]
    if wasm_ir.UnpackMemIdx(inst.imm2) != 0 {
        fail WasmCompileError(kind: WasmCompileErrorKind.Unsupported, message: "multi-memory LoadIndexed not yet supported")
    }
    args := self.f.InstArgs(id)
    scale_log2 := wasm_ir.UnpackIndexedScaleLog2(inst.imm2)
    kind := wasm_ir.UnpackIndexedKind(inst.imm2)
    mem_op := self.EmitEffectiveAddr(args[0], args[1], scale_log2, inst.imm)
    try self.EmitLoadByKind(inst.result, kind, mem_op, (inst.flags & wasm_ir.InstFlagGuardedMem) != 0)
}

O2.EmitLoadByKind(
    mut self,
    res: wasm_ir.ValId,
    kind: u32,
    mem_op: masm_x64.Mem,
    guarded: bool,
): WasmCompileError!void {
    if kind == wasm_ir.IndexedF32 {
        dst := self.DstXmmOr(res, XmmScratch)
        if guarded {
            try self.RecordHardwareTrap(TrapOutOfBounds)
        }
        self.VecLoad(masm_x64.VecMove.Movss, dst, mem_op)
        self.StoreXmm(res, wasm_ir.IrType.F32, dst)
        return
    }
    if kind == wasm_ir.IndexedF64 {
        dst := self.DstXmmOr(res, XmmScratch)
        if guarded {
            try self.RecordHardwareTrap(TrapOutOfBounds)
        }
        self.VecLoad(masm_x64.VecMove.Movsd, dst, mem_op)
        self.StoreXmm(res, wasm_ir.IrType.F64, dst)
        return
    }
    dst := self.DstGprOr(res, RegScratch)
    if guarded {
        try self.RecordHardwareTrap(TrapOutOfBounds)
    }
    var store_w := masm_x64.Width.W32
    match kind {
        wasm_ir.IndexedI32 { self.code.enc.MovRM(masm_x64.Width.W32, dst, mem_op) }
        wasm_ir.IndexedI64 {
            self.code.enc.MovRM(masm_x64.Width.W64, dst, mem_op)
            store_w = masm_x64.Width.W64
        }
        wasm_ir.IndexedI32W8S { self.code.enc.MovsxRM(masm_x64.Width.W32, dst, masm_x64.Width.W8, mem_op) }
        wasm_ir.IndexedI32W8U { self.code.enc.MovzxRM(masm_x64.Width.W32, dst, masm_x64.Width.W8, mem_op) }
        wasm_ir.IndexedI32W16S { self.code.enc.MovsxRM(masm_x64.Width.W32, dst, masm_x64.Width.W16, mem_op) }
        wasm_ir.IndexedI32W16U { self.code.enc.MovzxRM(masm_x64.Width.W32, dst, masm_x64.Width.W16, mem_op) }
        wasm_ir.IndexedI64W8S {
            self.code.enc.MovsxRM(masm_x64.Width.W64, dst, masm_x64.Width.W8, mem_op)
            store_w = masm_x64.Width.W64
        }
        wasm_ir.IndexedI64W8U {
            self.code.enc.MovzxRM(masm_x64.Width.W64, dst, masm_x64.Width.W8, mem_op)
            store_w = masm_x64.Width.W64
        }
        wasm_ir.IndexedI64W16S {
            self.code.enc.MovsxRM(masm_x64.Width.W64, dst, masm_x64.Width.W16, mem_op)
            store_w = masm_x64.Width.W64
        }
        wasm_ir.IndexedI64W16U {
            self.code.enc.MovzxRM(masm_x64.Width.W64, dst, masm_x64.Width.W16, mem_op)
            store_w = masm_x64.Width.W64
        }
        wasm_ir.IndexedI64W32S {
            self.code.enc.MovsxdRM(dst, mem_op)
            store_w = masm_x64.Width.W64
        }
        _ {
            // `IndexedI64W32U`: 32-bit load automatically zero-extends into 64-bit `dst`!
            self.code.enc.MovRM(masm_x64.Width.W32, dst, mem_op)
            store_w = masm_x64.Width.W64
        }
    }
    self.StoreGpr(res, store_w, dst)
}

// --- Scalar Stores & `StoreIndexed` ---

O2.EmitScalarStore(mut self, id: wasm_ir.InstId): WasmCompileError!void {
    inst := &self.f.insts[Cast[int](id)]
    if wasm_ir.UnpackMemIdx(inst.imm2) != 0 {
        fail WasmCompileError(kind: WasmCompileErrorKind.Unsupported, message: "multi-memory store not yet supported")
    }
    args := self.f.InstArgs(id)
    kind := wasm_ir.ScalarStoreToIndexedKind(inst.op) else {
        fail WasmCompileError(kind: WasmCompileErrorKind.Internal, message: "unexpected scalar store op")
    }
    try self.EmitStoreByKind(args[0], args[1], args[2], 0, inst.imm, kind, (inst.flags & wasm_ir.InstFlagGuardedMem) != 0)
}

O2.EmitStoreIndexed(mut self, id: wasm_ir.InstId): WasmCompileError!void {
    inst := &self.f.insts[Cast[int](id)]
    if wasm_ir.UnpackMemIdx(inst.imm2) != 0 {
        fail WasmCompileError(kind: WasmCompileErrorKind.Unsupported, message: "multi-memory StoreIndexed not yet supported")
    }
    args := self.f.InstArgs(id)
    scale_log2 := wasm_ir.UnpackIndexedScaleLog2(inst.imm2)
    kind := wasm_ir.UnpackIndexedKind(inst.imm2)
    try self.EmitStoreByKind(args[0], args[1], args[2], scale_log2, inst.imm, kind, (inst.flags & wasm_ir.InstFlagGuardedMem) != 0)
}

// Returns an encodable x86-64 immediate if `val` is a live integer constant fitting `store_w` (`MovMI`).
O2.TryStoreImm(&self, val: wasm_ir.ValId, store_w: masm_x64.Width): ?i32 {
    if c32 := self.TryConstI32(val) {
        return match store_w {
            .W8 { some(Cast[i32](c32 & 0xFF)) }
            .W16 { some(Cast[i32](c32 & 0xFFFF)) }
            .W32 { some(Trunc[i32](c32)) }
            .W64 { none }
        }
    }
    if c64 := self.TryConstI64(val) {
        return match store_w {
            .W8 { some(Cast[i32](c64 & 0xFF)) }
            .W16 { some(Cast[i32](c64 & 0xFFFF)) }
            .W32 { some(Trunc[i32](c64)) }
            .W64 {
                sc := Trunc[i64](c64)
                if sc >= -0x8000_0000 && sc <= 0x7FFF_FFFF {
                    some(Trunc[i32](sc))
                } else {
                    none
                }
            }
        }
    }
    return none
}

O2.EmitStoreByKind(
    mut self,
    base_val: wasm_ir.ValId,
    idx_val: wasm_ir.ValId,
    val: wasm_ir.ValId,
    scale_log2: u32,
    offset: u64,
    kind: u32,
    guarded: bool,
): WasmCompileError!void {
    mem_op := self.EmitEffectiveAddr(base_val, idx_val, scale_log2, offset)
    if kind == wasm_ir.IndexedF32 || kind == wasm_ir.IndexedF64 {
        ty := if kind == wasm_ir.IndexedF32 { wasm_ir.IrType.F32 } else { wasm_ir.IrType.F64 }
        mv := if kind == wasm_ir.IndexedF32 { masm_x64.VecMove.Movss } else { masm_x64.VecMove.Movsd }
        xr := self.ReadXmm(val, ty, XmmScratch)
        if guarded {
            try self.RecordHardwareTrap(TrapOutOfBounds)
        }
        self.VecStore(mv, mem_op, xr)
        return
    }
    store_w := match kind {
        wasm_ir.IndexedI32W8S | wasm_ir.IndexedI32W8U | wasm_ir.IndexedI64W8S | wasm_ir.IndexedI64W8U { masm_x64.Width.W8 }
        wasm_ir.IndexedI32W16S | wasm_ir.IndexedI32W16U | wasm_ir.IndexedI64W16S | wasm_ir.IndexedI64W16U { masm_x64.Width.W16 }
        wasm_ir.IndexedI32 | wasm_ir.IndexedI64W32S | wasm_ir.IndexedI64W32U { masm_x64.Width.W32 }
        _ { masm_x64.Width.W64 }
    }
    if imm := self.TryStoreImm(val, store_w) {
        if guarded {
            try self.RecordHardwareTrap(TrapOutOfBounds)
        }
        self.code.enc.MovMI(store_w, mem_op, imm)
        return
    }
    vloc := self.ValLoc(val)
    if vloc.kind == O2LocKind.Gpr {
        if guarded {
            try self.RecordHardwareTrap(TrapOutOfBounds)
        }
        self.code.enc.MovMR(store_w, mem_op, vloc.gpr)
        return
    }
    if vloc.kind == O2LocKind.PinnedMem0Base {
        if guarded {
            try self.RecordHardwareTrap(TrapOutOfBounds)
        }
        self.code.enc.MovMR(store_w, mem_op, RegMem0Base)
        return
    }
    // `val` is spilled (`Spill8`): pick a temp GPR disjoint from BOTH `mem_op.base` and `mem_op.index`,
    // save it to `OffO2ScratchD`, store, restore!
    tmp := PickTempGprDisjointFromMem(mem_op)
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, OffO2ScratchD), tmp)
    load_w := if store_w == masm_x64.Width.W64 { masm_x64.Width.W64 } else { masm_x64.Width.W32 }
    if vloc.kind == O2LocKind.Spill8 {
        self.code.enc.MovRM(load_w, tmp, MemOff(RegFp, vloc.rbp_off))
    } else {
        self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, tmp, tmp)
    }
    if guarded {
        try self.RecordHardwareTrap(TrapOutOfBounds)
    }
    self.code.enc.MovMR(store_w, mem_op, tmp)
    self.code.enc.MovRM(masm_x64.Width.W64, tmp, MemOff(RegFp, OffO2ScratchD))
}

// --- Globals, `memory.size`/`grow`, Bulk Memory, Tables & `ref.func` ---

O2.EmitGlobalGet(mut self, id: wasm_ir.InstId): WasmCompileError!void {
    inst := &self.f.insts[Cast[int](id)]
    if self.ValLoc(inst.result).kind == O2LocKind.None {
        return
    }
    gidx := Trunc[u32](inst.imm)
    gt := self.m.GlobalTypeOf(gidx) else {
        fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "GlobalGet index out of bounds")
    }
    off := Trunc[i32](gidx) * 8
    self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegVmCtx, OffVmGlobalsPtr))
    self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegScratch, off))
    if IsXmmValType(gt.val_type) {
        dst := self.DstXmmOr(inst.result, XmmScratch)
        mv := match gt.val_type {
            .F32 { masm_x64.VecMove.Movss }
            .F64 { masm_x64.VecMove.Movsd }
            _ { masm_x64.VecMove.Movdqu }
        }
        self.VecLoad(mv, dst, masm_x64.Mem.At(RegScratch))
        self.StoreXmm(inst.result, inst.ty, dst)
    } else {
        w := if gt.val_type == wasm.ValType.I32 { masm_x64.Width.W32 } else { masm_x64.Width.W64 }
        dst := self.DstGprOr(inst.result, RegScratch)
        self.code.enc.MovRM(w, dst, masm_x64.Mem.At(RegScratch))
        self.StoreGpr(inst.result, w, dst)
    }
}

O2.EmitGlobalSet(mut self, id: wasm_ir.InstId): WasmCompileError!void {
    inst := &self.f.insts[Cast[int](id)]
    gidx := Trunc[u32](inst.imm)
    gt := self.m.GlobalTypeOf(gidx) else {
        fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "GlobalSet index out of bounds")
    }
    args := self.f.InstArgs(id)
    off := Trunc[i32](gidx) * 8
    if IsXmmValType(gt.val_type) {
        xr := self.ReadXmm(args[0], self.f.ValType(args[0]), XmmScratch)
        self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegVmCtx, OffVmGlobalsPtr))
        self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegScratch, off))
        mv := match gt.val_type {
            .F32 { masm_x64.VecMove.Movss }
            .F64 { masm_x64.VecMove.Movsd }
            _ { masm_x64.VecMove.Movdqu }
        }
        self.VecStore(mv, masm_x64.Mem.At(RegScratch), xr)
        return
    }
    w := if gt.val_type == wasm.ValType.I32 { masm_x64.Width.W32 } else { masm_x64.Width.W64 }
    vloc := self.ValLoc(args[0])
    self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegVmCtx, OffVmGlobalsPtr))
    self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, MemOff(RegScratch, off))
    if vloc.kind == O2LocKind.Gpr {
        self.code.enc.MovMR(w, masm_x64.Mem.At(RegScratch), vloc.gpr)
    } else if vloc.kind == O2LocKind.PinnedMem0Base {
        self.code.enc.MovMR(w, masm_x64.Mem.At(RegScratch), RegMem0Base)
    } else if vloc.kind == O2LocKind.Spill8 {
        self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, OffO2ScratchD), masm_x64.Gpr.Rax)
        self.code.enc.MovRM(w, masm_x64.Gpr.Rax, MemOff(RegFp, vloc.rbp_off))
        self.code.enc.MovMR(w, masm_x64.Mem.At(RegScratch), masm_x64.Gpr.Rax)
        self.code.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rax, MemOff(RegFp, OffO2ScratchD))
    }
}

O2.EmitMemorySize(mut self, id: wasm_ir.InstId): WasmCompileError!void {
    inst := &self.f.insts[Cast[int](id)]
    if inst.imm != 0 {
        fail WasmCompileError(kind: WasmCompileErrorKind.Unsupported, message: "multi-memory memory.size not yet supported")
    }
    if self.ValLoc(inst.result).kind == O2LocKind.None {
        return
    }
    dst := self.DstGprOr(inst.result, RegScratch)
    self.code.enc.MovRM(masm_x64.Width.W64, dst, MemOff(RegVmCtx, OffVmMem0Size))
    self.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, dst, 16)
    self.StoreGpr(inst.result, masm_x64.Width.W32, dst)
}

// Helper: stages a 32-bit zero-extended or 64-bit SSA value into `[rbp + OffFrameTempC + slot * 8]`.
O2.StageTempCVal(mut self, slot: i32, v: wasm_ir.ValId, zero_ext_32: bool) {
    off := OffFrameTempC + slot * 8
    if zero_ext_32 {
        self.LoadI32ZeroExt(RegScratch, v)
    } else {
        self.LoadGprInto(RegScratch, v, masm_x64.Width.W64)
    }
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off), RegScratch)
}

O2.StageTempCImm(mut self, slot: i32, val: i64) {
    off := OffFrameTempC + slot * 8
    self.code.enc.MovImm64(RegScratch, val)
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off), RegScratch)
}

O2.EmitMemoryGrow(mut self, id: wasm_ir.InstId): WasmCompileError!void {
    inst := &self.f.insts[Cast[int](id)]
    args := self.f.InstArgs(id)
    self.StageTempCImm(0, Trunc[i64](inst.imm))
    self.StageTempCVal(1, args[0], true)
    self.EmitHelperCallFromTempC(OffHelperMemGrow, 2, true)
    // ALWAYS reload cached `rbx = [r12 + OffVmMem0Base]` after `memory.grow`!
    self.code.enc.MovRM(masm_x64.Width.W64, RegMem0Base, MemOff(RegVmCtx, OffVmMem0Base))
    self.StoreGpr(inst.result, masm_x64.Width.W32, masm_x64.Gpr.Rax)
}

O2.EmitMemoryCopy(mut self, id: wasm_ir.InstId): WasmCompileError!void {
    inst := &self.f.insts[Cast[int](id)]
    args := self.f.InstArgs(id)
    self.StageTempCImm(0, Trunc[i64](inst.imm))
    self.StageTempCImm(1, Cast[i64](inst.imm2))
    self.StageTempCVal(2, args[0], true)
    self.StageTempCVal(3, args[1], true)
    self.StageTempCVal(4, args[2], true)
    self.EmitHelperCallFromTempC(OffHelperMemCopy, 5, true)
}

O2.EmitMemoryFill(mut self, id: wasm_ir.InstId): WasmCompileError!void {
    inst := &self.f.insts[Cast[int](id)]
    args := self.f.InstArgs(id)
    self.StageTempCImm(0, Trunc[i64](inst.imm))
    self.StageTempCVal(1, args[0], true)
    self.StageTempCVal(2, args[1], true)
    self.StageTempCVal(3, args[2], true)
    self.EmitHelperCallFromTempC(OffHelperMemFill, 4, true)
}

O2.EmitMemoryInit(mut self, id: wasm_ir.InstId): WasmCompileError!void {
    inst := &self.f.insts[Cast[int](id)]
    args := self.f.InstArgs(id)
    // Helper signature: `(ctx, mem_idx, data_idx, dst, src, len)`; IR stores `imm = data_idx, imm2 = mem_idx`!
    self.StageTempCImm(0, Cast[i64](inst.imm2))
    self.StageTempCImm(1, Trunc[i64](inst.imm))
    self.StageTempCVal(2, args[0], true)
    self.StageTempCVal(3, args[1], true)
    self.StageTempCVal(4, args[2], true)
    self.EmitHelperCallFromTempC(OffHelperMemInit, 5, true)
}

O2.EmitDataDrop(mut self, id: wasm_ir.InstId): WasmCompileError!void {
    inst := &self.f.insts[Cast[int](id)]
    self.EmitHelperCall2Imm(OffHelperDataDrop, Trunc[i64](inst.imm))
}

O2.EmitTableGet(mut self, id: wasm_ir.InstId): WasmCompileError!void {
    inst := &self.f.insts[Cast[int](id)]
    args := self.f.InstArgs(id)
    self.StageTempCImm(0, Trunc[i64](inst.imm))
    self.StageTempCVal(1, args[0], true)
    self.EmitHelperCallFromTempC(OffHelperTableGet, 2, true)
    self.StoreGpr(inst.result, masm_x64.Width.W64, masm_x64.Gpr.Rax)
}

O2.EmitTableSet(mut self, id: wasm_ir.InstId): WasmCompileError!void {
    inst := &self.f.insts[Cast[int](id)]
    args := self.f.InstArgs(id)
    self.StageTempCImm(0, Trunc[i64](inst.imm))
    self.StageTempCVal(1, args[0], true)
    self.StageTempCVal(2, args[1], false)
    self.EmitHelperCallFromTempC(OffHelperTableSet, 3, true)
}

O2.EmitTableSize(mut self, id: wasm_ir.InstId): WasmCompileError!void {
    inst := &self.f.insts[Cast[int](id)]
    self.EmitHelperCall2Imm(OffHelperTableSize, Trunc[i64](inst.imm))
    self.StoreGpr(inst.result, masm_x64.Width.W32, masm_x64.Gpr.Rax)
}

O2.EmitTableGrow(mut self, id: wasm_ir.InstId): WasmCompileError!void {
    inst := &self.f.insts[Cast[int](id)]
    args := self.f.InstArgs(id)
    // Helper signature: `(ctx, table_idx, init_ref, delta)`; IR `args = [init_val, delta]`.
    self.StageTempCImm(0, Trunc[i64](inst.imm))
    self.StageTempCVal(1, args[0], false)
    self.StageTempCVal(2, args[1], true)
    self.EmitHelperCallFromTempC(OffHelperTableGrow, 3, true)
    self.StoreGpr(inst.result, masm_x64.Width.W32, masm_x64.Gpr.Rax)
}

O2.EmitTableFill(mut self, id: wasm_ir.InstId): WasmCompileError!void {
    inst := &self.f.insts[Cast[int](id)]
    args := self.f.InstArgs(id)
    self.StageTempCImm(0, Trunc[i64](inst.imm))
    self.StageTempCVal(1, args[0], true)
    self.StageTempCVal(2, args[1], false)
    self.StageTempCVal(3, args[2], true)
    self.EmitHelperCallFromTempC(OffHelperTableFill, 4, true)
}

O2.EmitTableCopy(mut self, id: wasm_ir.InstId): WasmCompileError!void {
    inst := &self.f.insts[Cast[int](id)]
    args := self.f.InstArgs(id)
    self.StageTempCImm(0, Trunc[i64](inst.imm))
    self.StageTempCImm(1, Cast[i64](inst.imm2))
    self.StageTempCVal(2, args[0], true)
    self.StageTempCVal(3, args[1], true)
    self.StageTempCVal(4, args[2], true)
    self.EmitHelperCallFromTempC(OffHelperTableCopy, 5, true)
}

O2.EmitTableInit(mut self, id: wasm_ir.InstId): WasmCompileError!void {
    inst := &self.f.insts[Cast[int](id)]
    args := self.f.InstArgs(id)
    // Helper signature: `(ctx, table_idx, elem_idx, dst, src, len)`; IR stores `imm = elem_idx, imm2 = table_idx`!
    self.StageTempCImm(0, Cast[i64](inst.imm2))
    self.StageTempCImm(1, Trunc[i64](inst.imm))
    self.StageTempCVal(2, args[0], true)
    self.StageTempCVal(3, args[1], true)
    self.StageTempCVal(4, args[2], true)
    self.EmitHelperCallFromTempC(OffHelperTableInit, 5, true)
}

O2.EmitElemDrop(mut self, id: wasm_ir.InstId): WasmCompileError!void {
    inst := &self.f.insts[Cast[int](id)]
    self.EmitHelperCall2Imm(OffHelperElemDrop, Trunc[i64](inst.imm))
}

O2.EmitRefFunc(mut self, id: wasm_ir.InstId): WasmCompileError!void {
    inst := &self.f.insts[Cast[int](id)]
    self.EmitHelperCall2Imm(OffHelperRefFunc, Trunc[i64](inst.imm))
    self.StoreGpr(inst.result, masm_x64.Width.W64, masm_x64.Gpr.Rax)
}
