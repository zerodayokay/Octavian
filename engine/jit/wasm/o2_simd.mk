// Tier 2 `Helios-Wasm O2` SIMD128 (`0xFD`) lowering — Part 1:
// Master `Simd*` IR dispatch, `ConstV128`, vector memory loads/stores/splats/lanes (with
// hardware trap-site recording on guarded accesses!), splats (AVX2 broadcasts on V3!),
// extract/replace lane, `i8x16.shuffle`, `v128.bitselect`, `SimdTest`, and float SIMD ops.
// Zero allocatable registers are ever clobbered (uses only `RegScratch`, `XmmScratch`, `XmmScratch2`, `OffFrameTempA..E`).
// 100% pure safe Mk (zero unsafe).

import masm_x64
import oct_front.wasm
import oct_platform.cpu
import wasm_ir

O2.EmitSimdInst(mut self, id: wasm_ir.InstId): WasmCompileError!void {
    inst := &self.f.insts[Cast[int](id)]
    args := self.f.InstArgs(id)
    res := inst.result

    if res != wasm_ir.NoVal && self.ValLoc(res).kind == O2LocKind.None &&
        (inst.flags & (wasm_ir.InstFlagMayTrap | wasm_ir.InstFlagSideEffect)) == 0 {
        return
    }

    match inst.op {
        .ConstV128 {
            if inst.imm >= Cast[u64](self.f.consts128.Len()) {
                fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "ConstV128 index out of bounds")
            }
            c := self.f.consts128[Cast[int](inst.imm)]
            dst := self.DstXmmOr(res, XmmScratch)
            if c.lo == 0 && c.hi == 0 {
                self.VecBin(masm_x64.VecOp.Pxor, dst, dst, dst)
            } else {
                lbl := self.code.enc.Const128(c.lo, c.hi)
                self.VecLoad(masm_x64.VecMove.Movdqa, dst, masm_x64.Mem.Rip(lbl))
            }
            self.StoreXmm(res, wasm_ir.IrType.V128, dst)
        }
        .SimdLoad | .SimdLoadSplat { try self.EmitO2SimdLoad(id) }
        .SimdStore { try self.EmitO2SimdStore(id) }
        .SimdLoadLane { try self.EmitO2SimdLoadLane(id) }
        .SimdStoreLane { try self.EmitO2SimdStoreLane(id) }
        .SimdSplat { self.EmitO2SimdSplat(res, args[0], Trunc[u32](inst.imm)) }
        .SimdExtractLane { self.EmitO2SimdExtractLane(res, args[0], Trunc[u32](inst.imm), Trunc[u8](inst.imm2)) }
        .SimdReplaceLane { self.EmitO2SimdReplaceLane(res, args[0], args[1], Trunc[u32](inst.imm), Trunc[u8](inst.imm2)) }
        .SimdShuffle { try self.EmitO2SimdShuffle(res, args[0], args[1], inst.imm) }
        .SimdTernary { self.EmitO2SimdBitselect(res, args[0], args[1], args[2]) }
        .SimdTest { self.EmitO2SimdTest(res, args[0], Trunc[u32](inst.imm)) }
        .SimdShift { try self.EmitO2SimdShift(res, args[0], args[1], Trunc[u32](inst.imm)) }
        .SimdUnary { try self.EmitO2SimdUnary(res, args[0], Trunc[u32](inst.imm)) }
        .SimdBinary { try self.EmitO2SimdBinary(res, args[0], args[1], Trunc[u32](inst.imm)) }
        _ { fail WasmCompileError(kind: WasmCompileErrorKind.Internal, message: "unexpected IrOp in EmitSimdInst") }
    }
}

// --- SIMD128 Linear Memory Operations (with Hardware Trap Recording) ---

O2.EmitO2SimdLoad(mut self, id: wasm_ir.InstId): WasmCompileError!void {
    inst := &self.f.insts[Cast[int](id)]
    if wasm_ir.UnpackMemIdx(inst.imm2) != 0 {
        fail WasmCompileError(kind: WasmCompileErrorKind.Unsupported, message: "multi-memory SIMD load not yet supported")
    }
    sub := wasm_ir.UnpackMemSub(inst.imm2)
    args := self.f.InstArgs(id)
    mem_op := self.EmitEffectiveAddr(args[0], args[1], 0, inst.imm)
    guarded := (inst.flags & wasm_ir.InstFlagGuardedMem) != 0
    // Keep `dst` out of `XmmScratch` if we may call `EmitO2SimdExtendLowInPlace` (uses `XmmScratch`).
    dst := self.DstXmmOr(inst.result, XmmScratch2)

    if guarded {
        try self.RecordHardwareTrap(TrapOutOfBounds)
    }
    match sub {
        wasm.SimdV128Load { self.VecLoad(masm_x64.VecMove.Movdqu, dst, mem_op) }
        wasm.SimdV128Load32Zero {
            if self.UseAvx() {
                self.code.enc.VmovdXM(dst, mem_op)
            } else {
                self.code.enc.MovdXM(dst, mem_op)
            }
        }
        wasm.SimdV128Load64Zero {
            if self.UseAvx() {
                self.code.enc.VmovqXM(dst, mem_op)
            } else {
                self.code.enc.MovqXM(dst, mem_op)
            }
        }
        wasm.SimdV128Load8Splat {
            if self.opts.features.Has(cpu.Feature.Avx2) {
                self.code.enc.VbroadcastRM(masm_x64.VecBcast.Vpbroadcastb, masm_x64.VecLen.L128, dst, mem_op)
            } else {
                self.code.enc.MovzxRM(masm_x64.Width.W32, RegScratch, masm_x64.Width.W8, mem_op)
                self.EmitO2SplatGpr(dst, RegScratch, 1)
            }
        }
        wasm.SimdV128Load16Splat {
            if self.opts.features.Has(cpu.Feature.Avx2) {
                self.code.enc.VbroadcastRM(masm_x64.VecBcast.Vpbroadcastw, masm_x64.VecLen.L128, dst, mem_op)
            } else {
                self.code.enc.MovzxRM(masm_x64.Width.W32, RegScratch, masm_x64.Width.W16, mem_op)
                self.EmitO2SplatGpr(dst, RegScratch, 2)
            }
        }
        wasm.SimdV128Load32Splat {
            if self.UseAvx() {
                self.code.enc.VbroadcastRM(masm_x64.VecBcast.Vbroadcastss, masm_x64.VecLen.L128, dst, mem_op)
            } else {
                self.code.enc.MovdXM(dst, mem_op)
                self.code.enc.SseShufRR(masm_x64.VecShuf.Pshufd, dst, dst, 0)
            }
        }
        wasm.SimdV128Load64Splat {
            if self.UseAvx() {
                self.code.enc.VexUnRM(masm_x64.VecUn.Movddup, masm_x64.VecLen.L128, dst, mem_op)
            } else if self.opts.features.Has(cpu.Feature.Sse3) {
                self.code.enc.SseUnRM(masm_x64.VecUn.Movddup, dst, mem_op)
            } else {
                self.code.enc.MovqXM(dst, mem_op)
                self.code.enc.SseRR(masm_x64.VecOp.Punpcklqdq, dst, dst)
            }
        }
        wasm.SimdV128Load8x8S | wasm.SimdV128Load8x8U | wasm.SimdV128Load16x4S |
            wasm.SimdV128Load16x4U | wasm.SimdV128Load32x2S | wasm.SimdV128Load32x2U {
            if self.opts.features.Has(cpu.Feature.Sse41) {
                op := match sub {
                    wasm.SimdV128Load8x8S { masm_x64.VecUn.Pmovsxbw }
                    wasm.SimdV128Load8x8U { masm_x64.VecUn.Pmovzxbw }
                    wasm.SimdV128Load16x4S { masm_x64.VecUn.Pmovsxwd }
                    wasm.SimdV128Load16x4U { masm_x64.VecUn.Pmovzxwd }
                    wasm.SimdV128Load32x2S { masm_x64.VecUn.Pmovsxdq }
                    _ { masm_x64.VecUn.Pmovzxdq }
                }
                self.VecUnM(op, dst, mem_op)
            } else {
                self.code.enc.MovqXM(dst, mem_op)
                self.EmitO2SimdExtendLowInPlace(dst, sub)
            }
        }
        _ { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "unknown SIMD load sub-opcode") }
    }
    self.StoreXmm(inst.result, wasm_ir.IrType.V128, dst)
}

O2.EmitO2SimdStore(mut self, id: wasm_ir.InstId): WasmCompileError!void {
    inst := &self.f.insts[Cast[int](id)]
    if wasm_ir.UnpackMemIdx(inst.imm2) != 0 {
        fail WasmCompileError(kind: WasmCompileErrorKind.Unsupported, message: "multi-memory SIMD store not yet supported")
    }
    args := self.f.InstArgs(id)
    mem_op := self.EmitEffectiveAddr(args[0], args[1], 0, inst.imm)
    vec := self.ReadXmm(args[2], wasm_ir.IrType.V128, XmmScratch)
    if (inst.flags & wasm_ir.InstFlagGuardedMem) != 0 {
        try self.RecordHardwareTrap(TrapOutOfBounds)
    }
    self.VecStore(masm_x64.VecMove.Movdqu, mem_op, vec)
}

O2.EmitO2SimdLoadLane(mut self, id: wasm_ir.InstId): WasmCompileError!void {
    inst := &self.f.insts[Cast[int](id)]
    if wasm_ir.UnpackMemIdx(inst.imm2) != 0 {
        fail WasmCompileError(kind: WasmCompileErrorKind.Unsupported, message: "multi-memory SIMD load_lane not yet supported")
    }
    sub := wasm_ir.UnpackMemSub(inst.imm2)
    lane := Trunc[u8](wasm_ir.UnpackMemLane(inst.imm2))
    args := self.f.InstArgs(id)
    mem_op := self.EmitEffectiveAddr(args[0], args[1], 0, inst.imm)
    vec := self.ReadXmm(args[2], wasm_ir.IrType.V128, XmmScratch2)
    dst := self.DstXmmOr(inst.result, XmmScratch2)
    if (inst.flags & wasm_ir.InstFlagGuardedMem) != 0 {
        try self.RecordHardwareTrap(TrapOutOfBounds)
    }
    width: u32 = match sub {
        wasm.SimdV128Load8Lane {
            self.code.enc.MovzxRM(masm_x64.Width.W32, RegScratch, masm_x64.Width.W8, mem_op)
            1
        }
        wasm.SimdV128Load16Lane {
            self.code.enc.MovzxRM(masm_x64.Width.W32, RegScratch, masm_x64.Width.W16, mem_op)
            2
        }
        wasm.SimdV128Load32Lane {
            self.code.enc.MovRM(masm_x64.Width.W32, RegScratch, mem_op)
            4
        }
        _ {
            self.code.enc.MovRM(masm_x64.Width.W64, RegScratch, mem_op)
            8
        }
    }
    self.EmitO2InsertLaneFromGpr(dst, vec, RegScratch, width, lane)
    self.StoreXmm(inst.result, wasm_ir.IrType.V128, dst)
}

O2.EmitO2SimdStoreLane(mut self, id: wasm_ir.InstId): WasmCompileError!void {
    inst := &self.f.insts[Cast[int](id)]
    if wasm_ir.UnpackMemIdx(inst.imm2) != 0 {
        fail WasmCompileError(kind: WasmCompileErrorKind.Unsupported, message: "multi-memory SIMD store_lane not yet supported")
    }
    sub := wasm_ir.UnpackMemSub(inst.imm2)
    lane := Trunc[u8](wasm_ir.UnpackMemLane(inst.imm2))
    args := self.f.InstArgs(id)
    mem_op := self.EmitEffectiveAddr(args[0], args[1], 0, inst.imm)
    vec := self.ReadXmm(args[2], wasm_ir.IrType.V128, XmmScratch2)
    guarded := (inst.flags & wasm_ir.InstFlagGuardedMem) != 0

    // Direct XMM-to-memory store_lane on AVX / SSE4.1 (single instruction, zero extra GPR!).
    if self.UseAvx() {
        if guarded {
            try self.RecordHardwareTrap(TrapOutOfBounds)
        }
        match sub {
            wasm.SimdV128Store8Lane { self.code.enc.VpextrbM(mem_op, vec, lane) }
            wasm.SimdV128Store16Lane { self.code.enc.VpextrwM(mem_op, vec, lane) }
            wasm.SimdV128Store32Lane { self.code.enc.VpextrdM(mem_op, vec, lane) }
            _ { self.code.enc.VpextrqM(mem_op, vec, lane) }
        }
        return
    }
    if self.opts.features.Has(cpu.Feature.Sse41) {
        if guarded {
            try self.RecordHardwareTrap(TrapOutOfBounds)
        }
        match sub {
            wasm.SimdV128Store8Lane { self.code.enc.PextrbM(mem_op, vec, lane) }
            wasm.SimdV128Store16Lane { self.code.enc.PextrwM(mem_op, vec, lane) }
            wasm.SimdV128Store32Lane { self.code.enc.PextrdM(mem_op, vec, lane) }
            _ { self.code.enc.PextrqM(mem_op, vec, lane) }
        }
        return
    }

    // Baseline SSE2 fallback: save a temp GPR disjoint from `mem_op.base` and `mem_op.index` in `OffO2ScratchD`, extract, store, restore.
    width: u32 = match sub {
        wasm.SimdV128Store8Lane { 1 }
        wasm.SimdV128Store16Lane { 2 }
        wasm.SimdV128Store32Lane { 4 }
        _ { 8 }
    }
    store_w := match width {
        1 { masm_x64.Width.W8 }
        2 { masm_x64.Width.W16 }
        4 { masm_x64.Width.W32 }
        _ { masm_x64.Width.W64 }
    }
    tmp := PickTempGprDisjointFromMem(mem_op)
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, OffO2ScratchD), tmp)
    self.EmitO2ExtractLaneToGpr(tmp, vec, width, lane, false)
    if guarded {
        try self.RecordHardwareTrap(TrapOutOfBounds)
    }
    self.code.enc.MovMR(store_w, mem_op, tmp)
    self.code.enc.MovRM(masm_x64.Width.W64, tmp, MemOff(RegFp, OffO2ScratchD))
}

// --- Splats, Extract Lane, Replace Lane, Shuffle, Bitselect, Tests ---

O2.EmitO2SplatGpr(mut self, dst: masm_x64.Xmm, src: masm_x64.Gpr, elem_bytes: u32) {
    if self.opts.features.Has(cpu.Feature.Avx2) {
        w := if elem_bytes == 8 { masm_x64.Width.W64 } else { masm_x64.Width.W32 }
        self.code.enc.VmovdXR(w, dst, src)
        bc := match elem_bytes {
            1 { masm_x64.VecBcast.Vpbroadcastb }
            2 { masm_x64.VecBcast.Vpbroadcastw }
            4 { masm_x64.VecBcast.Vpbroadcastd }
            _ { masm_x64.VecBcast.Vpbroadcastq }
        }
        self.code.enc.VbroadcastRR(bc, masm_x64.VecLen.L128, dst, dst)
        return
    }
    match elem_bytes {
        1 {
            self.VecMovdXR(masm_x64.Width.W32, dst, src)
            if self.opts.features.Has(cpu.Feature.Ssse3) {
                self.VecBin(masm_x64.VecOp.Pxor, XmmScratch, XmmScratch, XmmScratch)
                self.VecBin(masm_x64.VecOp.Pshufb, dst, dst, XmmScratch)
            } else {
                self.code.enc.SseRR(masm_x64.VecOp.Punpcklbw, dst, dst)
                self.code.enc.SseShufRR(masm_x64.VecShuf.Pshuflw, dst, dst, 0)
                self.code.enc.SseShufRR(masm_x64.VecShuf.Pshufd, dst, dst, 0)
            }
        }
        2 {
            self.VecMovdXR(masm_x64.Width.W32, dst, src)
            self.VecShuf(masm_x64.VecShuf.Pshuflw, dst, dst, 0)
            self.VecShuf(masm_x64.VecShuf.Pshufd, dst, dst, 0)
        }
        4 {
            self.VecMovdXR(masm_x64.Width.W32, dst, src)
            self.VecShuf(masm_x64.VecShuf.Pshufd, dst, dst, 0)
        }
        _ {
            self.VecMovdXR(masm_x64.Width.W64, dst, src)
            self.VecBin(masm_x64.VecOp.Punpcklqdq, dst, dst, dst)
        }
    }
}

O2.EmitO2SimdSplat(mut self, res: wasm_ir.ValId, scalar: wasm_ir.ValId, sub: u32) {
    dst := self.DstXmmOr(res, XmmScratch2)
    match sub {
        wasm.SimdI8x16Splat {
            s := self.ReadGpr(scalar, masm_x64.Width.W32, RegScratch)
            self.EmitO2SplatGpr(dst, s, 1)
        }
        wasm.SimdI16x8Splat {
            s := self.ReadGpr(scalar, masm_x64.Width.W32, RegScratch)
            self.EmitO2SplatGpr(dst, s, 2)
        }
        wasm.SimdI32x4Splat {
            s := self.ReadGpr(scalar, masm_x64.Width.W32, RegScratch)
            self.EmitO2SplatGpr(dst, s, 4)
        }
        wasm.SimdI64x2Splat {
            s := self.ReadGpr(scalar, masm_x64.Width.W64, RegScratch)
            self.EmitO2SplatGpr(dst, s, 8)
        }
        wasm.SimdF32x4Splat {
            x := self.ReadXmm(scalar, wasm_ir.IrType.F32, XmmScratch)
            if self.opts.features.Has(cpu.Feature.Avx2) {
                self.code.enc.VbroadcastRR(masm_x64.VecBcast.Vbroadcastss, masm_x64.VecLen.L128, dst, x)
            } else {
                self.VecShuf(masm_x64.VecShuf.Pshufd, dst, x, 0)
            }
        }
        _ {
            x := self.ReadXmm(scalar, wasm_ir.IrType.F64, XmmScratch)
            if self.opts.features.Has(cpu.Feature.Sse3) {
                self.VecUn(masm_x64.VecUn.Movddup, dst, x)
            } else {
                self.VecBin(masm_x64.VecOp.Punpcklqdq, dst, x, x)
            }
        }
    }
    self.StoreXmm(res, wasm_ir.IrType.V128, dst)
}

O2.EmitO2ExtractLaneToGpr(mut self, dst: masm_x64.Gpr, src: masm_x64.Xmm, elem_bytes: u32, lane: u8, signed: bool) {
    if elem_bytes == 1 {
        if self.UseAvx() {
            self.code.enc.Vpextrb(dst, src, lane)
        } else if self.opts.features.Has(cpu.Feature.Sse41) {
            self.code.enc.Pextrb(dst, src, lane)
        } else {
            self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempA), src)
            off := OffFrameTempA + i32(lane)
            self.code.enc.MovzxRM(masm_x64.Width.W32, dst, masm_x64.Width.W8, MemOff(RegFp, off))
        }
        if signed {
            self.code.enc.MovsxRR(masm_x64.Width.W32, dst, masm_x64.Width.W8, dst)
        }
    } else if elem_bytes == 2 {
        if self.UseAvx() {
            self.code.enc.Vpextrw(dst, src, lane)
        } else {
            self.code.enc.Pextrw(dst, src, lane)
        }
        if signed {
            self.code.enc.MovsxRR(masm_x64.Width.W32, dst, masm_x64.Width.W16, dst)
        }
    } else if elem_bytes == 4 {
        if lane == 0 {
            self.VecMovdRX(masm_x64.Width.W32, dst, src)
        } else if self.UseAvx() {
            self.code.enc.Vpextrd(dst, src, lane)
        } else if self.opts.features.Has(cpu.Feature.Sse41) {
            self.code.enc.Pextrd(dst, src, lane)
        } else {
            self.code.enc.SseShufRR(masm_x64.VecShuf.Pshufd, XmmScratch, src, lane)
            self.code.enc.MovdRX(masm_x64.Width.W32, dst, XmmScratch)
        }
    } else {
        if lane == 0 {
            self.VecMovdRX(masm_x64.Width.W64, dst, src)
        } else if self.UseAvx() {
            self.code.enc.Vpextrq(dst, src, lane)
        } else if self.opts.features.Has(cpu.Feature.Sse41) {
            self.code.enc.Pextrq(dst, src, lane)
        } else {
            self.code.enc.Movhlps(XmmScratch, src)
            self.code.enc.MovdRX(masm_x64.Width.W64, dst, XmmScratch)
        }
    }
}

O2.EmitO2InsertLaneFromGpr(mut self, dst: masm_x64.Xmm, src_vec: masm_x64.Xmm, val: masm_x64.Gpr, elem_bytes: u32, lane: u8) {
    if self.UseAvx() {
        match elem_bytes {
            1 { self.code.enc.Vpinsrb(dst, src_vec, val, lane) }
            2 { self.code.enc.Vpinsrw(dst, src_vec, val, lane) }
            4 { self.code.enc.Vpinsrd(dst, src_vec, val, lane) }
            _ { self.code.enc.Vpinsrq(dst, src_vec, val, lane) }
        }
        return
    }
    self.VecMov(dst, src_vec)
    if elem_bytes == 1 {
        if self.opts.features.Has(cpu.Feature.Sse41) {
            self.code.enc.Pinsrb(dst, val, lane)
            return
        }
        self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempA), dst)
        off := OffFrameTempA + i32(lane)
        self.code.enc.MovMR(masm_x64.Width.W8, MemOff(RegFp, off), val)
        self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, dst, MemOff(RegFp, OffFrameTempA))
    } else if elem_bytes == 2 {
        self.code.enc.Pinsrw(dst, val, lane)
    } else if elem_bytes == 4 {
        if self.opts.features.Has(cpu.Feature.Sse41) {
            self.code.enc.Pinsrd(dst, val, lane)
            return
        }
        self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempA), dst)
        off := OffFrameTempA + i32(lane) * 4
        self.code.enc.MovMR(masm_x64.Width.W32, MemOff(RegFp, off), val)
        self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, dst, MemOff(RegFp, OffFrameTempA))
    } else {
        if self.opts.features.Has(cpu.Feature.Sse41) {
            self.code.enc.Pinsrq(dst, val, lane)
            return
        }
        self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempA), dst)
        off := OffFrameTempA + i32(lane) * 8
        self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off), val)
        self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, dst, MemOff(RegFp, OffFrameTempA))
    }
}

O2.EmitO2SimdExtractLane(mut self, res: wasm_ir.ValId, vec_v: wasm_ir.ValId, sub: u32, lane: u8) {
    if sub == wasm.SimdF32x4ExtractLane {
        v := self.ReadXmm(vec_v, wasm_ir.IrType.V128, XmmScratch)
        dst := self.DstXmmOr(res, XmmScratch)
        if lane == 0 {
            self.VecMov(dst, v)
        } else {
            self.VecShuf(masm_x64.VecShuf.Pshufd, dst, v, lane)
        }
        self.StoreXmm(res, wasm_ir.IrType.F32, dst)
        return
    }
    if sub == wasm.SimdF64x2ExtractLane {
        v := self.ReadXmm(vec_v, wasm_ir.IrType.V128, XmmScratch)
        dst := self.DstXmmOr(res, XmmScratch)
        if lane == 0 {
            self.VecMov(dst, v)
        } else if self.UseAvx() {
            self.code.enc.Vmovhlps(dst, v, v)
        } else {
            self.code.enc.Movhlps(dst, v)
        }
        self.StoreXmm(res, wasm_ir.IrType.F64, dst)
        return
    }
    v := self.ReadXmm(vec_v, wasm_ir.IrType.V128, XmmScratch2)
    dst := self.DstGprOr(res, RegScratch)
    var w := masm_x64.Width.W32
    match sub {
        wasm.SimdI8x16ExtractLaneS { self.EmitO2ExtractLaneToGpr(dst, v, 1, lane, true) }
        wasm.SimdI8x16ExtractLaneU { self.EmitO2ExtractLaneToGpr(dst, v, 1, lane, false) }
        wasm.SimdI16x8ExtractLaneS { self.EmitO2ExtractLaneToGpr(dst, v, 2, lane, true) }
        wasm.SimdI16x8ExtractLaneU { self.EmitO2ExtractLaneToGpr(dst, v, 2, lane, false) }
        wasm.SimdI32x4ExtractLane { self.EmitO2ExtractLaneToGpr(dst, v, 4, lane, false) }
        _ {
            self.EmitO2ExtractLaneToGpr(dst, v, 8, lane, false)
            w = masm_x64.Width.W64
        }
    }
    self.StoreGpr(res, w, dst)
}

O2.EmitO2SimdReplaceLane(mut self, res: wasm_ir.ValId, vec_v: wasm_ir.ValId, scalar_v: wasm_ir.ValId, sub: u32, lane: u8) {
    if sub == wasm.SimdF32x4ReplaceLane {
        vec := self.ReadXmm(vec_v, wasm_ir.IrType.V128, XmmScratch)
        val := self.ReadXmm(scalar_v, wasm_ir.IrType.F32, XmmScratch2)
        dst := self.DstXmmOr(res, XmmScratch)
        if self.UseAvx() {
            self.code.enc.Vinsertps(dst, vec, val, lane << 4)
        } else if self.opts.features.Has(cpu.Feature.Sse41) {
            if dst == val && dst != vec {
                self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch2, val)
                self.code.enc.SseMov(masm_x64.VecMove.Movaps, dst, vec)
                self.code.enc.Insertps(dst, XmmScratch2, lane << 4)
            } else {
                self.VecMov(dst, vec)
                self.code.enc.Insertps(dst, val, lane << 4)
            }
        } else {
            self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempA), vec)
            off := OffFrameTempA + i32(lane) * 4
            self.code.enc.SseStore(masm_x64.VecMove.Movss, MemOff(RegFp, off), val)
            self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, dst, MemOff(RegFp, OffFrameTempA))
        }
        self.StoreXmm(res, wasm_ir.IrType.V128, dst)
        return
    }
    if sub == wasm.SimdF64x2ReplaceLane {
        vec := self.ReadXmm(vec_v, wasm_ir.IrType.V128, XmmScratch)
        val := self.ReadXmm(scalar_v, wasm_ir.IrType.F64, XmmScratch2)
        dst := self.DstXmmOr(res, XmmScratch)
        if self.UseAvx() {
            if lane == 0 {
                self.code.enc.Vmovsd(dst, vec, val)
            } else {
                self.code.enc.Vmovlhps(dst, vec, val)
            }
        } else {
            if dst == val && dst != vec {
                self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch2, val)
                self.code.enc.SseMov(masm_x64.VecMove.Movaps, dst, vec)
                if lane == 0 {
                    self.code.enc.MovsdXX(dst, XmmScratch2)
                } else {
                    self.code.enc.Movlhps(dst, XmmScratch2)
                }
            } else {
                self.VecMov(dst, vec)
                if lane == 0 {
                    self.code.enc.MovsdXX(dst, val)
                } else {
                    self.code.enc.Movlhps(dst, val)
                }
            }
        }
        self.StoreXmm(res, wasm_ir.IrType.V128, dst)
        return
    }
    width: u32 = match sub {
        wasm.SimdI8x16ReplaceLane { 1 }
        wasm.SimdI16x8ReplaceLane { 2 }
        wasm.SimdI32x4ReplaceLane { 4 }
        _ { 8 }
    }
    gpr_w := if width == 8 { masm_x64.Width.W64 } else { masm_x64.Width.W32 }
    val := self.ReadGpr(scalar_v, gpr_w, RegScratch)
    vec := self.ReadXmm(vec_v, wasm_ir.IrType.V128, XmmScratch2)
    dst := self.DstXmmOr(res, XmmScratch2)
    self.EmitO2InsertLaneFromGpr(dst, vec, val, width, lane)
    self.StoreXmm(res, wasm_ir.IrType.V128, dst)
}

O2.EmitO2SimdShuffle(mut self, res: wasm_ir.ValId, v0: wasm_ir.ValId, v1: wasm_ir.ValId, cid: u64): WasmCompileError!void {
    if cid >= Cast[u64](self.f.consts128.Len()) {
        fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "SimdShuffle const128_id out of bounds")
    }
    lanes := self.f.consts128[Cast[int](cid)].ToBytes()
    a := self.ReadXmm(v0, wasm_ir.IrType.V128, XmmScratch)
    b := self.ReadXmm(v1, wasm_ir.IrType.V128, XmmScratch2)
    dst := self.DstXmmOr(res, XmmScratch)
    if self.opts.features.Has(cpu.Feature.Ssse3) {
        var ma: [16]u8 = [0x80; 16]
        var mb: [16]u8 = [0x80; 16]
        for i in 0..16 {
            l := lanes[i]
            if l < 16 {
                ma[i] = l
            } else {
                mb[i] = l - 16
            }
        }
        ma_lbl := self.code.enc.Const128(ReadLeU64(ma[0..8]), ReadLeU64(ma[8..16]))
        mb_lbl := self.code.enc.Const128(ReadLeU64(mb[0..8]), ReadLeU64(mb[8..16]))
        // Compute into `XmmScratch` and `XmmScratch2` first -> 100% alias-safe even if `dst == b` or `a == b`!
        self.VecBinM(masm_x64.VecOp.Pshufb, XmmScratch, a, masm_x64.Mem.Rip(ma_lbl))
        self.VecBinM(masm_x64.VecOp.Pshufb, XmmScratch2, b, masm_x64.Mem.Rip(mb_lbl))
        self.VecBin(masm_x64.VecOp.Por, dst, XmmScratch, XmmScratch2)
        self.StoreXmm(res, wasm_ir.IrType.V128, dst)
        return
    }
    // Baseline SSE2 fallback via TempA, TempB, TempC.
    self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempA), a)
    self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempB), b)
    for i in 0..16 {
        l := lanes[i]
        src_off := if l < 16 { OffFrameTempA + i32(l) } else { OffFrameTempB + i32(l - 16) }
        dst_off := OffFrameTempC + Trunc[i32](i)
        self.code.enc.MovRM(masm_x64.Width.W8, RegScratch, MemOff(RegFp, src_off))
        self.code.enc.MovMR(masm_x64.Width.W8, MemOff(RegFp, dst_off), RegScratch)
    }
    self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, dst, MemOff(RegFp, OffFrameTempC))
    self.StoreXmm(res, wasm_ir.IrType.V128, dst)
}

O2.EmitO2SimdBitselect(mut self, res: wasm_ir.ValId, v1_v: wasm_ir.ValId, v2_v: wasm_ir.ValId, c_v: wasm_ir.ValId) {
    // `(v1 & c) | (~c & v2)`: stage `c` in `XmmScratch2`, `v1` in `XmmScratch`, never mutating live inputs!
    self.LoadXmmInto(XmmScratch2, c_v, wasm_ir.IrType.V128)
    self.LoadXmmInto(XmmScratch, v1_v, wasm_ir.IrType.V128)
    self.VecBin(masm_x64.VecOp.Pand, XmmScratch, XmmScratch, XmmScratch2)
    // Load `v2` (from reg or spill via `OffFrameTempA`? Wait: if `v2` is spilled, read into `TempA`? No, `VecBinM` reads `[rbp+off]` directly!)
    v2_loc := self.ValLoc(v2_v)
    if v2_loc.kind == O2LocKind.Xmm {
        self.VecBin(masm_x64.VecOp.Pandn, XmmScratch2, XmmScratch2, v2_loc.xmm)
    } else if v2_loc.kind == O2LocKind.Spill16 {
        self.VecBinM(masm_x64.VecOp.Pandn, XmmScratch2, XmmScratch2, MemOff(RegFp, v2_loc.rbp_off))
    } else {
        self.VecBin(masm_x64.VecOp.Pxor, XmmScratch2, XmmScratch2, XmmScratch2)
    }
    dst := self.DstXmmOr(res, XmmScratch)
    self.VecBin(masm_x64.VecOp.Por, dst, XmmScratch, XmmScratch2)
    self.StoreXmm(res, wasm_ir.IrType.V128, dst)
}

O2.EmitO2SimdTest(mut self, res: wasm_ir.ValId, vec_v: wasm_ir.ValId, sub: u32) {
    v := self.ReadXmm(vec_v, wasm_ir.IrType.V128, XmmScratch2)
    dst := self.DstGprOr(res, RegScratch)
    match sub {
        wasm.SimdV128AnyTrue {
            if self.UseAvx() {
                self.code.enc.Vptest(masm_x64.VecLen.L128, v, v)
                self.code.enc.SetccR(masm_x64.Cond.Ne, dst)
                self.code.enc.MovzxRR(masm_x64.Width.W32, dst, masm_x64.Width.W8, dst)
            } else if self.opts.features.Has(cpu.Feature.Sse41) {
                self.code.enc.Ptest(v, v)
                self.code.enc.SetccR(masm_x64.Cond.Ne, dst)
                self.code.enc.MovzxRR(masm_x64.Width.W32, dst, masm_x64.Width.W8, dst)
            } else {
                self.code.enc.SseRR(masm_x64.VecOp.Pxor, XmmScratch, XmmScratch)
                self.code.enc.SseRR(masm_x64.VecOp.Pcmpeqb, XmmScratch, v)
                self.code.enc.MovmskRX(masm_x64.VecMask.Pmovmskb, dst, XmmScratch)
                self.code.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, dst, 0xFFFF)
                self.code.enc.SetccR(masm_x64.Cond.Ne, dst)
                self.code.enc.MovzxRR(masm_x64.Width.W32, dst, masm_x64.Width.W8, dst)
            }
        }
        wasm.SimdI8x16Bitmask { self.VecMovmsk(masm_x64.VecMask.Pmovmskb, dst, v) }
        wasm.SimdI16x8Bitmask {
            self.VecBin(masm_x64.VecOp.Packsswb, XmmScratch, v, v)
            self.VecMovmsk(masm_x64.VecMask.Pmovmskb, dst, XmmScratch)
            self.code.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, dst, 0xFF)
        }
        wasm.SimdI32x4Bitmask { self.VecMovmsk(masm_x64.VecMask.Movmskps, dst, v) }
        wasm.SimdI64x2Bitmask { self.VecMovmsk(masm_x64.VecMask.Movmskpd, dst, v) }
        _ {
            // `all_true` (`i8x16`, `i16x8`, `i32x4`, `i64x2`): `pcmpeq*(0, v)` -> `pmovmskb == 0`!
            self.VecBin(masm_x64.VecOp.Pxor, XmmScratch, XmmScratch, XmmScratch)
            if sub == wasm.SimdI8x16AllTrue {
                self.VecBin(masm_x64.VecOp.Pcmpeqb, XmmScratch, XmmScratch, v)
            } else if sub == wasm.SimdI16x8AllTrue {
                self.VecBin(masm_x64.VecOp.Pcmpeqw, XmmScratch, XmmScratch, v)
            } else if sub == wasm.SimdI32x4AllTrue {
                self.VecBin(masm_x64.VecOp.Pcmpeqd, XmmScratch, XmmScratch, v)
            } else {
                // `i64x2.all_true`: `pcmpeqq(0, v)`
                if self.opts.features.Has(cpu.Feature.Sse41) {
                    self.VecBin(masm_x64.VecOp.Pcmpeqq, XmmScratch, XmmScratch, v)
                } else {
                    self.code.enc.SseRR(masm_x64.VecOp.Pcmpeqd, XmmScratch, v)
                    self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempA), XmmScratch)
                    self.code.enc.SseShufRR(masm_x64.VecShuf.Pshufd, XmmScratch, XmmScratch, 0xB1)
                    self.code.enc.SseRM(masm_x64.VecOp.Pand, XmmScratch, MemOff(RegFp, OffFrameTempA))
                }
            }
            self.VecMovmsk(masm_x64.VecMask.Pmovmskb, dst, XmmScratch)
            self.code.enc.TestRR(masm_x64.Width.W32, dst, dst)
            self.code.enc.SetccR(masm_x64.Cond.E, dst)
            self.code.enc.MovzxRR(masm_x64.Width.W32, dst, masm_x64.Width.W8, dst)
        }
    }
    self.StoreGpr(res, masm_x64.Width.W32, dst)
}

// --- Float Vector Helpers (Called by `EmitO2SimdUnary` & `EmitO2SimdBinary`) ---

O2.EmitO2SimdFpCmp(mut self, res: wasm_ir.ValId, v0: wasm_ir.ValId, v1: wasm_ir.ValId, sub: u32) {
    is_f32 := sub <= wasm.SimdF32x4Ge
    cmp_op := if is_f32 { masm_x64.VecCmp.Cmpps } else { masm_x64.VecCmp.Cmppd }
    swap := sub == wasm.SimdF32x4Gt || sub == wasm.SimdF32x4Ge || sub == wasm.SimdF64x2Gt || sub == wasm.SimdF64x2Ge
    pred := match sub {
        wasm.SimdF32x4Eq | wasm.SimdF64x2Eq { masm_x64.CmpPred.Eq }
        wasm.SimdF32x4Ne | wasm.SimdF64x2Ne { masm_x64.CmpPred.Neq }
        wasm.SimdF32x4Lt | wasm.SimdF32x4Gt | wasm.SimdF64x2Lt | wasm.SimdF64x2Gt { masm_x64.CmpPred.Lt }
        _ { masm_x64.CmpPred.Le }
    }
    a := self.ReadXmm(v0, wasm_ir.IrType.V128, XmmScratch)
    b := self.ReadXmm(v1, wasm_ir.IrType.V128, XmmScratch2)
    dst := self.DstXmmOr(res, XmmScratch)
    if swap {
        self.VecCmp(cmp_op, pred, dst, b, a)
    } else {
        self.VecCmp(cmp_op, pred, dst, a, b)
    }
    self.StoreXmm(res, wasm_ir.IrType.V128, dst)
}

O2.EmitO2SimdFpRound(mut self, res: wasm_ir.ValId, v0: wasm_ir.ValId, is_f32: bool, mode: masm_x64.RoundMode) {
    if self.UseAvx() {
        src := self.ReadXmm(v0, wasm_ir.IrType.V128, XmmScratch)
        dst := self.DstXmmOr(res, XmmScratch)
        if is_f32 {
            self.code.enc.Vroundps(mode, masm_x64.VecLen.L128, dst, src)
        } else {
            self.code.enc.Vroundpd(mode, masm_x64.VecLen.L128, dst, src)
        }
        self.StoreXmm(res, wasm_ir.IrType.V128, dst)
        return
    }
    if self.opts.features.Has(cpu.Feature.Sse41) {
        src := self.ReadXmm(v0, wasm_ir.IrType.V128, XmmScratch)
        dst := self.DstXmmOr(res, XmmScratch)
        if is_f32 {
            self.code.enc.Roundps(mode, dst, src)
        } else {
            self.code.enc.Roundpd(mode, dst, src)
        }
        self.StoreXmm(res, wasm_ir.IrType.V128, dst)
        return
    }
    // Baseline SSE2 fallback: store vector to `TempB`, round each lane in `XmmScratch2` (using `TempA` & `XmmScratch`)!
    src := self.ReadXmm(v0, wasm_ir.IrType.V128, XmmScratch2)
    self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempB), src)
    lanes := if is_f32 { 4 } else { 2 }
    stride: i32 = if is_f32 { 4 } else { 8 }
    mv := if is_f32 { masm_x64.VecMove.Movss } else { masm_x64.VecMove.Movsd }
    for i in 0..lanes {
        off := OffFrameTempB + Trunc[i32](i) * stride
        self.code.enc.SseLoad(mv, XmmScratch2, MemOff(RegFp, off))
        self.EmitO2FpRoundSse2InPlace(XmmScratch2, is_f32, mode)
        self.code.enc.SseStore(mv, MemOff(RegFp, off), XmmScratch2)
    }
    dst := self.DstXmmOr(res, XmmScratch2)
    self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, dst, MemOff(RegFp, OffFrameTempB))
    self.StoreXmm(res, wasm_ir.IrType.V128, dst)
}

// Branchless NaN-canonicalizing and `±0.0`-exact `f32x4`/`f64x2` `min`/`max` using zero extra allocatable XMMs!
O2.EmitO2SimdFpMinMax(mut self, res: wasm_ir.ValId, v0: wasm_ir.ValId, v1: wasm_ir.ValId, is_f32: bool, is_min: bool) {
    a := self.ReadXmm(v0, wasm_ir.IrType.V128, XmmScratch)
    b := self.ReadXmm(v1, wasm_ir.IrType.V128, XmmScratch2)
    // Save `t_nan = cmpunord(a, b)` into `TempA`, `t2 = min/max(b, a)` into `TempB`, compute `XmmScratch = min/max(a, b)`.
    cmp_op := if is_f32 { masm_x64.VecCmp.Cmpps } else { masm_x64.VecCmp.Cmppd }
    mm_op := if is_f32 {
        if is_min { masm_x64.VecOp.Minps } else { masm_x64.VecOp.Maxps }
    } else {
        if is_min { masm_x64.VecOp.Minpd } else { masm_x64.VecOp.Maxpd }
    }
    comb_op := if is_f32 {
        if is_min { masm_x64.VecOp.Orps } else { masm_x64.VecOp.Andps }
    } else {
        if is_min { masm_x64.VecOp.Orpd } else { masm_x64.VecOp.Andpd }
    }
    andn_op := if is_f32 { masm_x64.VecOp.Andnps } else { masm_x64.VecOp.Andnpd }
    and_op := if is_f32 { masm_x64.VecOp.Andps } else { masm_x64.VecOp.Andpd }
    or_op := if is_f32 { masm_x64.VecOp.Orps } else { masm_x64.VecOp.Orpd }

    // Preserve `a` and `b` in `TempA`/`TempB` so `XmmScratch`/`XmmScratch2` are 100% free!
    self.VecStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempA), a)
    self.VecStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempB), b)
    self.VecLoad(masm_x64.VecMove.Movdqa, XmmScratch, MemOff(RegFp, OffFrameTempA))
    self.VecLoad(masm_x64.VecMove.Movdqa, XmmScratch2, MemOff(RegFp, OffFrameTempB))

    // `TempC = cmpunord(a, b)`
    self.VecCmp(cmp_op, masm_x64.CmpPred.Unord, XmmScratch, XmmScratch, XmmScratch2)
    self.VecStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempC), XmmScratch)

    // `XmmScratch = min/max(a, b)`, `XmmScratch2 = min/max(b, a)` -> combine!
    self.VecLoad(masm_x64.VecMove.Movdqa, XmmScratch, MemOff(RegFp, OffFrameTempA))
    self.VecBin(mm_op, XmmScratch, XmmScratch, XmmScratch2)
    self.VecBinM(mm_op, XmmScratch2, XmmScratch2, MemOff(RegFp, OffFrameTempA))
    self.VecBin(comb_op, XmmScratch, XmmScratch, XmmScratch2)

    // Blend canonical QNaN where `TempC` is all-1s.
    qnan_lo := if is_f32 { F32x4QNaNLo } else { F64x2QNaNLo }
    qnan_lbl := self.code.enc.Const128(qnan_lo, qnan_lo)
    self.VecLoad(masm_x64.VecMove.Movdqa, XmmScratch2, MemOff(RegFp, OffFrameTempC))
    self.VecBin(andn_op, XmmScratch, XmmScratch2, XmmScratch)
    self.VecBinM(and_op, XmmScratch2, XmmScratch2, masm_x64.Mem.Rip(qnan_lbl))
    dst := self.DstXmmOr(res, XmmScratch)
    self.VecBin(or_op, dst, XmmScratch, XmmScratch2)
    self.StoreXmm(res, wasm_ir.IrType.V128, dst)
}

O2.EmitO2SimdTruncSatF32x4(mut self, res: wasm_ir.ValId, v0: wasm_ir.ValId, signed: bool) {
    self.LoadXmmInto(XmmScratch2, v0, wasm_ir.IrType.V128)
    dst := self.DstXmmOr(res, XmmScratch2)
    if signed {
        self.VecCmp(masm_x64.VecCmp.Cmpps, masm_x64.CmpPred.Eq, XmmScratch, XmmScratch2, XmmScratch2)
        self.VecBin(masm_x64.VecOp.Andps, XmmScratch2, XmmScratch2, XmmScratch)
        two31 := self.code.enc.Const128(F32x4Two31Lo, F32x4Two31Lo)
        self.VecCmpM(masm_x64.VecCmp.Cmpps, masm_x64.CmpPred.Nlt, XmmScratch, XmmScratch2, masm_x64.Mem.Rip(two31))
        self.VecUn(masm_x64.VecUn.Cvttps2dq, XmmScratch2, XmmScratch2)
        self.VecBin(masm_x64.VecOp.Pxor, dst, XmmScratch2, XmmScratch)
        self.StoreXmm(res, wasm_ir.IrType.V128, dst)
        return
    }
    // Unsigned `i32x4.trunc_sat_f32x4_u` using `TempA`, `TempB`, `TempC`.
    self.VecBin(masm_x64.VecOp.Xorps, XmmScratch, XmmScratch, XmmScratch)
    self.VecBin(masm_x64.VecOp.Maxps, XmmScratch2, XmmScratch2, XmmScratch)
    two31 := self.code.enc.Const128(F32x4Two31Lo, F32x4Two31Lo)
    two32 := self.code.enc.Const128(F32x4Two32Lo, F32x4Two32Lo)
    sign32 := self.code.enc.Const128(F32x4SignLo, F32x4SignLo)
    // `TempB = ge31`, `TempC = ge32`
    self.VecCmpM(masm_x64.VecCmp.Cmpps, masm_x64.CmpPred.Nlt, XmmScratch, XmmScratch2, masm_x64.Mem.Rip(two31))
    self.VecStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempB), XmmScratch)
    self.VecCmpM(masm_x64.VecCmp.Cmpps, masm_x64.CmpPred.Nlt, XmmScratch, XmmScratch2, masm_x64.Mem.Rip(two32))
    self.VecStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempC), XmmScratch)
    // `XmmScratch = r_hi = (cvttps2dq(x - 2^31) ^ 0x8000_0000) & ge31`
    self.VecBinM(masm_x64.VecOp.Subps, XmmScratch, XmmScratch2, masm_x64.Mem.Rip(two31))
    self.VecUn(masm_x64.VecUn.Cvttps2dq, XmmScratch, XmmScratch)
    self.VecBinM(masm_x64.VecOp.Pxor, XmmScratch, XmmScratch, masm_x64.Mem.Rip(sign32))
    self.VecBinM(masm_x64.VecOp.Pand, XmmScratch, XmmScratch, MemOff(RegFp, OffFrameTempB))
    // `XmmScratch2 = (~ge31 & cvttps2dq(x)) | r_hi` (stage `cvttps2dq(x)` in `TempA` so spilled `dst == XmmScratch2` never clobbers it!)
    self.VecUn(masm_x64.VecUn.Cvttps2dq, XmmScratch2, XmmScratch2)
    self.VecStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempA), XmmScratch2)
    self.VecLoad(masm_x64.VecMove.Movdqa, XmmScratch2, MemOff(RegFp, OffFrameTempB))
    self.VecBinM(masm_x64.VecOp.Pandn, XmmScratch2, XmmScratch2, MemOff(RegFp, OffFrameTempA))
    self.VecBin(masm_x64.VecOp.Por, XmmScratch2, XmmScratch2, XmmScratch)
    self.VecBinM(masm_x64.VecOp.Por, dst, XmmScratch2, MemOff(RegFp, OffFrameTempC))
    self.StoreXmm(res, wasm_ir.IrType.V128, dst)
}

O2.EmitO2SimdTruncSatF64x2(mut self, res: wasm_ir.ValId, v0: wasm_ir.ValId, signed: bool) {
    self.LoadXmmInto(XmmScratch2, v0, wasm_ir.IrType.V128)
    dst := self.DstXmmOr(res, XmmScratch2)
    if signed {
        self.VecCmp(masm_x64.VecCmp.Cmppd, masm_x64.CmpPred.Eq, XmmScratch, XmmScratch2, XmmScratch2)
        self.VecBin(masm_x64.VecOp.Andpd, XmmScratch2, XmmScratch2, XmmScratch)
        max_lbl := self.code.enc.Const128(F64x2MaxI32Lo, F64x2MaxI32Lo)
        min_lbl := self.code.enc.Const128(F64x2MinI32Lo, F64x2MinI32Lo)
        self.VecBinM(masm_x64.VecOp.Minpd, XmmScratch2, XmmScratch2, masm_x64.Mem.Rip(max_lbl))
        self.VecBinM(masm_x64.VecOp.Maxpd, XmmScratch2, XmmScratch2, masm_x64.Mem.Rip(min_lbl))
        self.VecUn(masm_x64.VecUn.Cvttpd2dq, dst, XmmScratch2)
        self.StoreXmm(res, wasm_ir.IrType.V128, dst)
        return
    }
    self.VecBin(masm_x64.VecOp.Xorpd, XmmScratch, XmmScratch, XmmScratch)
    self.VecBin(masm_x64.VecOp.Maxpd, XmmScratch2, XmmScratch2, XmmScratch)
    maxu_lbl := self.code.enc.Const128(F64x2MaxU32Lo, F64x2MaxU32Lo)
    two31_lbl := self.code.enc.Const128(F64x2Two31Lo, F64x2Two31Lo)
    bit31_lo_lbl := self.code.enc.Const128(F32x4SignLo, 0)
    self.VecBinM(masm_x64.VecOp.Minpd, XmmScratch2, XmmScratch2, masm_x64.Mem.Rip(maxu_lbl))
    self.VecCmpM(masm_x64.VecCmp.Cmppd, masm_x64.CmpPred.Nlt, XmmScratch, XmmScratch2, masm_x64.Mem.Rip(two31_lbl))
    self.VecStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempA), XmmScratch)
    self.VecBinM(masm_x64.VecOp.Andpd, XmmScratch, XmmScratch, masm_x64.Mem.Rip(two31_lbl))
    self.VecBin(masm_x64.VecOp.Subpd, XmmScratch2, XmmScratch2, XmmScratch)
    self.VecUn(masm_x64.VecUn.Cvttpd2dq, XmmScratch2, XmmScratch2)
    self.VecLoad(masm_x64.VecMove.Movdqa, XmmScratch, MemOff(RegFp, OffFrameTempA))
    self.VecShuf(masm_x64.VecShuf.Pshufd, XmmScratch, XmmScratch, 0x08)
    self.VecBinM(masm_x64.VecOp.Pand, XmmScratch, XmmScratch, masm_x64.Mem.Rip(bit31_lo_lbl))
    self.VecBin(masm_x64.VecOp.Pxor, dst, XmmScratch2, XmmScratch)
    self.StoreXmm(res, wasm_ir.IrType.V128, dst)
}

O2.EmitO2SimdConvertF32x4U(mut self, res: wasm_ir.ValId, v0: wasm_ir.ValId) {
    src := self.ReadXmm(v0, wasm_ir.IrType.V128, XmmScratch2)
    self.VecShiftI(masm_x64.VecShiftImm.Psrld, XmmScratch, src, 16)
    self.VecShiftI(masm_x64.VecShiftImm.Pslld, XmmScratch2, src, 16)
    self.VecShiftI(masm_x64.VecShiftImm.Psrld, XmmScratch2, XmmScratch2, 16)
    self.VecUn(masm_x64.VecUn.Cvtdq2ps, XmmScratch2, XmmScratch2)
    self.VecUn(masm_x64.VecUn.Cvtdq2ps, XmmScratch, XmmScratch)
    two16 := self.code.enc.Const128(F32x4Two16Lo, F32x4Two16Lo)
    self.VecBinM(masm_x64.VecOp.Mulps, XmmScratch, XmmScratch, masm_x64.Mem.Rip(two16))
    dst := self.DstXmmOr(res, XmmScratch2)
    self.VecBin(masm_x64.VecOp.Addps, dst, XmmScratch2, XmmScratch)
    self.StoreXmm(res, wasm_ir.IrType.V128, dst)
}

O2.EmitO2SimdConvertF64x2U(mut self, res: wasm_ir.ValId, v0: wasm_ir.ValId) {
    src := self.ReadXmm(v0, wasm_ir.IrType.V128, XmmScratch2)
    exp_lbl := self.code.enc.Const128(0x4330_0000_4330_0000, 0x4330_0000_4330_0000)
    sub_lbl := self.code.enc.Const128(F64x2Two52Lo, F64x2Two52Lo)
    dst := self.DstXmmOr(res, XmmScratch2)
    self.VecBinM(masm_x64.VecOp.Punpckldq, dst, src, masm_x64.Mem.Rip(exp_lbl))
    self.VecBinM(masm_x64.VecOp.Subpd, dst, dst, masm_x64.Mem.Rip(sub_lbl))
    self.StoreXmm(res, wasm_ir.IrType.V128, dst)
}
