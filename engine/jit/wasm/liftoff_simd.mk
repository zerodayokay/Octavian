// Tier 1 `Glint-Wasm` SIMD128 (`0xFD`) lowering — Part 1:
// Dispatch, vector memory loads/stores/splats/lanes/zero (0..11, 84..93), v128.const, shuffle, swizzle,
// splats, extract/replace lane (12..34), bitwise (77..83), float compares/arith/min/max/pmin/pmax/round/converts
// (65..76, 94..95, 103..106, 116..117, 122, 148, 224..255).

import masm_x64
import oct_front.wasm
import oct_platform.cpu

// Packed 128-bit IEEE 754 float constants (duplicated across lanes).
const F32x4AbsLo: u64 = 0x7FFF_FFFF_7FFF_FFFF
const F32x4SignLo: u64 = 0x8000_0000_8000_0000
const F32x4QNaNLo: u64 = 0x7FC0_0000_7FC0_0000
const F32x4Two31Lo: u64 = 0x4F00_0000_4F00_0000
const F32x4Two32Lo: u64 = 0x4F80_0000_4F80_0000
const F32x4Two16Lo: u64 = 0x4780_0000_4780_0000

const F64x2AbsLo: u64 = 0x7FFF_FFFF_FFFF_FFFF
const F64x2SignLo: u64 = 0x8000_0000_0000_0000
const F64x2QNaNLo: u64 = 0x7FF8_0000_0000_0000
const F64x2Two31Lo: u64 = 0x41E0_0000_0000_0000
const F64x2MaxI32Lo: u64 = 0x41DF_FFFF_FFC0_0000 // 2147483647.0
const F64x2MinI32Lo: u64 = 0xC1E0_0000_0000_0000 // -2147483648.0
const F64x2MaxU32Lo: u64 = 0x41EF_FFFF_FFE0_0000 // 4294967295.0
const F64x2Two52Lo: u64 = 0x4330_0000_0000_0000

// --- Master SIMD128 (`0xFD`) Dispatch ---

Liftoff.EmitSimdOp(mut self, r: mut wasm.BinaryReader, sub: u32): WasmCompileError!void {
    // 1. Vector memory ops (`0..11`, `84..93`).
    if sub <= wasm.SimdV128Store || (sub >= wasm.SimdV128Load8Lane && sub <= wasm.SimdV128Load64Zero) {
        try self.EmitSimdMemOp(r, sub)
        return
    }
    match sub {
        wasm.SimdV128Const { try self.EmitSimdConst(r) }
        wasm.SimdI8x16Shuffle { try self.EmitSimdShuffle(r) }
        wasm.SimdI8x16Swizzle { try self.EmitSimdSwizzle() }
        wasm.SimdI8x16Splat | wasm.SimdI16x8Splat | wasm.SimdI32x4Splat | wasm.SimdI64x2Splat | wasm.SimdF32x4Splat | wasm.SimdF64x2Splat {
            try self.EmitSimdSplat(sub)
        }
        wasm.SimdI8x16ExtractLaneS | wasm.SimdI8x16ExtractLaneU | wasm.SimdI16x8ExtractLaneS | wasm.SimdI16x8ExtractLaneU |
            wasm.SimdI32x4ExtractLane | wasm.SimdI64x2ExtractLane | wasm.SimdF32x4ExtractLane | wasm.SimdF64x2ExtractLane {
            lane := r.ReadByte() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad simd extract lane") }
            try self.EmitSimdExtractLane(sub, lane)
        }
        wasm.SimdI8x16ReplaceLane | wasm.SimdI16x8ReplaceLane | wasm.SimdI32x4ReplaceLane |
            wasm.SimdI64x2ReplaceLane | wasm.SimdF32x4ReplaceLane | wasm.SimdF64x2ReplaceLane {
            lane := r.ReadByte() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad simd replace lane") }
            try self.EmitSimdReplaceLane(sub, lane)
        }
        // Float vector comparisons (`65..76`).
        wasm.SimdF32x4Eq | wasm.SimdF32x4Ne | wasm.SimdF32x4Lt | wasm.SimdF32x4Gt | wasm.SimdF32x4Le | wasm.SimdF32x4Ge |
            wasm.SimdF64x2Eq | wasm.SimdF64x2Ne | wasm.SimdF64x2Lt | wasm.SimdF64x2Gt | wasm.SimdF64x2Le | wasm.SimdF64x2Ge {
            try self.EmitSimdFpCmp(sub)
        }
        // Bitwise ops & `v128.any_true` (`77..83`).
        wasm.SimdV128Not {
            v := try self.PopToXmmMut()
            self.code.enc.SseRR(masm_x64.VecOp.Pcmpeqd, XmmScratch, XmmScratch)
            self.code.enc.SseRR(masm_x64.VecOp.Pxor, v, XmmScratch)
            try self.PushXmm(wasm.ValType.V128, v)
        }
        wasm.SimdV128And { try self.EmitSimdBinSimple(masm_x64.VecOp.Pand) }
        wasm.SimdV128Andnot {
            // Wasm `v128.andnot(a, b) = a & ~b`; x86 `pandn dst, src = ~dst & src`, so `pandn b, a`!
            b := try self.PopToXmmMut()
            a := try self.PopToXmmRead()
            self.code.enc.SseRR(masm_x64.VecOp.Pandn, b, a)
            try self.PushXmm(wasm.ValType.V128, b)
        }
        wasm.SimdV128Or { try self.EmitSimdBinSimple(masm_x64.VecOp.Por) }
        wasm.SimdV128Xor { try self.EmitSimdBinSimple(masm_x64.VecOp.Pxor) }
        wasm.SimdV128Bitselect {
            // `bitselect(v1, v2, c) = (v1 & c) | (v2 & ~c)`.
            c := try self.PopToXmmMut()
            v2 := try self.PopToXmmRead()
            v1 := try self.PopToXmmMut()
            self.code.enc.SseRR(masm_x64.VecOp.Pand, v1, c)
            self.code.enc.SseRR(masm_x64.VecOp.Pandn, c, v2)
            self.code.enc.SseRR(masm_x64.VecOp.Por, v1, c)
            try self.PushXmm(wasm.ValType.V128, v1)
        }
        wasm.SimdV128AnyTrue {
            v := try self.PopToXmmRead()
            dst := self.AllocGpr()
            if self.opts.features.Has(cpu.Feature.Sse41) {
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
            try self.PushGpr(wasm.ValType.I32, dst)
        }
        // Float demote/promote (`94..95`).
        wasm.SimdF32x4DemoteF64x2Zero {
            v := try self.PopToXmmMut()
            self.code.enc.SseUnRR(masm_x64.VecUn.Cvtpd2ps, v, v)
            try self.PushXmm(wasm.ValType.V128, v)
        }
        wasm.SimdF64x2PromoteLowF32x4 {
            v := try self.PopToXmmMut()
            self.code.enc.SseUnRR(masm_x64.VecUn.Cvtps2pd, v, v)
            try self.PushXmm(wasm.ValType.V128, v)
        }
        // Packed float rounding (`103..106`, `116..117`, `122`, `148`).
        wasm.SimdF32x4Ceil { try self.EmitSimdFpRound(true, masm_x64.RoundMode.Ceil) }
        wasm.SimdF32x4Floor { try self.EmitSimdFpRound(true, masm_x64.RoundMode.Floor) }
        wasm.SimdF32x4Trunc { try self.EmitSimdFpRound(true, masm_x64.RoundMode.Trunc) }
        wasm.SimdF32x4Nearest { try self.EmitSimdFpRound(true, masm_x64.RoundMode.Nearest) }
        wasm.SimdF64x2Ceil { try self.EmitSimdFpRound(false, masm_x64.RoundMode.Ceil) }
        wasm.SimdF64x2Floor { try self.EmitSimdFpRound(false, masm_x64.RoundMode.Floor) }
        wasm.SimdF64x2Trunc { try self.EmitSimdFpRound(false, masm_x64.RoundMode.Trunc) }
        wasm.SimdF64x2Nearest { try self.EmitSimdFpRound(false, masm_x64.RoundMode.Nearest) }

        // Float vector arithmetic & conversions (`224..255`).
        wasm.SimdF32x4Abs {
            v := try self.PopToXmmMut()
            lbl := self.code.enc.Const128(F32x4AbsLo, F32x4AbsLo)
            self.code.enc.SseRM(masm_x64.VecOp.Andps, v, masm_x64.Mem.Rip(lbl))
            try self.PushXmm(wasm.ValType.V128, v)
        }
        wasm.SimdF32x4Neg {
            v := try self.PopToXmmMut()
            lbl := self.code.enc.Const128(F32x4SignLo, F32x4SignLo)
            self.code.enc.SseRM(masm_x64.VecOp.Xorps, v, masm_x64.Mem.Rip(lbl))
            try self.PushXmm(wasm.ValType.V128, v)
        }
        wasm.SimdF32x4Sqrt {
            v := try self.PopToXmmMut()
            self.code.enc.SseUnRR(masm_x64.VecUn.Sqrtps, v, v)
            try self.PushXmm(wasm.ValType.V128, v)
        }
        wasm.SimdF32x4Add { try self.EmitSimdBinSimple(masm_x64.VecOp.Addps) }
        wasm.SimdF32x4Sub { try self.EmitSimdBinSimple(masm_x64.VecOp.Subps) }
        wasm.SimdF32x4Mul { try self.EmitSimdBinSimple(masm_x64.VecOp.Mulps) }
        wasm.SimdF32x4Div { try self.EmitSimdBinSimple(masm_x64.VecOp.Divps) }
        wasm.SimdF32x4Min { try self.EmitSimdFpMinMax(true, true) }
        wasm.SimdF32x4Max { try self.EmitSimdFpMinMax(true, false) }
        wasm.SimdF32x4Pmin {
            // `pmin(a, b) = (b < a) ? b : a` == x86 `minps b, a`!
            b := try self.PopToXmmMut()
            a := try self.PopToXmmRead()
            self.code.enc.SseRR(masm_x64.VecOp.Minps, b, a)
            try self.PushXmm(wasm.ValType.V128, b)
        }
        wasm.SimdF32x4Pmax {
            // `pmax(a, b) = (a < b) ? b : a` == x86 `maxps b, a`!
            b := try self.PopToXmmMut()
            a := try self.PopToXmmRead()
            self.code.enc.SseRR(masm_x64.VecOp.Maxps, b, a)
            try self.PushXmm(wasm.ValType.V128, b)
        }
        wasm.SimdF64x2Abs {
            v := try self.PopToXmmMut()
            lbl := self.code.enc.Const128(F64x2AbsLo, F64x2AbsLo)
            self.code.enc.SseRM(masm_x64.VecOp.Andpd, v, masm_x64.Mem.Rip(lbl))
            try self.PushXmm(wasm.ValType.V128, v)
        }
        wasm.SimdF64x2Neg {
            v := try self.PopToXmmMut()
            lbl := self.code.enc.Const128(F64x2SignLo, F64x2SignLo)
            self.code.enc.SseRM(masm_x64.VecOp.Xorpd, v, masm_x64.Mem.Rip(lbl))
            try self.PushXmm(wasm.ValType.V128, v)
        }
        wasm.SimdF64x2Sqrt {
            v := try self.PopToXmmMut()
            self.code.enc.SseUnRR(masm_x64.VecUn.Sqrtpd, v, v)
            try self.PushXmm(wasm.ValType.V128, v)
        }
        wasm.SimdF64x2Add { try self.EmitSimdBinSimple(masm_x64.VecOp.Addpd) }
        wasm.SimdF64x2Sub { try self.EmitSimdBinSimple(masm_x64.VecOp.Subpd) }
        wasm.SimdF64x2Mul { try self.EmitSimdBinSimple(masm_x64.VecOp.Mulpd) }
        wasm.SimdF64x2Div { try self.EmitSimdBinSimple(masm_x64.VecOp.Divpd) }
        wasm.SimdF64x2Min { try self.EmitSimdFpMinMax(false, true) }
        wasm.SimdF64x2Max { try self.EmitSimdFpMinMax(false, false) }
        wasm.SimdF64x2Pmin {
            b := try self.PopToXmmMut()
            a := try self.PopToXmmRead()
            self.code.enc.SseRR(masm_x64.VecOp.Minpd, b, a)
            try self.PushXmm(wasm.ValType.V128, b)
        }
        wasm.SimdF64x2Pmax {
            b := try self.PopToXmmMut()
            a := try self.PopToXmmRead()
            self.code.enc.SseRR(masm_x64.VecOp.Maxpd, b, a)
            try self.PushXmm(wasm.ValType.V128, b)
        }
        wasm.SimdI32x4TruncSatF32x4S { try self.EmitSimdTruncSatF32x4(true) }
        wasm.SimdI32x4TruncSatF32x4U { try self.EmitSimdTruncSatF32x4(false) }
        wasm.SimdF32x4ConvertI32x4S {
            v := try self.PopToXmmMut()
            self.code.enc.SseUnRR(masm_x64.VecUn.Cvtdq2ps, v, v)
            try self.PushXmm(wasm.ValType.V128, v)
        }
        wasm.SimdF32x4ConvertI32x4U { try self.EmitSimdConvertF32x4U() }
        wasm.SimdI32x4TruncSatF64x2SZero { try self.EmitSimdTruncSatF64x2(true) }
        wasm.SimdI32x4TruncSatF64x2UZero { try self.EmitSimdTruncSatF64x2(false) }
        wasm.SimdF64x2ConvertLowI32x4S {
            v := try self.PopToXmmMut()
            self.code.enc.SseUnRR(masm_x64.VecUn.Cvtdq2pd, v, v)
            try self.PushXmm(wasm.ValType.V128, v)
        }
        wasm.SimdF64x2ConvertLowI32x4U { try self.EmitSimdConvertF64x2U() }

        // Integer vector comparisons & arithmetic (`35..64`, `96..223`).
        _ {
            try self.EmitSimdIntOp(sub)
        }
    }
}

Liftoff.EmitSimdBinSimple(mut self, op: masm_x64.VecOp): WasmCompileError!void {
    rhs := try self.PopToXmmRead()
    lhs := try self.PopToXmmMut()
    self.code.enc.SseRR(op, lhs, rhs)
    try self.PushXmm(wasm.ValType.V128, lhs)
}

// --- SIMD128 Linear Memory Operations (`0..11`, `84..93`) ---

Liftoff.EmitSimdMemOp(mut self, r: mut wasm.BinaryReader, sub: u32): WasmCompileError!void {
    _ = r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad simd memarg align") }
    offset := r.ReadU32() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad simd memarg offset") }

    // 1. `v128.store` (16 bytes).
    if sub == wasm.SimdV128Store {
        val := try self.PopToXmmRead()
        idx := try self.PopToGprMut()
        mem_op := self.EmitMemAddr(idx, offset, 16)
        if self.opts.guarded_mem0 {
            try self.RecordHardwareTrap(TrapOutOfBounds)
        }
        self.code.enc.SseStore(masm_x64.VecMove.Movdqu, mem_op, val)
        return
    }

    // 2. `v128.load{8,16,32,64}_lane` (`84..87`).
    if sub >= wasm.SimdV128Load8Lane && sub <= wasm.SimdV128Load64Lane {
        lane := r.ReadByte() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad simd load_lane idx") }
        width: u32 = match sub {
            wasm.SimdV128Load8Lane { 1 }
            wasm.SimdV128Load16Lane { 2 }
            wasm.SimdV128Load32Lane { 4 }
            _ { 8 }
        }
        vec := try self.PopToXmmMut()
        idx := try self.PopToGprMut()
        mem_op := self.EmitMemAddr(idx, offset, width)
        // Load scalar into `idx` first so hardware trap occurs cleanly on the single linear-memory load!
        if self.opts.guarded_mem0 {
            try self.RecordHardwareTrap(TrapOutOfBounds)
        }
        match sub {
            wasm.SimdV128Load8Lane { self.code.enc.MovzxRM(masm_x64.Width.W32, idx, masm_x64.Width.W8, mem_op) }
            wasm.SimdV128Load16Lane { self.code.enc.MovzxRM(masm_x64.Width.W32, idx, masm_x64.Width.W16, mem_op) }
            wasm.SimdV128Load32Lane { self.code.enc.MovRM(masm_x64.Width.W32, idx, mem_op) }
            _ { self.code.enc.MovRM(masm_x64.Width.W64, idx, mem_op) }
        }
        self.EmitInsertLaneFromGpr(vec, idx, width, lane)
        try self.PushXmm(wasm.ValType.V128, vec)
        return
    }

    // 3. `v128.store{8,16,32,64}_lane` (`88..91`).
    if sub >= wasm.SimdV128Store8Lane && sub <= wasm.SimdV128Store64Lane {
        lane := r.ReadByte() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad simd store_lane idx") }
        width: u32 = match sub {
            wasm.SimdV128Store8Lane { 1 }
            wasm.SimdV128Store16Lane { 2 }
            wasm.SimdV128Store32Lane { 4 }
            _ { 8 }
        }
        vec := try self.PopToXmmRead()
        idx := try self.PopToGprMut()
        val_r := self.AllocGpr()
        self.PinGpr(val_r)
        self.EmitExtractLaneToGpr(val_r, vec, width, lane, false)
        mem_op := self.EmitMemAddr(idx, offset, width)
        if self.opts.guarded_mem0 {
            try self.RecordHardwareTrap(TrapOutOfBounds)
        }
        store_w := match width {
            1 { masm_x64.Width.W8 }
            2 { masm_x64.Width.W16 }
            4 { masm_x64.Width.W32 }
            _ { masm_x64.Width.W64 }
        }
        self.code.enc.MovMR(store_w, mem_op, val_r)
        return
    }

    // 4. Vector loads (`0..10`, `92..93`).
    width: u32 = match sub {
        wasm.SimdV128Load { 16 }
        wasm.SimdV128Load8Splat { 1 }
        wasm.SimdV128Load16Splat { 2 }
        wasm.SimdV128Load32Splat | wasm.SimdV128Load32Zero { 4 }
        _ { 8 }
    }
    idx := try self.PopToGprMut()
    dst := self.AllocXmm()
    mem_op := self.EmitMemAddr(idx, offset, width)
    if self.opts.guarded_mem0 {
        try self.RecordHardwareTrap(TrapOutOfBounds)
    }
    match sub {
        wasm.SimdV128Load { self.code.enc.SseLoad(masm_x64.VecMove.Movdqu, dst, mem_op) }
        wasm.SimdV128Load32Zero { self.code.enc.MovdXM(dst, mem_op) }
        wasm.SimdV128Load64Zero { self.code.enc.MovqXM(dst, mem_op) }
        wasm.SimdV128Load8Splat {
            self.code.enc.MovzxRM(masm_x64.Width.W32, idx, masm_x64.Width.W8, mem_op)
            self.EmitSplatGpr(dst, idx, 1)
        }
        wasm.SimdV128Load16Splat {
            self.code.enc.MovzxRM(masm_x64.Width.W32, idx, masm_x64.Width.W16, mem_op)
            self.EmitSplatGpr(dst, idx, 2)
        }
        wasm.SimdV128Load32Splat {
            self.code.enc.MovdXM(dst, mem_op)
            self.code.enc.SseShufRR(masm_x64.VecShuf.Pshufd, dst, dst, 0)
        }
        wasm.SimdV128Load64Splat {
            if self.opts.features.Has(cpu.Feature.Sse3) {
                self.code.enc.SseUnRM(masm_x64.VecUn.Movddup, dst, mem_op)
            } else {
                self.code.enc.MovqXM(dst, mem_op)
                self.code.enc.SseRR(masm_x64.VecOp.Punpcklqdq, dst, dst)
            }
        }
        wasm.SimdV128Load8x8S | wasm.SimdV128Load8x8U | wasm.SimdV128Load16x4S |
            wasm.SimdV128Load16x4U | wasm.SimdV128Load32x2S | wasm.SimdV128Load32x2U {
            self.code.enc.MovqXM(dst, mem_op)
            self.EmitSimdExtendLowInPlace(dst, sub)
        }
        _ { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "unknown simd memory opcode") }
    }
    try self.PushXmm(wasm.ValType.V128, dst)
}

// --- `v128.const`, `i8x16.shuffle`, `i8x16.swizzle`, `splat`, `extract_lane`, `replace_lane` ---

Liftoff.EmitSimdConst(mut self, r: mut wasm.BinaryReader): WasmCompileError!void {
    bs := r.ReadV128() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad v128.const immediate") }
    lo := ReadLeU64(bs[0..8])
    hi := ReadLeU64(bs[8..16])
    dst := self.AllocXmm()
    if lo == 0 && hi == 0 {
        self.code.enc.SseRR(masm_x64.VecOp.Pxor, dst, dst)
    } else {
        lbl := self.code.enc.Const128(lo, hi)
        self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, dst, masm_x64.Mem.Rip(lbl))
    }
    try self.PushXmm(wasm.ValType.V128, dst)
}

ReadLeU64(bs: []u8): u64 {
    var acc: u64 = 0
    for i in 0..8 {
        acc = acc | (u64(bs[i]) << Cast[u64](i * 8))
    }
    return acc
}

Liftoff.EmitSimdShuffle(mut self, r: mut wasm.BinaryReader): WasmCompileError!void {
    lanes := r.ReadV128() else { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "bad i8x16.shuffle immediate") }
    b := try self.PopToXmmRead()
    a := try self.PopToXmmMut()
    if self.opts.features.Has(cpu.Feature.Ssse3) {
        // Build two 16-byte `pshufb` masks: mask_a picks lanes < 16 (0x80 otherwise), mask_b picks lanes >= 16.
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
        self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, b)
        self.code.enc.SseRM(masm_x64.VecOp.Pshufb, a, masm_x64.Mem.Rip(ma_lbl))
        self.code.enc.SseRM(masm_x64.VecOp.Pshufb, XmmScratch, masm_x64.Mem.Rip(mb_lbl))
        self.code.enc.SseRR(masm_x64.VecOp.Por, a, XmmScratch)
        try self.PushXmm(wasm.ValType.V128, a)
        return
    }
    // Baseline SSE2 fallback: store `a` in TempA, `b` in TempB, gather 16 bytes into TempC, reload into `a`!
    self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempA), a)
    self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempB), b)
    for i in 0..16 {
        l := lanes[i]
        src_off := if l < 16 { OffFrameTempA + i32(l) } else { OffFrameTempB + i32(l - 16) }
        dst_off := OffFrameTempC + Trunc[i32](i)
        self.code.enc.MovRM(masm_x64.Width.W8, RegScratch, MemOff(RegFp, src_off))
        self.code.enc.MovMR(masm_x64.Width.W8, MemOff(RegFp, dst_off), RegScratch)
    }
    self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, a, MemOff(RegFp, OffFrameTempC))
    try self.PushXmm(wasm.ValType.V128, a)
}

Liftoff.EmitSimdSwizzle(mut self): WasmCompileError!void {
    idx := try self.PopToXmmMut()
    src := try self.PopToXmmMut()
    if self.opts.features.Has(cpu.Feature.Ssse3) {
        // `paddusb idx, 0x70`: lanes in `0..15` become `0x70..0x7F` (bit 7 = 0, low 4 bits unchanged!);
        // lanes in `16..255` saturate into `0x80..0xFF` (bit 7 = 1 -> `pshufb` outputs 0!).
        bias: u64 = 0x7070_7070_7070_7070
        bias_lbl := self.code.enc.Const128(bias, bias)
        self.code.enc.SseRM(masm_x64.VecOp.Paddusb, idx, masm_x64.Mem.Rip(bias_lbl))
        self.code.enc.SseRR(masm_x64.VecOp.Pshufb, src, idx)
        try self.PushXmm(wasm.ValType.V128, src)
        return
    }
    // Baseline SSE2 fallback: store `src` in TempA, `idx` in TempB, loop 16 bytes into TempC!
    self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempA), src)
    self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempB), idx)
    cnt := self.AllocGpr()
    self.PinGpr(cnt)
    val := self.AllocGpr()
    self.PinGpr(val)
    loop_lbl := self.code.enc.NewLabel()
    zero_lbl := self.code.enc.NewLabel()
    store_lbl := self.code.enc.NewLabel()
    self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, cnt, cnt)
    self.code.enc.Bind(loop_lbl)
    self.code.enc.MovzxRM(masm_x64.Width.W32, RegScratch, masm_x64.Width.W8, MemIdx(RegFp, cnt, masm_x64.Scale.S1, OffFrameTempB))
    self.code.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, RegScratch, 16)
    self.code.enc.Jcc(masm_x64.Cond.Ae, zero_lbl)
    self.code.enc.MovzxRM(masm_x64.Width.W32, val, masm_x64.Width.W8, MemIdx(RegFp, RegScratch, masm_x64.Scale.S1, OffFrameTempA))
    self.code.enc.Jmp(store_lbl)
    self.code.enc.Bind(zero_lbl)
    self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, val, val)
    self.code.enc.Bind(store_lbl)
    self.code.enc.MovMR(masm_x64.Width.W8, MemIdx(RegFp, cnt, masm_x64.Scale.S1, OffFrameTempC), val)
    self.code.enc.StepR(masm_x64.StepOp.Inc, masm_x64.Width.W32, cnt)
    self.code.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, cnt, 16)
    self.code.enc.Jcc(masm_x64.Cond.B, loop_lbl)
    self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, src, MemOff(RegFp, OffFrameTempC))
    try self.PushXmm(wasm.ValType.V128, src)
}

Liftoff.EmitSplatGpr(mut self, dst: masm_x64.Xmm, src: masm_x64.Gpr, elem_bytes: u32) {
    match elem_bytes {
        1 {
            self.code.enc.MovdXR(masm_x64.Width.W32, dst, src)
            if self.opts.features.Has(cpu.Feature.Ssse3) {
                self.code.enc.SseRR(masm_x64.VecOp.Pxor, XmmScratch, XmmScratch)
                self.code.enc.SseRR(masm_x64.VecOp.Pshufb, dst, XmmScratch)
            } else {
                self.code.enc.SseRR(masm_x64.VecOp.Punpcklbw, dst, dst)
                self.code.enc.SseShufRR(masm_x64.VecShuf.Pshuflw, dst, dst, 0)
                self.code.enc.SseShufRR(masm_x64.VecShuf.Pshufd, dst, dst, 0)
            }
        }
        2 {
            self.code.enc.MovdXR(masm_x64.Width.W32, dst, src)
            self.code.enc.SseShufRR(masm_x64.VecShuf.Pshuflw, dst, dst, 0)
            self.code.enc.SseShufRR(masm_x64.VecShuf.Pshufd, dst, dst, 0)
        }
        4 {
            self.code.enc.MovdXR(masm_x64.Width.W32, dst, src)
            self.code.enc.SseShufRR(masm_x64.VecShuf.Pshufd, dst, dst, 0)
        }
        _ {
            self.code.enc.MovdXR(masm_x64.Width.W64, dst, src)
            self.code.enc.SseRR(masm_x64.VecOp.Punpcklqdq, dst, dst)
        }
    }
}

Liftoff.EmitSimdSplat(mut self, sub: u32): WasmCompileError!void {
    match sub {
        wasm.SimdI8x16Splat {
            src := try self.PopToGprRead()
            dst := self.AllocXmm()
            self.EmitSplatGpr(dst, src, 1)
            try self.PushXmm(wasm.ValType.V128, dst)
        }
        wasm.SimdI16x8Splat {
            src := try self.PopToGprRead()
            dst := self.AllocXmm()
            self.EmitSplatGpr(dst, src, 2)
            try self.PushXmm(wasm.ValType.V128, dst)
        }
        wasm.SimdI32x4Splat {
            src := try self.PopToGprRead()
            dst := self.AllocXmm()
            self.EmitSplatGpr(dst, src, 4)
            try self.PushXmm(wasm.ValType.V128, dst)
        }
        wasm.SimdI64x2Splat {
            src := try self.PopToGprRead()
            dst := self.AllocXmm()
            self.EmitSplatGpr(dst, src, 8)
            try self.PushXmm(wasm.ValType.V128, dst)
        }
        wasm.SimdF32x4Splat {
            x := try self.PopToXmmMut()
            self.code.enc.SseShufRR(masm_x64.VecShuf.Pshufd, x, x, 0)
            try self.PushXmm(wasm.ValType.V128, x)
        }
        _ {
            x := try self.PopToXmmMut()
            self.code.enc.SseRR(masm_x64.VecOp.Punpcklqdq, x, x)
            try self.PushXmm(wasm.ValType.V128, x)
        }
    }
}

Liftoff.EmitExtractLaneToGpr(mut self, dst: masm_x64.Gpr, src: masm_x64.Xmm, elem_bytes: u32, lane: u8, signed: bool) {
    if elem_bytes == 1 {
        if self.opts.features.Has(cpu.Feature.Sse41) {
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
        self.code.enc.Pextrw(dst, src, lane)
        if signed {
            self.code.enc.MovsxRR(masm_x64.Width.W32, dst, masm_x64.Width.W16, dst)
        }
    } else if elem_bytes == 4 {
        if lane == 0 {
            self.code.enc.MovdRX(masm_x64.Width.W32, dst, src)
        } else if self.opts.features.Has(cpu.Feature.Sse41) {
            self.code.enc.Pextrd(dst, src, lane)
        } else {
            self.code.enc.SseShufRR(masm_x64.VecShuf.Pshufd, XmmScratch, src, lane)
            self.code.enc.MovdRX(masm_x64.Width.W32, dst, XmmScratch)
        }
    } else {
        if lane == 0 {
            self.code.enc.MovdRX(masm_x64.Width.W64, dst, src)
        } else if self.opts.features.Has(cpu.Feature.Sse41) {
            self.code.enc.Pextrq(dst, src, lane)
        } else {
            self.code.enc.Movhlps(XmmScratch, src)
            self.code.enc.MovdRX(masm_x64.Width.W64, dst, XmmScratch)
        }
    }
}

Liftoff.EmitInsertLaneFromGpr(mut self, vec: masm_x64.Xmm, val: masm_x64.Gpr, elem_bytes: u32, lane: u8) {
    if elem_bytes == 1 {
        if self.opts.features.Has(cpu.Feature.Sse41) {
            self.code.enc.Pinsrb(vec, val, lane)
            return
        }
        self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempA), vec)
        off := OffFrameTempA + i32(lane)
        self.code.enc.MovMR(masm_x64.Width.W8, MemOff(RegFp, off), val)
        self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, vec, MemOff(RegFp, OffFrameTempA))
    } else if elem_bytes == 2 {
        self.code.enc.Pinsrw(vec, val, lane)
    } else if elem_bytes == 4 {
        if self.opts.features.Has(cpu.Feature.Sse41) {
            self.code.enc.Pinsrd(vec, val, lane)
            return
        }
        self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempA), vec)
        off := OffFrameTempA + i32(lane) * 4
        self.code.enc.MovMR(masm_x64.Width.W32, MemOff(RegFp, off), val)
        self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, vec, MemOff(RegFp, OffFrameTempA))
    } else {
        if self.opts.features.Has(cpu.Feature.Sse41) {
            self.code.enc.Pinsrq(vec, val, lane)
            return
        }
        self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempA), vec)
        off := OffFrameTempA + i32(lane) * 8
        self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off), val)
        self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, vec, MemOff(RegFp, OffFrameTempA))
    }
}

Liftoff.EmitSimdExtractLane(mut self, sub: u32, lane: u8): WasmCompileError!void {
    if sub == wasm.SimdF32x4ExtractLane {
        v := try self.PopToXmmMut()
        if lane != 0 {
            self.code.enc.SseShufRR(masm_x64.VecShuf.Pshufd, v, v, lane)
        }
        try self.PushXmm(wasm.ValType.F32, v)
        return
    }
    if sub == wasm.SimdF64x2ExtractLane {
        v := try self.PopToXmmMut()
        if lane != 0 {
            self.code.enc.Movhlps(v, v)
        }
        try self.PushXmm(wasm.ValType.F64, v)
        return
    }
    src := try self.PopToXmmRead()
    dst := self.AllocGpr()
    match sub {
        wasm.SimdI8x16ExtractLaneS {
            self.EmitExtractLaneToGpr(dst, src, 1, lane, true)
            try self.PushGpr(wasm.ValType.I32, dst)
        }
        wasm.SimdI8x16ExtractLaneU {
            self.EmitExtractLaneToGpr(dst, src, 1, lane, false)
            try self.PushGpr(wasm.ValType.I32, dst)
        }
        wasm.SimdI16x8ExtractLaneS {
            self.EmitExtractLaneToGpr(dst, src, 2, lane, true)
            try self.PushGpr(wasm.ValType.I32, dst)
        }
        wasm.SimdI16x8ExtractLaneU {
            self.EmitExtractLaneToGpr(dst, src, 2, lane, false)
            try self.PushGpr(wasm.ValType.I32, dst)
        }
        wasm.SimdI32x4ExtractLane {
            self.EmitExtractLaneToGpr(dst, src, 4, lane, false)
            try self.PushGpr(wasm.ValType.I32, dst)
        }
        _ {
            self.EmitExtractLaneToGpr(dst, src, 8, lane, false)
            try self.PushGpr(wasm.ValType.I64, dst)
        }
    }
}

Liftoff.EmitSimdReplaceLane(mut self, sub: u32, lane: u8): WasmCompileError!void {
    if sub == wasm.SimdF32x4ReplaceLane {
        val := try self.PopToXmmRead()
        vec := try self.PopToXmmMut()
        if self.opts.features.Has(cpu.Feature.Sse41) {
            self.code.enc.Insertps(vec, val, lane << 4)
        } else {
            self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempA), vec)
            off := OffFrameTempA + i32(lane) * 4
            self.code.enc.SseStore(masm_x64.VecMove.Movss, MemOff(RegFp, off), val)
            self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, vec, MemOff(RegFp, OffFrameTempA))
        }
        try self.PushXmm(wasm.ValType.V128, vec)
        return
    }
    if sub == wasm.SimdF64x2ReplaceLane {
        val := try self.PopToXmmRead()
        vec := try self.PopToXmmMut()
        if lane == 0 {
            self.code.enc.MovsdXX(vec, val)
        } else {
            self.code.enc.Movlhps(vec, val)
        }
        try self.PushXmm(wasm.ValType.V128, vec)
        return
    }
    val := try self.PopToGprRead()
    vec := try self.PopToXmmMut()
    width: u32 = match sub {
        wasm.SimdI8x16ReplaceLane { 1 }
        wasm.SimdI16x8ReplaceLane { 2 }
        wasm.SimdI32x4ReplaceLane { 4 }
        _ { 8 }
    }
    self.EmitInsertLaneFromGpr(vec, val, width, lane)
    try self.PushXmm(wasm.ValType.V128, vec)
}

// --- Float Vector Compares, Rounding, Min/Max & Conversions ---

Liftoff.EmitSimdFpCmp(mut self, sub: u32): WasmCompileError!void {
    is_f32 := sub <= wasm.SimdF32x4Ge
    cmp_op := if is_f32 { masm_x64.VecCmp.Cmpps } else { masm_x64.VecCmp.Cmppd }
    swap := sub == wasm.SimdF32x4Gt || sub == wasm.SimdF32x4Ge || sub == wasm.SimdF64x2Gt || sub == wasm.SimdF64x2Ge
    pred := match sub {
        wasm.SimdF32x4Eq | wasm.SimdF64x2Eq { masm_x64.CmpPred.Eq }
        wasm.SimdF32x4Ne | wasm.SimdF64x2Ne { masm_x64.CmpPred.Neq }
        wasm.SimdF32x4Lt | wasm.SimdF32x4Gt | wasm.SimdF64x2Lt | wasm.SimdF64x2Gt { masm_x64.CmpPred.Lt }
        _ { masm_x64.CmpPred.Le }
    }
    if swap {
        rhs := try self.PopToXmmMut()
        lhs := try self.PopToXmmRead()
        self.code.enc.SseCmpRR(cmp_op, pred, rhs, lhs)
        try self.PushXmm(wasm.ValType.V128, rhs)
    } else {
        rhs := try self.PopToXmmRead()
        lhs := try self.PopToXmmMut()
        self.code.enc.SseCmpRR(cmp_op, pred, lhs, rhs)
        try self.PushXmm(wasm.ValType.V128, lhs)
    }
}

Liftoff.EmitSimdFpRound(mut self, is_f32: bool, mode: masm_x64.RoundMode): WasmCompileError!void {
    v := try self.PopToXmmMut()
    if self.opts.features.Has(cpu.Feature.Sse41) {
        if is_f32 {
            self.code.enc.Roundps(mode, v, v)
        } else {
            self.code.enc.Roundpd(mode, v, v)
        }
        try self.PushXmm(wasm.ValType.V128, v)
        return
    }
    // Baseline SSE2 fallback: round each lane via `EmitFpRoundInPlace` using TempB (since `EmitFpRoundInPlace` uses TempA!).
    self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempB), v)
    lane_tmp := self.AllocXmm()
    self.PinXmm(lane_tmp)
    lanes := if is_f32 { 4 } else { 2 }
    stride: i32 = if is_f32 { 4 } else { 8 }
    mv := if is_f32 { masm_x64.VecMove.Movss } else { masm_x64.VecMove.Movsd }
    for i in 0..lanes {
        off := OffFrameTempB + Trunc[i32](i) * stride
        self.code.enc.SseLoad(mv, lane_tmp, MemOff(RegFp, off))
        self.EmitFpRoundInPlace(lane_tmp, is_f32, mode)
        self.code.enc.SseStore(mv, MemOff(RegFp, off), lane_tmp)
    }
    self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, v, MemOff(RegFp, OffFrameTempB))
    try self.PushXmm(wasm.ValType.V128, v)
}

// Branchless pure-SSE2 IEEE 754 NaN-canonicalizing and `-0.0`/`+0.0`-exact `min`/`max` for `f32x4` and `f64x2`.
Liftoff.EmitSimdFpMinMax(mut self, is_f32: bool, is_min: bool): WasmCompileError!void {
    b := try self.PopToXmmRead()
    a := try self.PopToXmmMut()
    t2 := self.AllocXmm()
    self.PinXmm(t2)
    t_nan := self.AllocXmm()
    self.PinXmm(t_nan)

    // `t_nan = cmpunord(a, b)` (all-1s where either lane is NaN).
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, t_nan, a)
    self.code.enc.SseCmpRR(if is_f32 { masm_x64.VecCmp.Cmpps } else { masm_x64.VecCmp.Cmppd }, masm_x64.CmpPred.Unord, t_nan, b)
    // `t2 = min/max(b, a)` and `a = min/max(a, b)`.
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, t2, b)
    op := if is_f32 {
        if is_min { masm_x64.VecOp.Minps } else { masm_x64.VecOp.Maxps }
    } else {
        if is_min { masm_x64.VecOp.Minpd } else { masm_x64.VecOp.Maxpd }
    }
    self.code.enc.SseRR(op, t2, a)
    self.code.enc.SseRR(op, a, b)
    // Combine signed zeros: `or` for min (`-0.0`), `and` for max (`+0.0`).
    comb := if is_f32 {
        if is_min { masm_x64.VecOp.Orps } else { masm_x64.VecOp.Andps }
    } else {
        if is_min { masm_x64.VecOp.Orpd } else { masm_x64.VecOp.Andpd }
    }
    self.code.enc.SseRR(comb, a, t2)
    // Blend canonical QNaN into any unordered lane: `a = (~t_nan & a) | (t_nan & QNaN)`.
    qnan_lo := if is_f32 { F32x4QNaNLo } else { F64x2QNaNLo }
    qnan_lbl := self.code.enc.Const128(qnan_lo, qnan_lo)
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, t_nan)
    self.code.enc.SseRR(if is_f32 { masm_x64.VecOp.Andnps } else { masm_x64.VecOp.Andnpd }, XmmScratch, a)
    self.code.enc.SseRM(if is_f32 { masm_x64.VecOp.Andps } else { masm_x64.VecOp.Andpd }, t_nan, masm_x64.Mem.Rip(qnan_lbl))
    self.code.enc.SseRR(if is_f32 { masm_x64.VecOp.Orps } else { masm_x64.VecOp.Orpd }, XmmScratch, t_nan)
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, a, XmmScratch)
    try self.PushXmm(wasm.ValType.V128, a)
}

Liftoff.EmitSimdTruncSatF32x4(mut self, signed: bool): WasmCompileError!void {
    x := try self.PopToXmmMut()
    if signed {
        // Branchless SSE2 `i32x4.trunc_sat_f32x4_s`.
        t_ge := self.AllocXmm()
        self.PinXmm(t_ge)
        self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, x)
        self.code.enc.SseCmpRR(masm_x64.VecCmp.Cmpps, masm_x64.CmpPred.Eq, XmmScratch, x)
        self.code.enc.SseRR(masm_x64.VecOp.Andps, x, XmmScratch)
        two31 := self.code.enc.Const128(F32x4Two31Lo, F32x4Two31Lo)
        self.code.enc.SseMov(masm_x64.VecMove.Movaps, t_ge, x)
        self.code.enc.SseCmpRM(masm_x64.VecCmp.Cmpps, masm_x64.CmpPred.Nlt, t_ge, masm_x64.Mem.Rip(two31))
        self.code.enc.SseUnRR(masm_x64.VecUn.Cvttps2dq, x, x)
        // Lanes >= 2^31 produced `0x8000_0000`; XOR with `0xFFFF_FFFF` (`t_ge`) yields `0x7FFF_FFFF = INT32_MAX`!
        self.code.enc.SseRR(masm_x64.VecOp.Pxor, x, t_ge)
        try self.PushXmm(wasm.ValType.V128, x)
        return
    }
    // Branchless SSE2 `i32x4.trunc_sat_f32x4_u`.
    ge31 := self.AllocXmm()
    self.PinXmm(ge31)
    ge32 := self.AllocXmm()
    self.PinXmm(ge32)
    r_hi := self.AllocXmm()
    self.PinXmm(r_hi)
    // `maxps x, zero`: returns `0.0` when `x` is NaN or `< 0.0`!
    self.code.enc.SseRR(masm_x64.VecOp.Xorps, XmmScratch, XmmScratch)
    self.code.enc.SseRR(masm_x64.VecOp.Maxps, x, XmmScratch)
    two31 := self.code.enc.Const128(F32x4Two31Lo, F32x4Two31Lo)
    two32 := self.code.enc.Const128(F32x4Two32Lo, F32x4Two32Lo)
    sign32 := self.code.enc.Const128(F32x4SignLo, F32x4SignLo)
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, ge31, x)
    self.code.enc.SseCmpRM(masm_x64.VecCmp.Cmpps, masm_x64.CmpPred.Nlt, ge31, masm_x64.Mem.Rip(two31))
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, ge32, x)
    self.code.enc.SseCmpRM(masm_x64.VecCmp.Cmpps, masm_x64.CmpPred.Nlt, ge32, masm_x64.Mem.Rip(two32))
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, r_hi, x)
    self.code.enc.SseRM(masm_x64.VecOp.Subps, r_hi, masm_x64.Mem.Rip(two31))
    self.code.enc.SseUnRR(masm_x64.VecUn.Cvttps2dq, r_hi, r_hi)
    self.code.enc.SseRM(masm_x64.VecOp.Pxor, r_hi, masm_x64.Mem.Rip(sign32))
    self.code.enc.SseUnRR(masm_x64.VecUn.Cvttps2dq, x, x)
    // `x = (~ge31 & x) | (ge31 & r_hi) | ge32`.
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, ge31)
    self.code.enc.SseRR(masm_x64.VecOp.Pandn, XmmScratch, x)
    self.code.enc.SseRR(masm_x64.VecOp.Pand, r_hi, ge31)
    self.code.enc.SseRR(masm_x64.VecOp.Por, XmmScratch, r_hi)
    self.code.enc.SseRR(masm_x64.VecOp.Por, XmmScratch, ge32)
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, x, XmmScratch)
    try self.PushXmm(wasm.ValType.V128, x)
}

Liftoff.EmitSimdTruncSatF64x2(mut self, signed: bool): WasmCompileError!void {
    x := try self.PopToXmmMut()
    if signed {
        // Clamp NaN -> 0.0, then `[INT32_MIN, INT32_MAX]`, then `cvttpd2dq` (zeroes upper 64 bits!).
        self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, x)
        self.code.enc.SseCmpRR(masm_x64.VecCmp.Cmppd, masm_x64.CmpPred.Eq, XmmScratch, x)
        self.code.enc.SseRR(masm_x64.VecOp.Andpd, x, XmmScratch)
        max_lbl := self.code.enc.Const128(F64x2MaxI32Lo, F64x2MaxI32Lo)
        min_lbl := self.code.enc.Const128(F64x2MinI32Lo, F64x2MinI32Lo)
        self.code.enc.SseRM(masm_x64.VecOp.Minpd, x, masm_x64.Mem.Rip(max_lbl))
        self.code.enc.SseRM(masm_x64.VecOp.Maxpd, x, masm_x64.Mem.Rip(min_lbl))
        self.code.enc.SseUnRR(masm_x64.VecUn.Cvttpd2dq, x, x)
        try self.PushXmm(wasm.ValType.V128, x)
        return
    }
    // Branchless SSE2 `i32x4.trunc_sat_f64x2_u_zero`:
    ge31 := self.AllocXmm()
    self.PinXmm(ge31)
    self.code.enc.SseRR(masm_x64.VecOp.Xorpd, XmmScratch, XmmScratch)
    self.code.enc.SseRR(masm_x64.VecOp.Maxpd, x, XmmScratch)
    maxu_lbl := self.code.enc.Const128(F64x2MaxU32Lo, F64x2MaxU32Lo)
    two31_lbl := self.code.enc.Const128(F64x2Two31Lo, F64x2Two31Lo)
    bit31_lo_lbl := self.code.enc.Const128(F32x4SignLo, 0)
    self.code.enc.SseRM(masm_x64.VecOp.Minpd, x, masm_x64.Mem.Rip(maxu_lbl))
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, ge31, x)
    self.code.enc.SseCmpRM(masm_x64.VecCmp.Cmppd, masm_x64.CmpPred.Nlt, ge31, masm_x64.Mem.Rip(two31_lbl))
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, ge31)
    self.code.enc.SseRM(masm_x64.VecOp.Andpd, XmmScratch, masm_x64.Mem.Rip(two31_lbl))
    self.code.enc.SseRR(masm_x64.VecOp.Subpd, x, XmmScratch)
    self.code.enc.SseUnRR(masm_x64.VecUn.Cvttpd2dq, x, x)
    // Pack 64-bit mask lanes `(dword 0, dword 2)` into `(lane 0, lane 1)` with `pshufd 0x08` and mask bit 31.
    self.code.enc.SseShufRR(masm_x64.VecShuf.Pshufd, ge31, ge31, 0x08)
    self.code.enc.SseRM(masm_x64.VecOp.Pand, ge31, masm_x64.Mem.Rip(bit31_lo_lbl))
    self.code.enc.SseRR(masm_x64.VecOp.Pxor, x, ge31)
    try self.PushXmm(wasm.ValType.V128, x)
}

Liftoff.EmitSimdConvertF32x4U(mut self): WasmCompileError!void {
    // Bit-exact single-rounding `f32x4.convert_i32x4_u`: split into exact 16-bit hi/lo halves.
    v := try self.PopToXmmMut()
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, v)
    self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psrld, XmmScratch, 16)
    self.code.enc.SseShiftI(masm_x64.VecShiftImm.Pslld, v, 16)
    self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psrld, v, 16)
    self.code.enc.SseUnRR(masm_x64.VecUn.Cvtdq2ps, v, v)
    self.code.enc.SseUnRR(masm_x64.VecUn.Cvtdq2ps, XmmScratch, XmmScratch)
    two16 := self.code.enc.Const128(F32x4Two16Lo, F32x4Two16Lo)
    self.code.enc.SseRM(masm_x64.VecOp.Mulps, XmmScratch, masm_x64.Mem.Rip(two16))
    self.code.enc.SseRR(masm_x64.VecOp.Addps, v, XmmScratch)
    try self.PushXmm(wasm.ValType.V128, v)
}

Liftoff.EmitSimdConvertF64x2U(mut self): WasmCompileError!void {
    // Exact 2-instruction SSE2 `f64x2.convert_low_i32x4_u`: place `0x4330_0000` (`2^52`) in high dwords, subtract `2^52`.
    v := try self.PopToXmmMut()
    exp_lbl := self.code.enc.Const128(0x4330_0000_4330_0000, 0x4330_0000_4330_0000)
    sub_lbl := self.code.enc.Const128(F64x2Two52Lo, F64x2Two52Lo)
    self.code.enc.SseRM(masm_x64.VecOp.Punpckldq, v, masm_x64.Mem.Rip(exp_lbl))
    self.code.enc.SseRM(masm_x64.VecOp.Subpd, v, masm_x64.Mem.Rip(sub_lbl))
    try self.PushXmm(wasm.ValType.V128, v)
}
