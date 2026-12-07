// Tier 1 `Glint-Wasm` SIMD128 (`0xFD`) lowering — Part 2:
// All integer vector compares (`35..64`, `214..219`), reductions (`all_true`, `bitmask`),
// unary (`abs`, `neg`, `i8x16.popcnt`), narrows, extends, shifts, arithmetic, saturating arithmetic,
// min/max, avgr_u, pairwise extadd, dot, q15mulr_sat_s, mul, and extmul (`96..223`).

import masm_x64
import oct_front.wasm
import oct_platform.cpu

const I8SignMask64: u64 = 0x8080_8080_8080_8080
const I16SignMask64: u64 = 0x8000_8000_8000_8000
const I32SignMask64: u64 = 0x8000_0000_8000_0000
const I8Ones64: u64 = 0x0101_0101_0101_0101
const I16Ones64: u64 = 0x0001_0001_0001_0001
const I16LoByte64: u64 = 0x00FF_00FF_00FF_00FF
const I32LoWord64: u64 = 0x0000_FFFF_0000_FFFF
const I8Mask55: u64 = 0x5555_5555_5555_5555
const I8Mask33: u64 = 0x3333_3333_3333_3333
const I8Mask0F: u64 = 0x0F0F_0F0F_0F0F_0F0F
// 16-entry nibble popcount LUT for SSSE3 `pshufb`: [0,1,1,2, 1,2,2,3, 1,2,2,3, 2,3,3,4].
const PopcntLutLo: u64 = 0x0302_0201_0201_0100
const PopcntLutHi: u64 = 0x0403_0302_0302_0201

// --- Integer Vector Dispatch ---

Liftoff.EmitSimdIntOp(mut self, sub: u32): WasmCompileError!void {
    // 1. i8x16, i16x8, i32x4 comparisons (`35..64`).
    if sub >= wasm.SimdI8x16Eq && sub <= wasm.SimdI32x4GeU {
        try self.EmitSimdIntCmp(sub)
        return
    }
    // 2. i64x2 comparisons (`214..219`).
    if sub >= wasm.SimdI64x2Eq && sub <= wasm.SimdI64x2GeS {
        try self.EmitSimdI64Cmp(sub)
        return
    }
    match sub {
        // --- i8x16 ops (`96..123`) ---
        wasm.SimdI8x16Abs { try self.EmitSimdIntAbs(1) }
        wasm.SimdI8x16Neg { try self.EmitSimdIntNeg(masm_x64.VecOp.Psubb) }
        wasm.SimdI8x16Popcnt { try self.EmitSimdI8x16Popcnt() }
        wasm.SimdI8x16AllTrue { try self.EmitSimdAllTrue(1) }
        wasm.SimdI8x16Bitmask {
            v := try self.PopToXmmRead()
            dst := self.AllocGpr()
            self.code.enc.MovmskRX(masm_x64.VecMask.Pmovmskb, dst, v)
            try self.PushGpr(wasm.ValType.I32, dst)
        }
        wasm.SimdI8x16NarrowI16x8S { try self.EmitSimdBinSimple(masm_x64.VecOp.Packsswb) }
        wasm.SimdI8x16NarrowI16x8U { try self.EmitSimdBinSimple(masm_x64.VecOp.Packuswb) }
        wasm.SimdI8x16Shl { try self.EmitSimdI8x16Shift(0) }
        wasm.SimdI8x16ShrS { try self.EmitSimdI8x16Shift(1) }
        wasm.SimdI8x16ShrU { try self.EmitSimdI8x16Shift(2) }
        wasm.SimdI8x16Add { try self.EmitSimdBinSimple(masm_x64.VecOp.Paddb) }
        wasm.SimdI8x16AddSatS { try self.EmitSimdBinSimple(masm_x64.VecOp.Paddsb) }
        wasm.SimdI8x16AddSatU { try self.EmitSimdBinSimple(masm_x64.VecOp.Paddusb) }
        wasm.SimdI8x16Sub { try self.EmitSimdBinSimple(masm_x64.VecOp.Psubb) }
        wasm.SimdI8x16SubSatS { try self.EmitSimdBinSimple(masm_x64.VecOp.Psubsb) }
        wasm.SimdI8x16SubSatU { try self.EmitSimdBinSimple(masm_x64.VecOp.Psubusb) }
        wasm.SimdI8x16MinS { try self.EmitSimdIntMinMax(1, true, true) }
        wasm.SimdI8x16MinU { try self.EmitSimdBinSimple(masm_x64.VecOp.Pminub) }
        wasm.SimdI8x16MaxS { try self.EmitSimdIntMinMax(1, true, false) }
        wasm.SimdI8x16MaxU { try self.EmitSimdBinSimple(masm_x64.VecOp.Pmaxub) }
        wasm.SimdI8x16AvgrU { try self.EmitSimdBinSimple(masm_x64.VecOp.Pavgb) }

        // --- Extadd pairwise (`124..127`) ---
        wasm.SimdI16x8ExtaddPairwiseI8x16S { try self.EmitSimdExtaddPairwise(true, true) }
        wasm.SimdI16x8ExtaddPairwiseI8x16U { try self.EmitSimdExtaddPairwise(true, false) }
        wasm.SimdI32x4ExtaddPairwiseI16x8S { try self.EmitSimdExtaddPairwise(false, true) }
        wasm.SimdI32x4ExtaddPairwiseI16x8U { try self.EmitSimdExtaddPairwise(false, false) }

        // --- i16x8 ops (`128..159`) ---
        wasm.SimdI16x8Abs { try self.EmitSimdIntAbs(2) }
        wasm.SimdI16x8Neg { try self.EmitSimdIntNeg(masm_x64.VecOp.Psubw) }
        wasm.SimdI16x8Q15mulrSatS { try self.EmitSimdQ15mulrSatS() }
        wasm.SimdI16x8AllTrue { try self.EmitSimdAllTrue(2) }
        wasm.SimdI16x8Bitmask {
            v := try self.PopToXmmRead()
            dst := self.AllocGpr()
            self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, v)
            self.code.enc.SseRR(masm_x64.VecOp.Packsswb, XmmScratch, XmmScratch)
            self.code.enc.MovmskRX(masm_x64.VecMask.Pmovmskb, dst, XmmScratch)
            self.code.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, dst, 0xFF)
            try self.PushGpr(wasm.ValType.I32, dst)
        }
        wasm.SimdI16x8NarrowI32x4S { try self.EmitSimdBinSimple(masm_x64.VecOp.Packssdw) }
        wasm.SimdI16x8NarrowI32x4U { try self.EmitSimdNarrowI32x4U() }
        wasm.SimdI16x8ExtendLowI8x16S { try self.EmitSimdExtendOp(wasm.SimdV128Load8x8S, false) }
        wasm.SimdI16x8ExtendHighI8x16S { try self.EmitSimdExtendOp(wasm.SimdV128Load8x8S, true) }
        wasm.SimdI16x8ExtendLowI8x16U { try self.EmitSimdExtendOp(wasm.SimdV128Load8x8U, false) }
        wasm.SimdI16x8ExtendHighI8x16U { try self.EmitSimdExtendOp(wasm.SimdV128Load8x8U, true) }
        wasm.SimdI16x8Shl { try self.EmitSimdLaneShift(masm_x64.VecOp.Psllw, 15) }
        wasm.SimdI16x8ShrS { try self.EmitSimdLaneShift(masm_x64.VecOp.Psraw, 15) }
        wasm.SimdI16x8ShrU { try self.EmitSimdLaneShift(masm_x64.VecOp.Psrlw, 15) }
        wasm.SimdI16x8Add { try self.EmitSimdBinSimple(masm_x64.VecOp.Paddw) }
        wasm.SimdI16x8AddSatS { try self.EmitSimdBinSimple(masm_x64.VecOp.Paddsw) }
        wasm.SimdI16x8AddSatU { try self.EmitSimdBinSimple(masm_x64.VecOp.Paddusw) }
        wasm.SimdI16x8Sub { try self.EmitSimdBinSimple(masm_x64.VecOp.Psubw) }
        wasm.SimdI16x8SubSatS { try self.EmitSimdBinSimple(masm_x64.VecOp.Psubsw) }
        wasm.SimdI16x8SubSatU { try self.EmitSimdBinSimple(masm_x64.VecOp.Psubusw) }
        wasm.SimdI16x8Mul { try self.EmitSimdBinSimple(masm_x64.VecOp.Pmullw) }
        wasm.SimdI16x8MinS { try self.EmitSimdBinSimple(masm_x64.VecOp.Pminsw) }
        wasm.SimdI16x8MinU { try self.EmitSimdIntMinMax(2, false, true) }
        wasm.SimdI16x8MaxS { try self.EmitSimdBinSimple(masm_x64.VecOp.Pmaxsw) }
        wasm.SimdI16x8MaxU { try self.EmitSimdIntMinMax(2, false, false) }
        wasm.SimdI16x8AvgrU { try self.EmitSimdBinSimple(masm_x64.VecOp.Pavgw) }
        wasm.SimdI16x8ExtmulLowI8x16S { try self.EmitSimdExtmul(1, false, true) }
        wasm.SimdI16x8ExtmulHighI8x16S { try self.EmitSimdExtmul(1, true, true) }
        wasm.SimdI16x8ExtmulLowI8x16U { try self.EmitSimdExtmul(1, false, false) }
        wasm.SimdI16x8ExtmulHighI8x16U { try self.EmitSimdExtmul(1, true, false) }

        // --- i32x4 ops (`160..191`) ---
        wasm.SimdI32x4Abs { try self.EmitSimdIntAbs(4) }
        wasm.SimdI32x4Neg { try self.EmitSimdIntNeg(masm_x64.VecOp.Psubd) }
        wasm.SimdI32x4AllTrue { try self.EmitSimdAllTrue(4) }
        wasm.SimdI32x4Bitmask {
            v := try self.PopToXmmRead()
            dst := self.AllocGpr()
            self.code.enc.MovmskRX(masm_x64.VecMask.Movmskps, dst, v)
            try self.PushGpr(wasm.ValType.I32, dst)
        }
        wasm.SimdI32x4ExtendLowI16x8S { try self.EmitSimdExtendOp(wasm.SimdV128Load16x4S, false) }
        wasm.SimdI32x4ExtendHighI16x8S { try self.EmitSimdExtendOp(wasm.SimdV128Load16x4S, true) }
        wasm.SimdI32x4ExtendLowI16x8U { try self.EmitSimdExtendOp(wasm.SimdV128Load16x4U, false) }
        wasm.SimdI32x4ExtendHighI16x8U { try self.EmitSimdExtendOp(wasm.SimdV128Load16x4U, true) }
        wasm.SimdI32x4Shl { try self.EmitSimdLaneShift(masm_x64.VecOp.Pslld, 31) }
        wasm.SimdI32x4ShrS { try self.EmitSimdLaneShift(masm_x64.VecOp.Psrad, 31) }
        wasm.SimdI32x4ShrU { try self.EmitSimdLaneShift(masm_x64.VecOp.Psrld, 31) }
        wasm.SimdI32x4Add { try self.EmitSimdBinSimple(masm_x64.VecOp.Paddd) }
        wasm.SimdI32x4Sub { try self.EmitSimdBinSimple(masm_x64.VecOp.Psubd) }
        wasm.SimdI32x4Mul { try self.EmitSimdI32x4Mul() }
        wasm.SimdI32x4MinS { try self.EmitSimdIntMinMax(4, true, true) }
        wasm.SimdI32x4MinU { try self.EmitSimdIntMinMax(4, false, true) }
        wasm.SimdI32x4MaxS { try self.EmitSimdIntMinMax(4, true, false) }
        wasm.SimdI32x4MaxU { try self.EmitSimdIntMinMax(4, false, false) }
        wasm.SimdI32x4DotI16x8S { try self.EmitSimdBinSimple(masm_x64.VecOp.Pmaddwd) }
        wasm.SimdI32x4ExtmulLowI16x8S { try self.EmitSimdExtmul(2, false, true) }
        wasm.SimdI32x4ExtmulHighI16x8S { try self.EmitSimdExtmul(2, true, true) }
        wasm.SimdI32x4ExtmulLowI16x8U { try self.EmitSimdExtmul(2, false, false) }
        wasm.SimdI32x4ExtmulHighI16x8U { try self.EmitSimdExtmul(2, true, false) }

        // --- i64x2 ops (`192..223`) ---
        wasm.SimdI64x2Abs { try self.EmitSimdI64x2Abs() }
        wasm.SimdI64x2Neg { try self.EmitSimdIntNeg(masm_x64.VecOp.Psubq) }
        wasm.SimdI64x2AllTrue { try self.EmitSimdAllTrue(8) }
        wasm.SimdI64x2Bitmask {
            v := try self.PopToXmmRead()
            dst := self.AllocGpr()
            self.code.enc.MovmskRX(masm_x64.VecMask.Movmskpd, dst, v)
            try self.PushGpr(wasm.ValType.I32, dst)
        }
        wasm.SimdI64x2ExtendLowI32x4S { try self.EmitSimdExtendOp(wasm.SimdV128Load32x2S, false) }
        wasm.SimdI64x2ExtendHighI32x4S { try self.EmitSimdExtendOp(wasm.SimdV128Load32x2S, true) }
        wasm.SimdI64x2ExtendLowI32x4U { try self.EmitSimdExtendOp(wasm.SimdV128Load32x2U, false) }
        wasm.SimdI64x2ExtendHighI32x4U { try self.EmitSimdExtendOp(wasm.SimdV128Load32x2U, true) }
        wasm.SimdI64x2Shl { try self.EmitSimdLaneShift(masm_x64.VecOp.Psllq, 63) }
        wasm.SimdI64x2ShrS { try self.EmitSimdI64x2ShrS() }
        wasm.SimdI64x2ShrU { try self.EmitSimdLaneShift(masm_x64.VecOp.Psrlq, 63) }
        wasm.SimdI64x2Add { try self.EmitSimdBinSimple(masm_x64.VecOp.Paddq) }
        wasm.SimdI64x2Sub { try self.EmitSimdBinSimple(masm_x64.VecOp.Psubq) }
        wasm.SimdI64x2Mul { try self.EmitSimdI64x2Mul() }
        wasm.SimdI64x2ExtmulLowI32x4S { try self.EmitSimdExtmul(4, false, true) }
        wasm.SimdI64x2ExtmulHighI32x4S { try self.EmitSimdExtmul(4, true, true) }
        wasm.SimdI64x2ExtmulLowI32x4U { try self.EmitSimdExtmul(4, false, false) }
        wasm.SimdI64x2ExtmulHighI32x4U { try self.EmitSimdExtmul(4, true, false) }
        _ { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "unknown SIMD128 sub-opcode") }
    }
}

// --- Integer Vector Comparisons (`i8x16`, `i16x8`, `i32x4`, `i64x2`) ---

Liftoff.EmitSimdIntCmp(mut self, sub: u32): WasmCompileError!void {
    // Map `sub` to `(width: 1/2/4, kind: 0=eq,1=ne,2=lt_s,3=lt_u,4=gt_s,5=gt_u,6=le_s,7=le_u,8=ge_s,9=ge_u)`.
    base := if sub < wasm.SimdI16x8Eq { wasm.SimdI8x16Eq } else if sub < wasm.SimdI32x4Eq { wasm.SimdI16x8Eq } else { wasm.SimdI32x4Eq }
    w: u32 = if base == wasm.SimdI8x16Eq { 1 } else if base == wasm.SimdI16x8Eq { 2 } else { 4 }
    kind := sub - base
    eq_op := if w == 1 { masm_x64.VecOp.Pcmpeqb } else if w == 2 { masm_x64.VecOp.Pcmpeqw } else { masm_x64.VecOp.Pcmpeqd }
    gt_op := if w == 1 { masm_x64.VecOp.Pcmpgtb } else if w == 2 { masm_x64.VecOp.Pcmpgtw } else { masm_x64.VecOp.Pcmpgtd }
    sign_m := if w == 1 { I8SignMask64 } else if w == 2 { I16SignMask64 } else { I32SignMask64 }

    b := try self.PopToXmmMut()
    a := try self.PopToXmmMut()
    match kind {
        0 { self.code.enc.SseRR(eq_op, a, b) }
        1 {
            self.code.enc.SseRR(eq_op, a, b)
            self.code.enc.SseRR(masm_x64.VecOp.Pcmpeqd, XmmScratch, XmmScratch)
            self.code.enc.SseRR(masm_x64.VecOp.Pxor, a, XmmScratch)
        }
        2 {
            // lt_s(a, b) = gt_s(b, a)
            self.code.enc.SseRR(gt_op, b, a)
            self.code.enc.SseMov(masm_x64.VecMove.Movaps, a, b)
        }
        3 {
            // lt_u(a, b) = gt_s(b ^ sign, a ^ sign)
            lbl := self.code.enc.Const128(sign_m, sign_m)
            self.code.enc.SseRM(masm_x64.VecOp.Pxor, a, masm_x64.Mem.Rip(lbl))
            self.code.enc.SseRM(masm_x64.VecOp.Pxor, b, masm_x64.Mem.Rip(lbl))
            self.code.enc.SseRR(gt_op, b, a)
            self.code.enc.SseMov(masm_x64.VecMove.Movaps, a, b)
        }
        4 { self.code.enc.SseRR(gt_op, a, b) }
        5 {
            lbl := self.code.enc.Const128(sign_m, sign_m)
            self.code.enc.SseRM(masm_x64.VecOp.Pxor, a, masm_x64.Mem.Rip(lbl))
            self.code.enc.SseRM(masm_x64.VecOp.Pxor, b, masm_x64.Mem.Rip(lbl))
            self.code.enc.SseRR(gt_op, a, b)
        }
        6 {
            // le_s(a, b) = ~gt_s(a, b)
            self.code.enc.SseRR(gt_op, a, b)
            self.code.enc.SseRR(masm_x64.VecOp.Pcmpeqd, XmmScratch, XmmScratch)
            self.code.enc.SseRR(masm_x64.VecOp.Pxor, a, XmmScratch)
        }
        7 {
            lbl := self.code.enc.Const128(sign_m, sign_m)
            self.code.enc.SseRM(masm_x64.VecOp.Pxor, a, masm_x64.Mem.Rip(lbl))
            self.code.enc.SseRM(masm_x64.VecOp.Pxor, b, masm_x64.Mem.Rip(lbl))
            self.code.enc.SseRR(gt_op, a, b)
            self.code.enc.SseRR(masm_x64.VecOp.Pcmpeqd, XmmScratch, XmmScratch)
            self.code.enc.SseRR(masm_x64.VecOp.Pxor, a, XmmScratch)
        }
        8 {
            // ge_s(a, b) = ~gt_s(b, a)
            self.code.enc.SseRR(gt_op, b, a)
            self.code.enc.SseRR(masm_x64.VecOp.Pcmpeqd, XmmScratch, XmmScratch)
            self.code.enc.SseRR(masm_x64.VecOp.Pxor, b, XmmScratch)
            self.code.enc.SseMov(masm_x64.VecMove.Movaps, a, b)
        }
        _ {
            // ge_u(a, b) = ~gt_s(b ^ sign, a ^ sign)
            lbl := self.code.enc.Const128(sign_m, sign_m)
            self.code.enc.SseRM(masm_x64.VecOp.Pxor, a, masm_x64.Mem.Rip(lbl))
            self.code.enc.SseRM(masm_x64.VecOp.Pxor, b, masm_x64.Mem.Rip(lbl))
            self.code.enc.SseRR(gt_op, b, a)
            self.code.enc.SseRR(masm_x64.VecOp.Pcmpeqd, XmmScratch, XmmScratch)
            self.code.enc.SseRR(masm_x64.VecOp.Pxor, b, XmmScratch)
            self.code.enc.SseMov(masm_x64.VecMove.Movaps, a, b)
        }
    }
    try self.PushXmm(wasm.ValType.V128, a)
}

// Emits `dst = (dst == src)` for 64-bit lanes (SSE4.1 `pcmpeqq` or SSE2 fallback).
Liftoff.EmitPcmpeqq(mut self, dst: masm_x64.Xmm, src: masm_x64.Xmm) {
    if self.opts.features.Has(cpu.Feature.Sse41) {
        self.code.enc.SseRR(masm_x64.VecOp.Pcmpeqq, dst, src)
        return
    }
    self.code.enc.SseRR(masm_x64.VecOp.Pcmpeqd, dst, src)
    self.code.enc.SseShufRR(masm_x64.VecShuf.Pshufd, XmmScratch, dst, 0xB1)
    self.code.enc.SseRR(masm_x64.VecOp.Pand, dst, XmmScratch)
}

// Emits `dst = (dst >_s src)` for 64-bit lanes (SSE4.2 `pcmpgtq` or exact SSE2 fallback).
Liftoff.EmitPcmpgtq(mut self, dst: masm_x64.Xmm, src: masm_x64.Xmm) {
    if self.opts.features.Has(cpu.Feature.Sse42) {
        self.code.enc.SseRR(masm_x64.VecOp.Pcmpgtq, dst, src)
        return
    }
    // Exact SSE2 signed 64-bit `a > b`: `(hi_a >_s hi_b) || (hi_a == hi_b && lo_a >_u lo_b)`.
    t_eq := self.AllocXmm()
    self.PinXmm(t_eq)
    t_lo := self.AllocXmm()
    self.PinXmm(t_lo)
    sign32 := self.code.enc.Const128(I32SignMask64, I32SignMask64)
    // `t_eq = pcmpeqd(a, b)` (we want high dwords at 1, 3).
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, t_eq, dst)
    self.code.enc.SseRR(masm_x64.VecOp.Pcmpeqd, t_eq, src)
    // `t_lo = (a ^ 0x80000000) >_s (b ^ 0x80000000)` (unsigned dword gt in low dwords 0, 2).
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, t_lo, dst)
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, src)
    self.code.enc.SseRM(masm_x64.VecOp.Pxor, t_lo, masm_x64.Mem.Rip(sign32))
    self.code.enc.SseRM(masm_x64.VecOp.Pxor, XmmScratch, masm_x64.Mem.Rip(sign32))
    self.code.enc.SseRR(masm_x64.VecOp.Pcmpgtd, t_lo, XmmScratch)
    // Shift low-dword `t_lo` (lanes 0, 2) into high-dword positions (lanes 1, 3): `pshufd 0xA0` replicates 0->0,1 and 2->2,3!
    self.code.enc.SseShufRR(masm_x64.VecShuf.Pshufd, t_lo, t_lo, 0xA0)
    self.code.enc.SseRR(masm_x64.VecOp.Pand, t_lo, t_eq)
    // `dst = pcmpgtd(a, b)` (high dwords 1, 3 hold signed hi comparison), OR with `t_lo`, then broadcast lanes 1, 3 (`pshufd 0xF5`)!
    self.code.enc.SseRR(masm_x64.VecOp.Pcmpgtd, dst, src)
    self.code.enc.SseRR(masm_x64.VecOp.Por, dst, t_lo)
    self.code.enc.SseShufRR(masm_x64.VecShuf.Pshufd, dst, dst, 0xF5)
}

Liftoff.EmitSimdI64Cmp(mut self, sub: u32): WasmCompileError!void {
    b := try self.PopToXmmMut()
    a := try self.PopToXmmMut()
    match sub {
        wasm.SimdI64x2Eq { self.EmitPcmpeqq(a, b) }
        wasm.SimdI64x2Ne {
            self.EmitPcmpeqq(a, b)
            self.code.enc.SseRR(masm_x64.VecOp.Pcmpeqd, XmmScratch, XmmScratch)
            self.code.enc.SseRR(masm_x64.VecOp.Pxor, a, XmmScratch)
        }
        wasm.SimdI64x2GtS { self.EmitPcmpgtq(a, b) }
        wasm.SimdI64x2LtS {
            self.EmitPcmpgtq(b, a)
            self.code.enc.SseMov(masm_x64.VecMove.Movaps, a, b)
        }
        wasm.SimdI64x2LeS {
            self.EmitPcmpgtq(a, b)
            self.code.enc.SseRR(masm_x64.VecOp.Pcmpeqd, XmmScratch, XmmScratch)
            self.code.enc.SseRR(masm_x64.VecOp.Pxor, a, XmmScratch)
        }
        _ {
            // GeS: ~gt_s(b, a)
            self.EmitPcmpgtq(b, a)
            self.code.enc.SseRR(masm_x64.VecOp.Pcmpeqd, XmmScratch, XmmScratch)
            self.code.enc.SseRR(masm_x64.VecOp.Pxor, b, XmmScratch)
            self.code.enc.SseMov(masm_x64.VecMove.Movaps, a, b)
        }
    }
    try self.PushXmm(wasm.ValType.V128, a)
}

// --- Unary, Reductions, Popcnt, Narrows, Extends ---

Liftoff.EmitSimdIntNeg(mut self, sub_op: masm_x64.VecOp): WasmCompileError!void {
    v := try self.PopToXmmMut()
    self.code.enc.SseRR(masm_x64.VecOp.Pxor, XmmScratch, XmmScratch)
    self.code.enc.SseRR(sub_op, XmmScratch, v)
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, v, XmmScratch)
    try self.PushXmm(wasm.ValType.V128, v)
}

Liftoff.EmitSimdIntAbs(mut self, elem_bytes: u32): WasmCompileError!void {
    v := try self.PopToXmmMut()
    if self.opts.features.Has(cpu.Feature.Ssse3) {
        un_op := if elem_bytes == 1 { masm_x64.VecUn.Pabsb } else if elem_bytes == 2 { masm_x64.VecUn.Pabsw } else { masm_x64.VecUn.Pabsd }
        self.code.enc.SseUnRR(un_op, v, v)
        try self.PushXmm(wasm.ValType.V128, v)
        return
    }
    // Baseline SSE2 abs: `mask = (0 >_s v)`, `v = (v ^ mask) - mask`.
    self.code.enc.SseRR(masm_x64.VecOp.Pxor, XmmScratch, XmmScratch)
    gt_op := if elem_bytes == 1 { masm_x64.VecOp.Pcmpgtb } else if elem_bytes == 2 { masm_x64.VecOp.Pcmpgtw } else { masm_x64.VecOp.Pcmpgtd }
    sub_op := if elem_bytes == 1 { masm_x64.VecOp.Psubb } else if elem_bytes == 2 { masm_x64.VecOp.Psubw } else { masm_x64.VecOp.Psubd }
    self.code.enc.SseRR(gt_op, XmmScratch, v)
    self.code.enc.SseRR(masm_x64.VecOp.Pxor, v, XmmScratch)
    self.code.enc.SseRR(sub_op, v, XmmScratch)
    try self.PushXmm(wasm.ValType.V128, v)
}

Liftoff.EmitSimdI64x2Abs(mut self): WasmCompileError!void {
    v := try self.PopToXmmMut()
    // Broadcast sign bit of each 64-bit lane via `pshufd(0xF5)` + `psrad 31`: `(v ^ mask) - mask`.
    self.code.enc.SseShufRR(masm_x64.VecShuf.Pshufd, XmmScratch, v, 0xF5)
    self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psrad, XmmScratch, 31)
    self.code.enc.SseRR(masm_x64.VecOp.Pxor, v, XmmScratch)
    self.code.enc.SseRR(masm_x64.VecOp.Psubq, v, XmmScratch)
    try self.PushXmm(wasm.ValType.V128, v)
}

Liftoff.EmitSimdI8x16Popcnt(mut self): WasmCompileError!void {
    v := try self.PopToXmmMut()
    if self.opts.features.Has(cpu.Feature.Ssse3) {
        lo_lut := self.AllocXmm()
        self.PinXmm(lo_lut)
        hi_lut := self.AllocXmm()
        self.PinXmm(hi_lut)
        lut_lbl := self.code.enc.Const128(PopcntLutLo, PopcntLutHi)
        mask_lbl := self.code.enc.Const128(I8Mask0F, I8Mask0F)
        self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, lo_lut, masm_x64.Mem.Rip(lut_lbl))
        self.code.enc.SseMov(masm_x64.VecMove.Movaps, hi_lut, lo_lut)
        // `XmmScratch = v & 0x0F`, `v = (v >> 4) & 0x0F`.
        self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, v)
        self.code.enc.SseRM(masm_x64.VecOp.Pand, XmmScratch, masm_x64.Mem.Rip(mask_lbl))
        self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psrlw, v, 4)
        self.code.enc.SseRM(masm_x64.VecOp.Pand, v, masm_x64.Mem.Rip(mask_lbl))
        self.code.enc.SseRR(masm_x64.VecOp.Pshufb, lo_lut, XmmScratch)
        self.code.enc.SseRR(masm_x64.VecOp.Pshufb, hi_lut, v)
        self.code.enc.SseRR(masm_x64.VecOp.Paddb, lo_lut, hi_lut)
        self.code.enc.SseMov(masm_x64.VecMove.Movaps, v, lo_lut)
        try self.PushXmm(wasm.ValType.V128, v)
        return
    }
    // Baseline SSE2 branchless parallel SWAR popcnt per byte.
    m55 := self.code.enc.Const128(I8Mask55, I8Mask55)
    m33 := self.code.enc.Const128(I8Mask33, I8Mask33)
    m0f := self.code.enc.Const128(I8Mask0F, I8Mask0F)
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, v)
    self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psrlw, XmmScratch, 1)
    self.code.enc.SseRM(masm_x64.VecOp.Pand, XmmScratch, masm_x64.Mem.Rip(m55))
    self.code.enc.SseRR(masm_x64.VecOp.Psubb, v, XmmScratch)

    self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, v)
    self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psrlw, XmmScratch, 2)
    self.code.enc.SseRM(masm_x64.VecOp.Pand, XmmScratch, masm_x64.Mem.Rip(m33))
    self.code.enc.SseRM(masm_x64.VecOp.Pand, v, masm_x64.Mem.Rip(m33))
    self.code.enc.SseRR(masm_x64.VecOp.Paddb, v, XmmScratch)

    self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, v)
    self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psrlw, XmmScratch, 4)
    self.code.enc.SseRR(masm_x64.VecOp.Paddb, v, XmmScratch)
    self.code.enc.SseRM(masm_x64.VecOp.Pand, v, masm_x64.Mem.Rip(m0f))
    try self.PushXmm(wasm.ValType.V128, v)
}

Liftoff.EmitSimdAllTrue(mut self, elem_bytes: u32): WasmCompileError!void {
    v := try self.PopToXmmRead()
    dst := self.AllocGpr()
    tmp := self.AllocXmm()
    self.PinXmm(tmp)
    self.code.enc.SseRR(masm_x64.VecOp.Pxor, tmp, tmp)
    match elem_bytes {
        1 { self.code.enc.SseRR(masm_x64.VecOp.Pcmpeqb, tmp, v) }
        2 { self.code.enc.SseRR(masm_x64.VecOp.Pcmpeqw, tmp, v) }
        4 { self.code.enc.SseRR(masm_x64.VecOp.Pcmpeqd, tmp, v) }
        _ { self.EmitPcmpeqq(tmp, v) }
    }
    self.code.enc.MovmskRX(masm_x64.VecMask.Pmovmskb, dst, tmp)
    self.code.enc.TestRR(masm_x64.Width.W32, dst, dst)
    self.code.enc.SetccR(masm_x64.Cond.E, dst)
    self.code.enc.MovzxRR(masm_x64.Width.W32, dst, masm_x64.Width.W8, dst)
    try self.PushGpr(wasm.ValType.I32, dst)
}

Liftoff.EmitSimdNarrowI32x4U(mut self): WasmCompileError!void {
    if self.opts.features.Has(cpu.Feature.Sse41) {
        try self.EmitSimdBinSimple(masm_x64.VecOp.Packusdw)
        return
    }
    // Baseline SSE2 `packusdw(a, b)`: clamp signed i32 to `[0, 65535]`, shift left/right via bias `-32768`, `packssdw`, add `0x8000`!
    b := try self.PopToXmmMut()
    a := try self.PopToXmmMut()
    self.EmitClampI32ForPackusdw(a)
    self.EmitClampI32ForPackusdw(b)
    self.code.enc.SseRR(masm_x64.VecOp.Packssdw, a, b)
    bias16 := self.code.enc.Const128(I16SignMask64, I16SignMask64)
    self.code.enc.SseRM(masm_x64.VecOp.Paddw, a, masm_x64.Mem.Rip(bias16))
    try self.PushXmm(wasm.ValType.V128, a)
}

Liftoff.EmitClampI32ForPackusdw(mut self, x: masm_x64.Xmm) {
    // Clamp signed i32 lanes of `x` to `[0, 65535]`, then subtract 32768 so values fit `[-32768, 32767]`.
    c_max := self.code.enc.Const128(0x0000_FFFF_0000_FFFF, 0x0000_FFFF_0000_FFFF)
    c_bias := self.code.enc.Const128(0x0000_8000_0000_8000, 0x0000_8000_0000_8000)
    // Negative lanes -> 0: `x = x & ~(x >> 31)` (via `XmmScratch = x; psrad 31; pandn XmmScratch, x`).
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, x)
    self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psrad, XmmScratch, 31)
    self.code.enc.SseRR(masm_x64.VecOp.Pandn, XmmScratch, x)
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, x, XmmScratch)
    // Lanes > 65535 -> 65535: `mask = (x > 65535)`, `x = (mask & 65535) | (~mask & x)`.
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, x)
    self.code.enc.SseRM(masm_x64.VecOp.Pcmpgtd, XmmScratch, masm_x64.Mem.Rip(c_max))
    self.code.enc.SseRR(masm_x64.VecOp.Pandn, XmmScratch, x)
    // Wait: simpler! `over = (x > 65535); x = (~over & x) | (over & 65535)` using `t = alloc`.
    t := self.AllocXmm()
    self.PinXmm(t)
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, t, x)
    self.code.enc.SseRM(masm_x64.VecOp.Pcmpgtd, t, masm_x64.Mem.Rip(c_max))
    self.code.enc.SseRM(masm_x64.VecOp.Pand, t, masm_x64.Mem.Rip(c_max))
    self.code.enc.SseRR(masm_x64.VecOp.Por, XmmScratch, t)
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, x, XmmScratch)
    self.code.enc.SseRM(masm_x64.VecOp.Psubd, x, masm_x64.Mem.Rip(c_bias))
    self.UnpinXmm(t)
}

Liftoff.EmitSimdExtendOp(mut self, load_kind: u32, high: bool): WasmCompileError!void {
    v := try self.PopToXmmMut()
    if high {
        self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psrldq, v, 8)
    }
    self.EmitSimdExtendLowInPlace(v, load_kind)
    try self.PushXmm(wasm.ValType.V128, v)
}

// Sign- or zero-extends the low 64 bits of `v` in place according to `load_kind` (`SimdV128Load8x8S..32x2U`).
Liftoff.EmitSimdExtendLowInPlace(mut self, v: masm_x64.Xmm, load_kind: u32) {
    if self.opts.features.Has(cpu.Feature.Sse41) {
        op := match load_kind {
            wasm.SimdV128Load8x8S { masm_x64.VecUn.Pmovsxbw }
            wasm.SimdV128Load8x8U { masm_x64.VecUn.Pmovzxbw }
            wasm.SimdV128Load16x4S { masm_x64.VecUn.Pmovsxwd }
            wasm.SimdV128Load16x4U { masm_x64.VecUn.Pmovzxwd }
            wasm.SimdV128Load32x2S { masm_x64.VecUn.Pmovsxdq }
            _ { masm_x64.VecUn.Pmovzxdq }
        }
        self.code.enc.SseUnRR(op, v, v)
        return
    }
    match load_kind {
        wasm.SimdV128Load8x8S {
            self.code.enc.SseRR(masm_x64.VecOp.Punpcklbw, v, v)
            self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psraw, v, 8)
        }
        wasm.SimdV128Load8x8U {
            self.code.enc.SseRR(masm_x64.VecOp.Pxor, XmmScratch, XmmScratch)
            self.code.enc.SseRR(masm_x64.VecOp.Punpcklbw, v, XmmScratch)
        }
        wasm.SimdV128Load16x4S {
            self.code.enc.SseRR(masm_x64.VecOp.Punpcklwd, v, v)
            self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psrad, v, 16)
        }
        wasm.SimdV128Load16x4U {
            self.code.enc.SseRR(masm_x64.VecOp.Pxor, XmmScratch, XmmScratch)
            self.code.enc.SseRR(masm_x64.VecOp.Punpcklwd, v, XmmScratch)
        }
        wasm.SimdV128Load32x2S {
            self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, v)
            self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psrad, XmmScratch, 31)
            self.code.enc.SseRR(masm_x64.VecOp.Punpckldq, v, XmmScratch)
        }
        _ {
            self.code.enc.SseRR(masm_x64.VecOp.Pxor, XmmScratch, XmmScratch)
            self.code.enc.SseRR(masm_x64.VecOp.Punpckldq, v, XmmScratch)
        }
    }
}

// --- Vector Shifts (`i8x16`, `i16x8`, `i32x4`, `i64x2`) ---

Liftoff.EmitSimdLaneShift(mut self, op: masm_x64.VecOp, mask: i32): WasmCompileError!void {
    cnt := try self.PopToGprRead()
    v := try self.PopToXmmMut()
    self.code.enc.MovRR(masm_x64.Width.W32, RegScratch, cnt)
    self.code.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, RegScratch, mask)
    self.code.enc.MovdXR(masm_x64.Width.W32, XmmScratch, RegScratch)
    self.code.enc.SseRR(op, v, XmmScratch)
    try self.PushXmm(wasm.ValType.V128, v)
}

Liftoff.EmitSimdI8x16Shift(mut self, mode: u8): WasmCompileError!void {
    // `mode`: 0 = shl, 1 = shr_s, 2 = shr_u. Widen to 16-bit halves, shift by `(cnt & 7)`, repack (100% SSE2!).
    cnt := try self.PopToGprRead()
    v := try self.PopToXmmMut()
    hi := self.AllocXmm()
    self.PinXmm(hi)
    sh := self.AllocXmm()
    self.PinXmm(sh)
    self.code.enc.MovRR(masm_x64.Width.W32, RegScratch, cnt)
    self.code.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, RegScratch, 7)
    self.code.enc.MovdXR(masm_x64.Width.W32, sh, RegScratch)

    self.code.enc.SseMov(masm_x64.VecMove.Movaps, hi, v)
    self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psrldq, hi, 8)
    if mode == 1 {
        // Signed right shift: sign-extend bytes -> i16, `psraw`, `packsswb`!
        self.EmitSimdExtendLowInPlace(v, wasm.SimdV128Load8x8S)
        self.EmitSimdExtendLowInPlace(hi, wasm.SimdV128Load8x8S)
        self.code.enc.SseRR(masm_x64.VecOp.Psraw, v, sh)
        self.code.enc.SseRR(masm_x64.VecOp.Psraw, hi, sh)
        self.code.enc.SseRR(masm_x64.VecOp.Packsswb, v, hi)
    } else {
        // Zero-extend bytes -> i16, `psllw` or `psrlw`, mask low byte `0x00FF`, `packuswb`!
        self.EmitSimdExtendLowInPlace(v, wasm.SimdV128Load8x8U)
        self.EmitSimdExtendLowInPlace(hi, wasm.SimdV128Load8x8U)
        op := if mode == 0 { masm_x64.VecOp.Psllw } else { masm_x64.VecOp.Psrlw }
        self.code.enc.SseRR(op, v, sh)
        self.code.enc.SseRR(op, hi, sh)
        if mode == 0 {
            lo_mask := self.code.enc.Const128(I16LoByte64, I16LoByte64)
            self.code.enc.SseRM(masm_x64.VecOp.Pand, v, masm_x64.Mem.Rip(lo_mask))
            self.code.enc.SseRM(masm_x64.VecOp.Pand, hi, masm_x64.Mem.Rip(lo_mask))
        }
        self.code.enc.SseRR(masm_x64.VecOp.Packuswb, v, hi)
    }
    try self.PushXmm(wasm.ValType.V128, v)
}

Liftoff.EmitSimdI64x2ShrS(mut self): WasmCompileError!void {
    // Exact 5-instruction SSE2 arithmetic right shift of 64-bit lanes:
    // `sign_mask = (v < 0) ? -1 : 0`, `res = ((v ^ sign_mask) >>_u (cnt & 63)) ^ sign_mask`.
    cnt := try self.PopToGprRead()
    v := try self.PopToXmmMut()
    sign_m := self.AllocXmm()
    self.PinXmm(sign_m)
    self.code.enc.MovRR(masm_x64.Width.W32, RegScratch, cnt)
    self.code.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, RegScratch, 63)
    self.code.enc.MovdXR(masm_x64.Width.W32, XmmScratch, RegScratch)

    self.code.enc.SseShufRR(masm_x64.VecShuf.Pshufd, sign_m, v, 0xF5)
    self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psrad, sign_m, 31)
    self.code.enc.SseRR(masm_x64.VecOp.Pxor, v, sign_m)
    self.code.enc.SseRR(masm_x64.VecOp.Psrlq, v, XmmScratch)
    self.code.enc.SseRR(masm_x64.VecOp.Pxor, v, sign_m)
    try self.PushXmm(wasm.ValType.V128, v)
}

// --- Integer Min/Max, Pairwise Extadd, Q15mulr, Mul & Extmul ---

Liftoff.EmitSimdIntMinMax(mut self, w: u32, signed: bool, is_min: bool): WasmCompileError!void {
    if self.opts.features.Has(cpu.Feature.Sse41) {
        op := match w {
            1 { if is_min { masm_x64.VecOp.Pminsb } else { masm_x64.VecOp.Pmaxsb } }
            2 { if is_min { masm_x64.VecOp.Pminuw } else { masm_x64.VecOp.Pmaxuw } }
            _ {
                if signed {
                    if is_min { masm_x64.VecOp.Pminsd } else { masm_x64.VecOp.Pmaxsd }
                } else {
                    if is_min { masm_x64.VecOp.Pminud } else { masm_x64.VecOp.Pmaxud }
                }
            }
        }
        try self.EmitSimdBinSimple(op)
        return
    }
    // Baseline SSE2 fallback: compute `mask = (a > b)` (biased by sign mask if unsigned), then blend!
    b := try self.PopToXmmRead()
    a := try self.PopToXmmMut()
    mask := self.AllocXmm()
    self.PinXmm(mask)
    gt_op := if w == 1 { masm_x64.VecOp.Pcmpgtb } else if w == 2 { masm_x64.VecOp.Pcmpgtw } else { masm_x64.VecOp.Pcmpgtd }
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, mask, a)
    if signed {
        self.code.enc.SseRR(gt_op, mask, b)
    } else {
        sign_m := if w == 1 { I8SignMask64 } else if w == 2 { I16SignMask64 } else { I32SignMask64 }
        lbl := self.code.enc.Const128(sign_m, sign_m)
        self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, b)
        self.code.enc.SseRM(masm_x64.VecOp.Pxor, mask, masm_x64.Mem.Rip(lbl))
        self.code.enc.SseRM(masm_x64.VecOp.Pxor, XmmScratch, masm_x64.Mem.Rip(lbl))
        self.code.enc.SseRR(gt_op, mask, XmmScratch)
    }
    // `mask` is all-1s where `a > b`.
    // For `max`: `(mask & a) | (~mask & b)`. For `min`: `(~mask & a) | (mask & b)`.
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, mask)
    if is_min {
        self.code.enc.SseRR(masm_x64.VecOp.Pandn, XmmScratch, a)
        self.code.enc.SseRR(masm_x64.VecOp.Pand, mask, b)
    } else {
        self.code.enc.SseRR(masm_x64.VecOp.Pand, a, mask)
        self.code.enc.SseRR(masm_x64.VecOp.Pandn, XmmScratch, b)
        self.code.enc.SseRR(masm_x64.VecOp.Por, a, XmmScratch)
        try self.PushXmm(wasm.ValType.V128, a)
        return
    }
    self.code.enc.SseRR(masm_x64.VecOp.Por, XmmScratch, mask)
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, a, XmmScratch)
    try self.PushXmm(wasm.ValType.V128, a)
}

Liftoff.EmitSimdExtaddPairwise(mut self, is_i16: bool, signed: bool): WasmCompileError!void {
    v := try self.PopToXmmMut()
    if is_i16 {
        if signed {
            if self.opts.features.Has(cpu.Feature.Ssse3) {
                ones := self.code.enc.Const128(I8Ones64, I8Ones64)
                self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, XmmScratch, masm_x64.Mem.Rip(ones))
                self.code.enc.SseRR(masm_x64.VecOp.Pmaddubsw, XmmScratch, v)
                self.code.enc.SseMov(masm_x64.VecMove.Movaps, v, XmmScratch)
            } else {
                // Even bytes sign-extended (`psllw 8; psraw 8`) + odd bytes sign-extended (`psraw 8`).
                self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, v)
                self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psllw, v, 8)
                self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psraw, v, 8)
                self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psraw, XmmScratch, 8)
                self.code.enc.SseRR(masm_x64.VecOp.Paddw, v, XmmScratch)
            }
        } else {
            lo_mask := self.code.enc.Const128(I16LoByte64, I16LoByte64)
            self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, v)
            self.code.enc.SseRM(masm_x64.VecOp.Pand, v, masm_x64.Mem.Rip(lo_mask))
            self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psrlw, XmmScratch, 8)
            self.code.enc.SseRR(masm_x64.VecOp.Paddw, v, XmmScratch)
        }
    } else {
        if signed {
            ones := self.code.enc.Const128(I16Ones64, I16Ones64)
            self.code.enc.SseRM(masm_x64.VecOp.Pmaddwd, v, masm_x64.Mem.Rip(ones))
        } else {
            lo_mask := self.code.enc.Const128(I32LoWord64, I32LoWord64)
            self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, v)
            self.code.enc.SseRM(masm_x64.VecOp.Pand, v, masm_x64.Mem.Rip(lo_mask))
            self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psrld, XmmScratch, 16)
            self.code.enc.SseRR(masm_x64.VecOp.Paddd, v, XmmScratch)
        }
    }
    try self.PushXmm(wasm.ValType.V128, v)
}

Liftoff.EmitSimdQ15mulrSatS(mut self): WasmCompileError!void {
    b := try self.PopToXmmRead()
    a := try self.PopToXmmMut()
    if self.opts.features.Has(cpu.Feature.Ssse3) {
        // `pmulhrsw` computes `(a * b + 16384) >> 15`; only `(-32768 * -32768)` produces `0x8000` -> saturate to `0x7FFF`!
        self.code.enc.SseRR(masm_x64.VecOp.Pmulhrsw, a, b)
        min16 := self.code.enc.Const128(I16SignMask64, I16SignMask64)
        self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, XmmScratch, masm_x64.Mem.Rip(min16))
        self.code.enc.SseRR(masm_x64.VecOp.Pcmpeqw, XmmScratch, a)
        self.code.enc.SseRR(masm_x64.VecOp.Pxor, a, XmmScratch)
        try self.PushXmm(wasm.ValType.V128, a)
        return
    }
    // Baseline SSE2: `lo = pmullw(a, b)`, `hi = pmulhw(a, b)`, interleave to 32-bit products, add `0x4000`, `psrad 15`, `packssdw`!
    hi := self.AllocXmm()
    self.PinXmm(hi)
    p_lo := self.AllocXmm()
    self.PinXmm(p_lo)
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, hi, a)
    self.code.enc.SseRR(masm_x64.VecOp.Pmullw, a, b)
    self.code.enc.SseRR(masm_x64.VecOp.Pmulhw, hi, b)
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, p_lo, a)
    self.code.enc.SseRR(masm_x64.VecOp.Punpcklwd, p_lo, hi)
    self.code.enc.SseRR(masm_x64.VecOp.Punpckhwd, a, hi)
    rnd := self.code.enc.Const128(0x0000_4000_0000_4000, 0x0000_4000_0000_4000)
    self.code.enc.SseRM(masm_x64.VecOp.Paddd, p_lo, masm_x64.Mem.Rip(rnd))
    self.code.enc.SseRM(masm_x64.VecOp.Paddd, a, masm_x64.Mem.Rip(rnd))
    self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psrad, p_lo, 15)
    self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psrad, a, 15)
    self.code.enc.SseRR(masm_x64.VecOp.Packssdw, p_lo, a)
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, a, p_lo)
    try self.PushXmm(wasm.ValType.V128, a)
}

Liftoff.EmitSimdI32x4Mul(mut self): WasmCompileError!void {
    if self.opts.features.Has(cpu.Feature.Sse41) {
        try self.EmitSimdBinSimple(masm_x64.VecOp.Pmulld)
        return
    }
    b := try self.PopToXmmRead()
    a := try self.PopToXmmMut()
    odd := self.AllocXmm()
    self.PinXmm(odd)
    self.code.enc.SseShufRR(masm_x64.VecShuf.Pshufd, odd, a, 0xF5)
    self.code.enc.SseShufRR(masm_x64.VecShuf.Pshufd, XmmScratch, b, 0xF5)
    self.code.enc.SseRR(masm_x64.VecOp.Pmuludq, odd, XmmScratch)
    self.code.enc.SseRR(masm_x64.VecOp.Pmuludq, a, b)
    self.code.enc.SseShufRR(masm_x64.VecShuf.Pshufd, a, a, 0x08)
    self.code.enc.SseShufRR(masm_x64.VecShuf.Pshufd, odd, odd, 0x08)
    self.code.enc.SseRR(masm_x64.VecOp.Punpckldq, a, odd)
    try self.PushXmm(wasm.ValType.V128, a)
}

Liftoff.EmitSimdI64x2Mul(mut self): WasmCompileError!void {
    b := try self.PopToXmmRead()
    a := try self.PopToXmmMut()
    self.EmitSimdI64x2MulInPlace(a, b)
    try self.PushXmm(wasm.ValType.V128, a)
}

// Pure SSE2 `i64x2.mul`: `lo(a)*lo(b) + ((hi(a)*lo(b) + lo(a)*hi(b)) << 32)`.
Liftoff.EmitSimdI64x2MulInPlace(mut self, a: masm_x64.Xmm, b: masm_x64.Xmm) {
    t1 := self.AllocXmm()
    self.PinXmm(t1)
    t2 := self.AllocXmm()
    self.PinXmm(t2)
    // `t1 = (a >> 32) * lo(b)`
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, t1, a)
    self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psrlq, t1, 32)
    self.code.enc.SseRR(masm_x64.VecOp.Pmuludq, t1, b)
    // `t2 = (b >> 32) * lo(a)`
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, t2, b)
    self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psrlq, t2, 32)
    self.code.enc.SseRR(masm_x64.VecOp.Pmuludq, t2, a)
    self.code.enc.SseRR(masm_x64.VecOp.Paddq, t1, t2)
    self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psllq, t1, 32)
    self.code.enc.SseRR(masm_x64.VecOp.Pmuludq, a, b)
    self.code.enc.SseRR(masm_x64.VecOp.Paddq, a, t1)
    self.UnpinXmm(t2)
    self.UnpinXmm(t1)
}

Liftoff.EmitSimdExtmul(mut self, src_bytes: u32, high: bool, signed: bool): WasmCompileError!void {
    b := try self.PopToXmmMut()
    a := try self.PopToXmmMut()
    if src_bytes == 1 {
        kind := if signed { wasm.SimdV128Load8x8S } else { wasm.SimdV128Load8x8U }
        if high {
            self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psrldq, a, 8)
            self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psrldq, b, 8)
        }
        self.EmitSimdExtendLowInPlace(a, kind)
        self.EmitSimdExtendLowInPlace(b, kind)
        self.code.enc.SseRR(masm_x64.VecOp.Pmullw, a, b)
        try self.PushXmm(wasm.ValType.V128, a)
        return
    }
    if src_bytes == 2 {
        // Pure SSE2 3-instruction `i32x4.extmul_{low,high}_i16x8_{s,u}` using `pmullw` + `pmulhw`/`pmulhuw` + `punpckl/hwd`!
        self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, a)
        self.code.enc.SseRR(masm_x64.VecOp.Pmullw, a, b)
        self.code.enc.SseRR(if signed { masm_x64.VecOp.Pmulhw } else { masm_x64.VecOp.Pmulhuw }, XmmScratch, b)
        self.code.enc.SseRR(if high { masm_x64.VecOp.Punpckhwd } else { masm_x64.VecOp.Punpcklwd }, a, XmmScratch)
        try self.PushXmm(wasm.ValType.V128, a)
        return
    }
    // `src_bytes == 4`: `i64x2.extmul_{low,high}_i32x4_{s,u}`.
    shuf_imm: u8 = if high { 0xFA } else { 0x50 }
    if !signed {
        self.code.enc.SseShufRR(masm_x64.VecShuf.Pshufd, a, a, shuf_imm)
        self.code.enc.SseShufRR(masm_x64.VecShuf.Pshufd, b, b, shuf_imm)
        self.code.enc.SseRR(masm_x64.VecOp.Pmuludq, a, b)
        try self.PushXmm(wasm.ValType.V128, a)
        return
    }
    if self.opts.features.Has(cpu.Feature.Sse41) {
        self.code.enc.SseShufRR(masm_x64.VecShuf.Pshufd, a, a, shuf_imm)
        self.code.enc.SseShufRR(masm_x64.VecShuf.Pshufd, b, b, shuf_imm)
        self.code.enc.SseRR(masm_x64.VecOp.Pmuldq, a, b)
        try self.PushXmm(wasm.ValType.V128, a)
        return
    }
    // Baseline SSE2 signed `i64x2.extmul`: extend both to `i64x2`, then `EmitSimdI64x2MulInPlace`.
    if high {
        self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psrldq, a, 8)
        self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psrldq, b, 8)
    }
    self.EmitSimdExtendLowInPlace(a, wasm.SimdV128Load32x2S)
    self.EmitSimdExtendLowInPlace(b, wasm.SimdV128Load32x2S)
    self.EmitSimdI64x2MulInPlace(a, b)
    try self.PushXmm(wasm.ValType.V128, a)
}
