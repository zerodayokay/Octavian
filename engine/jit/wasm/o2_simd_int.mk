// Tier 2 `Helios-Wasm O2` SIMD128 (`0xFD`) lowering — Part 2:
// `EmitO2SimdUnary`, `EmitO2SimdBinary`, `EmitO2SimdShift` covering every remaining integer,
// bitwise, swizzle, comparison, unary, narrow, extend, shift, arithmetic, saturating arithmetic,
// min/max, avgr_u, extadd_pairwise, q15mulr_sat_s, dot, mul, and extmul opcode across Baseline/V2/V3!
// Uses ONLY `RegScratch`, `XmmScratch`, `XmmScratch2`, and `OffFrameTempA..E` (zero extra allocatable regs!).
// 100% pure safe Mk (zero unsafe).

import masm_x64
import oct_front.wasm
import oct_platform.cpu
import wasm_ir

// --- `SimdUnary` Dispatch (`[v128] -> [v128]`) ---

O2.EmitO2SimdUnary(mut self, res: wasm_ir.ValId, v0: wasm_ir.ValId, sub: u32): WasmCompileError!void {
    match sub {
        wasm.SimdV128Not {
            src := self.ReadXmm(v0, wasm_ir.IrType.V128, XmmScratch2)
            dst := self.DstXmmOr(res, XmmScratch2)
            self.VecBin(masm_x64.VecOp.Pcmpeqd, XmmScratch, XmmScratch, XmmScratch)
            self.VecBin(masm_x64.VecOp.Pxor, dst, src, XmmScratch)
            self.StoreXmm(res, wasm_ir.IrType.V128, dst)
        }
        wasm.SimdF32x4DemoteF64x2Zero {
            src := self.ReadXmm(v0, wasm_ir.IrType.V128, XmmScratch)
            dst := self.DstXmmOr(res, XmmScratch)
            self.VecUn(masm_x64.VecUn.Cvtpd2ps, dst, src)
            self.StoreXmm(res, wasm_ir.IrType.V128, dst)
        }
        wasm.SimdF64x2PromoteLowF32x4 {
            src := self.ReadXmm(v0, wasm_ir.IrType.V128, XmmScratch)
            dst := self.DstXmmOr(res, XmmScratch)
            self.VecUn(masm_x64.VecUn.Cvtps2pd, dst, src)
            self.StoreXmm(res, wasm_ir.IrType.V128, dst)
        }
        wasm.SimdF32x4Ceil { self.EmitO2SimdFpRound(res, v0, true, masm_x64.RoundMode.Ceil) }
        wasm.SimdF32x4Floor { self.EmitO2SimdFpRound(res, v0, true, masm_x64.RoundMode.Floor) }
        wasm.SimdF32x4Trunc { self.EmitO2SimdFpRound(res, v0, true, masm_x64.RoundMode.Trunc) }
        wasm.SimdF32x4Nearest { self.EmitO2SimdFpRound(res, v0, true, masm_x64.RoundMode.Nearest) }
        wasm.SimdF64x2Ceil { self.EmitO2SimdFpRound(res, v0, false, masm_x64.RoundMode.Ceil) }
        wasm.SimdF64x2Floor { self.EmitO2SimdFpRound(res, v0, false, masm_x64.RoundMode.Floor) }
        wasm.SimdF64x2Trunc { self.EmitO2SimdFpRound(res, v0, false, masm_x64.RoundMode.Trunc) }
        wasm.SimdF64x2Nearest { self.EmitO2SimdFpRound(res, v0, false, masm_x64.RoundMode.Nearest) }
        wasm.SimdF32x4Abs {
            src := self.ReadXmm(v0, wasm_ir.IrType.V128, XmmScratch)
            dst := self.DstXmmOr(res, XmmScratch)
            lbl := self.code.enc.Const128(F32x4AbsLo, F32x4AbsLo)
            self.VecBinM(masm_x64.VecOp.Andps, dst, src, masm_x64.Mem.Rip(lbl))
            self.StoreXmm(res, wasm_ir.IrType.V128, dst)
        }
        wasm.SimdF32x4Neg {
            src := self.ReadXmm(v0, wasm_ir.IrType.V128, XmmScratch)
            dst := self.DstXmmOr(res, XmmScratch)
            lbl := self.code.enc.Const128(F32x4SignLo, F32x4SignLo)
            self.VecBinM(masm_x64.VecOp.Xorps, dst, src, masm_x64.Mem.Rip(lbl))
            self.StoreXmm(res, wasm_ir.IrType.V128, dst)
        }
        wasm.SimdF32x4Sqrt {
            src := self.ReadXmm(v0, wasm_ir.IrType.V128, XmmScratch)
            dst := self.DstXmmOr(res, XmmScratch)
            self.VecUn(masm_x64.VecUn.Sqrtps, dst, src)
            self.StoreXmm(res, wasm_ir.IrType.V128, dst)
        }
        wasm.SimdF64x2Abs {
            src := self.ReadXmm(v0, wasm_ir.IrType.V128, XmmScratch)
            dst := self.DstXmmOr(res, XmmScratch)
            lbl := self.code.enc.Const128(F64x2AbsLo, F64x2AbsLo)
            self.VecBinM(masm_x64.VecOp.Andpd, dst, src, masm_x64.Mem.Rip(lbl))
            self.StoreXmm(res, wasm_ir.IrType.V128, dst)
        }
        wasm.SimdF64x2Neg {
            src := self.ReadXmm(v0, wasm_ir.IrType.V128, XmmScratch)
            dst := self.DstXmmOr(res, XmmScratch)
            lbl := self.code.enc.Const128(F64x2SignLo, F64x2SignLo)
            self.VecBinM(masm_x64.VecOp.Xorpd, dst, src, masm_x64.Mem.Rip(lbl))
            self.StoreXmm(res, wasm_ir.IrType.V128, dst)
        }
        wasm.SimdF64x2Sqrt {
            src := self.ReadXmm(v0, wasm_ir.IrType.V128, XmmScratch)
            dst := self.DstXmmOr(res, XmmScratch)
            self.VecUn(masm_x64.VecUn.Sqrtpd, dst, src)
            self.StoreXmm(res, wasm_ir.IrType.V128, dst)
        }
        wasm.SimdI32x4TruncSatF32x4S { self.EmitO2SimdTruncSatF32x4(res, v0, true) }
        wasm.SimdI32x4TruncSatF32x4U { self.EmitO2SimdTruncSatF32x4(res, v0, false) }
        wasm.SimdF32x4ConvertI32x4S {
            src := self.ReadXmm(v0, wasm_ir.IrType.V128, XmmScratch)
            dst := self.DstXmmOr(res, XmmScratch)
            self.VecUn(masm_x64.VecUn.Cvtdq2ps, dst, src)
            self.StoreXmm(res, wasm_ir.IrType.V128, dst)
        }
        wasm.SimdF32x4ConvertI32x4U { self.EmitO2SimdConvertF32x4U(res, v0) }
        wasm.SimdI32x4TruncSatF64x2SZero { self.EmitO2SimdTruncSatF64x2(res, v0, true) }
        wasm.SimdI32x4TruncSatF64x2UZero { self.EmitO2SimdTruncSatF64x2(res, v0, false) }
        wasm.SimdF64x2ConvertLowI32x4S {
            src := self.ReadXmm(v0, wasm_ir.IrType.V128, XmmScratch)
            dst := self.DstXmmOr(res, XmmScratch)
            self.VecUn(masm_x64.VecUn.Cvtdq2pd, dst, src)
            self.StoreXmm(res, wasm_ir.IrType.V128, dst)
        }
        wasm.SimdF64x2ConvertLowI32x4U { self.EmitO2SimdConvertF64x2U(res, v0) }

        wasm.SimdI8x16Abs { self.EmitO2SimdIntAbs(res, v0, 1) }
        wasm.SimdI16x8Abs { self.EmitO2SimdIntAbs(res, v0, 2) }
        wasm.SimdI32x4Abs { self.EmitO2SimdIntAbs(res, v0, 4) }
        wasm.SimdI64x2Abs { self.EmitO2SimdI64x2Abs(res, v0) }
        wasm.SimdI8x16Neg { self.EmitO2SimdIntNeg(res, v0, masm_x64.VecOp.Psubb) }
        wasm.SimdI16x8Neg { self.EmitO2SimdIntNeg(res, v0, masm_x64.VecOp.Psubw) }
        wasm.SimdI32x4Neg { self.EmitO2SimdIntNeg(res, v0, masm_x64.VecOp.Psubd) }
        wasm.SimdI64x2Neg { self.EmitO2SimdIntNeg(res, v0, masm_x64.VecOp.Psubq) }
        wasm.SimdI8x16Popcnt { self.EmitO2SimdI8x16Popcnt(res, v0) }

        wasm.SimdI16x8ExtaddPairwiseI8x16S { self.EmitO2SimdExtaddPairwise(res, v0, true, true) }
        wasm.SimdI16x8ExtaddPairwiseI8x16U { self.EmitO2SimdExtaddPairwise(res, v0, true, false) }
        wasm.SimdI32x4ExtaddPairwiseI16x8S { self.EmitO2SimdExtaddPairwise(res, v0, false, true) }
        wasm.SimdI32x4ExtaddPairwiseI16x8U { self.EmitO2SimdExtaddPairwise(res, v0, false, false) }

        wasm.SimdI16x8ExtendLowI8x16S { self.EmitO2SimdExtendOp(res, v0, wasm.SimdV128Load8x8S, false) }
        wasm.SimdI16x8ExtendHighI8x16S { self.EmitO2SimdExtendOp(res, v0, wasm.SimdV128Load8x8S, true) }
        wasm.SimdI16x8ExtendLowI8x16U { self.EmitO2SimdExtendOp(res, v0, wasm.SimdV128Load8x8U, false) }
        wasm.SimdI16x8ExtendHighI8x16U { self.EmitO2SimdExtendOp(res, v0, wasm.SimdV128Load8x8U, true) }
        wasm.SimdI32x4ExtendLowI16x8S { self.EmitO2SimdExtendOp(res, v0, wasm.SimdV128Load16x4S, false) }
        wasm.SimdI32x4ExtendHighI16x8S { self.EmitO2SimdExtendOp(res, v0, wasm.SimdV128Load16x4S, true) }
        wasm.SimdI32x4ExtendLowI16x8U { self.EmitO2SimdExtendOp(res, v0, wasm.SimdV128Load16x4U, false) }
        wasm.SimdI32x4ExtendHighI16x8U { self.EmitO2SimdExtendOp(res, v0, wasm.SimdV128Load16x4U, true) }
        wasm.SimdI64x2ExtendLowI32x4S { self.EmitO2SimdExtendOp(res, v0, wasm.SimdV128Load32x2S, false) }
        wasm.SimdI64x2ExtendHighI32x4S { self.EmitO2SimdExtendOp(res, v0, wasm.SimdV128Load32x2S, true) }
        wasm.SimdI64x2ExtendLowI32x4U { self.EmitO2SimdExtendOp(res, v0, wasm.SimdV128Load32x2U, false) }
        wasm.SimdI64x2ExtendHighI32x4U { self.EmitO2SimdExtendOp(res, v0, wasm.SimdV128Load32x2U, true) }
        _ { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "unknown SIMD unary sub-opcode") }
    }
}

// --- `SimdBinary` Dispatch (`[v128, v128] -> [v128]`) ---

O2.EmitO2SimdBinary(mut self, res: wasm_ir.ValId, v0: wasm_ir.ValId, v1: wasm_ir.ValId, sub: u32): WasmCompileError!void {
    if sub >= wasm.SimdI8x16Eq && sub <= wasm.SimdI32x4GeU {
        self.EmitO2SimdIntCmp(res, v0, v1, sub)
        return
    }
    if sub >= wasm.SimdF32x4Eq && sub <= wasm.SimdF64x2Ge {
        self.EmitO2SimdFpCmp(res, v0, v1, sub)
        return
    }
    if sub >= wasm.SimdI64x2Eq && sub <= wasm.SimdI64x2GeS {
        self.EmitO2SimdI64Cmp(res, v0, v1, sub)
        return
    }
    match sub {
        wasm.SimdI8x16Swizzle { self.EmitO2SimdSwizzle(res, v0, v1) }
        wasm.SimdV128And { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Pand) }
        wasm.SimdV128Andnot {
            // Wasm `andnot(a, b) = a & ~b`; x86 `pandn(x, y) = ~x & y`, so `pandn(b, a)`!
            a := self.ReadXmm(v0, wasm_ir.IrType.V128, XmmScratch)
            b := self.ReadXmm(v1, wasm_ir.IrType.V128, XmmScratch2)
            dst := self.DstXmmOr(res, XmmScratch)
            self.VecBin(masm_x64.VecOp.Pandn, dst, b, a)
            self.StoreXmm(res, wasm_ir.IrType.V128, dst)
        }
        wasm.SimdV128Or { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Por) }
        wasm.SimdV128Xor { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Pxor) }

        wasm.SimdI8x16NarrowI16x8S { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Packsswb) }
        wasm.SimdI8x16NarrowI16x8U { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Packuswb) }
        wasm.SimdI8x16Add { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Paddb) }
        wasm.SimdI8x16AddSatS { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Paddsb) }
        wasm.SimdI8x16AddSatU { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Paddusb) }
        wasm.SimdI8x16Sub { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Psubb) }
        wasm.SimdI8x16SubSatS { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Psubsb) }
        wasm.SimdI8x16SubSatU { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Psubusb) }
        wasm.SimdI8x16MinS { self.EmitO2SimdIntMinMax(res, v0, v1, 1, true, true) }
        wasm.SimdI8x16MinU { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Pminub) }
        wasm.SimdI8x16MaxS { self.EmitO2SimdIntMinMax(res, v0, v1, 1, true, false) }
        wasm.SimdI8x16MaxU { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Pmaxub) }
        wasm.SimdI8x16AvgrU { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Pavgb) }

        wasm.SimdI16x8Q15mulrSatS { self.EmitO2SimdQ15mulrSatS(res, v0, v1) }
        wasm.SimdI16x8NarrowI32x4S { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Packssdw) }
        wasm.SimdI16x8NarrowI32x4U { self.EmitO2SimdNarrowI32x4U(res, v0, v1) }
        wasm.SimdI16x8Add { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Paddw) }
        wasm.SimdI16x8AddSatS { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Paddsw) }
        wasm.SimdI16x8AddSatU { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Paddusw) }
        wasm.SimdI16x8Sub { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Psubw) }
        wasm.SimdI16x8SubSatS { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Psubsw) }
        wasm.SimdI16x8SubSatU { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Psubusw) }
        wasm.SimdI16x8Mul { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Pmullw) }
        wasm.SimdI16x8MinS { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Pminsw) }
        wasm.SimdI16x8MinU { self.EmitO2SimdIntMinMax(res, v0, v1, 2, false, true) }
        wasm.SimdI16x8MaxS { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Pmaxsw) }
        wasm.SimdI16x8MaxU { self.EmitO2SimdIntMinMax(res, v0, v1, 2, false, false) }
        wasm.SimdI16x8AvgrU { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Pavgw) }
        wasm.SimdI16x8ExtmulLowI8x16S { self.EmitO2SimdExtmul(res, v0, v1, 1, false, true) }
        wasm.SimdI16x8ExtmulHighI8x16S { self.EmitO2SimdExtmul(res, v0, v1, 1, true, true) }
        wasm.SimdI16x8ExtmulLowI8x16U { self.EmitO2SimdExtmul(res, v0, v1, 1, false, false) }
        wasm.SimdI16x8ExtmulHighI8x16U { self.EmitO2SimdExtmul(res, v0, v1, 1, true, false) }

        wasm.SimdI32x4Add { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Paddd) }
        wasm.SimdI32x4Sub { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Psubd) }
        wasm.SimdI32x4Mul { self.EmitO2SimdI32x4Mul(res, v0, v1) }
        wasm.SimdI32x4MinS { self.EmitO2SimdIntMinMax(res, v0, v1, 4, true, true) }
        wasm.SimdI32x4MinU { self.EmitO2SimdIntMinMax(res, v0, v1, 4, false, true) }
        wasm.SimdI32x4MaxS { self.EmitO2SimdIntMinMax(res, v0, v1, 4, true, false) }
        wasm.SimdI32x4MaxU { self.EmitO2SimdIntMinMax(res, v0, v1, 4, false, false) }
        wasm.SimdI32x4DotI16x8S { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Pmaddwd) }
        wasm.SimdI32x4ExtmulLowI16x8S { self.EmitO2SimdExtmul(res, v0, v1, 2, false, true) }
        wasm.SimdI32x4ExtmulHighI16x8S { self.EmitO2SimdExtmul(res, v0, v1, 2, true, true) }
        wasm.SimdI32x4ExtmulLowI16x8U { self.EmitO2SimdExtmul(res, v0, v1, 2, false, false) }
        wasm.SimdI32x4ExtmulHighI16x8U { self.EmitO2SimdExtmul(res, v0, v1, 2, true, false) }

        wasm.SimdI64x2Add { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Paddq) }
        wasm.SimdI64x2Sub { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Psubq) }
        wasm.SimdI64x2Mul { self.EmitO2SimdI64x2Mul(res, v0, v1) }
        wasm.SimdI64x2ExtmulLowI32x4S { self.EmitO2SimdExtmul(res, v0, v1, 4, false, true) }
        wasm.SimdI64x2ExtmulHighI32x4S { self.EmitO2SimdExtmul(res, v0, v1, 4, true, true) }
        wasm.SimdI64x2ExtmulLowI32x4U { self.EmitO2SimdExtmul(res, v0, v1, 4, false, false) }
        wasm.SimdI64x2ExtmulHighI32x4U { self.EmitO2SimdExtmul(res, v0, v1, 4, true, false) }

        wasm.SimdF32x4Add { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Addps) }
        wasm.SimdF32x4Sub { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Subps) }
        wasm.SimdF32x4Mul { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Mulps) }
        wasm.SimdF32x4Div { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Divps) }
        wasm.SimdF32x4Min { self.EmitO2SimdFpMinMax(res, v0, v1, true, true) }
        wasm.SimdF32x4Max { self.EmitO2SimdFpMinMax(res, v0, v1, true, false) }
        wasm.SimdF32x4Pmin { self.EmitO2SimdBinSimple(res, v1, v0, masm_x64.VecOp.Minps) }
        wasm.SimdF32x4Pmax { self.EmitO2SimdBinSimple(res, v1, v0, masm_x64.VecOp.Maxps) }

        wasm.SimdF64x2Add { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Addpd) }
        wasm.SimdF64x2Sub { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Subpd) }
        wasm.SimdF64x2Mul { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Mulpd) }
        wasm.SimdF64x2Div { self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Divpd) }
        wasm.SimdF64x2Min { self.EmitO2SimdFpMinMax(res, v0, v1, false, true) }
        wasm.SimdF64x2Max { self.EmitO2SimdFpMinMax(res, v0, v1, false, false) }
        wasm.SimdF64x2Pmin { self.EmitO2SimdBinSimple(res, v1, v0, masm_x64.VecOp.Minpd) }
        wasm.SimdF64x2Pmax { self.EmitO2SimdBinSimple(res, v1, v0, masm_x64.VecOp.Maxpd) }
        _ { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "unknown SIMD binary sub-opcode") }
    }
}

O2.EmitO2SimdBinSimple(mut self, res: wasm_ir.ValId, v0: wasm_ir.ValId, v1: wasm_ir.ValId, op: masm_x64.VecOp) {
    a := self.ReadXmm(v0, wasm_ir.IrType.V128, XmmScratch)
    b := self.ReadXmm(v1, wasm_ir.IrType.V128, XmmScratch2)
    dst := self.DstXmmOr(res, XmmScratch)
    self.VecBin(op, dst, a, b)
    self.StoreXmm(res, wasm_ir.IrType.V128, dst)
}

// --- `SimdShift` Dispatch (`[v128, i32] -> [v128]`) ---

O2.EmitO2SimdShift(mut self, res: wasm_ir.ValId, vec_v: wasm_ir.ValId, cnt_v: wasm_ir.ValId, sub: u32): WasmCompileError!void {
    match sub {
        wasm.SimdI8x16Shl { self.EmitO2SimdI8x16Shift(res, vec_v, cnt_v, 0) }
        wasm.SimdI8x16ShrS { self.EmitO2SimdI8x16Shift(res, vec_v, cnt_v, 1) }
        wasm.SimdI8x16ShrU { self.EmitO2SimdI8x16Shift(res, vec_v, cnt_v, 2) }
        wasm.SimdI16x8Shl { self.EmitO2SimdLaneShift(res, vec_v, cnt_v, masm_x64.VecOp.Psllw, masm_x64.VecShiftImm.Psllw, 15) }
        wasm.SimdI16x8ShrS { self.EmitO2SimdLaneShift(res, vec_v, cnt_v, masm_x64.VecOp.Psraw, masm_x64.VecShiftImm.Psraw, 15) }
        wasm.SimdI16x8ShrU { self.EmitO2SimdLaneShift(res, vec_v, cnt_v, masm_x64.VecOp.Psrlw, masm_x64.VecShiftImm.Psrlw, 15) }
        wasm.SimdI32x4Shl { self.EmitO2SimdLaneShift(res, vec_v, cnt_v, masm_x64.VecOp.Pslld, masm_x64.VecShiftImm.Pslld, 31) }
        wasm.SimdI32x4ShrS { self.EmitO2SimdLaneShift(res, vec_v, cnt_v, masm_x64.VecOp.Psrad, masm_x64.VecShiftImm.Psrad, 31) }
        wasm.SimdI32x4ShrU { self.EmitO2SimdLaneShift(res, vec_v, cnt_v, masm_x64.VecOp.Psrld, masm_x64.VecShiftImm.Psrld, 31) }
        wasm.SimdI64x2Shl { self.EmitO2SimdLaneShift(res, vec_v, cnt_v, masm_x64.VecOp.Psllq, masm_x64.VecShiftImm.Psllq, 63) }
        wasm.SimdI64x2ShrS { self.EmitO2SimdI64x2ShrS(res, vec_v, cnt_v) }
        wasm.SimdI64x2ShrU { self.EmitO2SimdLaneShift(res, vec_v, cnt_v, masm_x64.VecOp.Psrlq, masm_x64.VecShiftImm.Psrlq, 63) }
        _ { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "unknown SIMD shift sub-opcode") }
    }
}

O2.EmitO2SimdLaneShift(
    mut self,
    res: wasm_ir.ValId,
    vec_v: wasm_ir.ValId,
    cnt_v: wasm_ir.ValId,
    op: masm_x64.VecOp,
    imm_op: masm_x64.VecShiftImm,
    mask: i32,
) {
    src := self.ReadXmm(vec_v, wasm_ir.IrType.V128, XmmScratch2)
    dst := self.DstXmmOr(res, XmmScratch2)
    if c := self.TryConstI32(cnt_v) {
        sh := Trunc[u8](c & Trunc[u32](mask))
        self.VecShiftI(imm_op, dst, src, sh)
        self.StoreXmm(res, wasm_ir.IrType.V128, dst)
        return
    }
    self.LoadGprInto(RegScratch, cnt_v, masm_x64.Width.W32)
    self.code.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, RegScratch, mask)
    self.VecMovdXR(masm_x64.Width.W32, XmmScratch, RegScratch)
    self.VecBin(op, dst, src, XmmScratch)
    self.StoreXmm(res, wasm_ir.IrType.V128, dst)
}

O2.EmitO2SimdI8x16Shift(mut self, res: wasm_ir.ValId, vec_v: wasm_ir.ValId, cnt_v: wasm_ir.ValId, mode: u8) {
    self.LoadGprInto(RegScratch, cnt_v, masm_x64.Width.W32)
    self.code.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, RegScratch, 7)
    self.VecMovdXR(masm_x64.Width.W32, XmmScratch, RegScratch)
    self.VecStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempA), XmmScratch)

    // Stage low half in `XmmScratch2`, save high half in `TempB`!
    src := self.ReadXmm(vec_v, wasm_ir.IrType.V128, XmmScratch2)
    self.VecShiftI(masm_x64.VecShiftImm.Psrldq, XmmScratch, src, 8)
    self.VecStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempB), XmmScratch)
    self.VecMov(XmmScratch2, src)

    kind := if mode == 1 { wasm.SimdV128Load8x8S } else { wasm.SimdV128Load8x8U }
    self.EmitO2SimdExtendLowInPlace(XmmScratch2, kind)
    sh_op := if mode == 1 { masm_x64.VecOp.Psraw } else if mode == 0 { masm_x64.VecOp.Psllw } else { masm_x64.VecOp.Psrlw }
    self.VecBinM(sh_op, XmmScratch2, XmmScratch2, MemOff(RegFp, OffFrameTempA))
    if mode == 0 {
        lo_m := self.code.enc.Const128(I16LoByte64, I16LoByte64)
        self.VecBinM(masm_x64.VecOp.Pand, XmmScratch2, XmmScratch2, masm_x64.Mem.Rip(lo_m))
    }
    self.VecStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempC), XmmScratch2)

    // High half:
    self.VecLoad(masm_x64.VecMove.Movdqa, XmmScratch2, MemOff(RegFp, OffFrameTempB))
    self.EmitO2SimdExtendLowInPlace(XmmScratch2, kind)
    self.VecBinM(sh_op, XmmScratch2, XmmScratch2, MemOff(RegFp, OffFrameTempA))
    if mode == 0 {
        lo_m := self.code.enc.Const128(I16LoByte64, I16LoByte64)
        self.VecBinM(masm_x64.VecOp.Pand, XmmScratch2, XmmScratch2, masm_x64.Mem.Rip(lo_m))
    }
    self.VecLoad(masm_x64.VecMove.Movdqa, XmmScratch, MemOff(RegFp, OffFrameTempC))
    dst := self.DstXmmOr(res, XmmScratch)
    pack_op := if mode == 1 { masm_x64.VecOp.Packsswb } else { masm_x64.VecOp.Packuswb }
    self.VecBin(pack_op, dst, XmmScratch, XmmScratch2)
    self.StoreXmm(res, wasm_ir.IrType.V128, dst)
}

O2.EmitO2SimdI64x2ShrS(mut self, res: wasm_ir.ValId, vec_v: wasm_ir.ValId, cnt_v: wasm_ir.ValId) {
    self.LoadGprInto(RegScratch, cnt_v, masm_x64.Width.W32)
    self.code.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, RegScratch, 63)
    self.VecMovdXR(masm_x64.Width.W32, XmmScratch, RegScratch)
    self.VecStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempA), XmmScratch)

    src := self.ReadXmm(vec_v, wasm_ir.IrType.V128, XmmScratch2)
    self.VecShuf(masm_x64.VecShuf.Pshufd, XmmScratch, src, 0xF5)
    self.VecShiftI(masm_x64.VecShiftImm.Psrad, XmmScratch, XmmScratch, 31)
    self.VecBin(masm_x64.VecOp.Pxor, XmmScratch2, src, XmmScratch)
    self.VecBinM(masm_x64.VecOp.Psrlq, XmmScratch2, XmmScratch2, MemOff(RegFp, OffFrameTempA))
    dst := self.DstXmmOr(res, XmmScratch2)
    self.VecBin(masm_x64.VecOp.Pxor, dst, XmmScratch2, XmmScratch)
    self.StoreXmm(res, wasm_ir.IrType.V128, dst)
}

// --- Integer Vector Compares, Swizzle, Unary, Narrow, Extend, Min/Max, Pairwise, Mul, Extmul ---

O2.EmitO2SimdSwizzle(mut self, res: wasm_ir.ValId, v0: wasm_ir.ValId, v1: wasm_ir.ValId) {
    a := self.ReadXmm(v0, wasm_ir.IrType.V128, XmmScratch)
    b := self.ReadXmm(v1, wasm_ir.IrType.V128, XmmScratch2)
    dst := self.DstXmmOr(res, XmmScratch)
    if self.opts.features.Has(cpu.Feature.Ssse3) {
        bias: u64 = 0x7070_7070_7070_7070
        bias_lbl := self.code.enc.Const128(bias, bias)
        self.VecBinM(masm_x64.VecOp.Paddusb, XmmScratch2, b, masm_x64.Mem.Rip(bias_lbl))
        self.VecBin(masm_x64.VecOp.Pshufb, dst, a, XmmScratch2)
        self.StoreXmm(res, wasm_ir.IrType.V128, dst)
        return
    }
    // Baseline SSE2 fallback: save `Rax` & `Rcx` in `OffO2ScratchD`, loop 16 bytes using TempA/TempB/TempC, restore!
    self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempA), a)
    self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempB), b)
    off_d_hi := OffO2ScratchD + 8
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, OffO2ScratchD), masm_x64.Gpr.Rax)
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, off_d_hi), masm_x64.Gpr.Rcx)
    loop_lbl := self.code.enc.NewLabel()
    zero_lbl := self.code.enc.NewLabel()
    store_lbl := self.code.enc.NewLabel()
    self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Gpr.Rax)
    self.code.enc.Bind(loop_lbl)
    self.code.enc.MovzxRM(masm_x64.Width.W32, RegScratch, masm_x64.Width.W8, MemIdx(RegFp, masm_x64.Gpr.Rax, masm_x64.Scale.S1, OffFrameTempB))
    self.code.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, RegScratch, 16)
    self.code.enc.Jcc(masm_x64.Cond.Ae, zero_lbl)
    self.code.enc.MovzxRM(masm_x64.Width.W32, masm_x64.Gpr.Rcx, masm_x64.Width.W8, MemIdx(RegFp, RegScratch, masm_x64.Scale.S1, OffFrameTempA))
    self.code.enc.Jmp(store_lbl)
    self.code.enc.Bind(zero_lbl)
    self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, masm_x64.Gpr.Rcx, masm_x64.Gpr.Rcx)
    self.code.enc.Bind(store_lbl)
    self.code.enc.MovMR(masm_x64.Width.W8, MemIdx(RegFp, masm_x64.Gpr.Rax, masm_x64.Scale.S1, OffFrameTempC), masm_x64.Gpr.Rcx)
    self.code.enc.StepR(masm_x64.StepOp.Inc, masm_x64.Width.W32, masm_x64.Gpr.Rax)
    self.code.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rax, 16)
    self.code.enc.Jcc(masm_x64.Cond.B, loop_lbl)
    self.code.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rax, MemOff(RegFp, OffO2ScratchD))
    self.code.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rcx, MemOff(RegFp, off_d_hi))
    self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, dst, MemOff(RegFp, OffFrameTempC))
    self.StoreXmm(res, wasm_ir.IrType.V128, dst)
}

O2.EmitO2SimdIntCmp(mut self, res: wasm_ir.ValId, v0: wasm_ir.ValId, v1: wasm_ir.ValId, sub: u32) {
    base := if sub < wasm.SimdI16x8Eq { wasm.SimdI8x16Eq } else if sub < wasm.SimdI32x4Eq { wasm.SimdI16x8Eq } else { wasm.SimdI32x4Eq }
    w: u32 = if base == wasm.SimdI8x16Eq { 1 } else if base == wasm.SimdI16x8Eq { 2 } else { 4 }
    kind := sub - base
    eq_op := if w == 1 { masm_x64.VecOp.Pcmpeqb } else if w == 2 { masm_x64.VecOp.Pcmpeqw } else { masm_x64.VecOp.Pcmpeqd }
    gt_op := if w == 1 { masm_x64.VecOp.Pcmpgtb } else if w == 2 { masm_x64.VecOp.Pcmpgtw } else { masm_x64.VecOp.Pcmpgtd }
    sign_m := if w == 1 { I8SignMask64 } else if w == 2 { I16SignMask64 } else { I32SignMask64 }

    a := self.ReadXmm(v0, wasm_ir.IrType.V128, XmmScratch)
    b := self.ReadXmm(v1, wasm_ir.IrType.V128, XmmScratch2)
    dst := self.DstXmmOr(res, XmmScratch2)
    is_unsigned := kind == 3 || kind == 5 || kind == 7 || kind == 9
    if is_unsigned {
        lbl := self.code.enc.Const128(sign_m, sign_m)
        self.VecBinM(masm_x64.VecOp.Pxor, XmmScratch, a, masm_x64.Mem.Rip(lbl))
        self.VecBinM(masm_x64.VecOp.Pxor, XmmScratch2, b, masm_x64.Mem.Rip(lbl))
        if kind == 3 || kind == 9 {
            self.VecBin(gt_op, dst, XmmScratch2, XmmScratch)
        } else {
            self.VecBin(gt_op, dst, XmmScratch, XmmScratch2)
        }
        if kind == 7 || kind == 9 {
            self.VecBin(masm_x64.VecOp.Pcmpeqd, XmmScratch, XmmScratch, XmmScratch)
            self.VecBin(masm_x64.VecOp.Pxor, dst, dst, XmmScratch)
        }
        self.StoreXmm(res, wasm_ir.IrType.V128, dst)
        return
    }
    match kind {
        0 { self.VecBin(eq_op, dst, a, b) }
        1 {
            self.VecBin(eq_op, dst, a, b)
            self.VecBin(masm_x64.VecOp.Pcmpeqd, XmmScratch, XmmScratch, XmmScratch)
            self.VecBin(masm_x64.VecOp.Pxor, dst, dst, XmmScratch)
        }
        2 { self.VecBin(gt_op, dst, b, a) }
        4 { self.VecBin(gt_op, dst, a, b) }
        6 {
            self.VecBin(gt_op, dst, a, b)
            self.VecBin(masm_x64.VecOp.Pcmpeqd, XmmScratch, XmmScratch, XmmScratch)
            self.VecBin(masm_x64.VecOp.Pxor, dst, dst, XmmScratch)
        }
        _ {
            // ge_s: ~gt_s(b, a)
            self.VecBin(gt_op, dst, b, a)
            self.VecBin(masm_x64.VecOp.Pcmpeqd, XmmScratch, XmmScratch, XmmScratch)
            self.VecBin(masm_x64.VecOp.Pxor, dst, dst, XmmScratch)
        }
    }
    self.StoreXmm(res, wasm_ir.IrType.V128, dst)
}

// Emits `dst = (a >_s b)` for 64-bit lanes (AVX/SSE4.2 `pcmpgtq` or exact SSE2 fallback using TempA/TempB/TempC).
O2.EmitO2Pcmpgtq(mut self, dst: masm_x64.Xmm, a: masm_x64.Xmm, b: masm_x64.Xmm) {
    if self.opts.features.Has(cpu.Feature.Sse42) {
        self.VecBin(masm_x64.VecOp.Pcmpgtq, dst, a, b)
        return
    }
    // Baseline SSE2 signed 64-bit `a > b`: `(hi_a >_s hi_b) || (hi_a == hi_b && lo_a >_u lo_b)`.
    self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempA), a)
    self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempB), b)
    sign32 := self.code.enc.Const128(I32SignMask64, I32SignMask64)
    // `TempC = pcmpeqd(a, b)`
    self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, XmmScratch, MemOff(RegFp, OffFrameTempA))
    self.code.enc.SseRM(masm_x64.VecOp.Pcmpeqd, XmmScratch, MemOff(RegFp, OffFrameTempB))
    self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempC), XmmScratch)
    // `XmmScratch2 = (a ^ 0x80000000) >_s (b ^ 0x80000000)` -> shift lo->hi (`0xA0`), `& TempC`
    self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, XmmScratch2, MemOff(RegFp, OffFrameTempA))
    self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, XmmScratch, MemOff(RegFp, OffFrameTempB))
    self.code.enc.SseRM(masm_x64.VecOp.Pxor, XmmScratch2, masm_x64.Mem.Rip(sign32))
    self.code.enc.SseRM(masm_x64.VecOp.Pxor, XmmScratch, masm_x64.Mem.Rip(sign32))
    self.code.enc.SseRR(masm_x64.VecOp.Pcmpgtd, XmmScratch2, XmmScratch)
    self.code.enc.SseShufRR(masm_x64.VecShuf.Pshufd, XmmScratch2, XmmScratch2, 0xA0)
    self.code.enc.SseRM(masm_x64.VecOp.Pand, XmmScratch2, MemOff(RegFp, OffFrameTempC))
    // `XmmScratch = pcmpgtd(a, b) | XmmScratch2`, broadcast lanes 1, 3 (`0xF5`) into `dst` (safe when `dst == XmmScratch2`!).
    self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, XmmScratch, MemOff(RegFp, OffFrameTempA))
    self.code.enc.SseRM(masm_x64.VecOp.Pcmpgtd, XmmScratch, MemOff(RegFp, OffFrameTempB))
    self.code.enc.SseRR(masm_x64.VecOp.Por, XmmScratch, XmmScratch2)
    self.code.enc.SseShufRR(masm_x64.VecShuf.Pshufd, dst, XmmScratch, 0xF5)
}

O2.EmitO2SimdI64Cmp(mut self, res: wasm_ir.ValId, v0: wasm_ir.ValId, v1: wasm_ir.ValId, sub: u32) {
    a := self.ReadXmm(v0, wasm_ir.IrType.V128, XmmScratch)
    b := self.ReadXmm(v1, wasm_ir.IrType.V128, XmmScratch2)
    dst := self.DstXmmOr(res, XmmScratch2)
    if sub == wasm.SimdI64x2Eq || sub == wasm.SimdI64x2Ne {
        if self.opts.features.Has(cpu.Feature.Sse41) {
            self.VecBin(masm_x64.VecOp.Pcmpeqq, dst, a, b)
        } else {
            self.VecBin(masm_x64.VecOp.Pcmpeqd, dst, a, b)
            self.code.enc.SseShufRR(masm_x64.VecShuf.Pshufd, XmmScratch, dst, 0xB1)
            self.code.enc.SseRR(masm_x64.VecOp.Pand, dst, XmmScratch)
        }
        if sub == wasm.SimdI64x2Ne {
            self.VecBin(masm_x64.VecOp.Pcmpeqd, XmmScratch, XmmScratch, XmmScratch)
            self.VecBin(masm_x64.VecOp.Pxor, dst, dst, XmmScratch)
        }
        self.StoreXmm(res, wasm_ir.IrType.V128, dst)
        return
    }
    if sub == wasm.SimdI64x2GtS || sub == wasm.SimdI64x2LeS {
        self.EmitO2Pcmpgtq(dst, a, b)
    } else {
        self.EmitO2Pcmpgtq(dst, b, a)
    }
    if sub == wasm.SimdI64x2LeS || sub == wasm.SimdI64x2GeS {
        self.VecBin(masm_x64.VecOp.Pcmpeqd, XmmScratch, XmmScratch, XmmScratch)
        self.VecBin(masm_x64.VecOp.Pxor, dst, dst, XmmScratch)
    }
    self.StoreXmm(res, wasm_ir.IrType.V128, dst)
}

O2.EmitO2SimdIntNeg(mut self, res: wasm_ir.ValId, v0: wasm_ir.ValId, sub_op: masm_x64.VecOp) {
    src := self.ReadXmm(v0, wasm_ir.IrType.V128, XmmScratch2)
    dst := self.DstXmmOr(res, XmmScratch)
    self.VecBin(masm_x64.VecOp.Pxor, XmmScratch, XmmScratch, XmmScratch)
    self.VecBin(sub_op, dst, XmmScratch, src)
    self.StoreXmm(res, wasm_ir.IrType.V128, dst)
}

O2.EmitO2SimdIntAbs(mut self, res: wasm_ir.ValId, v0: wasm_ir.ValId, elem_bytes: u32) {
    src := self.ReadXmm(v0, wasm_ir.IrType.V128, XmmScratch2)
    dst := self.DstXmmOr(res, XmmScratch2)
    if self.opts.features.Has(cpu.Feature.Ssse3) {
        un_op := if elem_bytes == 1 { masm_x64.VecUn.Pabsb } else if elem_bytes == 2 { masm_x64.VecUn.Pabsw } else { masm_x64.VecUn.Pabsd }
        self.VecUn(un_op, dst, src)
        self.StoreXmm(res, wasm_ir.IrType.V128, dst)
        return
    }
    gt_op := if elem_bytes == 1 { masm_x64.VecOp.Pcmpgtb } else if elem_bytes == 2 { masm_x64.VecOp.Pcmpgtw } else { masm_x64.VecOp.Pcmpgtd }
    sub_op := if elem_bytes == 1 { masm_x64.VecOp.Psubb } else if elem_bytes == 2 { masm_x64.VecOp.Psubw } else { masm_x64.VecOp.Psubd }
    self.VecMov(dst, src)
    self.code.enc.SseRR(masm_x64.VecOp.Pxor, XmmScratch, XmmScratch)
    self.code.enc.SseRR(gt_op, XmmScratch, dst)
    self.code.enc.SseRR(masm_x64.VecOp.Pxor, dst, XmmScratch)
    self.code.enc.SseRR(sub_op, dst, XmmScratch)
    self.StoreXmm(res, wasm_ir.IrType.V128, dst)
}

O2.EmitO2SimdI64x2Abs(mut self, res: wasm_ir.ValId, v0: wasm_ir.ValId) {
    src := self.ReadXmm(v0, wasm_ir.IrType.V128, XmmScratch2)
    dst := self.DstXmmOr(res, XmmScratch2)
    self.VecShuf(masm_x64.VecShuf.Pshufd, XmmScratch, src, 0xF5)
    self.VecShiftI(masm_x64.VecShiftImm.Psrad, XmmScratch, XmmScratch, 31)
    self.VecBin(masm_x64.VecOp.Pxor, dst, src, XmmScratch)
    self.VecBin(masm_x64.VecOp.Psubq, dst, dst, XmmScratch)
    self.StoreXmm(res, wasm_ir.IrType.V128, dst)
}

O2.EmitO2SimdI8x16Popcnt(mut self, res: wasm_ir.ValId, v0: wasm_ir.ValId) {
    src := self.ReadXmm(v0, wasm_ir.IrType.V128, XmmScratch2)
    dst := self.DstXmmOr(res, XmmScratch2)
    if self.opts.features.Has(cpu.Feature.Ssse3) {
        lut_lbl := self.code.enc.Const128(PopcntLutLo, PopcntLutHi)
        mask_lbl := self.code.enc.Const128(I8Mask0F, I8Mask0F)
        // `TempA = (src >> 4) & 0x0F`, `XmmScratch = src & 0x0F`
        self.VecShiftI(masm_x64.VecShiftImm.Psrlw, XmmScratch, src, 4)
        self.VecBinM(masm_x64.VecOp.Pand, XmmScratch, XmmScratch, masm_x64.Mem.Rip(mask_lbl))
        self.VecStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempA), XmmScratch)
        self.VecBinM(masm_x64.VecOp.Pand, XmmScratch2, src, masm_x64.Mem.Rip(mask_lbl))
        // `XmmScratch = lut[lo]`, `XmmScratch2 = lut[hi]`
        self.VecLoad(masm_x64.VecMove.Movdqa, XmmScratch, masm_x64.Mem.Rip(lut_lbl))
        self.VecBin(masm_x64.VecOp.Pshufb, XmmScratch, XmmScratch, XmmScratch2)
        self.VecLoad(masm_x64.VecMove.Movdqa, XmmScratch2, masm_x64.Mem.Rip(lut_lbl))
        self.VecBinM(masm_x64.VecOp.Pshufb, XmmScratch2, XmmScratch2, MemOff(RegFp, OffFrameTempA))
        self.VecBin(masm_x64.VecOp.Paddb, dst, XmmScratch, XmmScratch2)
        self.StoreXmm(res, wasm_ir.IrType.V128, dst)
        return
    }
    m55 := self.code.enc.Const128(I8Mask55, I8Mask55)
    m33 := self.code.enc.Const128(I8Mask33, I8Mask33)
    m0f := self.code.enc.Const128(I8Mask0F, I8Mask0F)
    self.VecMov(dst, src)
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, dst)
    self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psrlw, XmmScratch, 1)
    self.code.enc.SseRM(masm_x64.VecOp.Pand, XmmScratch, masm_x64.Mem.Rip(m55))
    self.code.enc.SseRR(masm_x64.VecOp.Psubb, dst, XmmScratch)

    self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, dst)
    self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psrlw, XmmScratch, 2)
    self.code.enc.SseRM(masm_x64.VecOp.Pand, XmmScratch, masm_x64.Mem.Rip(m33))
    self.code.enc.SseRM(masm_x64.VecOp.Pand, dst, masm_x64.Mem.Rip(m33))
    self.code.enc.SseRR(masm_x64.VecOp.Paddb, dst, XmmScratch)

    self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, dst)
    self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psrlw, XmmScratch, 4)
    self.code.enc.SseRR(masm_x64.VecOp.Paddb, dst, XmmScratch)
    self.code.enc.SseRM(masm_x64.VecOp.Pand, dst, masm_x64.Mem.Rip(m0f))
    self.StoreXmm(res, wasm_ir.IrType.V128, dst)
}

O2.EmitO2SimdExtendOp(mut self, res: wasm_ir.ValId, v0: wasm_ir.ValId, load_kind: u32, high: bool) {
    src := self.ReadXmm(v0, wasm_ir.IrType.V128, XmmScratch2)
    dst := self.DstXmmOr(res, XmmScratch2)
    if high {
        self.VecShiftI(masm_x64.VecShiftImm.Psrldq, dst, src, 8)
    } else {
        self.VecMov(dst, src)
    }
    self.EmitO2SimdExtendLowInPlace(dst, load_kind)
    self.StoreXmm(res, wasm_ir.IrType.V128, dst)
}

// Caller guarantees `v != XmmScratch`.
O2.EmitO2SimdExtendLowInPlace(mut self, v: masm_x64.Xmm, load_kind: u32) {
    if self.opts.features.Has(cpu.Feature.Sse41) {
        op := match load_kind {
            wasm.SimdV128Load8x8S { masm_x64.VecUn.Pmovsxbw }
            wasm.SimdV128Load8x8U { masm_x64.VecUn.Pmovzxbw }
            wasm.SimdV128Load16x4S { masm_x64.VecUn.Pmovsxwd }
            wasm.SimdV128Load16x4U { masm_x64.VecUn.Pmovzxwd }
            wasm.SimdV128Load32x2S { masm_x64.VecUn.Pmovsxdq }
            _ { masm_x64.VecUn.Pmovzxdq }
        }
        self.VecUn(op, v, v)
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

O2.EmitO2SimdNarrowI32x4U(mut self, res: wasm_ir.ValId, v0: wasm_ir.ValId, v1: wasm_ir.ValId) {
    if self.opts.features.Has(cpu.Feature.Sse41) {
        self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Packusdw)
        return
    }
    // Baseline SSE2 `packusdw(a, b)` using `TempA`/`TempB` and `XmmScratch`/`XmmScratch2`.
    a := self.ReadXmm(v0, wasm_ir.IrType.V128, XmmScratch)
    b := self.ReadXmm(v1, wasm_ir.IrType.V128, XmmScratch2)
    self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempB), b)
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch2, a)
    self.EmitO2ClampI32ForPackusdw(XmmScratch2)
    self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempA), XmmScratch2)
    self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, XmmScratch2, MemOff(RegFp, OffFrameTempB))
    self.EmitO2ClampI32ForPackusdw(XmmScratch2)
    dst := self.DstXmmOr(res, XmmScratch)
    self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, dst, MemOff(RegFp, OffFrameTempA))
    self.code.enc.SseRR(masm_x64.VecOp.Packssdw, dst, XmmScratch2)
    bias16 := self.code.enc.Const128(I16SignMask64, I16SignMask64)
    self.code.enc.SseRM(masm_x64.VecOp.Paddw, dst, masm_x64.Mem.Rip(bias16))
    self.StoreXmm(res, wasm_ir.IrType.V128, dst)
}

// Clamps signed i32 lanes of `x` (`x != XmmScratch`) to `[0, 65535]` and subtracts 32768 (uses `TempC` + `XmmScratch`).
O2.EmitO2ClampI32ForPackusdw(mut self, x: masm_x64.Xmm) {
    c_max := self.code.enc.Const128(0x0000_FFFF_0000_FFFF, 0x0000_FFFF_0000_FFFF)
    c_bias := self.code.enc.Const128(0x0000_8000_0000_8000, 0x0000_8000_0000_8000)
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, x)
    self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psrad, XmmScratch, 31)
    self.code.enc.SseRR(masm_x64.VecOp.Pandn, XmmScratch, x)
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, x, XmmScratch)

    self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, x)
    self.code.enc.SseRM(masm_x64.VecOp.Pcmpgtd, XmmScratch, masm_x64.Mem.Rip(c_max))
    self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempC), XmmScratch)
    self.code.enc.SseRR(masm_x64.VecOp.Pandn, XmmScratch, x)
    self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, x, MemOff(RegFp, OffFrameTempC))
    self.code.enc.SseRM(masm_x64.VecOp.Pand, x, masm_x64.Mem.Rip(c_max))
    self.code.enc.SseRR(masm_x64.VecOp.Por, x, XmmScratch)
    self.code.enc.SseRM(masm_x64.VecOp.Psubd, x, masm_x64.Mem.Rip(c_bias))
}

O2.EmitO2SimdIntMinMax(mut self, res: wasm_ir.ValId, v0: wasm_ir.ValId, v1: wasm_ir.ValId, w: u32, signed: bool, is_min: bool) {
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
        self.EmitO2SimdBinSimple(res, v0, v1, op)
        return
    }
    // Baseline SSE2 fallback using `TempA`/`TempB` and `XmmScratch`/`XmmScratch2`.
    a := self.ReadXmm(v0, wasm_ir.IrType.V128, XmmScratch)
    b := self.ReadXmm(v1, wasm_ir.IrType.V128, XmmScratch2)
    self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempA), a)
    self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempB), b)
    gt_op := if w == 1 { masm_x64.VecOp.Pcmpgtb } else if w == 2 { masm_x64.VecOp.Pcmpgtw } else { masm_x64.VecOp.Pcmpgtd }
    self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, XmmScratch2, MemOff(RegFp, OffFrameTempA))
    if signed {
        self.code.enc.SseRM(gt_op, XmmScratch2, MemOff(RegFp, OffFrameTempB))
    } else {
        sign_m := if w == 1 { I8SignMask64 } else if w == 2 { I16SignMask64 } else { I32SignMask64 }
        lbl := self.code.enc.Const128(sign_m, sign_m)
        self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, XmmScratch, MemOff(RegFp, OffFrameTempB))
        self.code.enc.SseRM(masm_x64.VecOp.Pxor, XmmScratch2, masm_x64.Mem.Rip(lbl))
        self.code.enc.SseRM(masm_x64.VecOp.Pxor, XmmScratch, masm_x64.Mem.Rip(lbl))
        self.code.enc.SseRR(gt_op, XmmScratch2, XmmScratch)
    }
    // `XmmScratch2` is all-1s where `a > b`.
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, XmmScratch2)
    dst := self.DstXmmOr(res, XmmScratch)
    if is_min {
        self.code.enc.SseRM(masm_x64.VecOp.Pandn, XmmScratch, MemOff(RegFp, OffFrameTempA))
        self.code.enc.SseRM(masm_x64.VecOp.Pand, XmmScratch2, MemOff(RegFp, OffFrameTempB))
    } else {
        self.code.enc.SseRM(masm_x64.VecOp.Pand, XmmScratch2, MemOff(RegFp, OffFrameTempA))
        self.code.enc.SseRM(masm_x64.VecOp.Pandn, XmmScratch, MemOff(RegFp, OffFrameTempB))
    }
    self.code.enc.SseRR(masm_x64.VecOp.Por, XmmScratch, XmmScratch2)
    self.VecMov(dst, XmmScratch)
    self.StoreXmm(res, wasm_ir.IrType.V128, dst)
}

O2.EmitO2SimdExtaddPairwise(mut self, res: wasm_ir.ValId, v0: wasm_ir.ValId, is_i16: bool, signed: bool) {
    src := self.ReadXmm(v0, wasm_ir.IrType.V128, XmmScratch2)
    dst := self.DstXmmOr(res, XmmScratch2)
    if is_i16 {
        if signed {
            if self.opts.features.Has(cpu.Feature.Ssse3) {
                ones := self.code.enc.Const128(I8Ones64, I8Ones64)
                self.VecLoad(masm_x64.VecMove.Movdqa, XmmScratch, masm_x64.Mem.Rip(ones))
                self.VecBin(masm_x64.VecOp.Pmaddubsw, dst, XmmScratch, src)
            } else {
                self.VecMov(XmmScratch, src)
                self.VecMov(dst, src)
                self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psllw, dst, 8)
                self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psraw, dst, 8)
                self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psraw, XmmScratch, 8)
                self.code.enc.SseRR(masm_x64.VecOp.Paddw, dst, XmmScratch)
            }
        } else {
            lo_mask := self.code.enc.Const128(I16LoByte64, I16LoByte64)
            self.VecShiftI(masm_x64.VecShiftImm.Psrlw, XmmScratch, src, 8)
            self.VecBinM(masm_x64.VecOp.Pand, dst, src, masm_x64.Mem.Rip(lo_mask))
            self.VecBin(masm_x64.VecOp.Paddw, dst, dst, XmmScratch)
        }
    } else {
        if signed {
            ones := self.code.enc.Const128(I16Ones64, I16Ones64)
            self.VecBinM(masm_x64.VecOp.Pmaddwd, dst, src, masm_x64.Mem.Rip(ones))
        } else {
            lo_mask := self.code.enc.Const128(I32LoWord64, I32LoWord64)
            self.VecShiftI(masm_x64.VecShiftImm.Psrld, XmmScratch, src, 16)
            self.VecBinM(masm_x64.VecOp.Pand, dst, src, masm_x64.Mem.Rip(lo_mask))
            self.VecBin(masm_x64.VecOp.Paddd, dst, dst, XmmScratch)
        }
    }
    self.StoreXmm(res, wasm_ir.IrType.V128, dst)
}

O2.EmitO2SimdQ15mulrSatS(mut self, res: wasm_ir.ValId, v0: wasm_ir.ValId, v1: wasm_ir.ValId) {
    a := self.ReadXmm(v0, wasm_ir.IrType.V128, XmmScratch)
    b := self.ReadXmm(v1, wasm_ir.IrType.V128, XmmScratch2)
    dst := self.DstXmmOr(res, XmmScratch2)
    if self.opts.features.Has(cpu.Feature.Ssse3) {
        self.VecBin(masm_x64.VecOp.Pmulhrsw, dst, a, b)
        min16 := self.code.enc.Const128(I16SignMask64, I16SignMask64)
        self.VecLoad(masm_x64.VecMove.Movdqa, XmmScratch, masm_x64.Mem.Rip(min16))
        self.VecBin(masm_x64.VecOp.Pcmpeqw, XmmScratch, XmmScratch, dst)
        self.VecBin(masm_x64.VecOp.Pxor, dst, dst, XmmScratch)
        self.StoreXmm(res, wasm_ir.IrType.V128, dst)
        return
    }
    // Baseline SSE2: `TempA = pmullw(a, b)`, `TempB = pmulhw(a, b)`, interleave, round, shift, pack!
    self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempC), b)
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch2, a)
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, a)
    self.code.enc.SseRM(masm_x64.VecOp.Pmullw, XmmScratch2, MemOff(RegFp, OffFrameTempC))
    self.code.enc.SseRM(masm_x64.VecOp.Pmulhw, XmmScratch, MemOff(RegFp, OffFrameTempC))
    self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempA), XmmScratch2)
    self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempB), XmmScratch)
    self.code.enc.SseRR(masm_x64.VecOp.Punpcklwd, XmmScratch2, XmmScratch)
    self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, XmmScratch, MemOff(RegFp, OffFrameTempA))
    self.code.enc.SseRM(masm_x64.VecOp.Punpckhwd, XmmScratch, MemOff(RegFp, OffFrameTempB))
    rnd := self.code.enc.Const128(0x0000_4000_0000_4000, 0x0000_4000_0000_4000)
    self.code.enc.SseRM(masm_x64.VecOp.Paddd, XmmScratch2, masm_x64.Mem.Rip(rnd))
    self.code.enc.SseRM(masm_x64.VecOp.Paddd, XmmScratch, masm_x64.Mem.Rip(rnd))
    self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psrad, XmmScratch2, 15)
    self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psrad, XmmScratch, 15)
    self.code.enc.SseRR(masm_x64.VecOp.Packssdw, XmmScratch2, XmmScratch)
    self.VecMov(dst, XmmScratch2)
    self.StoreXmm(res, wasm_ir.IrType.V128, dst)
}

O2.EmitO2SimdI32x4Mul(mut self, res: wasm_ir.ValId, v0: wasm_ir.ValId, v1: wasm_ir.ValId) {
    if self.opts.features.Has(cpu.Feature.Sse41) {
        self.EmitO2SimdBinSimple(res, v0, v1, masm_x64.VecOp.Pmulld)
        return
    }
    a := self.ReadXmm(v0, wasm_ir.IrType.V128, XmmScratch)
    b := self.ReadXmm(v1, wasm_ir.IrType.V128, XmmScratch2)
    self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempA), a)
    self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempB), b)
    self.code.enc.SseShufRR(masm_x64.VecShuf.Pshufd, XmmScratch2, a, 0xF5)
    self.code.enc.SseShufRM(masm_x64.VecShuf.Pshufd, XmmScratch, MemOff(RegFp, OffFrameTempB), 0xF5)
    self.code.enc.SseRR(masm_x64.VecOp.Pmuludq, XmmScratch2, XmmScratch)
    self.code.enc.SseShufRR(masm_x64.VecShuf.Pshufd, XmmScratch2, XmmScratch2, 0x08)
    dst := self.DstXmmOr(res, XmmScratch)
    self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, dst, MemOff(RegFp, OffFrameTempA))
    self.code.enc.SseRM(masm_x64.VecOp.Pmuludq, dst, MemOff(RegFp, OffFrameTempB))
    self.code.enc.SseShufRR(masm_x64.VecShuf.Pshufd, dst, dst, 0x08)
    self.code.enc.SseRR(masm_x64.VecOp.Punpckldq, dst, XmmScratch2)
    self.StoreXmm(res, wasm_ir.IrType.V128, dst)
}

O2.EmitO2SimdI64x2Mul(mut self, res: wasm_ir.ValId, v0: wasm_ir.ValId, v1: wasm_ir.ValId) {
    a := self.ReadXmm(v0, wasm_ir.IrType.V128, XmmScratch)
    b := self.ReadXmm(v1, wasm_ir.IrType.V128, XmmScratch2)
    dst := self.DstXmmOr(res, XmmScratch2)
    self.EmitO2SimdI64x2MulInto(dst, a, b)
    self.StoreXmm(res, wasm_ir.IrType.V128, dst)
}

// Pure SSE2/AVX `i64x2.mul` into `dst` using ONLY `XmmScratch`, `XmmScratch2`, `TempA`, `TempB`.
O2.EmitO2SimdI64x2MulInto(mut self, dst: masm_x64.Xmm, a: masm_x64.Xmm, b: masm_x64.Xmm) {
    self.VecStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempA), a)
    self.VecStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempB), b)
    // `XmmScratch = (a >> 32) * lo(b)`
    self.VecLoad(masm_x64.VecMove.Movdqa, XmmScratch, MemOff(RegFp, OffFrameTempA))
    self.VecShiftI(masm_x64.VecShiftImm.Psrlq, XmmScratch, XmmScratch, 32)
    self.VecBinM(masm_x64.VecOp.Pmuludq, XmmScratch, XmmScratch, MemOff(RegFp, OffFrameTempB))
    // `XmmScratch2 = (b >> 32) * lo(a)`
    self.VecLoad(masm_x64.VecMove.Movdqa, XmmScratch2, MemOff(RegFp, OffFrameTempB))
    self.VecShiftI(masm_x64.VecShiftImm.Psrlq, XmmScratch2, XmmScratch2, 32)
    self.VecBinM(masm_x64.VecOp.Pmuludq, XmmScratch2, XmmScratch2, MemOff(RegFp, OffFrameTempA))
    self.VecBin(masm_x64.VecOp.Paddq, XmmScratch, XmmScratch, XmmScratch2)
    self.VecShiftI(masm_x64.VecShiftImm.Psllq, XmmScratch, XmmScratch, 32)
    // `dst = lo(a) * lo(b) + XmmScratch`
    self.VecLoad(masm_x64.VecMove.Movdqa, XmmScratch2, MemOff(RegFp, OffFrameTempA))
    self.VecBinM(masm_x64.VecOp.Pmuludq, XmmScratch2, XmmScratch2, MemOff(RegFp, OffFrameTempB))
    self.VecBin(masm_x64.VecOp.Paddq, dst, XmmScratch2, XmmScratch)
}

O2.EmitO2SimdExtmul(mut self, res: wasm_ir.ValId, v0: wasm_ir.ValId, v1: wasm_ir.ValId, src_bytes: u32, high: bool, signed: bool) {
    a := self.ReadXmm(v0, wasm_ir.IrType.V128, XmmScratch)
    b := self.ReadXmm(v1, wasm_ir.IrType.V128, XmmScratch2)
    dst := self.DstXmmOr(res, XmmScratch2)

    if src_bytes == 1 {
        self.VecStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempB), b)
        kind := if signed { wasm.SimdV128Load8x8S } else { wasm.SimdV128Load8x8U }
        if high {
            self.VecShiftI(masm_x64.VecShiftImm.Psrldq, XmmScratch2, a, 8)
        } else {
            self.VecMov(XmmScratch2, a)
        }
        self.EmitO2SimdExtendLowInPlace(XmmScratch2, kind)
        self.VecStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempA), XmmScratch2)
        self.VecLoad(masm_x64.VecMove.Movdqa, XmmScratch2, MemOff(RegFp, OffFrameTempB))
        if high {
            self.VecShiftI(masm_x64.VecShiftImm.Psrldq, XmmScratch2, XmmScratch2, 8)
        }
        self.EmitO2SimdExtendLowInPlace(XmmScratch2, kind)
        self.VecBinM(masm_x64.VecOp.Pmullw, dst, XmmScratch2, MemOff(RegFp, OffFrameTempA))
        self.StoreXmm(res, wasm_ir.IrType.V128, dst)
        return
    }
    if src_bytes == 2 {
        self.VecStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempA), a)
        self.VecStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempB), b)
        self.VecLoad(masm_x64.VecMove.Movdqa, XmmScratch, MemOff(RegFp, OffFrameTempA))
        self.VecBinM(masm_x64.VecOp.Pmullw, XmmScratch, XmmScratch, MemOff(RegFp, OffFrameTempB))
        self.VecLoad(masm_x64.VecMove.Movdqa, XmmScratch2, MemOff(RegFp, OffFrameTempA))
        hi_op := if signed { masm_x64.VecOp.Pmulhw } else { masm_x64.VecOp.Pmulhuw }
        self.VecBinM(hi_op, XmmScratch2, XmmScratch2, MemOff(RegFp, OffFrameTempB))
        unpck := if high { masm_x64.VecOp.Punpckhwd } else { masm_x64.VecOp.Punpcklwd }
        self.VecBin(unpck, dst, XmmScratch, XmmScratch2)
        self.StoreXmm(res, wasm_ir.IrType.V128, dst)
        return
    }
    // `src_bytes == 4`: `i64x2.extmul_{low,high}_i32x4_{s,u}`.
    shuf_imm: u8 = if high { 0xFA } else { 0x50 }
    if !signed {
        self.VecShuf(masm_x64.VecShuf.Pshufd, XmmScratch, a, shuf_imm)
        self.VecShuf(masm_x64.VecShuf.Pshufd, XmmScratch2, b, shuf_imm)
        self.VecBin(masm_x64.VecOp.Pmuludq, dst, XmmScratch, XmmScratch2)
        self.StoreXmm(res, wasm_ir.IrType.V128, dst)
        return
    }
    if self.opts.features.Has(cpu.Feature.Sse41) {
        self.VecShuf(masm_x64.VecShuf.Pshufd, XmmScratch, a, shuf_imm)
        self.VecShuf(masm_x64.VecShuf.Pshufd, XmmScratch2, b, shuf_imm)
        self.VecBin(masm_x64.VecOp.Pmuldq, dst, XmmScratch, XmmScratch2)
        self.StoreXmm(res, wasm_ir.IrType.V128, dst)
        return
    }
    // Baseline SSE2 signed `i64x2.extmul`: extend both to `i64x2`, then `EmitO2SimdI64x2MulInto`!
    self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffFrameTempC), b)
    if high {
        self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch2, a)
        self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psrldq, XmmScratch2, 8)
    } else {
        self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch2, a)
    }
    self.EmitO2SimdExtendLowInPlace(XmmScratch2, wasm.SimdV128Load32x2S)
    self.code.enc.SseStore(masm_x64.VecMove.Movdqa, MemOff(RegFp, OffO2ScratchD), XmmScratch2)
    self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, XmmScratch2, MemOff(RegFp, OffFrameTempC))
    if high {
        self.code.enc.SseShiftI(masm_x64.VecShiftImm.Psrldq, XmmScratch2, 8)
    }
    self.EmitO2SimdExtendLowInPlace(XmmScratch2, wasm.SimdV128Load32x2S)
    self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, XmmScratch, MemOff(RegFp, OffO2ScratchD))
    self.EmitO2SimdI64x2MulInto(dst, XmmScratch, XmmScratch2)
    self.StoreXmm(res, wasm_ir.IrType.V128, dst)
}
