// Tier 2 `Helios-Wasm O2` scalar floating-point (`f32`/`f64`) arithmetic, NaN-exact comparisons,
// exact Wasm `min`/`max`, SSE4.1/AVX & SSE2 `ceil`/`floor`/`trunc`/`nearest`, `copysign`,
// trapping and saturating float-to-int truncations, int-to-float conversions, and bit reinterprets.
// Uses 3-op non-destructive AVX VEX on V3 and alias-safe SSE2/SSE4.1 on Baseline/V2.
// 100% pure safe Mk (zero unsafe).

import masm_x64
import oct_platform.cpu
import wasm_ir

O2.EmitUcomi(mut self, is_f32: bool, a: masm_x64.Xmm, b: masm_x64.Xmm) {
    if is_f32 {
        if self.UseAvx() {
            self.code.enc.Vucomiss(a, b)
        } else {
            self.code.enc.Ucomiss(a, b)
        }
    } else {
        self.VecUn(masm_x64.VecUn.Ucomisd, a, b)
    }
}

O2.EmitUcomiM(mut self, is_f32: bool, a: masm_x64.Xmm, m: masm_x64.Mem) {
    if is_f32 {
        if self.UseAvx() {
            self.code.enc.VucomissM(a, m)
        } else {
            self.code.enc.UcomissM(a, m)
        }
    } else {
        self.VecUnM(masm_x64.VecUn.Ucomisd, a, m)
    }
}

O2.EmitCvtsi2Fp(mut self, is_f32: bool, w: masm_x64.Width, dst: masm_x64.Xmm, src: masm_x64.Gpr) {
    if is_f32 {
        self.VecBin(masm_x64.VecOp.Xorps, dst, dst, dst)
        if self.UseAvx() {
            self.code.enc.Vcvtsi2ss(w, dst, dst, src)
        } else {
            self.code.enc.Cvtsi2ss(w, dst, src)
        }
    } else {
        self.VecBin(masm_x64.VecOp.Xorpd, dst, dst, dst)
        if self.UseAvx() {
            self.code.enc.Vcvtsi2sdXR(w, dst, dst, src)
        } else {
            self.code.enc.Cvtsi2sdXR(w, dst, src)
        }
    }
}

O2.EmitCvttFp2Si(mut self, is_f32: bool, w: masm_x64.Width, dst: masm_x64.Gpr, src: masm_x64.Xmm) {
    if is_f32 {
        if self.UseAvx() {
            self.code.enc.Vcvttss2si(w, dst, src)
        } else {
            self.code.enc.Cvttss2si(w, dst, src)
        }
    } else {
        if self.UseAvx() {
            self.code.enc.Vcvttsd2siRX(w, dst, src)
        } else {
            self.code.enc.Cvttsd2siRX(w, dst, src)
        }
    }
}

// --- Master Scalar FP Instruction Dispatcher ---

O2.EmitFpInst(mut self, id: wasm_ir.InstId): WasmCompileError!void {
    inst := &self.f.insts[Cast[int](id)]
    args := self.f.InstArgs(id)
    res := inst.result

    match inst.op {
        // --- f32 unary & binary ---
        .F32Abs {
            x := self.ReadXmm(args[0], wasm_ir.IrType.F32, XmmScratch)
            dst := self.DstXmmOr(res, XmmScratch)
            lbl := self.code.enc.Const128(F32AbsMask, 0)
            self.VecBinM(masm_x64.VecOp.Andps, dst, x, masm_x64.Mem.Rip(lbl))
            self.StoreXmm(res, wasm_ir.IrType.F32, dst)
        }
        .F32Neg {
            x := self.ReadXmm(args[0], wasm_ir.IrType.F32, XmmScratch)
            dst := self.DstXmmOr(res, XmmScratch)
            lbl := self.code.enc.Const128(F32SignBit, 0)
            self.VecBinM(masm_x64.VecOp.Xorps, dst, x, masm_x64.Mem.Rip(lbl))
            self.StoreXmm(res, wasm_ir.IrType.F32, dst)
        }
        .F32Ceil { self.EmitO2FpRound(res, args[0], true, masm_x64.RoundMode.Ceil) }
        .F32Floor { self.EmitO2FpRound(res, args[0], true, masm_x64.RoundMode.Floor) }
        .F32Trunc { self.EmitO2FpRound(res, args[0], true, masm_x64.RoundMode.Trunc) }
        .F32Nearest { self.EmitO2FpRound(res, args[0], true, masm_x64.RoundMode.Nearest) }
        .F32Sqrt {
            x := self.ReadXmm(args[0], wasm_ir.IrType.F32, XmmScratch)
            dst := self.DstXmmOr(res, XmmScratch)
            self.VecBin(masm_x64.VecOp.Sqrtss, dst, x, x)
            self.StoreXmm(res, wasm_ir.IrType.F32, dst)
        }
        .F32Add { self.EmitO2FpBin(res, wasm_ir.IrType.F32, masm_x64.VecOp.Addss, args[0], args[1]) }
        .F32Sub { self.EmitO2FpBin(res, wasm_ir.IrType.F32, masm_x64.VecOp.Subss, args[0], args[1]) }
        .F32Mul { self.EmitO2FpBin(res, wasm_ir.IrType.F32, masm_x64.VecOp.Mulss, args[0], args[1]) }
        .F32Div { self.EmitO2FpBin(res, wasm_ir.IrType.F32, masm_x64.VecOp.Divss, args[0], args[1]) }
        .F32Min { self.EmitO2FpMinMax(res, args[0], args[1], true, true) }
        .F32Max { self.EmitO2FpMinMax(res, args[0], args[1], true, false) }
        .F32Copysign { self.EmitO2FpCopysign(res, args[0], args[1], true) }
        .F32Eq | .F32Ne | .F32Lt | .F32Gt | .F32Le | .F32Ge {
            self.EmitO2FpCmp(res, inst.op, args[0], args[1], true)
        }

        // --- f64 unary & binary ---
        .F64Abs {
            x := self.ReadXmm(args[0], wasm_ir.IrType.F64, XmmScratch)
            dst := self.DstXmmOr(res, XmmScratch)
            lbl := self.code.enc.Const128(F64AbsMask, 0)
            self.VecBinM(masm_x64.VecOp.Andpd, dst, x, masm_x64.Mem.Rip(lbl))
            self.StoreXmm(res, wasm_ir.IrType.F64, dst)
        }
        .F64Neg {
            x := self.ReadXmm(args[0], wasm_ir.IrType.F64, XmmScratch)
            dst := self.DstXmmOr(res, XmmScratch)
            lbl := self.code.enc.Const128(F64SignBit, 0)
            self.VecBinM(masm_x64.VecOp.Xorpd, dst, x, masm_x64.Mem.Rip(lbl))
            self.StoreXmm(res, wasm_ir.IrType.F64, dst)
        }
        .F64Ceil { self.EmitO2FpRound(res, args[0], false, masm_x64.RoundMode.Ceil) }
        .F64Floor { self.EmitO2FpRound(res, args[0], false, masm_x64.RoundMode.Floor) }
        .F64Trunc { self.EmitO2FpRound(res, args[0], false, masm_x64.RoundMode.Trunc) }
        .F64Nearest { self.EmitO2FpRound(res, args[0], false, masm_x64.RoundMode.Nearest) }
        .F64Sqrt {
            x := self.ReadXmm(args[0], wasm_ir.IrType.F64, XmmScratch)
            dst := self.DstXmmOr(res, XmmScratch)
            self.VecBin(masm_x64.VecOp.Sqrtsd, dst, x, x)
            self.StoreXmm(res, wasm_ir.IrType.F64, dst)
        }
        .F64Add { self.EmitO2FpBin(res, wasm_ir.IrType.F64, masm_x64.VecOp.Addsd, args[0], args[1]) }
        .F64Sub { self.EmitO2FpBin(res, wasm_ir.IrType.F64, masm_x64.VecOp.Subsd, args[0], args[1]) }
        .F64Mul { self.EmitO2FpBin(res, wasm_ir.IrType.F64, masm_x64.VecOp.Mulsd, args[0], args[1]) }
        .F64Div { self.EmitO2FpBin(res, wasm_ir.IrType.F64, masm_x64.VecOp.Divsd, args[0], args[1]) }
        .F64Min { self.EmitO2FpMinMax(res, args[0], args[1], false, true) }
        .F64Max { self.EmitO2FpMinMax(res, args[0], args[1], false, false) }
        .F64Copysign { self.EmitO2FpCopysign(res, args[0], args[1], false) }
        .F64Eq | .F64Ne | .F64Lt | .F64Gt | .F64Le | .F64Ge {
            self.EmitO2FpCmp(res, inst.op, args[0], args[1], false)
        }

        // --- Trapping float -> int truncations ---
        .I32TruncF32S { self.EmitO2TruncToI32(res, args[0], true, true) }
        .I32TruncF32U { self.EmitO2TruncToI32(res, args[0], true, false) }
        .I32TruncF64S { self.EmitO2TruncToI32(res, args[0], false, true) }
        .I32TruncF64U { self.EmitO2TruncToI32(res, args[0], false, false) }
        .I64TruncF32S { self.EmitO2TruncToI64(res, args[0], true, true) }
        .I64TruncF32U { self.EmitO2TruncToI64(res, args[0], true, false) }
        .I64TruncF64S { self.EmitO2TruncToI64(res, args[0], false, true) }
        .I64TruncF64U { self.EmitO2TruncToI64(res, args[0], false, false) }

        // --- Saturating float -> int truncations ---
        .I32TruncSatF32S { self.EmitO2TruncSatToI32(res, args[0], true, true) }
        .I32TruncSatF32U { self.EmitO2TruncSatToI32(res, args[0], true, false) }
        .I32TruncSatF64S { self.EmitO2TruncSatToI32(res, args[0], false, true) }
        .I32TruncSatF64U { self.EmitO2TruncSatToI32(res, args[0], false, false) }
        .I64TruncSatF32S { self.EmitO2TruncSatToI64(res, args[0], true, true) }
        .I64TruncSatF32U { self.EmitO2TruncSatToI64(res, args[0], true, false) }
        .I64TruncSatF64S { self.EmitO2TruncSatToI64(res, args[0], false, true) }
        .I64TruncSatF64U { self.EmitO2TruncSatToI64(res, args[0], false, false) }

        // --- Int -> float conversions, demote/promote, reinterprets ---
        .F32ConvertI32S {
            src := self.ReadGpr(args[0], masm_x64.Width.W32, RegScratch)
            dst := self.DstXmmOr(res, XmmScratch)
            self.EmitCvtsi2Fp(true, masm_x64.Width.W32, dst, src)
            self.StoreXmm(res, wasm_ir.IrType.F32, dst)
        }
        .F32ConvertI32U {
            self.LoadI32ZeroExt(RegScratch, args[0])
            dst := self.DstXmmOr(res, XmmScratch)
            self.EmitCvtsi2Fp(true, masm_x64.Width.W64, dst, RegScratch)
            self.StoreXmm(res, wasm_ir.IrType.F32, dst)
        }
        .F32ConvertI64S {
            src := self.ReadGpr(args[0], masm_x64.Width.W64, RegScratch)
            dst := self.DstXmmOr(res, XmmScratch)
            self.EmitCvtsi2Fp(true, masm_x64.Width.W64, dst, src)
            self.StoreXmm(res, wasm_ir.IrType.F32, dst)
        }
        .F32ConvertI64U { self.EmitO2ConvertU64ToFp(res, args[0], true) }
        .F32DemoteF64 {
            x := self.ReadXmm(args[0], wasm_ir.IrType.F64, XmmScratch)
            dst := self.DstXmmOr(res, XmmScratch)
            self.VecBin(masm_x64.VecOp.Cvtsd2ss, dst, x, x)
            self.StoreXmm(res, wasm_ir.IrType.F32, dst)
        }
        .F64ConvertI32S {
            src := self.ReadGpr(args[0], masm_x64.Width.W32, RegScratch)
            dst := self.DstXmmOr(res, XmmScratch)
            self.EmitCvtsi2Fp(false, masm_x64.Width.W32, dst, src)
            self.StoreXmm(res, wasm_ir.IrType.F64, dst)
        }
        .F64ConvertI32U {
            self.LoadI32ZeroExt(RegScratch, args[0])
            dst := self.DstXmmOr(res, XmmScratch)
            self.EmitCvtsi2Fp(false, masm_x64.Width.W64, dst, RegScratch)
            self.StoreXmm(res, wasm_ir.IrType.F64, dst)
        }
        .F64ConvertI64S {
            src := self.ReadGpr(args[0], masm_x64.Width.W64, RegScratch)
            dst := self.DstXmmOr(res, XmmScratch)
            self.EmitCvtsi2Fp(false, masm_x64.Width.W64, dst, src)
            self.StoreXmm(res, wasm_ir.IrType.F64, dst)
        }
        .F64ConvertI64U { self.EmitO2ConvertU64ToFp(res, args[0], false) }
        .F64PromoteF32 {
            x := self.ReadXmm(args[0], wasm_ir.IrType.F32, XmmScratch)
            dst := self.DstXmmOr(res, XmmScratch)
            self.VecBin(masm_x64.VecOp.Cvtss2sd, dst, x, x)
            self.StoreXmm(res, wasm_ir.IrType.F64, dst)
        }
        .I32ReinterpretF32 {
            src := self.ReadXmm(args[0], wasm_ir.IrType.F32, XmmScratch)
            dst := self.DstGprOr(res, RegScratch)
            self.VecMovdRX(masm_x64.Width.W32, dst, src)
            self.StoreGpr(res, masm_x64.Width.W32, dst)
        }
        .I64ReinterpretF64 {
            src := self.ReadXmm(args[0], wasm_ir.IrType.F64, XmmScratch)
            dst := self.DstGprOr(res, RegScratch)
            self.VecMovdRX(masm_x64.Width.W64, dst, src)
            self.StoreGpr(res, masm_x64.Width.W64, dst)
        }
        .F32ReinterpretI32 {
            src := self.ReadGpr(args[0], masm_x64.Width.W32, RegScratch)
            dst := self.DstXmmOr(res, XmmScratch)
            self.VecMovdXR(masm_x64.Width.W32, dst, src)
            self.StoreXmm(res, wasm_ir.IrType.F32, dst)
        }
        .F64ReinterpretI64 {
            src := self.ReadGpr(args[0], masm_x64.Width.W64, RegScratch)
            dst := self.DstXmmOr(res, XmmScratch)
            self.VecMovdXR(masm_x64.Width.W64, dst, src)
            self.StoreXmm(res, wasm_ir.IrType.F64, dst)
        }
        _ {
            fail WasmCompileError(kind: WasmCompileErrorKind.Internal, message: "unhandled IrOp in O2 EmitFpInst")
        }
    }
}

O2.EmitO2FpBin(mut self, res: wasm_ir.ValId, ty: wasm_ir.IrType, op: masm_x64.VecOp, lhs: wasm_ir.ValId, rhs: wasm_ir.ValId) {
    a := self.ReadXmm(lhs, ty, XmmScratch)
    b := self.ReadXmm(rhs, ty, XmmScratch2)
    dst := self.DstXmmOr(res, XmmScratch)
    self.VecBin(op, dst, a, b)
    self.StoreXmm(res, ty, dst)
}

O2.EmitO2FpCmp(mut self, res: wasm_ir.ValId, op: wasm_ir.IrOp, lhs: wasm_ir.ValId, rhs: wasm_ir.ValId, is_f32: bool) {
    ty := if is_f32 { wasm_ir.IrType.F32 } else { wasm_ir.IrType.F64 }
    a_in := self.ReadXmm(lhs, ty, XmmScratch)
    b_in := self.ReadXmm(rhs, ty, XmmScratch2)
    is_lt := op == wasm_ir.IrOp.F32Lt || op == wasm_ir.IrOp.F64Lt
    is_le := op == wasm_ir.IrOp.F32Le || op == wasm_ir.IrOp.F64Le
    a := if is_lt || is_le { b_in } else { a_in }
    b := if is_lt || is_le { a_in } else { b_in }
    self.EmitUcomi(is_f32, a, b)

    // Note: `eq` and `ne` use `RegScratch` for `setnp`/`setp`, so compute into `dst` (using `OffO2ScratchE` if `dst == RegScratch`!).
    dloc := self.ValLoc(res)
    is_eq := op == wasm_ir.IrOp.F32Eq || op == wasm_ir.IrOp.F64Eq
    is_ne := op == wasm_ir.IrOp.F32Ne || op == wasm_ir.IrOp.F64Ne
    if (is_eq || is_ne) && dloc.kind != O2LocKind.Gpr {
        self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, OffO2ScratchE), masm_x64.Gpr.Rax)
        if is_eq {
            self.code.enc.SetccR(masm_x64.Cond.E, masm_x64.Gpr.Rax)
            self.code.enc.SetccR(masm_x64.Cond.Np, RegScratch)
            self.code.enc.AluRR(masm_x64.AluOp.And, masm_x64.Width.W8, masm_x64.Gpr.Rax, RegScratch)
        } else {
            self.code.enc.SetccR(masm_x64.Cond.Ne, masm_x64.Gpr.Rax)
            self.code.enc.SetccR(masm_x64.Cond.P, RegScratch)
            self.code.enc.AluRR(masm_x64.AluOp.Or, masm_x64.Width.W8, masm_x64.Gpr.Rax, RegScratch)
        }
        self.code.enc.MovzxRR(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Width.W8, masm_x64.Gpr.Rax)
        self.StoreGpr(res, masm_x64.Width.W32, masm_x64.Gpr.Rax)
        self.code.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rax, MemOff(RegFp, OffO2ScratchE))
        return
    }
    dst := self.DstGprOr(res, RegScratch)
    if is_eq {
        self.code.enc.SetccR(masm_x64.Cond.E, dst)
        self.code.enc.SetccR(masm_x64.Cond.Np, RegScratch)
        self.code.enc.AluRR(masm_x64.AluOp.And, masm_x64.Width.W8, dst, RegScratch)
    } else if is_ne {
        self.code.enc.SetccR(masm_x64.Cond.Ne, dst)
        self.code.enc.SetccR(masm_x64.Cond.P, RegScratch)
        self.code.enc.AluRR(masm_x64.AluOp.Or, masm_x64.Width.W8, dst, RegScratch)
    } else if is_lt || op == wasm_ir.IrOp.F32Gt || op == wasm_ir.IrOp.F64Gt {
        self.code.enc.SetccR(masm_x64.Cond.A, dst)
    } else {
        self.code.enc.SetccR(masm_x64.Cond.Ae, dst)
    }
    self.code.enc.MovzxRR(masm_x64.Width.W32, dst, masm_x64.Width.W8, dst)
    self.StoreGpr(res, masm_x64.Width.W32, dst)
}

O2.EmitO2FpCopysign(mut self, res: wasm_ir.ValId, lhs: wasm_ir.ValId, rhs: wasm_ir.ValId, is_f32: bool) {
    ty := if is_f32 { wasm_ir.IrType.F32 } else { wasm_ir.IrType.F64 }
    a := self.ReadXmm(lhs, ty, XmmScratch)
    b := self.ReadXmm(rhs, ty, XmmScratch2)
    sign_lbl := self.code.enc.Const128(if is_f32 { F32SignBit } else { F64SignBit }, 0)
    abs_lbl := self.code.enc.Const128(if is_f32 { F32AbsMask } else { F64AbsMask }, 0)
    and_op := if is_f32 { masm_x64.VecOp.Andps } else { masm_x64.VecOp.Andpd }
    or_op := if is_f32 { masm_x64.VecOp.Orps } else { masm_x64.VecOp.Orpd }
    // Compute `XmmScratch2 = b & sign`, `XmmScratch = a & ~sign`, `dst = XmmScratch | XmmScratch2` (100% alias-safe!).
    self.VecBinM(and_op, XmmScratch2, b, masm_x64.Mem.Rip(sign_lbl))
    self.VecBinM(and_op, XmmScratch, a, masm_x64.Mem.Rip(abs_lbl))
    dst := self.DstXmmOr(res, XmmScratch)
    self.VecBin(or_op, dst, XmmScratch, XmmScratch2)
    self.StoreXmm(res, ty, dst)
}

O2.EmitO2FpMinMax(mut self, res: wasm_ir.ValId, lhs: wasm_ir.ValId, rhs: wasm_ir.ValId, is_f32: bool, is_min: bool) {
    ty := if is_f32 { wasm_ir.IrType.F32 } else { wasm_ir.IrType.F64 }
    a := self.ReadXmm(lhs, ty, XmmScratch)
    b := self.ReadXmm(rhs, ty, XmmScratch2)
    dst := self.DstXmmOr(res, XmmScratch)
    is_nan := self.code.enc.NewLabel()
    is_eq := self.code.enc.NewLabel()
    done := self.code.enc.NewLabel()

    self.EmitUcomi(is_f32, a, b)
    self.code.enc.Jcc(masm_x64.Cond.P, is_nan)
    self.code.enc.Jcc(masm_x64.Cond.E, is_eq)
    op := if is_f32 {
        if is_min { masm_x64.VecOp.Minss } else { masm_x64.VecOp.Maxss }
    } else {
        if is_min { masm_x64.VecOp.Minsd } else { masm_x64.VecOp.Maxsd }
    }
    self.VecBin(op, dst, a, b)
    self.code.enc.Jmp(done)

    self.code.enc.Bind(is_eq)
    eq_op := if is_f32 {
        if is_min { masm_x64.VecOp.Orps } else { masm_x64.VecOp.Andps }
    } else {
        if is_min { masm_x64.VecOp.Orpd } else { masm_x64.VecOp.Andpd }
    }
    self.VecBin(eq_op, dst, a, b)
    self.code.enc.Jmp(done)

    self.code.enc.Bind(is_nan)
    nan_lbl := self.code.enc.Const64(if is_f32 { F32CanonNaN } else { F64CanonNaN })
    self.VecLoad(if is_f32 { masm_x64.VecMove.Movss } else { masm_x64.VecMove.Movsd }, dst, masm_x64.Mem.Rip(nan_lbl))
    self.code.enc.Bind(done)
    self.StoreXmm(res, ty, dst)
}

O2.EmitO2FpRound(mut self, res: wasm_ir.ValId, v: wasm_ir.ValId, is_f32: bool, mode: masm_x64.RoundMode) {
    ty := if is_f32 { wasm_ir.IrType.F32 } else { wasm_ir.IrType.F64 }
    if self.UseAvx() {
        src := self.ReadXmm(v, ty, XmmScratch)
        dst := self.DstXmmOr(res, XmmScratch)
        if is_f32 {
            self.code.enc.Vroundss(mode, dst, src, src)
        } else {
            self.code.enc.Vroundsd(mode, dst, src, src)
        }
        self.StoreXmm(res, ty, dst)
        return
    }
    if self.opts.features.Has(cpu.Feature.Sse41) {
        src := self.ReadXmm(v, ty, XmmScratch)
        dst := self.DstXmmOr(res, XmmScratch)
        if is_f32 {
            self.code.enc.Roundss(mode, dst, src)
        } else {
            self.code.enc.Roundsd(mode, dst, src)
        }
        self.StoreXmm(res, ty, dst)
        return
    }
    // Baseline SSE2 fallback uses `XmmScratch` internally, so keep `dst` in `X0..X13` or `XmmScratch2`!
    src := self.ReadXmm(v, ty, XmmScratch2)
    dst := self.DstXmmOr(res, XmmScratch2)
    self.VecMov(dst, src)
    self.EmitO2FpRoundSse2InPlace(dst, is_f32, mode)
    self.StoreXmm(res, ty, dst)
}

// Baseline SSE2 exact scalar rounding in place on `x` (uses ONLY `XmmScratch`, `RegScratch`, and `OffFrameTempA`!).
// Caller guarantees `x != XmmScratch`.
O2.EmitO2FpRoundSse2InPlace(mut self, x: masm_x64.Xmm, is_f32: bool, mode: masm_x64.RoundMode) {
    done := self.code.enc.NewLabel()
    large_or_nan := self.code.enc.NewLabel()
    abs_mask := self.code.enc.Const128(if is_f32 { F32AbsMask } else { F64AbsMask }, 0)
    sign_mask := self.code.enc.Const128(if is_f32 { F32SignBit } else { F64SignBit }, 0)
    thresh := self.code.enc.Const64(if is_f32 { F32Two23 } else { F64Two52 })

    self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, x)
    if is_f32 {
        self.code.enc.SseRM(masm_x64.VecOp.Andps, XmmScratch, masm_x64.Mem.Rip(abs_mask))
        self.code.enc.UcomissM(XmmScratch, masm_x64.Mem.Rip(thresh))
    } else {
        self.code.enc.SseRM(masm_x64.VecOp.Andpd, XmmScratch, masm_x64.Mem.Rip(abs_mask))
        self.code.enc.SseUnRM(masm_x64.VecUn.Ucomisd, XmmScratch, masm_x64.Mem.Rip(thresh))
    }
    self.code.enc.Jcc(masm_x64.Cond.P, large_or_nan)
    self.code.enc.Jcc(masm_x64.Cond.Ae, done)

    self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, x)
    if is_f32 {
        self.code.enc.SseRM(masm_x64.VecOp.Andps, XmmScratch, masm_x64.Mem.Rip(sign_mask))
        self.code.enc.SseStore(masm_x64.VecMove.Movss, MemOff(RegFp, OffFrameTempA), XmmScratch)
    } else {
        self.code.enc.SseRM(masm_x64.VecOp.Andpd, XmmScratch, masm_x64.Mem.Rip(sign_mask))
        self.code.enc.SseStore(masm_x64.VecMove.Movsd, MemOff(RegFp, OffFrameTempA), XmmScratch)
    }

    if mode == masm_x64.RoundMode.Nearest {
        if is_f32 {
            self.code.enc.SseLoad(masm_x64.VecMove.Movss, XmmScratch, masm_x64.Mem.Rip(thresh))
            self.code.enc.SseRM(masm_x64.VecOp.Orps, XmmScratch, MemOff(RegFp, OffFrameTempA))
            self.code.enc.SseRR(masm_x64.VecOp.Addss, x, XmmScratch)
            self.code.enc.SseRR(masm_x64.VecOp.Subss, x, XmmScratch)
            self.code.enc.SseRM(masm_x64.VecOp.Orps, x, MemOff(RegFp, OffFrameTempA))
        } else {
            self.code.enc.SseLoad(masm_x64.VecMove.Movsd, XmmScratch, masm_x64.Mem.Rip(thresh))
            self.code.enc.SseRM(masm_x64.VecOp.Orpd, XmmScratch, MemOff(RegFp, OffFrameTempA))
            self.code.enc.SseRR(masm_x64.VecOp.Addsd, x, XmmScratch)
            self.code.enc.SseRR(masm_x64.VecOp.Subsd, x, XmmScratch)
            self.code.enc.SseRM(masm_x64.VecOp.Orpd, x, MemOff(RegFp, OffFrameTempA))
        }
        self.code.enc.Jmp(done)
    } else {
        if is_f32 {
            self.code.enc.Cvttss2si(masm_x64.Width.W64, RegScratch, x)
            self.code.enc.SseRR(masm_x64.VecOp.Xorps, XmmScratch, XmmScratch)
            self.code.enc.Cvtsi2ss(masm_x64.Width.W64, XmmScratch, RegScratch)
        } else {
            self.code.enc.Cvttsd2siRX(masm_x64.Width.W64, RegScratch, x)
            self.code.enc.SseRR(masm_x64.VecOp.Xorpd, XmmScratch, XmmScratch)
            self.code.enc.Cvtsi2sdXR(masm_x64.Width.W64, XmmScratch, RegScratch)
        }
        if mode == masm_x64.RoundMode.Floor {
            skip_adj := self.code.enc.NewLabel()
            if is_f32 {
                self.code.enc.Ucomiss(XmmScratch, x)
            } else {
                self.code.enc.SseUnRR(masm_x64.VecUn.Ucomisd, XmmScratch, x)
            }
            self.code.enc.Jcc(masm_x64.Cond.Be, skip_adj)
            one := self.code.enc.Const64(if is_f32 { F32One } else { F64One })
            self.code.enc.SseRM(if is_f32 { masm_x64.VecOp.Subss } else { masm_x64.VecOp.Subsd }, XmmScratch, masm_x64.Mem.Rip(one))
            self.code.enc.Bind(skip_adj)
        } else if mode == masm_x64.RoundMode.Ceil {
            skip_adj := self.code.enc.NewLabel()
            if is_f32 {
                self.code.enc.Ucomiss(x, XmmScratch)
            } else {
                self.code.enc.SseUnRR(masm_x64.VecUn.Ucomisd, x, XmmScratch)
            }
            self.code.enc.Jcc(masm_x64.Cond.Be, skip_adj)
            one := self.code.enc.Const64(if is_f32 { F32One } else { F64One })
            self.code.enc.SseRM(if is_f32 { masm_x64.VecOp.Addss } else { masm_x64.VecOp.Addsd }, XmmScratch, masm_x64.Mem.Rip(one))
            self.code.enc.Bind(skip_adj)
        }
        if is_f32 {
            self.code.enc.SseRM(masm_x64.VecOp.Orps, XmmScratch, MemOff(RegFp, OffFrameTempA))
            self.code.enc.MovssXX(x, XmmScratch)
        } else {
            self.code.enc.SseRM(masm_x64.VecOp.Orpd, XmmScratch, MemOff(RegFp, OffFrameTempA))
            self.code.enc.MovsdXX(x, XmmScratch)
        }
        self.code.enc.Jmp(done)
    }

    self.code.enc.Bind(large_or_nan)
    self.code.enc.SseRR(if is_f32 { masm_x64.VecOp.Addss } else { masm_x64.VecOp.Addsd }, x, x)
    self.code.enc.Bind(done)
}

O2.EmitO2ConvertU64ToFp(mut self, res: wasm_ir.ValId, v: wasm_ir.ValId, is_f32: bool) {
    ty := if is_f32 { wasm_ir.IrType.F32 } else { wasm_ir.IrType.F64 }
    // Copy `v` to `RegScratch` so we NEVER mutate `v`'s live GPR!
    self.LoadGprInto(RegScratch, v, masm_x64.Width.W64)
    dst := self.DstXmmOr(res, XmmScratch)
    hi_bit := self.code.enc.NewLabel()
    done := self.code.enc.NewLabel()

    self.code.enc.TestRR(masm_x64.Width.W64, RegScratch, RegScratch)
    self.code.enc.Jcc(masm_x64.Cond.S, hi_bit)
    self.EmitCvtsi2Fp(is_f32, masm_x64.Width.W64, dst, RegScratch)
    self.code.enc.Jmp(done)

    self.code.enc.Bind(hi_bit)
    // Preserve sticky low bit without touching any other GPR: save low bit in `[rbp + OffO2ScratchE]`!
    self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, OffO2ScratchE), RegScratch)
    self.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, RegScratch, 1)
    self.code.enc.AluMI(masm_x64.AluOp.And, masm_x64.Width.W64, MemOff(RegFp, OffO2ScratchE), 1)
    self.code.enc.AluRM(masm_x64.AluOp.Or, masm_x64.Width.W64, RegScratch, MemOff(RegFp, OffO2ScratchE))
    self.EmitCvtsi2Fp(is_f32, masm_x64.Width.W64, dst, RegScratch)
    self.VecBin(if is_f32 { masm_x64.VecOp.Addss } else { masm_x64.VecOp.Addsd }, dst, dst, dst)
    self.code.enc.Bind(done)
    self.StoreXmm(res, ty, dst)
}

// --- Trapping Float -> Int Truncations ---

O2.EmitO2TruncToI32(mut self, res: wasm_ir.ValId, v: wasm_ir.ValId, is_f32: bool, signed: bool) {
    ty := if is_f32 { wasm_ir.IrType.F32 } else { wasm_ir.IrType.F64 }
    src := self.ReadXmm(v, ty, XmmScratch)
    dst := self.DstGprOr(res, RegScratch)
    self.EmitUcomi(is_f32, src, src)
    self.code.enc.Jcc(masm_x64.Cond.P, self.UseTrap(TrapInvalidConversion))
    if signed {
        lo_c := if is_f32 { F32MinI32 } else { F64MinI32M1 }
        hi_c := if is_f32 { F32MaxI32P1 } else { F64MaxI32P1 }
        lo_cc := if is_f32 { masm_x64.Cond.B } else { masm_x64.Cond.Be }
        lo_lbl := self.code.enc.Const64(lo_c)
        hi_lbl := self.code.enc.Const64(hi_c)
        self.EmitUcomiM(is_f32, src, masm_x64.Mem.Rip(lo_lbl))
        self.code.enc.Jcc(lo_cc, self.UseTrap(TrapIntOverflow))
        self.EmitUcomiM(is_f32, src, masm_x64.Mem.Rip(hi_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Ae, self.UseTrap(TrapIntOverflow))
        self.EmitCvttFp2Si(is_f32, masm_x64.Width.W32, dst, src)
    } else {
        lo_lbl := self.code.enc.Const64(if is_f32 { F32NegOne } else { F64NegOne })
        hi_lbl := self.code.enc.Const64(if is_f32 { F32MaxU32P1 } else { F64MaxU32P1 })
        self.EmitUcomiM(is_f32, src, masm_x64.Mem.Rip(lo_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Be, self.UseTrap(TrapIntOverflow))
        self.EmitUcomiM(is_f32, src, masm_x64.Mem.Rip(hi_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Ae, self.UseTrap(TrapIntOverflow))
        self.EmitCvttFp2Si(is_f32, masm_x64.Width.W64, dst, src)
    }
    self.StoreGpr(res, masm_x64.Width.W32, dst)
}

O2.EmitO2TruncToI64(mut self, res: wasm_ir.ValId, v: wasm_ir.ValId, is_f32: bool, signed: bool) {
    ty := if is_f32 { wasm_ir.IrType.F32 } else { wasm_ir.IrType.F64 }
    src := self.ReadXmm(v, ty, XmmScratch2)
    self.EmitUcomi(is_f32, src, src)
    self.code.enc.Jcc(masm_x64.Cond.P, self.UseTrap(TrapInvalidConversion))
    if signed {
        dst := self.DstGprOr(res, RegScratch)
        lo_lbl := self.code.enc.Const64(if is_f32 { F32MinI64 } else { F64MinI64 })
        hi_lbl := self.code.enc.Const64(if is_f32 { F32MaxI64P1 } else { F64MaxI64P1 })
        self.EmitUcomiM(is_f32, src, masm_x64.Mem.Rip(lo_lbl))
        self.code.enc.Jcc(masm_x64.Cond.B, self.UseTrap(TrapIntOverflow))
        self.EmitUcomiM(is_f32, src, masm_x64.Mem.Rip(hi_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Ae, self.UseTrap(TrapIntOverflow))
        self.EmitCvttFp2Si(is_f32, masm_x64.Width.W64, dst, src)
        self.StoreGpr(res, masm_x64.Width.W64, dst)
        return
    }
    // Unsigned i64: `hi_range` needs `xor dst, 0x8000_0000_0000_0000` using a RIP `Const64` so `dst == RegScratch` works cleanly!
    dst := self.DstGprOr(res, RegScratch)
    lo_lbl := self.code.enc.Const64(if is_f32 { F32NegOne } else { F64NegOne })
    mid_lbl := self.code.enc.Const64(if is_f32 { F32MaxI64P1 } else { F64MaxI64P1 })
    hi_lbl := self.code.enc.Const64(if is_f32 { F32MaxU64P1 } else { F64MaxU64P1 })
    sign_lbl := self.code.enc.Const64(F64SignBit)
    self.EmitUcomiM(is_f32, src, masm_x64.Mem.Rip(lo_lbl))
    self.code.enc.Jcc(masm_x64.Cond.Be, self.UseTrap(TrapIntOverflow))
    self.EmitUcomiM(is_f32, src, masm_x64.Mem.Rip(hi_lbl))
    self.code.enc.Jcc(masm_x64.Cond.Ae, self.UseTrap(TrapIntOverflow))
    hi_range := self.code.enc.NewLabel()
    done := self.code.enc.NewLabel()
    self.EmitUcomiM(is_f32, src, masm_x64.Mem.Rip(mid_lbl))
    self.code.enc.Jcc(masm_x64.Cond.Ae, hi_range)
    self.EmitCvttFp2Si(is_f32, masm_x64.Width.W64, dst, src)
    self.code.enc.Jmp(done)
    self.code.enc.Bind(hi_range)
    self.VecBinM(if is_f32 { masm_x64.VecOp.Subss } else { masm_x64.VecOp.Subsd }, XmmScratch, src, masm_x64.Mem.Rip(mid_lbl))
    self.EmitCvttFp2Si(is_f32, masm_x64.Width.W64, dst, XmmScratch)
    self.code.enc.AluRM(masm_x64.AluOp.Xor, masm_x64.Width.W64, dst, masm_x64.Mem.Rip(sign_lbl))
    self.code.enc.Bind(done)
    self.StoreGpr(res, masm_x64.Width.W64, dst)
}

// --- Saturating Float -> Int Truncations ---

O2.EmitO2TruncSatToI32(mut self, res: wasm_ir.ValId, v: wasm_ir.ValId, is_f32: bool, signed: bool) {
    ty := if is_f32 { wasm_ir.IrType.F32 } else { wasm_ir.IrType.F64 }
    src := self.ReadXmm(v, ty, XmmScratch)
    dst := self.DstGprOr(res, RegScratch)
    is_nan := self.code.enc.NewLabel()
    sat_lo := self.code.enc.NewLabel()
    sat_hi := self.code.enc.NewLabel()
    done := self.code.enc.NewLabel()

    self.EmitUcomi(is_f32, src, src)
    self.code.enc.Jcc(masm_x64.Cond.P, is_nan)
    if signed {
        lo_c := if is_f32 { F32MinI32 } else { F64MinI32M1 }
        hi_c := if is_f32 { F32MaxI32P1 } else { F64MaxI32P1 }
        lo_cc := if is_f32 { masm_x64.Cond.B } else { masm_x64.Cond.Be }
        lo_lbl := self.code.enc.Const64(lo_c)
        hi_lbl := self.code.enc.Const64(hi_c)
        self.EmitUcomiM(is_f32, src, masm_x64.Mem.Rip(lo_lbl))
        self.code.enc.Jcc(lo_cc, sat_lo)
        self.EmitUcomiM(is_f32, src, masm_x64.Mem.Rip(hi_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Ae, sat_hi)
        self.EmitCvttFp2Si(is_f32, masm_x64.Width.W32, dst, src)
        self.code.enc.Jmp(done)
        self.code.enc.Bind(sat_lo)
        self.code.enc.MovRI(masm_x64.Width.W32, dst, -0x7FFF_FFFF - 1)
        self.code.enc.Jmp(done)
        self.code.enc.Bind(sat_hi)
        self.code.enc.MovRI(masm_x64.Width.W32, dst, 0x7FFF_FFFF)
        self.code.enc.Jmp(done)
    } else {
        lo_lbl := self.code.enc.Const64(if is_f32 { F32NegOne } else { F64NegOne })
        hi_lbl := self.code.enc.Const64(if is_f32 { F32MaxU32P1 } else { F64MaxU32P1 })
        self.EmitUcomiM(is_f32, src, masm_x64.Mem.Rip(lo_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Be, is_nan)
        self.EmitUcomiM(is_f32, src, masm_x64.Mem.Rip(hi_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Ae, sat_hi)
        self.EmitCvttFp2Si(is_f32, masm_x64.Width.W64, dst, src)
        self.code.enc.Jmp(done)
        self.code.enc.Bind(sat_hi)
        self.code.enc.MovRI(masm_x64.Width.W32, dst, -1)
        self.code.enc.Jmp(done)
    }
    self.code.enc.Bind(is_nan)
    self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, dst, dst)
    self.code.enc.Bind(done)
    self.StoreGpr(res, masm_x64.Width.W32, dst)
}

O2.EmitO2TruncSatToI64(mut self, res: wasm_ir.ValId, v: wasm_ir.ValId, is_f32: bool, signed: bool) {
    ty := if is_f32 { wasm_ir.IrType.F32 } else { wasm_ir.IrType.F64 }
    src := self.ReadXmm(v, ty, XmmScratch2)
    dst := self.DstGprOr(res, RegScratch)
    is_nan := self.code.enc.NewLabel()
    sat_lo := self.code.enc.NewLabel()
    sat_hi := self.code.enc.NewLabel()
    done := self.code.enc.NewLabel()

    self.EmitUcomi(is_f32, src, src)
    self.code.enc.Jcc(masm_x64.Cond.P, is_nan)
    if signed {
        lo_lbl := self.code.enc.Const64(if is_f32 { F32MinI64 } else { F64MinI64 })
        hi_lbl := self.code.enc.Const64(if is_f32 { F32MaxI64P1 } else { F64MaxI64P1 })
        self.EmitUcomiM(is_f32, src, masm_x64.Mem.Rip(lo_lbl))
        self.code.enc.Jcc(masm_x64.Cond.B, sat_lo)
        self.EmitUcomiM(is_f32, src, masm_x64.Mem.Rip(hi_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Ae, sat_hi)
        self.EmitCvttFp2Si(is_f32, masm_x64.Width.W64, dst, src)
        self.code.enc.Jmp(done)
        self.code.enc.Bind(sat_lo)
        self.code.enc.MovImm64(dst, Trunc[i64](F64SignBit))
        self.code.enc.Jmp(done)
        self.code.enc.Bind(sat_hi)
        self.code.enc.MovImm64(dst, 0x7FFF_FFFF_FFFF_FFFF)
        self.code.enc.Jmp(done)
    } else {
        lo_lbl := self.code.enc.Const64(if is_f32 { F32NegOne } else { F64NegOne })
        mid_lbl := self.code.enc.Const64(if is_f32 { F32MaxI64P1 } else { F64MaxI64P1 })
        hi_lbl := self.code.enc.Const64(if is_f32 { F32MaxU64P1 } else { F64MaxU64P1 })
        sign_lbl := self.code.enc.Const64(F64SignBit)
        hi_range := self.code.enc.NewLabel()
        self.EmitUcomiM(is_f32, src, masm_x64.Mem.Rip(lo_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Be, is_nan)
        self.EmitUcomiM(is_f32, src, masm_x64.Mem.Rip(hi_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Ae, sat_hi)
        self.EmitUcomiM(is_f32, src, masm_x64.Mem.Rip(mid_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Ae, hi_range)
        self.EmitCvttFp2Si(is_f32, masm_x64.Width.W64, dst, src)
        self.code.enc.Jmp(done)
        self.code.enc.Bind(hi_range)
        self.VecBinM(if is_f32 { masm_x64.VecOp.Subss } else { masm_x64.VecOp.Subsd }, XmmScratch, src, masm_x64.Mem.Rip(mid_lbl))
        self.EmitCvttFp2Si(is_f32, masm_x64.Width.W64, dst, XmmScratch)
        self.code.enc.AluRM(masm_x64.AluOp.Xor, masm_x64.Width.W64, dst, masm_x64.Mem.Rip(sign_lbl))
        self.code.enc.Jmp(done)
        self.code.enc.Bind(sat_hi)
        self.code.enc.MovRI(masm_x64.Width.W64, dst, -1)
        self.code.enc.Jmp(done)
    }
    self.code.enc.Bind(is_nan)
    self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, dst, dst)
    self.code.enc.Bind(done)
    self.StoreGpr(res, masm_x64.Width.W64, dst)
}
