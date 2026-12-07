// Tier 2 `Helios-Wasm O2` scalar constants, parametric `Copy`/`Select`, `RefIsNull`,
// x86-64 strength-reduced `AddrAdd`/`I32LeaScale`/`I64LeaScale`/`I32MulHi*`/`I64MulHi*`,
// and all `i32`/`i64` arithmetic, shifts (BMI2 + legacy `cl`), div/rem, bit counts, compares, and sign-exts.
// 100% pure safe Mk (zero unsafe).

import masm_x64
import oct_platform.cpu
import wasm_ir

O2.EmitScalarInst(mut self, id: wasm_ir.InstId): WasmCompileError!void {
    inst := &self.f.insts[Cast[int](id)]
    args := self.f.InstArgs(id)
    res := inst.result

    // Pure unused or immediate-folded values need no code; trapping/side-effecting ops still execute.
    if res != wasm_ir.NoVal {
        rk := self.ValLoc(res).kind
        if (rk == O2LocKind.None || rk == O2LocKind.ImmFolded) &&
            (inst.flags & (wasm_ir.InstFlagMayTrap | wasm_ir.InstFlagSideEffect)) == 0 {
            return
        }
    }

    match inst.op {
        // --- Constants ---
        .ConstI32 {
            dst := self.DstGprOr(res, RegScratch)
            v := Trunc[i32](inst.imm)
            if v == 0 {
                self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, dst, dst)
            } else {
                self.code.enc.MovRI(masm_x64.Width.W32, dst, v)
            }
            self.StoreGpr(res, masm_x64.Width.W32, dst)
        }
        .ConstI64 {
            dst := self.DstGprOr(res, RegScratch)
            v := Trunc[i64](inst.imm)
            if v == 0 {
                self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, dst, dst)
            } else {
                self.code.enc.MovImm64(dst, v)
            }
            self.StoreGpr(res, masm_x64.Width.W64, dst)
        }
        .ConstF32 {
            dst := self.DstXmmOr(res, XmmScratch)
            bits := Trunc[u32](inst.imm)
            if bits == 0 {
                self.VecBin(masm_x64.VecOp.Xorps, dst, dst, dst)
            } else {
                lbl := self.code.enc.Const64(u64(bits))
                self.VecLoad(masm_x64.VecMove.Movss, dst, masm_x64.Mem.Rip(lbl))
            }
            self.StoreXmm(res, wasm_ir.IrType.F32, dst)
        }
        .ConstF64 {
            dst := self.DstXmmOr(res, XmmScratch)
            if inst.imm == 0 {
                self.VecBin(masm_x64.VecOp.Xorpd, dst, dst, dst)
            } else {
                lbl := self.code.enc.Const64(inst.imm)
                self.VecLoad(masm_x64.VecMove.Movsd, dst, masm_x64.Mem.Rip(lbl))
            }
            self.StoreXmm(res, wasm_ir.IrType.F64, dst)
        }
        .ConstRefNull {
            dst := self.DstGprOr(res, RegScratch)
            self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, dst, dst)
            self.StoreGpr(res, masm_x64.Width.W64, dst)
        }

        // --- Copy, Select, RefIsNull ---
        .Copy {
            if src_m := ValLocToMoveLoc(self.ValLoc(args[0])) {
                if dst_m := ValLocToMoveLoc(self.ValLoc(res)) {
                    EmitOneMove(mut self.code.enc, self.opts.features, src_m, dst_m, inst.ty)
                }
            }
        }
        .Select { self.EmitSelectOp(res, inst.ty, args[0], args[1], args[2]) }
        .RefIsNull { self.EmitIntEqzOp(res, masm_x64.Width.W64, args[0]) }

        // --- Strength-Reduced x86-64 Ops (`AddrAdd`, `LeaScale`, `MulHiU/S`) ---
        .AddrAdd | .I32LeaScale { self.EmitLeaScaleOp(res, masm_x64.Width.W32, args, inst.imm, inst.imm2) }
        .I64LeaScale { self.EmitLeaScaleOp(res, masm_x64.Width.W64, args, inst.imm, inst.imm2) }
        .I32MulHiU { self.EmitMulHiOp(res, masm_x64.Width.W32, args[0], args[1], false) }
        .I32MulHiS { self.EmitMulHiOp(res, masm_x64.Width.W32, args[0], args[1], true) }
        .I64MulHiU { self.EmitMulHiOp(res, masm_x64.Width.W64, args[0], args[1], false) }
        .I64MulHiS { self.EmitMulHiOp(res, masm_x64.Width.W64, args[0], args[1], true) }

        // --- I32 ALU, Div/Rem, Shifts, Bit Counts, Compares, Sign-Ext ---
        .I32Add { self.EmitIntAluOp(res, masm_x64.Width.W32, masm_x64.AluOp.Add, args[0], args[1], true) }
        .I32Sub { self.EmitIntAluOp(res, masm_x64.Width.W32, masm_x64.AluOp.Sub, args[0], args[1], false) }
        .I32And { self.EmitIntAluOp(res, masm_x64.Width.W32, masm_x64.AluOp.And, args[0], args[1], true) }
        .I32Or { self.EmitIntAluOp(res, masm_x64.Width.W32, masm_x64.AluOp.Or, args[0], args[1], true) }
        .I32Xor { self.EmitIntAluOp(res, masm_x64.Width.W32, masm_x64.AluOp.Xor, args[0], args[1], true) }
        .I32Andn { self.EmitIntAndnOp(res, masm_x64.Width.W32, args[0], args[1]) }
        .I32Mul { self.EmitIntMulOp(res, masm_x64.Width.W32, args[0], args[1]) }
        .I32DivS { self.EmitIntDivRemOp(res, masm_x64.Width.W32, args[0], args[1], true, false) }
        .I32DivU { self.EmitIntDivRemOp(res, masm_x64.Width.W32, args[0], args[1], false, false) }
        .I32RemS { self.EmitIntDivRemOp(res, masm_x64.Width.W32, args[0], args[1], true, true) }
        .I32RemU { self.EmitIntDivRemOp(res, masm_x64.Width.W32, args[0], args[1], false, true) }
        .I32Shl { self.EmitIntShiftOp(res, masm_x64.Width.W32, masm_x64.ShiftOp.Shl, args[0], args[1]) }
        .I32ShrS { self.EmitIntShiftOp(res, masm_x64.Width.W32, masm_x64.ShiftOp.Sar, args[0], args[1]) }
        .I32ShrU { self.EmitIntShiftOp(res, masm_x64.Width.W32, masm_x64.ShiftOp.Shr, args[0], args[1]) }
        .I32Rotl { self.EmitIntShiftOp(res, masm_x64.Width.W32, masm_x64.ShiftOp.Rol, args[0], args[1]) }
        .I32Rotr { self.EmitIntShiftOp(res, masm_x64.Width.W32, masm_x64.ShiftOp.Ror, args[0], args[1]) }
        .I32Clz { self.EmitIntClzOp(res, masm_x64.Width.W32, args[0]) }
        .I32Ctz { self.EmitIntCtzOp(res, masm_x64.Width.W32, args[0]) }
        .I32Popcnt { self.EmitIntPopcntOp(res, masm_x64.Width.W32, args[0]) }
        .I32Eqz { self.EmitIntEqzOp(res, masm_x64.Width.W32, args[0]) }
        .I32Eq { self.EmitIntCmpOp(res, masm_x64.Width.W32, masm_x64.Cond.E, args[0], args[1]) }
        .I32Ne { self.EmitIntCmpOp(res, masm_x64.Width.W32, masm_x64.Cond.Ne, args[0], args[1]) }
        .I32LtS { self.EmitIntCmpOp(res, masm_x64.Width.W32, masm_x64.Cond.L, args[0], args[1]) }
        .I32LtU { self.EmitIntCmpOp(res, masm_x64.Width.W32, masm_x64.Cond.B, args[0], args[1]) }
        .I32GtS { self.EmitIntCmpOp(res, masm_x64.Width.W32, masm_x64.Cond.G, args[0], args[1]) }
        .I32GtU { self.EmitIntCmpOp(res, masm_x64.Width.W32, masm_x64.Cond.A, args[0], args[1]) }
        .I32LeS { self.EmitIntCmpOp(res, masm_x64.Width.W32, masm_x64.Cond.Le, args[0], args[1]) }
        .I32LeU { self.EmitIntCmpOp(res, masm_x64.Width.W32, masm_x64.Cond.Be, args[0], args[1]) }
        .I32GeS { self.EmitIntCmpOp(res, masm_x64.Width.W32, masm_x64.Cond.Ge, args[0], args[1]) }
        .I32GeU { self.EmitIntCmpOp(res, masm_x64.Width.W32, masm_x64.Cond.Ae, args[0], args[1]) }
        .I32Extend8S {
            src := self.ReadGpr(args[0], masm_x64.Width.W32, RegScratch)
            dst := self.DstGprOr(res, RegScratch)
            self.code.enc.MovsxRR(masm_x64.Width.W32, dst, masm_x64.Width.W8, src)
            self.StoreGpr(res, masm_x64.Width.W32, dst)
        }
        .I32Extend16S {
            src := self.ReadGpr(args[0], masm_x64.Width.W32, RegScratch)
            dst := self.DstGprOr(res, RegScratch)
            self.code.enc.MovsxRR(masm_x64.Width.W32, dst, masm_x64.Width.W16, src)
            self.StoreGpr(res, masm_x64.Width.W32, dst)
        }

        // --- I64 ALU, Div/Rem, Shifts, Bit Counts, Compares, Wrap/Extend ---
        .I64Add { self.EmitIntAluOp(res, masm_x64.Width.W64, masm_x64.AluOp.Add, args[0], args[1], true) }
        .I64Sub { self.EmitIntAluOp(res, masm_x64.Width.W64, masm_x64.AluOp.Sub, args[0], args[1], false) }
        .I64And { self.EmitIntAluOp(res, masm_x64.Width.W64, masm_x64.AluOp.And, args[0], args[1], true) }
        .I64Or { self.EmitIntAluOp(res, masm_x64.Width.W64, masm_x64.AluOp.Or, args[0], args[1], true) }
        .I64Xor { self.EmitIntAluOp(res, masm_x64.Width.W64, masm_x64.AluOp.Xor, args[0], args[1], true) }
        .I64Andn { self.EmitIntAndnOp(res, masm_x64.Width.W64, args[0], args[1]) }
        .I64Mul { self.EmitIntMulOp(res, masm_x64.Width.W64, args[0], args[1]) }
        .I64DivS { self.EmitIntDivRemOp(res, masm_x64.Width.W64, args[0], args[1], true, false) }
        .I64DivU { self.EmitIntDivRemOp(res, masm_x64.Width.W64, args[0], args[1], false, false) }
        .I64RemS { self.EmitIntDivRemOp(res, masm_x64.Width.W64, args[0], args[1], true, true) }
        .I64RemU { self.EmitIntDivRemOp(res, masm_x64.Width.W64, args[0], args[1], false, true) }
        .I64Shl { self.EmitIntShiftOp(res, masm_x64.Width.W64, masm_x64.ShiftOp.Shl, args[0], args[1]) }
        .I64ShrS { self.EmitIntShiftOp(res, masm_x64.Width.W64, masm_x64.ShiftOp.Sar, args[0], args[1]) }
        .I64ShrU { self.EmitIntShiftOp(res, masm_x64.Width.W64, masm_x64.ShiftOp.Shr, args[0], args[1]) }
        .I64Rotl { self.EmitIntShiftOp(res, masm_x64.Width.W64, masm_x64.ShiftOp.Rol, args[0], args[1]) }
        .I64Rotr { self.EmitIntShiftOp(res, masm_x64.Width.W64, masm_x64.ShiftOp.Ror, args[0], args[1]) }
        .I64Clz { self.EmitIntClzOp(res, masm_x64.Width.W64, args[0]) }
        .I64Ctz { self.EmitIntCtzOp(res, masm_x64.Width.W64, args[0]) }
        .I64Popcnt { self.EmitIntPopcntOp(res, masm_x64.Width.W64, args[0]) }
        .I64Eqz { self.EmitIntEqzOp(res, masm_x64.Width.W64, args[0]) }
        .I64Eq { self.EmitIntCmpOp(res, masm_x64.Width.W64, masm_x64.Cond.E, args[0], args[1]) }
        .I64Ne { self.EmitIntCmpOp(res, masm_x64.Width.W64, masm_x64.Cond.Ne, args[0], args[1]) }
        .I64LtS { self.EmitIntCmpOp(res, masm_x64.Width.W64, masm_x64.Cond.L, args[0], args[1]) }
        .I64LtU { self.EmitIntCmpOp(res, masm_x64.Width.W64, masm_x64.Cond.B, args[0], args[1]) }
        .I64GtS { self.EmitIntCmpOp(res, masm_x64.Width.W64, masm_x64.Cond.G, args[0], args[1]) }
        .I64GtU { self.EmitIntCmpOp(res, masm_x64.Width.W64, masm_x64.Cond.A, args[0], args[1]) }
        .I64LeS { self.EmitIntCmpOp(res, masm_x64.Width.W64, masm_x64.Cond.Le, args[0], args[1]) }
        .I64LeU { self.EmitIntCmpOp(res, masm_x64.Width.W64, masm_x64.Cond.Be, args[0], args[1]) }
        .I64GeS { self.EmitIntCmpOp(res, masm_x64.Width.W64, masm_x64.Cond.Ge, args[0], args[1]) }
        .I64GeU { self.EmitIntCmpOp(res, masm_x64.Width.W64, masm_x64.Cond.Ae, args[0], args[1]) }
        .I32WrapI64 {
            dst := self.DstGprOr(res, RegScratch)
            self.LoadI32ZeroExt(dst, args[0])
            self.StoreGpr(res, masm_x64.Width.W32, dst)
        }
        .I64ExtendI32S | .I64Extend32S {
            src := self.ReadGpr(args[0], masm_x64.Width.W32, RegScratch)
            dst := self.DstGprOr(res, RegScratch)
            self.code.enc.MovsxdRR(dst, src)
            self.StoreGpr(res, masm_x64.Width.W64, dst)
        }
        .I64ExtendI32U {
            dst := self.DstGprOr(res, RegScratch)
            self.LoadI32ZeroExt(dst, args[0])
            self.StoreGpr(res, masm_x64.Width.W64, dst)
        }
        .I64Extend8S {
            src := self.ReadGpr(args[0], masm_x64.Width.W64, RegScratch)
            dst := self.DstGprOr(res, RegScratch)
            self.code.enc.MovsxRR(masm_x64.Width.W64, dst, masm_x64.Width.W8, src)
            self.StoreGpr(res, masm_x64.Width.W64, dst)
        }
        .I64Extend16S {
            src := self.ReadGpr(args[0], masm_x64.Width.W64, RegScratch)
            dst := self.DstGprOr(res, RegScratch)
            self.code.enc.MovsxRR(masm_x64.Width.W64, dst, masm_x64.Width.W16, src)
            self.StoreGpr(res, masm_x64.Width.W64, dst)
        }

        // --- All Scalar Floating-Point Ops, Conversions, Truncations & Reinterprets ---
        _ {
            try self.EmitFpInst(id)
        }
    }
}

// --- Select (Alias-Safe for Both GPR & XMM) ---

O2.EmitSelectOp(mut self, res: wasm_ir.ValId, ty: wasm_ir.IrType, cond: wasm_ir.ValId, t_val: wasm_ir.ValId, f_val: wasm_ir.ValId) {
    if O2IsXmmType(ty) {
        c_reg := self.ReadGpr(cond, masm_x64.Width.W32, RegScratch)
        dst := self.DstXmmOr(res, XmmScratch)
        floc := self.ValLoc(f_val)
        tloc := self.ValLoc(t_val)
        done := self.code.enc.NewLabel()
        if floc.kind == O2LocKind.Xmm && floc.xmm == dst && !(tloc.kind == O2LocKind.Xmm && tloc.xmm == dst) {
            self.code.enc.TestRR(masm_x64.Width.W32, c_reg, c_reg)
            self.code.enc.Jcc(masm_x64.Cond.E, done)
            self.LoadXmmInto(dst, t_val, ty)
            self.code.enc.Bind(done)
        } else {
            self.LoadXmmInto(dst, t_val, ty)
            self.code.enc.TestRR(masm_x64.Width.W32, c_reg, c_reg)
            self.code.enc.Jcc(masm_x64.Cond.Ne, done)
            self.LoadXmmInto(dst, f_val, ty)
            self.code.enc.Bind(done)
        }
        self.StoreXmm(res, ty, dst)
        return
    }
    w := if ty == wasm_ir.IrType.I32 { masm_x64.Width.W32 } else { masm_x64.Width.W64 }
    dst := self.DstGprOr(res, RegScratch)
    cloc := self.ValLoc(cond)
    tloc := self.ValLoc(t_val)
    floc := self.ValLoc(f_val)
    // Preserve `cond` if `dst` aliases `cond` or `dst` is `RegScratch`!
    var c_reg := RegScratch
    if cloc.kind == O2LocKind.Gpr && cloc.gpr != dst {
        c_reg = cloc.gpr
    } else if dst != RegScratch {
        self.LoadGprInto(RegScratch, cond, masm_x64.Width.W32)
        c_reg = RegScratch
    } else {
        // `dst` is `RegScratch` (result is spilled): test `cond` directly from GPR or `[rbp+off]` via branch!
        done := self.code.enc.NewLabel()
        use_f := self.code.enc.NewLabel()
        if cloc.kind == O2LocKind.Gpr {
            self.code.enc.TestRR(masm_x64.Width.W32, cloc.gpr, cloc.gpr)
        } else {
            self.code.enc.AluMI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, MemOff(RegFp, cloc.rbp_off), 0)
        }
        self.code.enc.Jcc(masm_x64.Cond.E, use_f)
        self.LoadGprInto(RegScratch, t_val, w)
        self.code.enc.Jmp(done)
        self.code.enc.Bind(use_f)
        self.LoadGprInto(RegScratch, f_val, w)
        self.code.enc.Bind(done)
        self.StoreGpr(res, w, RegScratch)
        return
    }
    // `dst` is a real GPR and `c_reg != dst`.
    if floc.kind == O2LocKind.Gpr && floc.gpr == dst && !(tloc.kind == O2LocKind.Gpr && tloc.gpr == dst) {
        self.code.enc.TestRR(masm_x64.Width.W32, c_reg, c_reg)
        self.EmitCmovFromVal(masm_x64.Cond.Ne, w, dst, t_val)
    } else {
        self.LoadGprInto(dst, t_val, w)
        self.code.enc.TestRR(masm_x64.Width.W32, c_reg, c_reg)
        self.EmitCmovFromVal(masm_x64.Cond.E, w, dst, f_val)
    }
    self.StoreGpr(res, w, dst)
}

O2.EmitCmovFromVal(mut self, cc: masm_x64.Cond, w: masm_x64.Width, dst: masm_x64.Gpr, src: wasm_ir.ValId) {
    loc := self.ValLoc(src)
    match loc.kind {
        .Gpr { self.code.enc.CmovRR(cc, w, dst, loc.gpr) }
        .PinnedMem0Base { self.code.enc.CmovRR(cc, w, dst, RegMem0Base) }
        .Spill8 { self.code.enc.CmovRM(cc, w, dst, MemOff(RegFp, loc.rbp_off)) }
        _ {}
    }
}

// --- `AddrAdd` / `I32LeaScale` / `I64LeaScale` ---

O2.EmitLeaScaleOp(mut self, res: wasm_ir.ValId, w: masm_x64.Width, args: []wasm_ir.ValId, addend_u64: u64, scale_u32: u32) {
    sc := match scale_u32 {
        2 { masm_x64.Scale.S2 }
        4 { masm_x64.Scale.S4 }
        8 { masm_x64.Scale.S8 }
        _ { masm_x64.Scale.S1 }
    }
    sh_bits: u8 = match scale_u32 {
        2 { 1 }
        4 { 2 }
        8 { 3 }
        _ { 0 }
    }
    add_i64 := Trunc[i64](addend_u64)
    fits_i32 := w == masm_x64.Width.W32 || (add_i64 >= -0x8000_0000 && add_i64 <= 0x7FFF_FFFF)
    disp_i32: i32 = if fits_i32 { Trunc[i32](addend_u64) } else { OffZero }
    dst := self.DstGprOr(res, RegScratch)

    if args.Len() == 1 {
        ig := self.ReadGpr(args[0], w, RegScratch)
        if scale_u32 == 1 {
            self.code.enc.Lea(w, dst, MemOff(ig, disp_i32))
        } else if scale_u32 == 2 {
            self.code.enc.Lea(w, dst, MemIdx(ig, ig, masm_x64.Scale.S1, disp_i32))
        } else {
            if dst != ig {
                self.code.enc.MovRR(w, dst, ig)
            }
            self.code.enc.ShiftRI(masm_x64.ShiftOp.Shl, w, dst, sh_bits)
            if disp_i32 != 0 {
                self.code.enc.AluRI(masm_x64.AluOp.Add, w, dst, disp_i32)
            }
        }
    } else {
        bloc := self.ValLoc(args[0])
        iloc := self.ValLoc(args[1])
        b_gpr: ?masm_x64.Gpr = match bloc.kind {
            .Gpr { some(bloc.gpr) }
            .PinnedMem0Base { some(RegMem0Base) }
            _ { none }
        }
        i_gpr: ?masm_x64.Gpr = match iloc.kind {
            .Gpr { some(iloc.gpr) }
            .PinnedMem0Base { some(RegMem0Base) }
            _ { none }
        }
        if bg := b_gpr {
            if ig := i_gpr {
                self.code.enc.Lea(w, dst, MemIdx(bg, ig, sc, disp_i32))
            } else {
                self.LoadGprInto(RegScratch, args[1], w)
                self.code.enc.Lea(w, dst, MemIdx(bg, RegScratch, sc, disp_i32))
            }
        } else if ig := i_gpr {
            self.LoadGprInto(RegScratch, args[0], w)
            self.code.enc.Lea(w, dst, MemIdx(RegScratch, ig, sc, disp_i32))
        } else {
            // Both `base` and `idx` spilled: compute into `dst` cleanly.
            self.LoadGprInto(dst, args[1], w)
            if sh_bits > 0 {
                self.code.enc.ShiftRI(masm_x64.ShiftOp.Shl, w, dst, sh_bits)
            }
            self.code.enc.AluRM(masm_x64.AluOp.Add, w, dst, MemOff(RegFp, bloc.rbp_off))
            if disp_i32 != 0 {
                self.code.enc.AluRI(masm_x64.AluOp.Add, w, dst, disp_i32)
            }
        }
    }

    if !fits_i32 {
        if dst != RegScratch {
            self.code.enc.MovImm64(RegScratch, add_i64)
            self.code.enc.AluRR(masm_x64.AluOp.Add, masm_x64.Width.W64, dst, RegScratch)
        } else {
            self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, OffO2ScratchE), RegScratch)
            self.code.enc.MovImm64(RegScratch, add_i64)
            self.code.enc.AluRM(masm_x64.AluOp.Add, masm_x64.Width.W64, RegScratch, MemOff(RegFp, OffO2ScratchE))
        }
    }
    self.StoreGpr(res, w, dst)
}

// --- High-Half Multiplies (`I32MulHiU/S`, `I64MulHiU/S`) ---

O2.EmitMulHiOp(mut self, res: wasm_ir.ValId, w: masm_x64.Width, lhs: wasm_ir.ValId, rhs: wasm_ir.ValId, signed: bool) {
    // Regalloc reserves `Rax | Rdx` across `MulHi`, so clobbering `Rax`/`Rdx` is 100% safe!
    self.LoadGprInto(RegScratch, rhs, w)
    self.LoadGprInto(masm_x64.Gpr.Rax, lhs, w)
    self.code.enc.UnaryR(if signed { masm_x64.UnOp.Imul } else { masm_x64.UnOp.Mul }, w, RegScratch)
    self.StoreGpr(res, w, masm_x64.Gpr.Rdx)
}

// --- Integer ALU, Mul, Div/Rem, Shifts, Bit Counts & Comparisons ---

// Helper: emits `dst = base_v (op) imm32` using single-instruction `lea` for non-destructive `Add`/`Sub` when `base_v` is in a GPR!
O2.EmitIntAluImm(mut self, res: wasm_ir.ValId, w: masm_x64.Width, op: masm_x64.AluOp, dst: masm_x64.Gpr, base_v: wasm_ir.ValId, imm32: i32) {
    bloc := self.ValLoc(base_v)
    if bloc.kind == O2LocKind.Gpr && dst != bloc.gpr {
        if op == masm_x64.AluOp.Add {
            self.code.enc.Lea(w, dst, MemOff(bloc.gpr, imm32))
            self.StoreGpr(res, w, dst)
            return
        }
        if op == masm_x64.AluOp.Sub && imm32 != (-0x7FFF_FFFF - 1) {
            self.code.enc.Lea(w, dst, MemOff(bloc.gpr, -imm32))
            self.StoreGpr(res, w, dst)
            return
        }
    }
    self.LoadGprInto(dst, base_v, w)
    self.code.enc.AluRI(op, w, dst, imm32)
    self.StoreGpr(res, w, dst)
}

O2.EmitIntAluOp(mut self, res: wasm_ir.ValId, w: masm_x64.Width, op: masm_x64.AluOp, lhs: wasm_ir.ValId, rhs: wasm_ir.ValId, comm: bool) {
    dst := self.DstGprOr(res, RegScratch)
    // Immediate RHS fast path (plus commutative LHS immediate fallback)!
    if w == masm_x64.Width.W32 {
        if c := self.TryConstI32(rhs) {
            self.EmitIntAluImm(res, masm_x64.Width.W32, op, dst, lhs, Trunc[i32](c))
            return
        }
        if comm {
            if c := self.TryConstI32(lhs) {
                self.EmitIntAluImm(res, masm_x64.Width.W32, op, dst, rhs, Trunc[i32](c))
                return
            }
        }
    } else {
        if c := self.TryConstI64(rhs) {
            sc := Trunc[i64](c)
            if sc >= -0x8000_0000 && sc <= 0x7FFF_FFFF {
                self.EmitIntAluImm(res, masm_x64.Width.W64, op, dst, lhs, Trunc[i32](sc))
                return
            }
        }
        if comm {
            if c := self.TryConstI64(lhs) {
                sc := Trunc[i64](c)
                if sc >= -0x8000_0000 && sc <= 0x7FFF_FFFF {
                    self.EmitIntAluImm(res, masm_x64.Width.W64, op, dst, rhs, Trunc[i32](sc))
                    return
                }
            }
        }
    }
    lloc := self.ValLoc(lhs)
    rloc := self.ValLoc(rhs)
    // Non-destructive 3-address `add` via 1-cycle `lea dst, [lhs + rhs]` when `dst` is distinct from both GPR operands!
    if op == masm_x64.AluOp.Add && lloc.kind == O2LocKind.Gpr && rloc.kind == O2LocKind.Gpr &&
        dst != lloc.gpr && dst != rloc.gpr {
        self.code.enc.Lea(w, dst, MemIdx(lloc.gpr, rloc.gpr, masm_x64.Scale.S1, OffZero))
        self.StoreGpr(res, w, dst)
        return
    }
    // Alias-safe 2-address selection:
    if rloc.kind == O2LocKind.Gpr && rloc.gpr == dst && !(lloc.kind == O2LocKind.Gpr && lloc.gpr == dst) {
        if comm {
            self.EmitAluWithVal(op, w, dst, lhs)
            self.StoreGpr(res, w, dst)
            return
        }
        // Non-commutative (`sub`) with `dst == rhs`: save `rhs` in `RegScratch` first!
        self.code.enc.MovRR(w, RegScratch, rloc.gpr)
        self.LoadGprInto(dst, lhs, w)
        self.code.enc.AluRR(op, w, dst, RegScratch)
        self.StoreGpr(res, w, dst)
        return
    }
    self.LoadGprInto(dst, lhs, w)
    self.EmitAluWithVal(op, w, dst, rhs)
    self.StoreGpr(res, w, dst)
}

// Emits `dst = (~a) & b` using single-instruction 3-operand BMI1 `andn` on V3, or alias-safe `xor -1; and` on Baseline/V2.
O2.EmitIntAndnOp(mut self, res: wasm_ir.ValId, w: masm_x64.Width, a: wasm_ir.ValId, b: wasm_ir.ValId) {
    dst := self.DstGprOr(res, RegScratch)
    if a == b {
        self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, dst, dst)
        self.StoreGpr(res, w, dst)
        return
    }
    if self.opts.features.Has(cpu.Feature.Bmi1) {
        a_reg := self.ReadGpr(a, w, RegScratch)
        bloc := self.ValLoc(b)
        match bloc.kind {
            .Gpr { self.code.enc.AndnRRR(w, dst, a_reg, bloc.gpr) }
            .PinnedMem0Base { self.code.enc.AndnRRR(w, dst, a_reg, RegMem0Base) }
            .Spill8 { self.code.enc.AndnRRM(w, dst, a_reg, MemOff(RegFp, bloc.rbp_off)) }
            _ { self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, dst, dst) }
        }
        self.StoreGpr(res, w, dst)
        return
    }
    bloc := self.ValLoc(b)
    if bloc.kind == O2LocKind.Gpr && bloc.gpr == dst {
        self.LoadGprInto(RegScratch, a, w)
        self.code.enc.AluRI(masm_x64.AluOp.Xor, w, RegScratch, -1)
        self.code.enc.AluRR(masm_x64.AluOp.And, w, dst, RegScratch)
        self.StoreGpr(res, w, dst)
        return
    }
    self.LoadGprInto(dst, a, w)
    self.code.enc.AluRI(masm_x64.AluOp.Xor, w, dst, -1)
    self.EmitAluWithVal(masm_x64.AluOp.And, w, dst, b)
    self.StoreGpr(res, w, dst)
}

O2.EmitAluWithVal(mut self, op: masm_x64.AluOp, w: masm_x64.Width, dst: masm_x64.Gpr, v: wasm_ir.ValId) {
    loc := self.ValLoc(v)
    match loc.kind {
        .Gpr { self.code.enc.AluRR(op, w, dst, loc.gpr) }
        .PinnedMem0Base { self.code.enc.AluRR(op, w, dst, RegMem0Base) }
        .Spill8 { self.code.enc.AluRM(op, w, dst, MemOff(RegFp, loc.rbp_off)) }
        _ { self.code.enc.AluRI(op, w, dst, 0) }
    }
}

O2.EmitIntMulImm(mut self, res: wasm_ir.ValId, w: masm_x64.Width, dst: masm_x64.Gpr, base_v: wasm_ir.ValId, imm32: i32) {
    bloc := self.ValLoc(base_v)
    if bloc.kind == O2LocKind.Gpr {
        self.code.enc.ImulRRI(w, dst, bloc.gpr, imm32)
    } else if bloc.kind == O2LocKind.Spill8 {
        self.code.enc.ImulRMI(w, dst, MemOff(RegFp, bloc.rbp_off), imm32)
    } else {
        self.LoadGprInto(dst, base_v, w)
        self.code.enc.ImulRRI(w, dst, dst, imm32)
    }
    self.StoreGpr(res, w, dst)
}

O2.EmitIntMulOp(mut self, res: wasm_ir.ValId, w: masm_x64.Width, lhs: wasm_ir.ValId, rhs: wasm_ir.ValId) {
    dst := self.DstGprOr(res, RegScratch)
    if w == masm_x64.Width.W32 {
        if c := self.TryConstI32(rhs) {
            self.EmitIntMulImm(res, masm_x64.Width.W32, dst, lhs, Trunc[i32](c))
            return
        }
        if c := self.TryConstI32(lhs) {
            self.EmitIntMulImm(res, masm_x64.Width.W32, dst, rhs, Trunc[i32](c))
            return
        }
    } else {
        if c := self.TryConstI64(rhs) {
            sc := Trunc[i64](c)
            if sc >= -0x8000_0000 && sc <= 0x7FFF_FFFF {
                self.EmitIntMulImm(res, masm_x64.Width.W64, dst, lhs, Trunc[i32](sc))
                return
            }
        }
        if c := self.TryConstI64(lhs) {
            sc := Trunc[i64](c)
            if sc >= -0x8000_0000 && sc <= 0x7FFF_FFFF {
                self.EmitIntMulImm(res, masm_x64.Width.W64, dst, rhs, Trunc[i32](sc))
                return
            }
        }
    }
    lloc := self.ValLoc(lhs)
    rloc := self.ValLoc(rhs)
    if rloc.kind == O2LocKind.Gpr && rloc.gpr == dst && !(lloc.kind == O2LocKind.Gpr && lloc.gpr == dst) {
        if lloc.kind == O2LocKind.Gpr {
            self.code.enc.ImulRR(w, dst, lloc.gpr)
        } else if lloc.kind == O2LocKind.Spill8 {
            self.code.enc.ImulRM(w, dst, MemOff(RegFp, lloc.rbp_off))
        } else {
            self.code.enc.ImulRR(w, dst, RegMem0Base)
        }
        self.StoreGpr(res, w, dst)
        return
    }
    self.LoadGprInto(dst, lhs, w)
    if rloc.kind == O2LocKind.Gpr {
        self.code.enc.ImulRR(w, dst, rloc.gpr)
    } else if rloc.kind == O2LocKind.Spill8 {
        self.code.enc.ImulRM(w, dst, MemOff(RegFp, rloc.rbp_off))
    } else if rloc.kind == O2LocKind.PinnedMem0Base {
        self.code.enc.ImulRR(w, dst, RegMem0Base)
    }
    self.StoreGpr(res, w, dst)
}

O2.EmitIntDivRemOp(mut self, res: wasm_ir.ValId, w: masm_x64.Width, lhs: wasm_ir.ValId, rhs: wasm_ir.ValId, signed: bool, is_rem: bool) {
    // Regalloc reserves `Rax | Rdx` across Div/Rem! Move divisor -> `r11`, dividend -> `rax`.
    self.LoadGprInto(RegScratch, rhs, w)
    self.LoadGprInto(masm_x64.Gpr.Rax, lhs, w)

    self.code.enc.TestRR(w, RegScratch, RegScratch)
    self.code.enc.Jcc(masm_x64.Cond.E, self.UseTrap(TrapIntDivByZero))

    done := self.code.enc.NewLabel()
    if signed {
        not_neg1 := self.code.enc.NewLabel()
        self.code.enc.AluRI(masm_x64.AluOp.Cmp, w, RegScratch, -1)
        self.code.enc.Jcc(masm_x64.Cond.Ne, not_neg1)
        if is_rem {
            // Wasm spec: `rem_s(x, -1) == 0` for all `x` including `INT_MIN` (never traps!).
            self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, masm_x64.Gpr.Rdx, masm_x64.Gpr.Rdx)
            self.code.enc.Jmp(done)
        } else {
            if w == masm_x64.Width.W32 {
                self.code.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rax, -0x7FFF_FFFF - 1)
            } else {
                self.code.enc.MovImm64(masm_x64.Gpr.Rdx, Trunc[i64](F64SignBit))
                self.code.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Gpr.Rdx)
            }
            self.code.enc.Jcc(masm_x64.Cond.E, self.UseTrap(TrapIntOverflow))
        }
        self.code.enc.Bind(not_neg1)
        if w == masm_x64.Width.W32 {
            self.code.enc.Cdq()
        } else {
            self.code.enc.Cqo()
        }
        self.code.enc.UnaryR(masm_x64.UnOp.Idiv, w, RegScratch)
    } else {
        self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, masm_x64.Gpr.Rdx, masm_x64.Gpr.Rdx)
        self.code.enc.UnaryR(masm_x64.UnOp.Div, w, RegScratch)
    }
    self.code.enc.Bind(done)
    self.StoreGpr(res, w, if is_rem { masm_x64.Gpr.Rdx } else { masm_x64.Gpr.Rax })
}

O2.EmitIntShiftOp(mut self, res: wasm_ir.ValId, w: masm_x64.Width, op: masm_x64.ShiftOp, lhs: wasm_ir.ValId, rhs: wasm_ir.ValId) {
    mask: u8 = if w == masm_x64.Width.W32 { 31 } else { 63 }
    dst := self.DstGprOr(res, RegScratch)

    // 1. Constant count fast path (including non-destructive BMI2 `rorx`!).
    var const_cnt: ?u8 = none
    if w == masm_x64.Width.W32 {
        if c := self.TryConstI32(rhs) {
            const_cnt = some(Trunc[u8](c) & mask)
        }
    } else {
        if c := self.TryConstI64(rhs) {
            const_cnt = some(Trunc[u8](c) & mask)
        }
    }
    if cnt := const_cnt {
        if cnt == 0 {
            self.LoadGprInto(dst, lhs, w)
            self.StoreGpr(res, w, dst)
            return
        }
        if self.opts.features.Has(cpu.Feature.Bmi2) && (op == masm_x64.ShiftOp.Ror || op == masm_x64.ShiftOp.Rol) {
            ror_cnt := if op == masm_x64.ShiftOp.Ror { cnt } else { ((mask + 1) - cnt) & mask }
            lloc := self.ValLoc(lhs)
            if lloc.kind == O2LocKind.Gpr {
                self.code.enc.RorxRRI(w, dst, lloc.gpr, ror_cnt)
            } else if lloc.kind == O2LocKind.Spill8 {
                self.code.enc.RorxRMI(w, dst, MemOff(RegFp, lloc.rbp_off), ror_cnt)
            } else {
                self.LoadGprInto(dst, lhs, w)
                self.code.enc.RorxRRI(w, dst, dst, ror_cnt)
            }
            self.StoreGpr(res, w, dst)
            return
        }
        self.LoadGprInto(dst, lhs, w)
        self.code.enc.ShiftRI(op, w, dst, cnt)
        self.StoreGpr(res, w, dst)
        return
    }

    // 2. BMI2 non-destructive variable shift (`shlx`/`sarx`/`shrx` — zero `rcx` constraint!).
    if self.opts.features.Has(cpu.Feature.Bmi2) &&
        (op == masm_x64.ShiftOp.Shl || op == masm_x64.ShiftOp.Shr || op == masm_x64.ShiftOp.Sar) {
        sx := match op {
            .Shl { masm_x64.ShiftX.Shlx }
            .Sar { masm_x64.ShiftX.Sarx }
            _ { masm_x64.ShiftX.Shrx }
        }
        cnt_r := self.ReadGpr(rhs, w, RegScratch)
        lloc := self.ValLoc(lhs)
        if lloc.kind == O2LocKind.Gpr {
            self.code.enc.ShiftXRRR(sx, w, dst, lloc.gpr, cnt_r)
        } else if lloc.kind == O2LocKind.Spill8 {
            self.code.enc.ShiftXRMR(sx, w, dst, MemOff(RegFp, lloc.rbp_off), cnt_r)
        } else {
            self.code.enc.ShiftXRRR(sx, w, dst, RegMem0Base, cnt_r)
        }
        self.StoreGpr(res, w, dst)
        return
    }

    // 3. Legacy `cl` variable shift/rotate (`rcx` is guaranteed non-clobbering by regalloc!).
    rloc := self.ValLoc(rhs)
    dloc := self.ValLoc(res)
    if dloc.kind == O2LocKind.Gpr && dloc.gpr != masm_x64.Gpr.Rcx &&
        !(rloc.kind == O2LocKind.Gpr && rloc.gpr == dloc.gpr) {
        self.LoadGprInto(dloc.gpr, lhs, w)
        self.LoadGprInto(masm_x64.Gpr.Rcx, rhs, w)
        self.code.enc.ShiftRCl(op, w, dloc.gpr)
        return
    }
    self.LoadGprInto(RegScratch, lhs, w)
    self.LoadGprInto(masm_x64.Gpr.Rcx, rhs, w)
    self.code.enc.ShiftRCl(op, w, RegScratch)
    self.StoreGpr(res, w, RegScratch)
}

O2.EmitIntEqzOp(mut self, res: wasm_ir.ValId, w: masm_x64.Width, v: wasm_ir.ValId) {
    src := self.ReadGpr(v, w, RegScratch)
    dst := self.DstGprOr(res, RegScratch)
    self.code.enc.TestRR(w, src, src)
    self.code.enc.SetccR(masm_x64.Cond.E, dst)
    self.code.enc.MovzxRR(masm_x64.Width.W32, dst, masm_x64.Width.W8, dst)
    self.StoreGpr(res, masm_x64.Width.W32, dst)
}

O2.EmitIntCmpOp(mut self, res: wasm_ir.ValId, w: masm_x64.Width, cc: masm_x64.Cond, lhs: wasm_ir.ValId, rhs: wasm_ir.ValId) {
    self.EmitIntCmpFlags(w, lhs, rhs)
    dst := self.DstGprOr(res, RegScratch)
    self.code.enc.SetccR(cc, dst)
    self.code.enc.MovzxRR(masm_x64.Width.W32, dst, masm_x64.Width.W8, dst)
    self.StoreGpr(res, masm_x64.Width.W32, dst)
}

O2.EmitIntClzOp(mut self, res: wasm_ir.ValId, w: masm_x64.Width, v: wasm_ir.ValId) {
    src := self.ReadGpr(v, w, RegScratch)
    dst := self.DstGprOr(res, RegScratch)
    if self.opts.features.Has(cpu.Feature.Lzcnt) {
        if dst != src {
            self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, dst, dst)
        }
        self.code.enc.BitCountRR(masm_x64.BitCount.Lzcnt, w, dst, src)
    } else {
        is_zero := self.code.enc.NewLabel()
        done := self.code.enc.NewLabel()
        self.code.enc.TestRR(w, src, src)
        self.code.enc.Jcc(masm_x64.Cond.E, is_zero)
        self.code.enc.ScanRR(masm_x64.ScanOp.Bsr, w, dst, src)
        xor_m: i32 = if w == masm_x64.Width.W32 { 31 } else { 63 }
        self.code.enc.AluRI(masm_x64.AluOp.Xor, w, dst, xor_m)
        self.code.enc.Jmp(done)
        self.code.enc.Bind(is_zero)
        zv: i32 = if w == masm_x64.Width.W32 { 32 } else { 64 }
        self.code.enc.MovRI(masm_x64.Width.W32, dst, zv)
        self.code.enc.Bind(done)
    }
    self.StoreGpr(res, w, dst)
}

O2.EmitIntCtzOp(mut self, res: wasm_ir.ValId, w: masm_x64.Width, v: wasm_ir.ValId) {
    src := self.ReadGpr(v, w, RegScratch)
    dst := self.DstGprOr(res, RegScratch)
    if self.opts.features.Has(cpu.Feature.Bmi1) {
        if dst != src {
            self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, dst, dst)
        }
        self.code.enc.BitCountRR(masm_x64.BitCount.Tzcnt, w, dst, src)
    } else {
        is_zero := self.code.enc.NewLabel()
        done := self.code.enc.NewLabel()
        self.code.enc.TestRR(w, src, src)
        self.code.enc.Jcc(masm_x64.Cond.E, is_zero)
        self.code.enc.ScanRR(masm_x64.ScanOp.Bsf, w, dst, src)
        self.code.enc.Jmp(done)
        self.code.enc.Bind(is_zero)
        zv: i32 = if w == masm_x64.Width.W32 { 32 } else { 64 }
        self.code.enc.MovRI(masm_x64.Width.W32, dst, zv)
        self.code.enc.Bind(done)
    }
    self.StoreGpr(res, w, dst)
}

O2.EmitIntPopcntOp(mut self, res: wasm_ir.ValId, w: masm_x64.Width, v: wasm_ir.ValId) {
    if self.opts.features.Has(cpu.Feature.Popcnt) {
        src := self.ReadGpr(v, w, RegScratch)
        dst := self.DstGprOr(res, RegScratch)
        if dst != src {
            self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, dst, dst)
        }
        self.code.enc.BitCountRR(masm_x64.BitCount.Popcnt, w, dst, src)
        self.StoreGpr(res, w, dst)
        return
    }
    // Baseline x86-64 branchless SWAR popcnt using zero extra allocatable GPRs (reads 64-bit masks from RIP pool!).
    // If `res` is spilled (`dst == RegScratch`), compute into `Rax` saved/restored in `OffO2ScratchE`!
    dloc := self.ValLoc(res)
    saved_rax := dloc.kind != O2LocKind.Gpr
    x := if saved_rax { masm_x64.Gpr.Rax } else { dloc.gpr }
    if saved_rax {
        self.code.enc.MovMR(masm_x64.Width.W64, MemOff(RegFp, OffO2ScratchE), masm_x64.Gpr.Rax)
    }
    self.LoadGprInto(x, v, w)
    if w == masm_x64.Width.W32 {
        self.code.enc.MovRR(masm_x64.Width.W32, RegScratch, x)
        self.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W32, RegScratch, 1)
        self.code.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, RegScratch, 0x5555_5555)
        self.code.enc.AluRR(masm_x64.AluOp.Sub, masm_x64.Width.W32, x, RegScratch)

        self.code.enc.MovRR(masm_x64.Width.W32, RegScratch, x)
        self.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W32, RegScratch, 2)
        self.code.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, RegScratch, 0x3333_3333)
        self.code.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, x, 0x3333_3333)
        self.code.enc.AluRR(masm_x64.AluOp.Add, masm_x64.Width.W32, x, RegScratch)

        self.code.enc.MovRR(masm_x64.Width.W32, RegScratch, x)
        self.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W32, RegScratch, 4)
        self.code.enc.AluRR(masm_x64.AluOp.Add, masm_x64.Width.W32, x, RegScratch)
        self.code.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, x, 0x0F0F_0F0F)
        self.code.enc.ImulRRI(masm_x64.Width.W32, x, x, 0x0101_0101)
        self.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W32, x, 24)
    } else {
        m55 := self.code.enc.Const64(0x5555_5555_5555_5555)
        m33 := self.code.enc.Const64(0x3333_3333_3333_3333)
        m0f := self.code.enc.Const64(0x0F0F_0F0F_0F0F_0F0F)
        m01 := self.code.enc.Const64(0x0101_0101_0101_0101)

        self.code.enc.MovRR(masm_x64.Width.W64, RegScratch, x)
        self.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, RegScratch, 1)
        self.code.enc.AluRM(masm_x64.AluOp.And, masm_x64.Width.W64, RegScratch, masm_x64.Mem.Rip(m55))
        self.code.enc.AluRR(masm_x64.AluOp.Sub, masm_x64.Width.W64, x, RegScratch)

        self.code.enc.MovRR(masm_x64.Width.W64, RegScratch, x)
        self.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, RegScratch, 2)
        self.code.enc.AluRM(masm_x64.AluOp.And, masm_x64.Width.W64, RegScratch, masm_x64.Mem.Rip(m33))
        self.code.enc.AluRM(masm_x64.AluOp.And, masm_x64.Width.W64, x, masm_x64.Mem.Rip(m33))
        self.code.enc.AluRR(masm_x64.AluOp.Add, masm_x64.Width.W64, x, RegScratch)

        self.code.enc.MovRR(masm_x64.Width.W64, RegScratch, x)
        self.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, RegScratch, 4)
        self.code.enc.AluRR(masm_x64.AluOp.Add, masm_x64.Width.W64, x, RegScratch)
        self.code.enc.AluRM(masm_x64.AluOp.And, masm_x64.Width.W64, x, masm_x64.Mem.Rip(m0f))
        self.code.enc.ImulRM(masm_x64.Width.W64, x, masm_x64.Mem.Rip(m01))
        self.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, x, 56)
    }
    self.StoreGpr(res, w, x)
    if saved_rax {
        self.code.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rax, MemOff(RegFp, OffO2ScratchE))
    }
}
