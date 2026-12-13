// Why: implements x86-64 macro expansion for complex JavaScript Float64 operations that
// require NaN/-0.0 semantics, exact ToInt32 bit extraction, or runtime leaf helpers.
// What: PipeEmitFloatMacro, PipeEmitFloatToInt32, PipeEmitFloatRounding, and SSE/VEX
// scalar emission helpers.
// How: dispatches Mod/Pow to cluster leaf calls, handles ECMA-262 min/max/round/-0.0
// edge cases in registers, and provides baseline SSE2 Floor/Ceil/Trunc/Round sequences.

import helios_ir
import layout
import masm_x64
import oct_platform.cpu

PipeSseOrVexUcomisd(e: mut masm_x64.Enc, a: masm_x64.Xmm, b: masm_x64.Xmm) {
    if e.Features().Has(cpu.Feature.Avx2) {
        e.VexUnRR(masm_x64.VecUn.Ucomisd, masm_x64.VecLen.L128, a, b)
    } else {
        e.SseUnRR(masm_x64.VecUn.Ucomisd, a, b)
    }
}

PipeSseOrVexScalarBin(e: mut masm_x64.Enc, op: masm_x64.VecOp, dst: masm_x64.Xmm, a: masm_x64.Xmm, b: masm_x64.Xmm) {
    if e.Features().Has(cpu.Feature.Avx2) {
        e.VexRRR(op, masm_x64.VecLen.L128, dst, a, b)
    } else {
        if dst != a {
            e.SseMov(masm_x64.VecMove.Movaps, dst, a)
        }
        e.SseRR(op, dst, b)
    }
}

PipeEmitFloatMacro(ctx: mut PipeEmitCtx, ii: u32): layout.CompileError!void {
    ins := ctx.f.InstAt(ii)
    op := Cast[helios_ir.Op](Trunc[u16](ins.imm))
    f := ctx.f
    al := ctx.al
    v3 := ctx.opts.features.Has(cpu.Feature.Avx2)
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    r11 := masm_x64.Gpr.R11
    x15 := masm_x64.Xmm.X15
    l128 := masm_x64.VecLen.L128

    if op == helios_ir.Op.Float64Mod || op == helios_ir.Op.Float64Pow {
        // Pure non-collecting leaf helper `fn(a_bits: u64, b_bits: u64): u64`.
        a_loc := al.OperandLoc(f, ii, 0)
        b_loc := al.OperandLoc(f, ii, 1)
        d_loc := al.OperandLoc(f, ii, 2)
        try PipeLoadXmm(mut ctx.code.enc, f, x15, a_loc)
        if v3 {
            ctx.code.enc.VexStore(masm_x64.VecMove.Movsd, l128, PipeRspMem(PipeAuxTmp0Off), x15)
        } else {
            ctx.code.enc.SseStore(masm_x64.VecMove.Movsd, PipeRspMem(PipeAuxTmp0Off), x15)
        }
        try PipeLoadXmm(mut ctx.code.enc, f, x15, b_loc)
        if v3 {
            ctx.code.enc.VexStore(masm_x64.VecMove.Movsd, l128, PipeRspMem(PipeAuxTmp1Off), x15)
        } else {
            ctx.code.enc.SseStore(masm_x64.VecMove.Movsd, PipeRspMem(PipeAuxTmp1Off), x15)
        }
        cid := if op == helios_ir.Op.Float64Mod { HeliosClusterF64Mod } else { HeliosClusterF64Pow }
        PipeEmitLeafCallFromTmps(ctx, cid, 2)
        if v3 {
            ctx.code.enc.VmovdXR(w64, x15, r11)
        } else {
            ctx.code.enc.MovdXR(w64, x15, r11)
        }
        try PipeStoreXmm(mut ctx.code.enc, d_loc, x15)
        return
    }
    e := mut ctx.code.enc
    match op {
        .Float64Min | .Float64Max {
            // Exact JS Math.min / Math.max (ECMA-262 21.3.2.25/24): NaN wins, -0 < +0.
            a_loc := al.OperandLoc(f, ii, 0)
            b_loc := al.OperandLoc(f, ii, 1)
            d_loc := al.OperandLoc(f, ii, 2)
            is_min := op == helios_ir.Op.Float64Min
            // Store b in Tmp0, load a in x15.
            try PipeLoadXmm(e, f, x15, b_loc)
            if v3 {
                e.VexStore(masm_x64.VecMove.Movsd, l128, PipeRspMem(PipeAuxTmp0Off), x15)
            } else {
                e.SseStore(masm_x64.VecMove.Movsd, PipeRspMem(PipeAuxTmp0Off), x15)
            }
            try PipeLoadXmm(e, f, x15, a_loc)
            ret_nan := e.NewLabel()
            check_eq := e.NewLabel()
            ret_b := e.NewLabel()
            done := e.NewLabel()
            if v3 {
                e.VexUnRM(masm_x64.VecUn.Ucomisd, l128, x15, PipeRspMem(PipeAuxTmp0Off))
            } else {
                e.SseUnRM(masm_x64.VecUn.Ucomisd, x15, PipeRspMem(PipeAuxTmp0Off))
            }
            e.JccRelax(masm_x64.Cond.P, ret_nan)
            e.JccRelax(masm_x64.Cond.E, check_eq)
            e.JccRelax(if is_min { masm_x64.Cond.B } else { masm_x64.Cond.A }, done)
            e.Bind(ret_b)
            if v3 {
                e.VexLoad(masm_x64.VecMove.Movsd, l128, x15, PipeRspMem(PipeAuxTmp0Off))
            } else {
                e.SseLoad(masm_x64.VecMove.Movsd, x15, PipeRspMem(PipeAuxTmp0Off))
            }
            e.JmpRelax(done)
            e.Bind(check_eq)
            // Equal: distinguish -0.0 and +0.0 (OR picks -0 for min, AND picks +0 for max) via 64-bit GPR ops (avoids 16B alignment fault).
            if v3 {
                e.VmovdRX(w64, r11, x15)
            } else {
                e.MovdRX(w64, r11, x15)
            }
            e.AluRM(if is_min { masm_x64.AluOp.Or } else { masm_x64.AluOp.And }, w64, r11, PipeRspMem(PipeAuxTmp0Off))
            if v3 {
                e.VmovdXR(w64, x15, r11)
            } else {
                e.MovdXR(w64, x15, r11)
            }
            e.JmpRelax(done)
            e.Bind(ret_nan)
            k_nan := e.Const64(0x7FF8_0000_0000_0000)
            if v3 {
                e.VexLoad(masm_x64.VecMove.Movsd, l128, x15, masm_x64.Mem.Rip(k_nan))
            } else {
                e.SseLoad(masm_x64.VecMove.Movsd, x15, masm_x64.Mem.Rip(k_nan))
            }
            e.Bind(done)
            try PipeStoreXmm(e, d_loc, x15)
        }
        .Float64Fround {
            a_loc := al.OperandLoc(f, ii, 0)
            d_loc := al.OperandLoc(f, ii, 1)
            try PipeLoadXmm(e, f, x15, a_loc)
            PipeSseOrVexScalarBin(e, masm_x64.VecOp.Cvtsd2ss, x15, x15, x15)
            PipeSseOrVexScalarBin(e, masm_x64.VecOp.Cvtss2sd, x15, x15, x15)
            try PipeStoreXmm(e, d_loc, x15)
        }
        .Float64Eq | .Float64Ne | .Float64Lt | .Float64Le {
            a_loc := al.OperandLoc(f, ii, 0)
            b_loc := al.OperandLoc(f, ii, 1)
            d_loc := al.OperandLoc(f, ii, 2)
            try PipeLoadXmm(e, f, x15, b_loc)
            if v3 {
                e.VexStore(masm_x64.VecMove.Movsd, l128, PipeRspMem(PipeAuxTmp0Off), x15)
            } else {
                e.SseStore(masm_x64.VecMove.Movsd, PipeRspMem(PipeAuxTmp0Off), x15)
            }
            try PipeLoadXmm(e, f, x15, a_loc)
            if v3 {
                e.VexUnRM(masm_x64.VecUn.Ucomisd, l128, x15, PipeRspMem(PipeAuxTmp0Off))
            } else {
                e.SseUnRM(masm_x64.VecUn.Ucomisd, x15, PipeRspMem(PipeAuxTmp0Off))
            }
            match op {
                .Float64Eq {
                    // `a == b` iff ZF=1 && PF=0 (`MovRI` preserves EFLAGS!).
                    e.MovRI(w32, r11, 0)
                    done := e.NewLabel()
                    e.JccRelax(masm_x64.Cond.P, done)
                    e.SetccR(masm_x64.Cond.E, r11)
                    e.Bind(done)
                }
                .Float64Ne {
                    // `!(a == b)` iff ZF=0 || PF=1.
                    e.MovRI(w32, r11, 1)
                    done := e.NewLabel()
                    e.JccRelax(masm_x64.Cond.P, done)
                    e.SetccR(masm_x64.Cond.Ne, r11)
                    e.Bind(done)
                }
                .Float64Lt {
                    // `a < b` iff CF=1 && PF=0 (`MovRI` preserves EFLAGS!).
                    e.MovRI(w32, r11, 0)
                    done := e.NewLabel()
                    e.JccRelax(masm_x64.Cond.P, done)
                    e.SetccR(masm_x64.Cond.B, r11)
                    e.Bind(done)
                }
                _ {
                    // `a <= b` iff (CF=1 || ZF=1) && PF=0 (`MovRI` preserves EFLAGS!).
                    e.MovRI(w32, r11, 0)
                    done := e.NewLabel()
                    e.JccRelax(masm_x64.Cond.P, done)
                    e.SetccR(masm_x64.Cond.Be, r11)
                    e.Bind(done)
                }
            }
            try PipeStoreGpr(e, d_loc, r11, w32)
        }
        .Float64IsNaN {
            a_loc := al.OperandLoc(f, ii, 0)
            d_loc := al.OperandLoc(f, ii, 1)
            try PipeLoadXmm(e, f, x15, a_loc)
            PipeSseOrVexUcomisd(e, x15, x15)
            e.SetccR(masm_x64.Cond.P, r11)
            e.MovzxRR(w32, r11, masm_x64.Width.W8, r11)
            try PipeStoreGpr(e, d_loc, r11, w32)
        }
        .Float64IsInt32 {
            // 1 iff x is integer in [-2^31, 2^31-1] and not -0.0.
            a_loc := al.OperandLoc(f, ii, 0)
            d_loc := al.OperandLoc(f, ii, 1)
            ret_zero := e.NewLabel()
            done := e.NewLabel()
            try PipeLoadXmm(e, f, x15, a_loc)
            if v3 {
                e.VmovdRX(w64, r11, x15)
                e.VexStore(masm_x64.VecMove.Movsd, l128, PipeRspMem(PipeAuxTmp0Off), x15)
            } else {
                e.MovdRX(w64, r11, x15)
                e.SseStore(masm_x64.VecMove.Movsd, PipeRspMem(PipeAuxTmp0Off), x15)
            }
            // Reject -0.0 (`0x8000_0000_0000_0000`).
            k_mzero := e.Const64(0x8000_0000_0000_0000)
            e.AluRM(masm_x64.AluOp.Cmp, w64, r11, masm_x64.Mem.Rip(k_mzero))
            e.JccRelax(masm_x64.Cond.E, ret_zero)
            if v3 {
                e.Vcvttsd2siRX(w32, r11, x15)
                e.Vcvtsi2sdXR(w32, x15, x15, r11)
                e.VexUnRM(masm_x64.VecUn.Ucomisd, l128, x15, PipeRspMem(PipeAuxTmp0Off))
            } else {
                e.Cvttsd2siRX(w32, r11, x15)
                e.Cvtsi2sdXR(w32, x15, r11)
                e.SseUnRM(masm_x64.VecUn.Ucomisd, x15, PipeRspMem(PipeAuxTmp0Off))
            }
            e.JccRelax(masm_x64.Cond.P, ret_zero)
            e.JccRelax(masm_x64.Cond.Ne, ret_zero)
            e.MovRI(w32, r11, 1)
            e.JmpRelax(done)
            e.Bind(ret_zero)
            e.AluRR(masm_x64.AluOp.Xor, w32, r11, r11)
            e.Bind(done)
            try PipeStoreGpr(e, d_loc, r11, w32)
        }
        .TruncateFloat64ToInt32 {
            // Exact ECMA-262 7.1.6 `ToInt32(x)`: fast `cvttsd2si` when in (-2^31, 2^31); exact bit-extract fallback.
            try PipeEmitFloatToInt32(e, f, al, ii, v3)
        }
        .Float64Round | .Float64Floor | .Float64Ceil | .Float64Trunc {
            try PipeEmitFloatRounding(e, f, al, ii, op, ctx.opts.features)
        }
        .Float64Neg | .Float64Abs {
            a_loc := al.OperandLoc(f, ii, 0)
            d_loc := al.OperandLoc(f, ii, 1)
            try PipeLoadXmm(e, f, x15, a_loc)
            mask: u64 = if op == helios_ir.Op.Float64Neg { 0x8000_0000_0000_0000 } else { 0x7FFF_FFFF_FFFF_FFFF }
            k := e.Const128(mask, 0)
            vop := if op == helios_ir.Op.Float64Neg { masm_x64.VecOp.Xorpd } else { masm_x64.VecOp.Andpd }
            if v3 {
                e.VexRRM(vop, l128, x15, x15, masm_x64.Mem.Rip(k))
            } else {
                e.SseRM(vop, x15, masm_x64.Mem.Rip(k))
            }
            try PipeStoreXmm(e, d_loc, x15)
        }
        .Float64Add | .Float64Sub | .Float64Mul | .Float64Div {
            a_loc := al.OperandLoc(f, ii, 0)
            b_loc := al.OperandLoc(f, ii, 1)
            d_loc := al.OperandLoc(f, ii, 2)
            vop := match op {
                .Float64Add { masm_x64.VecOp.Addsd }
                .Float64Sub { masm_x64.VecOp.Subsd }
                .Float64Mul { masm_x64.VecOp.Mulsd }
                _ { masm_x64.VecOp.Divsd }
            }
            try PipeLoadXmm(e, f, x15, b_loc)
            if v3 {
                e.VexStore(masm_x64.VecMove.Movsd, l128, PipeRspMem(PipeAuxTmp0Off), x15)
            } else {
                e.SseStore(masm_x64.VecMove.Movsd, PipeRspMem(PipeAuxTmp0Off), x15)
            }
            try PipeLoadXmm(e, f, x15, a_loc)
            if v3 {
                e.VexRRM(vop, l128, x15, x15, PipeRspMem(PipeAuxTmp0Off))
            } else {
                e.SseRM(vop, x15, PipeRspMem(PipeAuxTmp0Off))
            }
            try PipeStoreXmm(e, d_loc, x15)
        }
        _ { fail layout.CompileError.Internal() }
    }
}

// Exact ECMA-262 7.1.6 `ToInt32`: fast `cvttsd2si` path, exact IEEE-754 mantissa shift slow path (zero helper needed).
PipeEmitFloatToInt32(e: mut masm_x64.Enc, f: &helios_ir.MachFunc, al: &helios_ir.MachAlloc, ii: u32, v3: bool): layout.CompileError!void {
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    r11 := masm_x64.Gpr.R11
    x15 := masm_x64.Xmm.X15
    rcx := masm_x64.Gpr.Rcx
    rax := masm_x64.Gpr.Rax
    a_loc := al.OperandLoc(f, ii, 0)
    d_loc := al.OperandLoc(f, ii, 1)

    // Truncation modulo 2^32 only needs the low half of the result.
    // CVTTSD2SI returns INT64_MIN on invalid input. Subtracting one
    // overflows only for that sentinel. The real -2^63 is also handled
    // by the fallback. CMP keeps the converted value intact.
    try PipeLoadXmm(e, f, x15, a_loc)
    if v3 {
        e.Vcvttsd2siRX(w64, r11, x15)
    } else {
        e.Cvttsd2siRX(w64, r11, x15)
    }
    done := e.NewLabel()
    e.AluRI(masm_x64.AluOp.Cmp, w64, r11, 1)
    e.JccRelax(masm_x64.Cond.No, done)

    // Slow path: IEEE-754 double bits -> exact integer mod 2^32 (0 for NaN/Inf or exp >= 1023 + 84 or exp < 1023).
    e.MovMR(w64, PipeRspMem(PipeAuxTmp0Off), rax)
    e.MovMR(w64, PipeRspMem(PipeAuxTmp1Off), rcx)
    if v3 {
        e.VmovdRX(w64, rax, x15)
    } else {
        e.MovdRX(w64, rax, x15)
    }
    ret_zero := e.NewLabel()
    shift_right := e.NewLabel()
    apply_sign := e.NewLabel()
    e.MovRR(w64, rcx, rax)
    e.ShiftRI(masm_x64.ShiftOp.Shr, w64, rcx, 52)
    e.AluRI(masm_x64.AluOp.And, w32, rcx, 0x7FF)
    e.AluRI(masm_x64.AluOp.Sub, w32, rcx, 1023)
    e.AluRI(masm_x64.AluOp.Cmp, w32, rcx, 0)
    e.JccRelax(masm_x64.Cond.L, ret_zero)
    e.AluRI(masm_x64.AluOp.Cmp, w32, rcx, 84)
    e.JccRelax(masm_x64.Cond.Ge, ret_zero)
    // mant = (bits & 0x000F_FFFF_FFFF_FFFF) | 0x0010_0000_0000_0000 in r11.
    e.MovImm64(r11, 0x000F_FFFF_FFFF_FFFF)
    e.AluRR(masm_x64.AluOp.And, w64, r11, rax)
    k_imp := e.Const64(0x0010_0000_0000_0000)
    e.AluRM(masm_x64.AluOp.Or, w64, r11, masm_x64.Mem.Rip(k_imp))
    // If exp <= 52: r11 >>= (52 - exp); else r11 <<= (exp - 52).
    e.AluRI(masm_x64.AluOp.Sub, w32, rcx, 52)
    e.JccRelax(masm_x64.Cond.L, shift_right)
    e.ShiftRCl(masm_x64.ShiftOp.Shl, w64, r11)
    e.JmpRelax(apply_sign)
    e.Bind(shift_right)
    e.UnaryR(masm_x64.UnOp.Neg, w32, rcx)
    e.ShiftRCl(masm_x64.ShiftOp.Shr, w64, r11)
    e.Bind(apply_sign)
    e.TestRR(w64, rax, rax)
    no_neg := e.NewLabel()
    e.JccRelax(masm_x64.Cond.Ns, no_neg)
    e.UnaryR(masm_x64.UnOp.Neg, w32, r11)
    e.Bind(no_neg)
    e.MovRR(w32, r11, r11)
    restore_done := e.NewLabel()
    e.JmpRelax(restore_done)
    e.Bind(ret_zero)
    e.AluRR(masm_x64.AluOp.Xor, w32, r11, r11)
    e.Bind(restore_done)
    e.MovRM(w64, rax, PipeRspMem(PipeAuxTmp0Off))
    e.MovRM(w64, rcx, PipeRspMem(PipeAuxTmp1Off))
    e.Bind(done)
    try PipeStoreGpr(e, d_loc, r11, w32)
}

// Inline exact `Math.round` (and baseline SSE2 `Math.floor`/`Math.ceil`/`Math.trunc` when SSE4.1 is absent).
PipeEmitFloatRounding(e: mut masm_x64.Enc, f: &helios_ir.MachFunc, al: &helios_ir.MachAlloc, ii: u32, op: helios_ir.Op, set: cpu.FeatureSet): layout.CompileError!void {
    v3 := set.Has(cpu.Feature.Avx2)
    sse41 := set.Has(cpu.Feature.Sse41)
    w64 := masm_x64.Width.W64
    r11 := masm_x64.Gpr.R11
    x15 := masm_x64.Xmm.X15
    l128 := masm_x64.VecLen.L128
    a_loc := al.OperandLoc(f, ii, 0)
    d_loc := al.OperandLoc(f, ii, 1)
    try PipeLoadXmm(e, f, x15, a_loc)

    // Save original input in Tmp0; if |x| >= 2^52 or NaN/Inf/0, return x unchanged!
    if v3 {
        e.VexStore(masm_x64.VecMove.Movsd, l128, PipeRspMem(PipeAuxTmp0Off), x15)
        e.VmovdRX(w64, r11, x15)
    } else {
        e.SseStore(masm_x64.VecMove.Movsd, PipeRspMem(PipeAuxTmp0Off), x15)
        e.MovdRX(w64, r11, x15)
    }
    done := e.NewLabel()
    // Mask off sign bit: if (bits & 0x7FFF...) == 0 or >= 0x4330_0000_0000_0000 (2^52), return unchanged.
    k_abs := e.Const64(0x7FFF_FFFF_FFFF_FFFF)
    e.AluRM(masm_x64.AluOp.And, w64, r11, masm_x64.Mem.Rip(k_abs))
    e.TestRR(w64, r11, r11)
    e.JccRelax(masm_x64.Cond.E, done)
    k_2_52 := e.Const64(0x4330_0000_0000_0000)
    e.AluRM(masm_x64.AluOp.Cmp, w64, r11, masm_x64.Mem.Rip(k_2_52))
    e.JccRelax(masm_x64.Cond.Ae, done)

    if op == helios_ir.Op.Float64Round && sse41 {
        // ECMA-262 21.3.2.28: `floor(x + 0.5)` with `-0.0` preserved when `x < 0` and result is 0!
        // Note: `x` in `[-0.5, -0.0)` gives `x + 0.5 >= 0` -> floor = `+0.0`, so copy sign bit when result == 0!
        // Also watch IEEE rounding edge `0.49999999999999994` (`0x3FDFFFFFFFFFFFFF`): `x + 0.5` rounds to `1.0`!
        // Exact formula: `f = floor(x); if (x - f >= 0.5) f += 1.0; if (f == 0 && x < 0) f = -0.0` -> zero precision bug!
        if v3 {
            e.Vroundsd(masm_x64.RoundMode.Floor, x15, x15, x15)
            e.VexStore(masm_x64.VecMove.Movsd, l128, PipeRspMem(PipeAuxTmp1Off), x15)
            e.VexLoad(masm_x64.VecMove.Movsd, l128, x15, PipeRspMem(PipeAuxTmp0Off))
            e.VexRRM(masm_x64.VecOp.Subsd, l128, x15, x15, PipeRspMem(PipeAuxTmp1Off))
        } else {
            e.Roundsd(masm_x64.RoundMode.Floor, x15, x15)
            e.SseStore(masm_x64.VecMove.Movsd, PipeRspMem(PipeAuxTmp1Off), x15)
            e.SseLoad(masm_x64.VecMove.Movsd, x15, PipeRspMem(PipeAuxTmp0Off))
            e.SseRM(masm_x64.VecOp.Subsd, x15, PipeRspMem(PipeAuxTmp1Off))
        }
        k_half := e.Const64(0x3FE0_0000_0000_0000)
        k_one := e.Const64(0x3FF0_0000_0000_0000)
        if v3 {
            e.VexUnRM(masm_x64.VecUn.Ucomisd, l128, x15, masm_x64.Mem.Rip(k_half))
            e.VexLoad(masm_x64.VecMove.Movsd, l128, x15, PipeRspMem(PipeAuxTmp1Off))
        } else {
            e.SseUnRM(masm_x64.VecUn.Ucomisd, x15, masm_x64.Mem.Rip(k_half))
            e.SseLoad(masm_x64.VecMove.Movsd, x15, PipeRspMem(PipeAuxTmp1Off))
        }
        no_inc := e.NewLabel()
        e.JccRelax(masm_x64.Cond.B, no_inc)
        if v3 {
            e.VexRRM(masm_x64.VecOp.Addsd, l128, x15, x15, masm_x64.Mem.Rip(k_one))
        } else {
            e.SseRM(masm_x64.VecOp.Addsd, x15, masm_x64.Mem.Rip(k_one))
        }
        e.Bind(no_inc)
        // Preserve -0.0 if result is 0 and original x had sign bit set.
        if v3 {
            e.VmovdRX(w64, r11, x15)
        } else {
            e.MovdRX(w64, r11, x15)
        }
        e.TestRR(w64, r11, r11)
        e.JccRelax(masm_x64.Cond.Ne, done)
        e.MovRM(w64, r11, PipeRspMem(PipeAuxTmp0Off))
        k_sign := e.Const64(0x8000_0000_0000_0000)
        e.AluRM(masm_x64.AluOp.And, w64, r11, masm_x64.Mem.Rip(k_sign))
        if v3 {
            e.VmovdXR(w64, x15, r11)
        } else {
            e.MovdXR(w64, x15, r11)
        }
        e.Bind(done)
        try PipeStoreXmm(e, d_loc, x15)
        return
    }

    // Baseline SSE2 (`|x| < 2^52` guaranteed here, so `cvttsd2si r64` is 100% exact with zero overflow!):
    // trunc_i64 = cvttsd2si(x), t = cvtsi2sd(trunc_i64), then adjust by -1 (Floor), +1 (Ceil), or ±1 (Round), preserving -0.0!
    e.Cvttsd2siRX(w64, r11, x15)
    e.Cvtsi2sdXR(w64, x15, r11)
    k_one := e.Const64(0x3FF0_0000_0000_0000)
    if op == helios_ir.Op.Float64Floor {
        // If t > x (i.e. x < 0 and fractional): t -= 1.0.
        e.SseUnRM(masm_x64.VecUn.Ucomisd, x15, PipeRspMem(PipeAuxTmp0Off))
        ok_f := e.NewLabel()
        e.JccRelax(masm_x64.Cond.Be, ok_f)
        e.SseRM(masm_x64.VecOp.Subsd, x15, masm_x64.Mem.Rip(k_one))
        e.Bind(ok_f)
    } else if op == helios_ir.Op.Float64Ceil {
        // If t < x (i.e. x > 0 and fractional): t += 1.0.
        e.SseUnRM(masm_x64.VecUn.Ucomisd, x15, PipeRspMem(PipeAuxTmp0Off))
        ok_c := e.NewLabel()
        e.JccRelax(masm_x64.Cond.Ae, ok_c)
        e.SseRM(masm_x64.VecOp.Addsd, x15, masm_x64.Mem.Rip(k_one))
        e.Bind(ok_c)
    } else if op == helios_ir.Op.Float64Round {
        // Compute floor first, then same exact `x - f >= 0.5 -> f + 1.0`.
        e.SseUnRM(masm_x64.VecUn.Ucomisd, x15, PipeRspMem(PipeAuxTmp0Off))
        ok_fl := e.NewLabel()
        e.JccRelax(masm_x64.Cond.Be, ok_fl)
        e.SseRM(masm_x64.VecOp.Subsd, x15, masm_x64.Mem.Rip(k_one))
        e.Bind(ok_fl)
        e.SseStore(masm_x64.VecMove.Movsd, PipeRspMem(PipeAuxTmp1Off), x15)
        e.SseLoad(masm_x64.VecMove.Movsd, x15, PipeRspMem(PipeAuxTmp0Off))
        e.SseRM(masm_x64.VecOp.Subsd, x15, PipeRspMem(PipeAuxTmp1Off))
        k_half := e.Const64(0x3FE0_0000_0000_0000)
        e.SseUnRM(masm_x64.VecUn.Ucomisd, x15, masm_x64.Mem.Rip(k_half))
        e.SseLoad(masm_x64.VecMove.Movsd, x15, PipeRspMem(PipeAuxTmp1Off))
        no_inc := e.NewLabel()
        e.JccRelax(masm_x64.Cond.B, no_inc)
        e.SseRM(masm_x64.VecOp.Addsd, x15, masm_x64.Mem.Rip(k_one))
        e.Bind(no_inc)
    }
    // Preserve sign of -0.0 whenever result is +0.0 and original x was negative (all 4 ops: Floor/Ceil/Trunc/Round!).
    e.MovdRX(w64, r11, x15)
    e.TestRR(w64, r11, r11)
    e.JccRelax(masm_x64.Cond.Ne, done)
    e.MovRM(w64, r11, PipeRspMem(PipeAuxTmp0Off))
    k_sign := e.Const64(0x8000_0000_0000_0000)
    e.AluRM(masm_x64.AluOp.And, w64, r11, masm_x64.Mem.Rip(k_sign))
    e.MovdXR(w64, x15, r11)
    e.Bind(done)
    try PipeStoreXmm(e, d_loc, x15)
}
