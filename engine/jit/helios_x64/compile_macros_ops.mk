// Why: provides shared register/slot/constant operand transfer helpers, leaf-call
// state preservation, and scalar arithmetic/select/div-mod macro emission.
// What: PipeAux* stack scratch layout constants, PipeLoad*/PipeStore* helpers,
// PipeEmitLeafCall, PipeEmitIntDivMod, PipeEmitIntClzBase, and PipeEmitSelectMacro.
// How: saves volatile GPRs and XMM/YMM registers into the static RSP scratch region
// around leaf calls and checks overflow/zero/rem for checked Int32 div/mod.

import helios_ir
import layout
import masm
import masm_x64
import oct_platform.cpu

// Static RSP-relative scratch layout above `masm.ShimShadowBytes` (rsp never moves after prologue -> valid Win64 SEH).
const PipeAuxArg5Off: int = masm.ShimShadowBytes
const PipeAuxOldIdxOff: int = masm.ShimShadowBytes + layout.FrameWordBytes
const PipeAuxArg7Off: int = masm.ShimShadowBytes + 2 * layout.FrameWordBytes
const PipeAuxTmp0Off: int = masm.ShimShadowBytes + 3 * layout.FrameWordBytes
const PipeAuxTmp1Off: int = masm.ShimShadowBytes + 4 * layout.FrameWordBytes
const PipeAuxTmp2Off: int = masm.ShimShadowBytes + 5 * layout.FrameWordBytes
const PipeAuxGprBaseOff: int = masm.ShimShadowBytes + 6 * layout.FrameWordBytes
const PipeAuxXmmBaseOff: int = PipeAuxGprBaseOff + 8 * layout.FrameWordBytes
const PipeAuxXmmStride: int = 16
const PipeAuxYmmStride: int = 32
const PipeAuxVecRegs: int = 15
const PipeAuxScratchBytes: int = (PipeAuxXmmBaseOff + PipeAuxVecRegs * PipeAuxXmmStride) - masm.ShimShadowBytes
const PipeAuxScratchBytesYmm: int = (PipeAuxXmmBaseOff + PipeAuxVecRegs * PipeAuxYmmStride) - masm.ShimShadowBytes

// Volatile GPRs saved around leaf helpers & `BarrierSlow` (covers both Win64 and SysV caller-saved GPRs).
const PipeLeafGprs: [8]masm_x64.Gpr = [
    masm_x64.Gpr.Rax,
    masm_x64.Gpr.Rcx,
    masm_x64.Gpr.Rdx,
    masm_x64.Gpr.R8,
    masm_x64.Gpr.R9,
    masm_x64.Gpr.R10,
    masm_x64.Gpr.Rsi,
    masm_x64.Gpr.Rdi,
]

PipeRspMem(off: int): masm_x64.Mem {
    return masm_x64.Mem.Plus(masm_x64.Gpr.Rsp, Trunc[i32](off))
}

// Loads a general-class operand (Gpr, Slot, or Const) into register `dst` at width `w` (`W32` or `W64`).
PipeLoadGpr(e: mut masm_x64.Enc, f: &helios_ir.MachFunc, dst: masm_x64.Gpr, loc: helios_ir.Location, w: masm_x64.Width): layout.CompileError!void {
    match loc.kind {
        .Gpr {
            src := PipeMasmGpr(loc.Gpr())
            if src != dst || w == masm_x64.Width.W32 {
                e.MovRR(w, dst, src)
            }
        }
        .Slot {
            e.MovRM(w, dst, PipeSlotMem(loc.at))
        }
        .Const {
            if int(loc.at) >= f.ConstCount() {
                fail layout.CompileError.Internal()
            }
            bits := f.ConstAt(Trunc[u32](loc.at)).bits
            if w == masm_x64.Width.W32 {
                e.MovRI(masm_x64.Width.W32, dst, Trunc[i32](bits))
            } else {
                e.MovImm64(dst, Trunc[i64](bits))
            }
        }
        _ { fail layout.CompileError.Internal() }
    }
}

// Stores register `src` into a general-class destination (Gpr or Slot) at width `w`.
PipeStoreGpr(e: mut masm_x64.Enc, dst_loc: helios_ir.Location, src: masm_x64.Gpr, w: masm_x64.Width): layout.CompileError!void {
    match dst_loc.kind {
        .Gpr {
            dst := PipeMasmGpr(dst_loc.Gpr())
            if dst != src || w == masm_x64.Width.W32 {
                e.MovRR(w, dst, src)
            }
        }
        .Slot {
            e.MovMR(w, PipeSlotMem(dst_loc.at), src)
        }
        _ { fail layout.CompileError.Internal() }
    }
}

// Loads an XMM scalar double operand (Xmm, Slot, or Const) into `dst`. Clobbers `r11` on Const.
PipeLoadXmm(e: mut masm_x64.Enc, f: &helios_ir.MachFunc, dst: masm_x64.Xmm, loc: helios_ir.Location): layout.CompileError!void {
    v3 := e.Features().Has(cpu.Feature.Avx2)
    match loc.kind {
        .Xmm {
            src := PipeMasmXmm(int(loc.reg))
            if src != dst {
                if v3 {
                    e.VexMov(masm_x64.VecMove.Movaps, masm_x64.VecLen.L128, dst, src)
                } else {
                    e.SseMov(masm_x64.VecMove.Movaps, dst, src)
                }
            }
        }
        .Slot {
            if v3 {
                e.VexLoad(masm_x64.VecMove.Movsd, masm_x64.VecLen.L128, dst, PipeSlotMem(loc.at))
            } else {
                e.SseLoad(masm_x64.VecMove.Movsd, dst, PipeSlotMem(loc.at))
            }
        }
        .Const {
            if int(loc.at) >= f.ConstCount() {
                fail layout.CompileError.Internal()
            }
            bits := f.ConstAt(Trunc[u32](loc.at)).bits
            k := e.Const64(bits)
            if v3 {
                e.VexLoad(masm_x64.VecMove.Movsd, masm_x64.VecLen.L128, dst, masm_x64.Mem.Rip(k))
            } else {
                e.SseLoad(masm_x64.VecMove.Movsd, dst, masm_x64.Mem.Rip(k))
            }
        }
        _ { fail layout.CompileError.Internal() }
    }
}

// Stores scalar double `src` into destination `dst_loc` (Xmm or Slot).
PipeStoreXmm(e: mut masm_x64.Enc, dst_loc: helios_ir.Location, src: masm_x64.Xmm): layout.CompileError!void {
    v3 := e.Features().Has(cpu.Feature.Avx2)
    match dst_loc.kind {
        .Xmm {
            dst := PipeMasmXmm(int(dst_loc.reg))
            if dst != src {
                if v3 {
                    e.VexMov(masm_x64.VecMove.Movaps, masm_x64.VecLen.L128, dst, src)
                } else {
                    e.SseMov(masm_x64.VecMove.Movaps, dst, src)
                }
            }
        }
        .Slot {
            if v3 {
                e.VexStore(masm_x64.VecMove.Movsd, masm_x64.VecLen.L128, PipeSlotMem(dst_loc.at), src)
            } else {
                e.SseStore(masm_x64.VecMove.Movsd, PipeSlotMem(dst_loc.at), src)
            }
        }
        _ { fail layout.CompileError.Internal() }
    }
}

// Saves or restores all C-ABI volatile GPRs + XMM/YMMs in the static RSP scratch area (zero RSP movement).
// When `uses_ymm` holds, saves/restores full 256-bit `ymm0..ymm14` so `vzeroupper` & C-ABI calls never clobber upper halves.
// When `!uses_ymm`, saves/restores `xmm0..xmm5` (Win64) or `xmm0..xmm14` (SysV).
PipeSaveVolatileRegs(e: mut masm_x64.Enc, abi: helios_ir.Abi, uses_ymm: bool, restore: bool, skip_rax: bool) {
    ngpr := if abi == helios_ir.Abi.Win64 { 6 } else { 8 }
    nxmm := if uses_ymm || abi != helios_ir.Abi.Win64 { PipeAuxVecRegs } else { 6 }
    v3 := e.Features().Has(cpu.Feature.Avx2)
    for k in 0..ngpr {
        r := PipeLeafGprs[k]
        if skip_rax && r == masm_x64.Gpr.Rax {
            continue
        }
        off := PipeAuxGprBaseOff + k * layout.FrameWordBytes
        if restore {
            e.MovRM(masm_x64.Width.W64, r, PipeRspMem(off))
        } else {
            e.MovMR(masm_x64.Width.W64, PipeRspMem(off), r)
        }
    }
    for x in 0..nxmm {
        xm := PipeMasmXmm(x)
        if uses_ymm && v3 {
            off := PipeAuxXmmBaseOff + x * PipeAuxYmmStride
            if restore {
                e.VexLoad(masm_x64.VecMove.Movdqu, masm_x64.VecLen.L256, xm, PipeRspMem(off))
            } else {
                e.VexStore(masm_x64.VecMove.Movdqu, masm_x64.VecLen.L256, PipeRspMem(off), xm)
            }
        } else {
            off := PipeAuxXmmBaseOff + x * PipeAuxXmmStride
            if v3 {
                if restore {
                    e.VexLoad(masm_x64.VecMove.Movdqu, masm_x64.VecLen.L128, xm, PipeRspMem(off))
                } else {
                    e.VexStore(masm_x64.VecMove.Movdqu, masm_x64.VecLen.L128, PipeRspMem(off), xm)
                }
            } else if restore {
                e.SseLoad(masm_x64.VecMove.Movdqu, xm, PipeRspMem(off))
            } else {
                e.SseStore(masm_x64.VecMove.Movdqu, PipeRspMem(off), xm)
            }
        }
    }
}

// Returns the k-th C-ABI integer argument register (0..3) for `abi`.
PipeAbiArgReg(abi: helios_ir.Abi, k: int): masm_x64.Gpr {
    if abi == helios_ir.Abi.Win64 {
        return match k {
            0 { masm_x64.Gpr.Rcx }
            1 { masm_x64.Gpr.Rdx }
            2 { masm_x64.Gpr.R8 }
            _ { masm_x64.Gpr.R9 }
        }
    }
    return match k {
        0 { masm_x64.Gpr.Rdi }
        1 { masm_x64.Gpr.Rsi }
        2 { masm_x64.Gpr.Rdx }
        _ { masm_x64.Gpr.Rcx }
    }
}

// Emits a pure non-collecting leaf helper call to `Abs64Cluster(cluster_id)`, preserving ALL volatile GPRs & XMM/YMMs
// and returning the 64-bit result in `r11`. Args 0..n-1 are loaded from `PipeAuxTmp0Off..PipeAuxTmp2Off`.
PipeEmitLeafCallFromTmps(ctx: mut PipeEmitCtx, cluster_id: u32, nargs: int) {
    abi := ctx.opts.abi
    PipeSaveVolatileRegs(mut ctx.code.enc, abi, ctx.uses_ymm, false, false)
    for k in 0..nargs {
        off := PipeAuxTmp0Off + k * layout.FrameWordBytes
        ctx.code.enc.MovRM(masm_x64.Width.W64, PipeAbiArgReg(abi, k), PipeRspMem(off))
    }
    if ctx.uses_ymm {
        ctx.code.enc.Vzeroupper()
    }
    slot := ctx.code.enc.Abs64(masm_x64.RelocKind.Abs64Cluster, cluster_id)
    ctx.code.CallM(masm_x64.Mem.Rip(slot))
    ctx.code.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.R11, masm_x64.Gpr.Rax)
    PipeSaveVolatileRegs(mut ctx.code.enc, abi, ctx.uses_ymm, true, false)
}

// ---- IntDivMod (14 Int32 ops) ----

PipeEmitIntDivMod(ctx: mut PipeEmitCtx, ii: u32): layout.CompileError!void {
    ins := ctx.f.InstAt(ii)
    op := Cast[helios_ir.Op](Trunc[u16](ins.imm))
    e := mut ctx.code.enc
    f := ctx.f
    al := ctx.al
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    r11 := masm_x64.Gpr.R11
    rax := masm_x64.Gpr.Rax
    rdx := masm_x64.Gpr.Rdx

    match op {
        .Int32Div | .Int32Mod {
            // MachLift pins a in rax, b in Reg (not rax/rdx), def in rax (div) or rdx (mod), clobbers rax|rdx.
            b_loc := al.OperandLoc(f, ii, 1)
            if b_loc.kind != helios_ir.LocKind.Gpr {
                fail layout.CompileError.Internal()
            }
            b_gpr := PipeMasmGpr(b_loc.Gpr())
            is_mod := op == helios_ir.Op.Int32Mod
            done := e.NewLabel()
            zero_case := e.NewLabel()
            normal := e.NewLabel()
            e.TestRR(w32, b_gpr, b_gpr)
            e.JccRelax(masm_x64.Cond.E, zero_case)
            e.AluRI(masm_x64.AluOp.Cmp, w32, b_gpr, -1)
            e.JccRelax(masm_x64.Cond.Ne, normal)
            e.AluRI(masm_x64.AluOp.Cmp, w32, rax, -0x8000_0000)
            e.JccRelax(masm_x64.Cond.Ne, normal)
            if is_mod {
                e.AluRR(masm_x64.AluOp.Xor, w32, rdx, rdx)
            } else {
                // eax already holds INT32_MIN; zero-extend to 64 bits.
                e.MovRR(w32, rax, rax)
            }
            e.JmpRelax(done)
            e.Bind(zero_case)
            if is_mod {
                e.AluRR(masm_x64.AluOp.Xor, w32, rdx, rdx)
            } else {
                e.AluRR(masm_x64.AluOp.Xor, w32, rax, rax)
            }
            e.JmpRelax(done)
            e.Bind(normal)
            e.Cdq()
            e.UnaryR(masm_x64.UnOp.Idiv, w32, b_gpr)
            e.Bind(done)
        }
        .Int32DivChecked | .Int32ModChecked {
            desc := ctx.exits.DescriptorOf(ii)
            if desc == helios_ir.NoMachIndex || int(desc) >= ctx.exit_labels.Len() {
                fail layout.CompileError.Verify()
            }
            ctx.exit_used[int(desc)] = true
            ex_lbl := ctx.exit_labels[int(desc)]
            b_loc := al.OperandLoc(f, ii, 1)
            if b_loc.kind != helios_ir.LocKind.Gpr {
                fail layout.CompileError.Internal()
            }
            b_gpr := PipeMasmGpr(b_loc.Gpr())
            if op == helios_ir.Op.Int32ModChecked {
                // Int32ModFits is `b != 0`; exit BEFORE mutating rax/rdx!
                done := e.NewLabel()
                normal := e.NewLabel()
                e.TestRR(w32, b_gpr, b_gpr)
                e.JccRelax(masm_x64.Cond.E, ex_lbl)
                e.AluRI(masm_x64.AluOp.Cmp, w32, b_gpr, -1)
                e.JccRelax(masm_x64.Cond.Ne, normal)
                e.AluRI(masm_x64.AluOp.Cmp, w32, rax, -0x8000_0000)
                e.JccRelax(masm_x64.Cond.Ne, normal)
                e.AluRR(masm_x64.AluOp.Xor, w32, rdx, rdx)
                e.JmpRelax(done)
                e.Bind(normal)
                e.Cdq()
                e.UnaryR(masm_x64.UnOp.Idiv, w32, b_gpr)
                e.Bind(done)
            } else {
                // Int32DivChecked: save original `a` in `r11d` AND full 64-bit `rdx` to `PipeAuxTmp0Off` before `cdq`
                // so deopt on non-zero remainder restores both `eax` and any live frame-state value in `rdx`.
                bad_rem := e.NewLabel()
                e.TestRR(w32, b_gpr, b_gpr)
                e.JccRelax(masm_x64.Cond.E, ex_lbl)
                e.MovRR(w32, r11, rax)
                e.AluRI(masm_x64.AluOp.Cmp, w32, b_gpr, -1)
                not_ov := e.NewLabel()
                e.JccRelax(masm_x64.Cond.Ne, not_ov)
                e.AluRI(masm_x64.AluOp.Cmp, w32, rax, -0x8000_0000)
                e.JccRelax(masm_x64.Cond.E, ex_lbl)
                e.Bind(not_ov)
                e.MovMR(w64, PipeRspMem(PipeAuxTmp0Off), rdx)
                e.Cdq()
                e.UnaryR(masm_x64.UnOp.Idiv, w32, b_gpr)
                e.TestRR(w32, rdx, rdx)
                ok_lbl := e.NewLabel()
                e.JccRelax(masm_x64.Cond.E, ok_lbl)
                e.Bind(bad_rem)
                e.MovRR(w32, rax, r11)
                e.MovRM(w64, rdx, PipeRspMem(PipeAuxTmp0Off))
                e.JmpRelax(ex_lbl)
                e.Bind(ok_lbl)
            }
        }
        .Int32AddFits | .Int32SubFits | .Int32MulFits {
            a_loc := al.OperandLoc(f, ii, 0)
            b_loc := al.OperandLoc(f, ii, 1)
            d_loc := al.OperandLoc(f, ii, 2)
            // Compute 32-bit op in `r11` (load `b` to tmp0 if const/slot), test OF -> `setno`.
            try PipeLoadGpr(e, f, r11, b_loc, w32)
            e.MovMR(w32, PipeRspMem(PipeAuxTmp0Off), r11)
            try PipeLoadGpr(e, f, r11, a_loc, w32)
            match op {
                .Int32AddFits { e.AluRM(masm_x64.AluOp.Add, w32, r11, PipeRspMem(PipeAuxTmp0Off)) }
                .Int32SubFits { e.AluRM(masm_x64.AluOp.Sub, w32, r11, PipeRspMem(PipeAuxTmp0Off)) }
                _ { e.ImulRM(w32, r11, PipeRspMem(PipeAuxTmp0Off)) }
            }
            e.SetccR(masm_x64.Cond.No, r11)
            e.MovzxRR(w32, r11, masm_x64.Width.W8, r11)
            try PipeStoreGpr(e, d_loc, r11, w32)
        }
        .Int32NegFits {
            a_loc := al.OperandLoc(f, ii, 0)
            d_loc := al.OperandLoc(f, ii, 1)
            try PipeLoadGpr(e, f, r11, a_loc, w32)
            e.AluRI(masm_x64.AluOp.Cmp, w32, r11, -0x8000_0000)
            e.SetccR(masm_x64.Cond.Ne, r11)
            e.MovzxRR(w32, r11, masm_x64.Width.W8, r11)
            try PipeStoreGpr(e, d_loc, r11, w32)
        }
        .Uint32FitsInt32 {
            a_loc := al.OperandLoc(f, ii, 0)
            d_loc := al.OperandLoc(f, ii, 1)
            try PipeLoadGpr(e, f, r11, a_loc, w32)
            e.TestRR(w32, r11, r11)
            e.SetccR(masm_x64.Cond.Ns, r11)
            e.MovzxRR(w32, r11, masm_x64.Width.W8, r11)
            try PipeStoreGpr(e, d_loc, r11, w32)
        }
        .Int32MulNotMinusZero {
            // 1 unless (a == 0 || b == 0) && (a < 0 || b < 0).
            a_loc := al.OperandLoc(f, ii, 0)
            b_loc := al.OperandLoc(f, ii, 1)
            d_loc := al.OperandLoc(f, ii, 2)
            ret_one := e.NewLabel()
            done := e.NewLabel()
            try PipeLoadGpr(e, f, r11, b_loc, w32)
            e.MovMR(w32, PipeRspMem(PipeAuxTmp0Off), r11)
            try PipeLoadGpr(e, f, r11, a_loc, w32)
            e.TestRR(w32, r11, r11)
            check_sign := e.NewLabel()
            e.JccRelax(masm_x64.Cond.E, check_sign)
            e.AluMI(masm_x64.AluOp.Cmp, w32, PipeRspMem(PipeAuxTmp0Off), 0)
            e.JccRelax(masm_x64.Cond.Ne, ret_one)
            e.Bind(check_sign)
            e.AluRM(masm_x64.AluOp.Or, w32, r11, PipeRspMem(PipeAuxTmp0Off))
            e.TestRR(w32, r11, r11)
            e.SetccR(masm_x64.Cond.Ns, r11)
            e.MovzxRR(w32, r11, masm_x64.Width.W8, r11)
            e.JmpRelax(done)
            e.Bind(ret_one)
            e.MovRI(w32, r11, 1)
            e.Bind(done)
            try PipeStoreGpr(e, d_loc, r11, w32)
        }
        .Int32DivNotMinusZero {
            // 1 unless (a == 0 && b < 0).
            a_loc := al.OperandLoc(f, ii, 0)
            b_loc := al.OperandLoc(f, ii, 1)
            d_loc := al.OperandLoc(f, ii, 2)
            ret_one := e.NewLabel()
            done := e.NewLabel()
            try PipeLoadGpr(e, f, r11, a_loc, w32)
            e.TestRR(w32, r11, r11)
            e.JccRelax(masm_x64.Cond.Ne, ret_one)
            try PipeLoadGpr(e, f, r11, b_loc, w32)
            e.TestRR(w32, r11, r11)
            e.SetccR(masm_x64.Cond.Ns, r11)
            e.MovzxRR(w32, r11, masm_x64.Width.W8, r11)
            e.JmpRelax(done)
            e.Bind(ret_one)
            e.MovRI(w32, r11, 1)
            e.Bind(done)
            try PipeStoreGpr(e, d_loc, r11, w32)
        }
        .Int32ModFits {
            // 1 iff b != 0.
            b_loc := al.OperandLoc(f, ii, 1)
            d_loc := al.OperandLoc(f, ii, 2)
            try PipeLoadGpr(e, f, r11, b_loc, w32)
            e.TestRR(w32, r11, r11)
            e.SetccR(masm_x64.Cond.Ne, r11)
            e.MovzxRR(w32, r11, masm_x64.Width.W8, r11)
            try PipeStoreGpr(e, d_loc, r11, w32)
        }
        .Int32DivFits | .Int32ModNotMinusZero {
            // Both need `a % b == 0`; MachLift did NOT clobber rax/rdx, so save/restore rax and rdx in Tmp0/Tmp1!
            a_loc := al.OperandLoc(f, ii, 0)
            b_loc := al.OperandLoc(f, ii, 1)
            d_loc := al.OperandLoc(f, ii, 2)
            is_div := op == helios_ir.Op.Int32DivFits
            // Stage a -> Tmp2 (low 32), b -> Tmp2+4? Use Tmp0 for saved rax, Tmp1 for saved rdx, Tmp2 for b.
            try PipeLoadGpr(e, f, r11, b_loc, w32)
            e.MovMR(w32, PipeRspMem(PipeAuxTmp2Off), r11)
            try PipeLoadGpr(e, f, r11, a_loc, w32)
            e.MovMR(w64, PipeRspMem(PipeAuxTmp0Off), rax)
            e.MovMR(w64, PipeRspMem(PipeAuxTmp1Off), rdx)
            e.MovRR(w32, rax, r11)
            ret_zero := e.NewLabel()
            ret_one := e.NewLabel()
            done := e.NewLabel()
            e.AluMI(masm_x64.AluOp.Cmp, w32, PipeRspMem(PipeAuxTmp2Off), 0)
            e.JccRelax(masm_x64.Cond.E, if is_div { ret_zero } else { ret_one })
            if !is_div {
                // Int32ModNotMinusZero: 1 unless (b != 0 && a < 0 && a % b == 0).
                e.TestRR(w32, rax, rax)
                e.JccRelax(masm_x64.Cond.Ns, ret_one)
            }
            e.AluMI(masm_x64.AluOp.Cmp, w32, PipeRspMem(PipeAuxTmp2Off), -1)
            do_div := e.NewLabel()
            e.JccRelax(masm_x64.Cond.Ne, do_div)
            e.AluRI(masm_x64.AluOp.Cmp, w32, rax, -0x8000_0000)
            e.JccRelax(masm_x64.Cond.E, ret_zero)
            e.Bind(do_div)
            e.Cdq()
            e.UnaryM(masm_x64.UnOp.Idiv, w32, PipeRspMem(PipeAuxTmp2Off))
            e.TestRR(w32, rdx, rdx)
            e.SetccR(if is_div { masm_x64.Cond.E } else { masm_x64.Cond.Ne }, r11)
            e.MovzxRR(w32, r11, masm_x64.Width.W8, r11)
            e.JmpRelax(done)
            e.Bind(ret_zero)
            e.AluRR(masm_x64.AluOp.Xor, w32, r11, r11)
            e.JmpRelax(done)
            e.Bind(ret_one)
            e.MovRI(w32, r11, 1)
            e.Bind(done)
            e.MovRM(w64, rax, PipeRspMem(PipeAuxTmp0Off))
            e.MovRM(w64, rdx, PipeRspMem(PipeAuxTmp1Off))
            try PipeStoreGpr(e, d_loc, r11, w32)
        }
        _ { fail layout.CompileError.Internal() }
    }
}

// ---- IntClzBase (baseline x86-64 clz32 without LZCNT) ----

PipeEmitIntClzBase(ctx: mut PipeEmitCtx, ii: u32): layout.CompileError!void {
    e := mut ctx.code.enc
    f := ctx.f
    al := ctx.al
    w32 := masm_x64.Width.W32
    r11 := masm_x64.Gpr.R11
    a_loc := al.OperandLoc(f, ii, 0)
    d_loc := al.OperandLoc(f, ii, 1)
    try PipeLoadGpr(e, f, r11, a_loc, w32)
    e.ScanRR(masm_x64.ScanOp.Bsr, w32, r11, r11)
    zero_lbl := e.NewLabel()
    done := e.NewLabel()
    e.JccRelax(masm_x64.Cond.E, zero_lbl)
    e.AluRI(masm_x64.AluOp.Xor, w32, r11, 31)
    e.JmpRelax(done)
    e.Bind(zero_lbl)
    e.MovRI(w32, r11, 32)
    e.Bind(done)
    try PipeStoreGpr(e, d_loc, r11, w32)
}

// ---- SelectMacro (Float64 / Vec / dual-const / spilled GPR) ----

PipeEmitSelectMacro(ctx: mut PipeEmitCtx, ii: u32): layout.CompileError!void {
    ins := ctx.f.InstAt(ii)
    rep := Cast[helios_ir.Rep](Trunc[u8](ins.imm))
    e := mut ctx.code.enc
    f := ctx.f
    al := ctx.al
    c_loc := al.OperandLoc(f, ii, 0)
    t_loc := al.OperandLoc(f, ii, 1)
    f_loc := al.OperandLoc(f, ii, 2)
    d_loc := al.OperandLoc(f, ii, 3)

    // Test condition `c != 0` into flags using `r11`.
    try PipeLoadGpr(e, f, masm_x64.Gpr.R11, c_loc, masm_x64.Width.W32)
    e.TestRR(masm_x64.Width.W32, masm_x64.Gpr.R11, masm_x64.Gpr.R11)
    take_false := e.NewLabel()
    done := e.NewLabel()
    e.JccRelax(masm_x64.Cond.E, take_false)

    if rep == helios_ir.Rep.Vec {
        v3 := ctx.opts.features.Has(cpu.Feature.Avx2)
        vl := if v3 { masm_x64.VecLen.L256 } else { masm_x64.VecLen.L128 }
        PipeVecMov(e, v3, vl, PipeMasmXmm(int(d_loc.reg)), PipeMasmXmm(int(t_loc.reg)))
        e.JmpRelax(done)
        e.Bind(take_false)
        PipeVecMov(e, v3, vl, PipeMasmXmm(int(d_loc.reg)), PipeMasmXmm(int(f_loc.reg)))
        e.Bind(done)
        return
    }
    if IselIsXmm(rep) {
        try PipeLoadXmm(e, f, masm_x64.Xmm.X15, t_loc)
        try PipeStoreXmm(e, d_loc, masm_x64.Xmm.X15)
        e.JmpRelax(done)
        e.Bind(take_false)
        try PipeLoadXmm(e, f, masm_x64.Xmm.X15, f_loc)
        try PipeStoreXmm(e, d_loc, masm_x64.Xmm.X15)
        e.Bind(done)
        return
    }
    w := if IselWide(rep) { masm_x64.Width.W64 } else { masm_x64.Width.W32 }
    try PipeLoadGpr(e, f, masm_x64.Gpr.R11, t_loc, w)
    try PipeStoreGpr(e, d_loc, masm_x64.Gpr.R11, w)
    e.JmpRelax(done)
    e.Bind(take_false)
    try PipeLoadGpr(e, f, masm_x64.Gpr.R11, f_loc, w)
    try PipeStoreGpr(e, d_loc, masm_x64.Gpr.R11, w)
    e.Bind(done)
}

// ---- FloatMacro (all complex Float64 ops + baseline Floor/Ceil/Trunc + ToInt32) ----
