// Helios x86-64 TypedArray, 4B scale-4 element, Float64 field, and seq-cst `Op.Atomic` macro expansions (`O12B`).

import helios
import helios_ir
import layout
import masm
import masm_x64
import oct_front.spectrum.defs.builtins
import oct_heap.barrier
import oct_heap.cage
import oct_heap.word
import oct_object.elements
import oct_object.exotic
import oct_platform.cpu

const SharedArrElemsOff: i32 = Trunc[i32](exotic.OffSharedArrayElements)
const CanonicalNaN32Bits: i32 = Trunc[i32](0x7FC0_0000)

// Resolves an element access using the 1-slot block-local `r11` `ElemBase` cache
// (`r11 = r14 + elems*8 + (ElemsStart << scale) + ElemsHeaderBytes`), returning a single indexed/displaced
// `[r11 + idx*scale]` or `[r11 + const_disp]` memory operand when eligible, or `none` to fall back.
PipeTryElemBaseMem(ctx: mut PipeEmitCtx, s_loc: helios_ir.Location, i_loc: helios_ir.Location, scale: u8): layout.CompileError!?masm_x64.Mem {
    if s_loc.kind != helios_ir.LocKind.Gpr {
        return none
    }
    s_gpr := PipeMasmGpr(s_loc.Gpr())
    r11 := masm_x64.Gpr.R11
    if s_gpr == r11 {
        return none
    }
    f := ctx.f
    var mem := masm_x64.Mem.At(r11)
    match i_loc.kind {
        .Gpr {
            i_gpr := PipeMasmGpr(i_loc.Gpr())
            if i_gpr == r11 {
                return none
            }
            mem = masm_x64.Mem.Indexed(r11, i_gpr, Cast[masm_x64.Scale](scale), IselNoDisp)
        }
        .Const {
            if int(i_loc.at) >= f.ConstCount() {
                fail layout.CompileError.Internal()
            }
            iv := u64(Trunc[u32](f.ConstAt(Trunc[u32](i_loc.at)).bits))
            off := iv << scale
            if off > 0x7FFF_FFFF {
                return none
            }
            disp := Trunc[i32](off)
            mem = masm_x64.Mem.Plus(r11, disp)
        }
        _ { return none }
    }
    if !(ctx.elem_base_valid && ctx.elem_base_gpr == s_gpr && ctx.elem_base_scale == scale) {
        e := mut ctx.code.enc
        w32 := masm_x64.Width.W32
        w64 := masm_x64.Width.W64
        r14 := masm_x64.Gpr.R14
        e.MovRM(w32, r11, masm_x64.Mem.Indexed(r14, s_gpr, masm_x64.Scale.S8, Trunc[i32](layout.ElemsStart)))
        e.ShiftRI(masm_x64.ShiftOp.Shl, w64, r11, scale)
        e.Lea(w64, r11, masm_x64.Mem.Indexed(r11, s_gpr, masm_x64.Scale.S8, IselNoDisp))
        e.Lea(w64, r11, masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S1, Trunc[i32](layout.ElemsHeaderBytes)))
        ctx.elem_base_valid = true
        ctx.elem_base_gpr = s_gpr
        ctx.elem_base_scale = scale
    }
    return some(mem)
}

PipeEmitMemMacro(ctx: mut PipeEmitCtx, ii: u32): layout.CompileError!void {
    ins := ctx.f.InstAt(ii)
    op := ctx.g.Op(ins.node)
    if op != helios_ir.Op.LoadElement && op != helios_ir.Op.StoreElement {
        ctx.elem_base_valid = false
    }
    f := ctx.f
    al := ctx.al
    v3 := ctx.opts.features.Has(cpu.Feature.Avx2)
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    r11 := masm_x64.Gpr.R11
    r14 := masm_x64.Gpr.R14
    x15 := masm_x64.Xmm.X15
    l128 := masm_x64.VecLen.L128

    match op {
        .LoadTypedArray {
            try PipeEmitLoadTypedArrayMacro(mut ctx.code.enc, f, al, ii, ins.imm, ctx.g.RepOf(ins.node), v3)
        }
        .StoreTypedArray {
            val_rep := f.VregAt(f.Operands(ii)[2].vreg).rep
            try PipeEmitStoreTypedArrayMacro(mut ctx.code.enc, f, al, ii, ins.imm, val_rep, v3)
        }
        .LoadElement {
            s_loc := al.OperandLoc(f, ii, 0)
            i_loc := al.OperandLoc(f, ii, 1)
            d_loc := al.OperandLoc(f, ii, 2)
            cell := elements.CellOf(Trunc[u8](ins.imm))
            scale: u8 = if cell == elements.CellInt32 || cell == elements.CellRef32 { 2 } else { 3 }
            can_cache := cell == elements.CellDouble || d_loc.kind == helios_ir.LocKind.Gpr
            var mem := masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S1, Trunc[i32](layout.ElemsHeaderBytes))
            var used_cache := false
            if can_cache {
                if cm := try PipeTryElemBaseMem(ctx, s_loc, i_loc, scale) {
                    mem = cm
                    used_cache = true
                }
            }
            if !used_cache {
                ctx.elem_base_valid = false
                try PipeEmitElemByteOffset(mut ctx.code.enc, f, s_loc, i_loc, scale)
            }
            e := mut ctx.code.enc
            if cell == elements.CellDouble {
                if v3 {
                    e.VexLoad(masm_x64.VecMove.Movsd, l128, x15, mem)
                } else {
                    e.SseLoad(masm_x64.VecMove.Movsd, x15, mem)
                }
                try PipeStoreXmm(e, d_loc, x15)
            } else if cell == elements.CellAny {
                dst := if d_loc.kind == helios_ir.LocKind.Gpr { PipeMasmGpr(d_loc.Gpr()) } else { r11 }
                e.MovRM(w64, dst, mem)
                if d_loc.kind != helios_ir.LocKind.Gpr {
                    try PipeStoreGpr(e, d_loc, dst, w64)
                } else if ctx.elem_base_valid && dst == ctx.elem_base_gpr {
                    ctx.elem_base_valid = false
                }
            } else {
                dst := if d_loc.kind == helios_ir.LocKind.Gpr { PipeMasmGpr(d_loc.Gpr()) } else { r11 }
                e.MovRM(w32, dst, mem)
                if d_loc.kind != helios_ir.LocKind.Gpr {
                    try PipeStoreGpr(e, d_loc, dst, w32)
                } else if ctx.elem_base_valid && dst == ctx.elem_base_gpr {
                    ctx.elem_base_valid = false
                }
            }
        }
        .StoreElement {
            s_loc := al.OperandLoc(f, ii, 0)
            i_loc := al.OperandLoc(f, ii, 1)
            v_loc := al.OperandLoc(f, ii, 2)
            cell := elements.CellOf(Trunc[u8](ins.imm))
            scale: u8 = if cell == elements.CellInt32 || cell == elements.CellRef32 { 2 } else { 3 }
            var mem := masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S1, Trunc[i32](layout.ElemsHeaderBytes))
            if cm := try PipeTryElemBaseMem(ctx, s_loc, i_loc, scale) {
                mem = cm
            } else {
                ctx.elem_base_valid = false
                try PipeEmitElemByteOffset(mut ctx.code.enc, f, s_loc, i_loc, scale)
            }
            e := mut ctx.code.enc
            if cell == elements.CellDouble {
                try PipeLoadXmm(e, f, x15, v_loc)
                if v3 {
                    e.VexStore(masm_x64.VecMove.Movsd, l128, mem, x15)
                } else {
                    e.SseStore(masm_x64.VecMove.Movsd, mem, x15)
                }
            } else {
                w := if cell == elements.CellAny { w64 } else { w32 }
                if v_loc.kind == helios_ir.LocKind.Gpr {
                    e.MovMR(w, mem, PipeMasmGpr(v_loc.Gpr()))
                } else {
                    tmp := if i_loc.kind == helios_ir.LocKind.Gpr && PipeMasmGpr(i_loc.Gpr()) == masm_x64.Gpr.Rax {
                        masm_x64.Gpr.Rcx
                    } else {
                        masm_x64.Gpr.Rax
                    }
                    e.MovMR(w64, PipeRspMem(PipeAuxTmp0Off), tmp)
                    try PipeLoadGpr(e, f, tmp, v_loc, w)
                    e.MovMR(w, mem, tmp)
                    e.MovRM(w64, tmp, PipeRspMem(PipeAuxTmp0Off))
                }
            }
        }
        .LoadField {
            e := mut ctx.code.enc
            obj_loc := al.OperandLoc(f, ii, 0)
            d_loc := al.OperandLoc(f, ii, 1)
            try PipeLoadGpr(e, f, r11, obj_loc, w32)
            if v3 {
                e.VexLoad(masm_x64.VecMove.Movsd, l128, x15, masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S8, Trunc[i32](ins.imm)))
            } else {
                e.SseLoad(masm_x64.VecMove.Movsd, x15, masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S8, Trunc[i32](ins.imm)))
            }
            try PipeStoreXmm(e, d_loc, x15)
        }
        .StoreField {
            e := mut ctx.code.enc
            obj_loc := al.OperandLoc(f, ii, 0)
            v_loc := al.OperandLoc(f, ii, 1)
            v_rep := f.VregAt(f.Operands(ii)[1].vreg).rep
            try PipeLoadGpr(e, f, r11, obj_loc, w32)
            if IselIsXmm(v_rep) {
                try PipeLoadXmm(e, f, x15, v_loc)
                if v3 {
                    e.VexStore(masm_x64.VecMove.Movsd, l128, masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S8, Trunc[i32](ins.imm)), x15)
                } else {
                    e.SseStore(masm_x64.VecMove.Movsd, masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S8, Trunc[i32](ins.imm)), x15)
                }
            } else {
                w := if IselNarrow(v_rep) { w32 } else { w64 }
                if v_loc.kind == helios_ir.LocKind.Gpr {
                    e.MovMR(w, masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S8, Trunc[i32](ins.imm)), PipeMasmGpr(v_loc.Gpr()))
                } else {
                    e.MovMR(w64, PipeRspMem(PipeAuxTmp0Off), masm_x64.Gpr.Rax)
                    try PipeLoadGpr(e, f, masm_x64.Gpr.Rax, v_loc, w)
                    e.MovMR(w, masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S8, Trunc[i32](ins.imm)), masm_x64.Gpr.Rax)
                    e.MovRM(w64, masm_x64.Gpr.Rax, PipeRspMem(PipeAuxTmp0Off))
                }
            }
        }
        .CageMask {
            e := mut ctx.code.enc
            a_loc := al.OperandLoc(f, ii, 0)
            d_loc := al.OperandLoc(f, ii, 1)
            try PipeLoadGpr(e, f, r11, a_loc, w64)
            k := e.Const64(ins.imm)
            e.AluRM(masm_x64.AluOp.And, w64, r11, masm_x64.Mem.Rip(k))
            try PipeStoreGpr(e, d_loc, r11, w64)
        }
        .IndexClamp {
            e := mut ctx.code.enc
            a_loc := al.OperandLoc(f, ii, 0)
            b_loc := al.OperandLoc(f, ii, 1)
            d_loc := al.OperandLoc(f, ii, 2)
            w := if IselWide(ctx.g.RepOf(ins.node)) { w64 } else { w32 }
            try PipeLoadGpr(e, f, r11, b_loc, w)
            e.MovMR(w64, PipeRspMem(PipeAuxTmp0Off), r11)
            try PipeLoadGpr(e, f, r11, a_loc, w)
            e.AluRM(masm_x64.AluOp.Cmp, w, r11, PipeRspMem(PipeAuxTmp0Off))
            keep := e.NewLabel()
            e.JccRelax(masm_x64.Cond.B, keep)
            e.AluRR(masm_x64.AluOp.Xor, w32, r11, r11)
            e.Bind(keep)
            try PipeStoreGpr(e, d_loc, r11, w)
        }
        .StoreRaw {
            e := mut ctx.code.enc
            a_loc := al.OperandLoc(f, ii, 0)
            v_loc := al.OperandLoc(f, ii, 1)
            v_rep := f.VregAt(f.Operands(ii)[1].vreg).rep
            try PipeLoadGpr(e, f, r11, a_loc, w64)
            if IselIsXmm(v_rep) {
                try PipeLoadXmm(e, f, x15, v_loc)
                if v3 {
                    e.VexStore(masm_x64.VecMove.Movsd, l128, masm_x64.Mem.Plus(r11, Trunc[i32](ins.imm)), x15)
                } else {
                    e.SseStore(masm_x64.VecMove.Movsd, masm_x64.Mem.Plus(r11, Trunc[i32](ins.imm)), x15)
                }
            } else {
                w := if IselNarrow(v_rep) { w32 } else { w64 }
                e.MovMR(w64, PipeRspMem(PipeAuxTmp0Off), masm_x64.Gpr.Rax)
                try PipeLoadGpr(e, f, masm_x64.Gpr.Rax, v_loc, w)
                e.MovMR(w, masm_x64.Mem.Plus(r11, Trunc[i32](ins.imm)), masm_x64.Gpr.Rax)
                e.MovRM(w64, masm_x64.Gpr.Rax, PipeRspMem(PipeAuxTmp0Off))
            }
        }
        _ { fail layout.CompileError.Internal() }
    }
}

// Computes `(s*8) + (((start + i) mod 2^32) << scale)` into `r11` (single scratch `r11`, exact wrap-around).
// Zero stack spills when `s_loc` is a GPR (`Index32` GPRs are zero-extended to 64 bits per `IselElemIndex`).
PipeEmitElemByteOffset(e: mut masm_x64.Enc, f: &helios_ir.MachFunc, s_loc: helios_ir.Location, i_loc: helios_ir.Location, scale: u8): layout.CompileError!void {
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    r11 := masm_x64.Gpr.R11
    r14 := masm_x64.Gpr.R14
    if s_loc.kind == helios_ir.LocKind.Gpr {
        s_gpr := PipeMasmGpr(s_loc.Gpr())
        e.MovRM(w32, r11, masm_x64.Mem.Indexed(r14, s_gpr, masm_x64.Scale.S8, Trunc[i32](layout.ElemsStart)))
        match i_loc.kind {
            .Gpr { e.AluRR(masm_x64.AluOp.Add, w32, r11, PipeMasmGpr(i_loc.Gpr())) }
            .Slot { e.AluRM(masm_x64.AluOp.Add, w32, r11, PipeSlotMem(i_loc.at)) }
            .Const {
                if int(i_loc.at) >= f.ConstCount() {
                    fail layout.CompileError.Internal()
                }
                e.AluRI(masm_x64.AluOp.Add, w32, r11, Trunc[i32](f.ConstAt(Trunc[u32](i_loc.at)).bits))
            }
            _ { fail layout.CompileError.Internal() }
        }
        e.ShiftRI(masm_x64.ShiftOp.Shl, w64, r11, scale)
        e.Lea(w64, r11, masm_x64.Mem.Indexed(r11, s_gpr, masm_x64.Scale.S8, IselNoDisp))
        return
    }
    try PipeLoadGpr(e, f, r11, s_loc, w32)
    e.MovMR(w64, PipeRspMem(PipeAuxTmp1Off), r11)
    e.MovRM(w32, r11, masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S8, Trunc[i32](layout.ElemsStart)))
    match i_loc.kind {
        .Gpr { e.AluRR(masm_x64.AluOp.Add, w32, r11, PipeMasmGpr(i_loc.Gpr())) }
        .Slot { e.AluRM(masm_x64.AluOp.Add, w32, r11, PipeSlotMem(i_loc.at)) }
        .Const {
            if int(i_loc.at) >= f.ConstCount() {
                fail layout.CompileError.Internal()
            }
            e.AluRI(masm_x64.AluOp.Add, w32, r11, Trunc[i32](f.ConstAt(Trunc[u32](i_loc.at)).bits))
        }
        _ { fail layout.CompileError.Internal() }
    }
    e.ShiftRI(masm_x64.ShiftOp.Shl, w64, r11, scale)
    // Add `s * 8` without needing a second register: `add r11, [Tmp1]`? `s` is zero-extended u32 -> `s * 8` in Tmp1!
    e.MovMR(w64, PipeRspMem(PipeAuxTmp2Off), r11)
    e.MovRM(w64, r11, PipeRspMem(PipeAuxTmp1Off))
    e.ShiftRI(masm_x64.ShiftOp.Shl, w64, r11, 3)
    e.AluRM(masm_x64.AluOp.Add, w64, r11, PipeRspMem(PipeAuxTmp2Off))
}

PipeTypedShift(kind: u64): u8 {
    return match kind & helios.TypedKindRawMask {
        TypedKindInt8 | TypedKindUint8 | TypedKindUint8Clamped { 0 }
        TypedKindInt16 | TypedKindUint16 { 1 }
        TypedKindInt32 | TypedKindUint32 | TypedKindFloat32 { 2 }
        _ { 3 }
    }
}

// Computes unshared object-cage TypedArray element address `r14 + u32(base)*8 + disp + (idx << shift)` into `r11`
//. Uses 2 zero-spill `lea` instructions when both `base_loc` and `idx_loc` live in GPRs.
PipeEmitObjCageElemAddr(e: mut masm_x64.Enc, f: &helios_ir.MachFunc, base_loc: helios_ir.Location, idx_loc: helios_ir.Location, shift: u8, disp: i32): layout.CompileError!void {
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    r11 := masm_x64.Gpr.R11
    r14 := masm_x64.Gpr.R14
    if base_loc.kind == helios_ir.LocKind.Gpr && idx_loc.kind == helios_ir.LocKind.Gpr {
        e.Lea(w64, r11, masm_x64.Mem.Indexed(r14, PipeMasmGpr(base_loc.Gpr()), masm_x64.Scale.S8, disp))
        e.Lea(w64, r11, masm_x64.Mem.Indexed(r11, PipeMasmGpr(idx_loc.Gpr()), Cast[masm_x64.Scale](shift), IselNoDisp))
        return
    }
    try PipeLoadGpr(e, f, r11, idx_loc, w64)
    if shift > 0 {
        e.ShiftRI(masm_x64.ShiftOp.Shl, w64, r11, shift)
    }
    e.MovMR(w64, PipeRspMem(PipeAuxTmp1Off), r11)
    try PipeLoadGpr(e, f, r11, base_loc, w32)
    e.Lea(w64, r11, masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S8, disp))
    e.AluRM(masm_x64.AluOp.Add, w64, r11, PipeRspMem(PipeAuxTmp1Off))
}

PipeEmitLoadTypedArrayMacro(e: mut masm_x64.Enc, f: &helios_ir.MachFunc, al: &helios_ir.MachAlloc, ii: u32, kind: u64, rep: helios_ir.Rep, v3: bool): layout.CompileError!void {
    base_loc := al.OperandLoc(f, ii, 0)
    idx_loc := al.OperandLoc(f, ii, 1)
    d_loc := al.OperandLoc(f, ii, 2)
    raw_kind := kind & helios.TypedKindRawMask
    is_obj_cage := (kind & helios.TypedKindObjCageBit) != 0
    shift := PipeTypedShift(raw_kind)
    r11 := masm_x64.Gpr.R11
    r14 := masm_x64.Gpr.R14
    x15 := masm_x64.Xmm.X15
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    l128 := masm_x64.VecLen.L128

    // Fast indexed addressing `[r11 + idx*scale]` when base and idx are both GPRs, else general `r11` byte address.
    var mem := masm_x64.Mem.At(r11)
    if is_obj_cage {
        disp := Trunc[i32](Cast[u64](layout.ElemsHeaderBytes) +% (kind >> helios.TypedKindOffsetShift))
        if base_loc.kind == helios_ir.LocKind.Gpr && idx_loc.kind == helios_ir.LocKind.Gpr {
            e.Lea(w64, r11, masm_x64.Mem.Indexed(r14, PipeMasmGpr(base_loc.Gpr()), masm_x64.Scale.S8, disp))
            mem = masm_x64.Mem.Indexed(r11, PipeMasmGpr(idx_loc.Gpr()), Cast[masm_x64.Scale](shift), IselNoDisp)
        } else {
            try PipeEmitObjCageElemAddr(e, f, base_loc, idx_loc, shift, disp)
        }
    } else if base_loc.kind == helios_ir.LocKind.Gpr && idx_loc.kind == helios_ir.LocKind.Gpr {
        dc := e.Abs64(masm_x64.RelocKind.Abs64Cluster, HeliosClusterDataCage)
        e.MovRM(w64, r11, masm_x64.Mem.Rip(dc))
        e.AluRR(masm_x64.AluOp.Add, w64, r11, PipeMasmGpr(base_loc.Gpr()))
        mem = masm_x64.Mem.Indexed(r11, PipeMasmGpr(idx_loc.Gpr()), Cast[masm_x64.Scale](shift), IselNoDisp)
    } else {
        try PipeEmitDataCageElemAddr(e, f, base_loc, idx_loc, shift)
    }

    if raw_kind == TypedKindFloat32 {
        if v3 {
            e.VexLoad(masm_x64.VecMove.Movss, l128, x15, mem)
        } else {
            e.SseLoad(masm_x64.VecMove.Movss, x15, mem)
        }
        if IselIsXmm(rep) {
            dst := if d_loc.kind == helios_ir.LocKind.Xmm { PipeMasmXmm(int(d_loc.reg)) } else { x15 }
            PipeSseOrVexScalarBin(e, masm_x64.VecOp.Cvtss2sd, dst, dst, x15)
            try PipeStoreXmm(e, d_loc, dst)
        } else {
            if v3 { e.VmovdRX(w32, r11, x15) } else { e.MovdRX(w32, r11, x15) }
            try PipeStoreGpr(e, d_loc, r11, w32)
        }
        return
    }
    if raw_kind == TypedKindFloat64 {
        if IselIsXmm(rep) {
            dst := if d_loc.kind == helios_ir.LocKind.Xmm { PipeMasmXmm(int(d_loc.reg)) } else { x15 }
            if v3 { e.VexLoad(masm_x64.VecMove.Movsd, l128, dst, mem) } else { e.SseLoad(masm_x64.VecMove.Movsd, dst, mem) }
            try PipeStoreXmm(e, d_loc, dst)
        } else {
            dst := if d_loc.kind == helios_ir.LocKind.Gpr { PipeMasmGpr(d_loc.Gpr()) } else { r11 }
            e.MovRM(w64, dst, mem)
            try PipeStoreGpr(e, d_loc, dst, w64)
        }
        return
    }
    dst := if d_loc.kind == helios_ir.LocKind.Gpr { PipeMasmGpr(d_loc.Gpr()) } else { r11 }
    out_w := if IselNarrow(rep) { w32 } else { w64 }
    match raw_kind {
        TypedKindInt8 { e.MovsxRM(out_w, dst, masm_x64.Width.W8, mem) }
        TypedKindUint8 | TypedKindUint8Clamped { e.MovzxRM(w32, dst, masm_x64.Width.W8, mem) }
        TypedKindInt16 { e.MovsxRM(out_w, dst, masm_x64.Width.W16, mem) }
        TypedKindUint16 { e.MovzxRM(w32, dst, masm_x64.Width.W16, mem) }
        TypedKindInt32 {
            if IselNarrow(rep) {
                e.MovRM(w32, dst, mem)
            } else {
                e.MovsxdRM(dst, mem)
            }
        }
        TypedKindUint32 { e.MovRM(w32, dst, mem) }
        _ { e.MovRM(w64, dst, mem) }
    }
    try PipeStoreGpr(e, d_loc, dst, out_w)
}

PipeEmitStoreTypedArrayMacro(e: mut masm_x64.Enc, f: &helios_ir.MachFunc, al: &helios_ir.MachAlloc, ii: u32, kind: u64, val_rep: helios_ir.Rep, v3: bool): layout.CompileError!void {
    base_loc := al.OperandLoc(f, ii, 0)
    idx_loc := al.OperandLoc(f, ii, 1)
    v_loc := al.OperandLoc(f, ii, 2)
    raw_kind := kind & helios.TypedKindRawMask
    is_obj_cage := (kind & helios.TypedKindObjCageBit) != 0
    shift := PipeTypedShift(raw_kind)
    r11 := masm_x64.Gpr.R11
    x15 := masm_x64.Xmm.X15
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    l128 := masm_x64.VecLen.L128

    if is_obj_cage {
        disp := Trunc[i32](Cast[u64](layout.ElemsHeaderBytes) +% (kind >> helios.TypedKindOffsetShift))
        try PipeEmitObjCageElemAddr(e, f, base_loc, idx_loc, shift, disp)
    } else {
        try PipeEmitDataCageElemAddr(e, f, base_loc, idx_loc, shift)
    }
    mem := masm_x64.Mem.At(r11)
    if raw_kind == TypedKindFloat32 && IselIsXmm(val_rep) {
        try PipeLoadXmm(e, f, x15, v_loc)
        // J6: canonicalize NaN to 0x7FC0_0000 before storing Float32.
        PipeSseOrVexUcomisd(e, x15, x15)
        is_nan := e.NewLabel()
        done := e.NewLabel()
        e.JccRelax(masm_x64.Cond.P, is_nan)
        PipeSseOrVexScalarBin(e, masm_x64.VecOp.Cvtsd2ss, x15, x15, x15)
        if v3 { e.VexStore(masm_x64.VecMove.Movss, l128, mem, x15) } else { e.SseStore(masm_x64.VecMove.Movss, mem, x15) }
        e.JmpRelax(done)
        e.Bind(is_nan)
        e.MovMI(w32, mem, CanonicalNaN32Bits)
        e.Bind(done)
        return
    }
    if raw_kind == TypedKindFloat64 && IselIsXmm(val_rep) {
        try PipeLoadXmm(e, f, x15, v_loc)
        // J6: canonicalize NaN to `word.CanonicalNaN` before storing Float64.
        PipeSseOrVexUcomisd(e, x15, x15)
        not_nan := e.NewLabel()
        e.JccRelax(masm_x64.Cond.Np, not_nan)
        k_nan := e.Const64(word.CanonicalNaN)
        if v3 { e.VexLoad(masm_x64.VecMove.Movsd, l128, x15, masm_x64.Mem.Rip(k_nan)) } else { e.SseLoad(masm_x64.VecMove.Movsd, x15, masm_x64.Mem.Rip(k_nan)) }
        e.Bind(not_nan)
        if v3 { e.VexStore(masm_x64.VecMove.Movsd, l128, mem, x15) } else { e.SseStore(masm_x64.VecMove.Movsd, mem, x15) }
        return
    }
    // Integer / raw word store (if `Uint8Clamped` from GPR Int32, clamp to [0, 255]!).
    sw := match raw_kind {
        TypedKindInt8 | TypedKindUint8 | TypedKindUint8Clamped { masm_x64.Width.W8 }
        TypedKindInt16 | TypedKindUint16 { masm_x64.Width.W16 }
        TypedKindInt32 | TypedKindUint32 | TypedKindFloat32 { w32 }
        _ { w64 }
    }
    if v_loc.kind == helios_ir.LocKind.Gpr && raw_kind != TypedKindUint8Clamped {
        e.MovMR(sw, mem, PipeMasmGpr(v_loc.Gpr()))
        return
    }
    e.MovMR(w64, PipeRspMem(PipeAuxTmp0Off), masm_x64.Gpr.Rax)
    try PipeLoadGpr(e, f, masm_x64.Gpr.Rax, v_loc, if sw == w64 { w64 } else { w32 })
    if raw_kind == TypedKindUint8Clamped {
        e.AluRI(masm_x64.AluOp.Cmp, w32, masm_x64.Gpr.Rax, 0)
        e.MovMR(w64, PipeRspMem(PipeAuxTmp1Off), masm_x64.Gpr.Rdx)
        e.MovRI(w32, masm_x64.Gpr.Rdx, 0)
        e.CmovRR(masm_x64.Cond.L, w32, masm_x64.Gpr.Rax, masm_x64.Gpr.Rdx)
        e.MovRI(w32, masm_x64.Gpr.Rdx, 255)
        e.AluRI(masm_x64.AluOp.Cmp, w32, masm_x64.Gpr.Rax, 255)
        e.CmovRR(masm_x64.Cond.G, w32, masm_x64.Gpr.Rax, masm_x64.Gpr.Rdx)
        e.MovRM(w64, masm_x64.Gpr.Rdx, PipeRspMem(PipeAuxTmp1Off))
    }
    e.MovMR(sw, mem, masm_x64.Gpr.Rax)
    e.MovRM(w64, masm_x64.Gpr.Rax, PipeRspMem(PipeAuxTmp0Off))
}

// ---- AtomicMacro (8/16/32/64-bit seq-cst Atomics on TypedArray, SharedStruct, SharedArray) ----

PipeEmitAtomicMacro(ctx: mut PipeEmitCtx, ii: u32): layout.CompileError!void {
    ins := ctx.f.InstAt(ii)
    u := builtins.UnpackAtomicImm(ins.imm) else {
        fail layout.CompileError.Verify()
    }
    f := ctx.f
    al := ctx.al
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    r11 := masm_x64.Gpr.R11
    rax := masm_x64.Gpr.Rax
    rdx := masm_x64.Gpr.Rdx
    r14 := masm_x64.Gpr.R14

    nins := ctx.g.InputCount(ins.node)
    base_loc := al.OperandLoc(f, ii, 0)
    idx_loc := al.OperandLoc(f, ii, 1)
    d_loc := al.OperandLoc(f, ii, nins)

    // Determine element width, signedness, and target byte address in `r11`.
    var aw := w32
    var signed := true
    is_shared_obj := builtins.IsSharedStructAtomicImm(ins.imm) || builtins.IsSharedArrayAtomicImm(ins.imm)
    if builtins.IsSharedStructAtomicImm(ins.imm) {
        // `[r14 + base*8 + off]` (64-bit `word.Value`).
        aw = w64
        signed = false
        try PipeLoadGpr(mut ctx.code.enc, f, r11, base_loc, w64)
        ctx.code.enc.ShiftRI(masm_x64.ShiftOp.Shl, w64, r11, 3)
        ctx.code.enc.AluRR(masm_x64.AluOp.Add, w64, r11, r14)
        match idx_loc.kind {
            .Gpr { ctx.code.enc.AluRR(masm_x64.AluOp.Add, w64, r11, PipeMasmGpr(idx_loc.Gpr())) }
            .Slot { ctx.code.enc.AluRM(masm_x64.AluOp.Add, w64, r11, PipeSlotMem(idx_loc.at)) }
            .Const { ctx.code.enc.AluRI(masm_x64.AluOp.Add, w64, r11, Trunc[i32](f.ConstAt(Trunc[u32](idx_loc.at)).bits)) }
            _ { fail layout.CompileError.Internal() }
        }
    } else if builtins.IsSharedArrayAtomicImm(ins.imm) {
        // `[r14 + base*8 + idx*8 + OffSharedArrayElements]` (64-bit `word.Value`).
        aw = w64
        signed = false
        try PipeLoadGpr(mut ctx.code.enc, f, r11, idx_loc, w64)
        ctx.code.enc.ShiftRI(masm_x64.ShiftOp.Shl, w64, r11, 3)
        ctx.code.enc.MovMR(w64, PipeRspMem(PipeAuxTmp2Off), r11)
        try PipeLoadGpr(mut ctx.code.enc, f, r11, base_loc, w64)
        ctx.code.enc.ShiftRI(masm_x64.ShiftOp.Shl, w64, r11, 3)
        ctx.code.enc.AluRR(masm_x64.AluOp.Add, w64, r11, r14)
        ctx.code.enc.AluRM(masm_x64.AluOp.Add, w64, r11, PipeRspMem(PipeAuxTmp2Off))
        ctx.code.enc.AluRI(masm_x64.AluOp.Add, w64, r11, SharedArrElemsOff)
    } else {
        // SharedArrayBuffer TypedArray at `[DataCageBase + base + idx * elem_bytes]`.
        kind := u64(u.kind)
        aw = match kind {
            TypedKindInt8 | TypedKindUint8 { masm_x64.Width.W8 }
            TypedKindInt16 | TypedKindUint16 { masm_x64.Width.W16 }
            TypedKindInt32 | TypedKindUint32 { w32 }
            TypedKindBigInt64 | TypedKindBigUint64 { w64 }
            _ { fail helios_ir.UnsupportedError() }
        }
        signed = kind == TypedKindInt8 || kind == TypedKindInt16 || kind == TypedKindInt32
        try PipeEmitDataCageElemAddr(mut ctx.code.enc, f, base_loc, idx_loc, PipeTypedShift(kind))
    }

    // Save rax & rdx (MachLift does not clobber them on Op.Atomic!).
    ctx.code.enc.MovMR(w64, PipeRspMem(PipeAuxTmp0Off), rax)
    ctx.code.enc.MovMR(w64, PipeRspMem(PipeAuxTmp1Off), rdx)
    mem := masm_x64.Mem.At(r11)
    load_w := if aw == w64 { w64 } else { w32 }

    match u.op {
        .Load {
            // x86-64 TSO: aligned plain load + seq-cst ordering (`mov` is acquire, and prior seq-cst stores used `xchg`).
            match aw {
                .W8 { if signed { ctx.code.enc.MovsxRM(w32, rax, masm_x64.Width.W8, mem) } else { ctx.code.enc.MovzxRM(w32, rax, masm_x64.Width.W8, mem) } }
                .W16 { if signed { ctx.code.enc.MovsxRM(w32, rax, masm_x64.Width.W16, mem) } else { ctx.code.enc.MovzxRM(w32, rax, masm_x64.Width.W16, mem) } }
                .W32 { ctx.code.enc.MovRM(w32, rax, mem) }
                .W64 { ctx.code.enc.MovRM(w64, rax, mem) }
            }
        }
        .Store | .Exchange {
            // `xchg [r11], rax` is implicitly LOCKed -> full seq-cst store AND returns old value in rax!
            try PipeLoadGpr(mut ctx.code.enc, f, rax, al.OperandLoc(f, ii, 2), load_w)
            if u.op == builtins.AtomicsOp.Store {
                // ECMA-262 Atomics.store returns the stored value, NOT the overwritten old value !
                ctx.code.enc.MovMR(w64, PipeRspMem(PipeAuxArg5Off), rax)
            }
            ctx.code.enc.XchgMR(aw, mem, rax)
            if is_shared_obj {
                try PipeEmitAtomicSatb(ctx, ii, false)
            }
            if u.op == builtins.AtomicsOp.Store {
                ctx.code.enc.MovRM(w64, rax, PipeRspMem(PipeAuxArg5Off))
            }
            PipeAtomicExtend(mut ctx.code.enc, rax, aw, signed)
        }
        .Add | .Sub {
            try PipeLoadGpr(mut ctx.code.enc, f, rax, al.OperandLoc(f, ii, 2), load_w)
            if u.op == builtins.AtomicsOp.Sub {
                ctx.code.enc.UnaryR(masm_x64.UnOp.Neg, load_w, rax)
            }
            ctx.code.enc.Lock()
            ctx.code.enc.XaddMR(aw, mem, rax)
            PipeAtomicExtend(mut ctx.code.enc, rax, aw, signed)
        }
        .CompareExchange {
            // `lock cmpxchg [r11], rdx`: expected in rax, replacement in rdx, old value returned in rax!
            // Load BOTH before writing rax/rdx in case one was allocated to rax/rdx!
            exp_loc := al.OperandLoc(f, ii, 2)
            rep_loc := al.OperandLoc(f, ii, 3)
            ctx.code.enc.MovMR(w64, PipeRspMem(PipeAuxTmp2Off), r11)
            try PipeLoadGpr(mut ctx.code.enc, f, r11, rep_loc, load_w)
            ctx.code.enc.MovMR(w64, PipeRspMem(PipeAuxArg5Off), r11)
            try PipeLoadGpr(mut ctx.code.enc, f, rax, exp_loc, load_w)
            ctx.code.enc.MovRM(w64, rdx, PipeRspMem(PipeAuxArg5Off))
            ctx.code.enc.MovRM(w64, r11, PipeRspMem(PipeAuxTmp2Off))
            ctx.code.enc.Lock()
            ctx.code.enc.CmpxchgMR(aw, mem, rdx)
            if is_shared_obj {
                try PipeEmitAtomicSatb(ctx, ii, true)
            }
            PipeAtomicExtend(mut ctx.code.enc, rax, aw, signed)
        }
        .And | .Or | .Xor {
            // Seq-cst CAS loop: `old = [r11]; retry: new = old OP val; lock cmpxchg [r11], new; jne retry`.
            ctx.code.enc.MovMR(w64, PipeRspMem(PipeAuxTmp2Off), r11)
            try PipeLoadGpr(mut ctx.code.enc, f, r11, al.OperandLoc(f, ii, 2), load_w)
            ctx.code.enc.MovMR(w64, PipeRspMem(PipeAuxArg5Off), r11)
            ctx.code.enc.MovRM(w64, r11, PipeRspMem(PipeAuxTmp2Off))
            ctx.code.enc.MovRM(aw, rax, mem)
            retry := ctx.code.enc.NewLabel()
            ctx.code.enc.Bind(retry)
            ctx.code.enc.MovRR(load_w, rdx, rax)
            alu := match u.op {
                .And { masm_x64.AluOp.And }
                .Or { masm_x64.AluOp.Or }
                _ { masm_x64.AluOp.Xor }
            }
            ctx.code.enc.AluRM(alu, load_w, rdx, PipeRspMem(PipeAuxArg5Off))
            ctx.code.enc.Lock()
            ctx.code.enc.CmpxchgMR(aw, mem, rdx)
            ctx.code.enc.JccRelax(masm_x64.Cond.Ne, retry)
            PipeAtomicExtend(mut ctx.code.enc, rax, aw, signed)
        }
        _ { fail helios_ir.UnsupportedError() }
    }

    // Move result out of rax into r11, restore saved rax/rdx, then store to destination!
    ctx.code.enc.MovRR(load_w, r11, rax)
    ctx.code.enc.MovRM(w64, rax, PipeRspMem(PipeAuxTmp0Off))
    ctx.code.enc.MovRM(w64, rdx, PipeRspMem(PipeAuxTmp1Off))
    try PipeStoreGpr(mut ctx.code.enc, d_loc, r11, load_w)
}

// Emits a CT6.2 SATB marking barrier for the overwritten `old` word in `rax` on `SharedStruct`/`SharedArray` atomic
// writes . Preserves `rax` and all live volatile GPRs/XMM/YMMs; when `only_if_zf` is true (`lock cmpxchg`),
// skips logging if ZF == 0 (CAS failed and nothing was overwritten).
PipeEmitAtomicSatb(ctx: mut PipeEmitCtx, ii: u32, only_if_zf: bool): layout.CompileError!void {
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    rax := masm_x64.Gpr.Rax
    r11 := masm_x64.Gpr.R11
    r15 := masm_x64.Gpr.R15
    abi := ctx.opts.abi
    skip := ctx.code.enc.NewLabel()
    if only_if_zf {
        ctx.code.enc.JccRelax(masm_x64.Cond.Ne, skip)
    }
    ctx.code.enc.TestMI(masm_x64.Width.W8, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxBarrierState)), Trunc[i32](barrier.BarrierStateMarkingMask))
    ctx.code.enc.JccRelax(masm_x64.Cond.E, skip)
    // Test whether `rax` (`old`) is a non-zero heap reference word.
    ctx.code.enc.MovRR(w64, r11, rax)
    ctx.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, w64, r11, 48)
    ctx.code.enc.AluRI(masm_x64.AluOp.Sub, w32, r11, Trunc[i32](word.RefBase >> 48))
    ctx.code.enc.AluRI(masm_x64.AluOp.Cmp, w32, r11, Trunc[i32]((word.RefSpan >> 48) - 1))
    ctx.code.enc.JccRelax(masm_x64.Cond.A, skip)
    ctx.code.enc.MovRR(w32, r11, rax)
    ctx.code.enc.TestRR(w32, r11, r11)
    ctx.code.enc.JccRelax(masm_x64.Cond.E, skip)

    // Save `old_idx` in `PipeAuxOldIdxOff` and full `rax` in `PipeAuxTmp2Off`.
    ctx.code.enc.MovMR(w32, PipeRspMem(PipeAuxOldIdxOff), r11)
    ctx.code.enc.MovMR(w64, PipeRspMem(PipeAuxTmp2Off), rax)
    satb_full := ctx.code.enc.NewLabel()
    satb_write := ctx.code.enc.NewLabel()
    satb_done := ctx.code.enc.NewLabel()
    ctx.code.enc.MovRM(w64, r11, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxSatbCursor)))
    ctx.code.enc.AluRM(masm_x64.AluOp.Cmp, w64, r11, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxSatbLimit)))
    ctx.code.enc.JccRelax(masm_x64.Cond.Ae, satb_full)

    ctx.code.enc.Bind(satb_write)
    ctx.code.enc.MovRM(w32, rax, PipeRspMem(PipeAuxOldIdxOff))
    ctx.code.enc.MovMR(w32, masm_x64.Mem.At(r11), rax)
    ctx.code.enc.AluRI(masm_x64.AluOp.Add, w64, r11, Trunc[i32](layout.ValueHighHalf))
    ctx.code.enc.MovMR(w64, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxSatbCursor)), r11)
    ctx.code.enc.AluRM(masm_x64.AluOp.Cmp, w64, r11, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxSatbLimit)))
    ctx.code.enc.JccRelax(masm_x64.Cond.B, satb_done)
    // Flush filled SATB buffer via non-collecting `ShimId.BarrierSlow(cx, old_idx, CellHeaderBytes, 0, BarrierFlagFlush)`.
    try PipeEmitAtomicSatbFlush(ctx, ii, abi)
    ctx.code.enc.JmpRelax(satb_done)

    ctx.code.enc.Bind(satb_full)
    try PipeEmitAtomicSatbFlush(ctx, ii, abi)
    ctx.code.enc.MovRM(w64, r11, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxSatbCursor)))
    ctx.code.enc.AluRM(masm_x64.AluOp.Cmp, w64, r11, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxSatbLimit)))
    ctx.code.enc.JccRelax(masm_x64.Cond.B, satb_write)

    ctx.code.enc.Bind(satb_done)
    ctx.code.enc.MovRM(w64, rax, PipeRspMem(PipeAuxTmp2Off))
    ctx.code.enc.Bind(skip)
}

PipeEmitAtomicSatbFlush(ctx: mut PipeEmitCtx, ii: u32, abi: helios_ir.Abi): layout.CompileError!void {
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    // Preserve `PipeAuxArg5Off` (stored value for Atomics.store) in `PipeAuxArg7Off` across Win64 5th-arg slot!
    ctx.code.enc.MovRM(w64, masm_x64.Gpr.R11, PipeRspMem(PipeAuxArg5Off))
    ctx.code.enc.MovMR(w64, PipeRspMem(PipeAuxArg7Off), masm_x64.Gpr.R11)
    PipeSaveVolatileRegs(mut ctx.code.enc, abi, ctx.uses_ymm, false, false)
    if abi == helios_ir.Abi.Win64 {
        ctx.code.enc.MovRM(w32, masm_x64.Gpr.Rdx, PipeRspMem(PipeAuxOldIdxOff))
        ctx.code.enc.MovRI(w32, masm_x64.Gpr.R8, Trunc[i32](cage.CellHeaderBytes))
        ctx.code.enc.AluRR(masm_x64.AluOp.Xor, w32, masm_x64.Gpr.R9, masm_x64.Gpr.R9)
        ctx.code.enc.MovImm64(masm_x64.Gpr.R11, Trunc[i64](barrier.BarrierFlagFlush))
        ctx.code.enc.MovMR(w64, PipeRspMem(PipeAuxArg5Off), masm_x64.Gpr.R11)
    } else {
        ctx.code.enc.MovRM(w32, masm_x64.Gpr.Rsi, PipeRspMem(PipeAuxOldIdxOff))
        ctx.code.enc.MovRI(w32, masm_x64.Gpr.Rdx, Trunc[i32](cage.CellHeaderBytes))
        ctx.code.enc.AluRR(masm_x64.AluOp.Xor, w32, masm_x64.Gpr.Rcx, masm_x64.Gpr.Rcx)
        ctx.code.enc.MovImm64(masm_x64.Gpr.R8, Trunc[i64](barrier.BarrierFlagFlush))
    }
    if ctx.uses_ymm {
        ctx.code.enc.Vzeroupper()
    }
    ret := try PipeEmitShimCall(abi, &ctx.frame, mut ctx.code, masm.ShimId.BarrierSlow, none)
    ctx.smap_sites.Push(PipeSmapSite(label: ret, inst: ii)) else { fail helios_ir.LimitError() }
    PipeSaveVolatileRegs(mut ctx.code.enc, abi, ctx.uses_ymm, true, false)
    ctx.code.enc.MovRM(w64, masm_x64.Gpr.R11, PipeRspMem(PipeAuxArg7Off))
    ctx.code.enc.MovMR(w64, PipeRspMem(PipeAuxArg5Off), masm_x64.Gpr.R11)
}

PipeAtomicExtend(e: mut masm_x64.Enc, dst: masm_x64.Gpr, aw: masm_x64.Width, signed: bool) {
    match aw {
        .W8 {
            if signed {
                e.MovsxRR(masm_x64.Width.W32, dst, masm_x64.Width.W8, dst)
            } else {
                e.MovzxRR(masm_x64.Width.W32, dst, masm_x64.Width.W8, dst)
            }
        }
        .W16 {
            if signed {
                e.MovsxRR(masm_x64.Width.W32, dst, masm_x64.Width.W16, dst)
            } else {
                e.MovzxRR(masm_x64.Width.W32, dst, masm_x64.Width.W16, dst)
            }
        }
        .W32 { e.MovRR(masm_x64.Width.W32, dst, dst) }
        .W64 {}
    }
}
