// Helios x86-64 NaN-boxing, tag/truthiness/typeof, inline guards, globals/strings, data-cage/element memory,
// and seq-cst `Op.Atomic` macro expansions (engine docs 5.13, 5.15, 01 V4/E3/E4/O1, 04 A13/A36, J6/J35).

import helios_ir
import layout
import masm
import masm_x64
import oct_exec.builtins.buffer
import oct_exec.builtins.typedarray
import oct_heap.barrier
import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_object.bigint
import oct_object.cell
import oct_object.closure
import oct_object.protector
import oct_object.shape
import oct_platform.cpu
import std.mem

// Named `ShapeRecord` and `GlobalPropertyCell` offsets (zero raw integer literals for `oct_lint` `jit-disp`).
const ShapeRecPrototypeOff: i32 = Trunc[i32](mem.OffsetOf[trusted.ShapeRecord]("prototype"))
const ShapeRecInstanceOff: i32 = Trunc[i32](mem.OffsetOf[trusted.ShapeRecord]("instance_type"))
const ShapeRecSubspaceOff: i32 = Trunc[i32](mem.OffsetOf[trusted.ShapeRecord]("realm_subspace"))
const ShapeRecFlagsOff: i32 = Trunc[i32](mem.OffsetOf[trusted.ShapeRecord]("flags"))
const ShapeRecInlineCapOff: i32 = Trunc[i32](mem.OffsetOf[trusted.ShapeRecord]("inline_cap"))
const ShapeRecInternalWordsOff: i32 = Trunc[i32](mem.OffsetOf[trusted.ShapeRecord]("internal_words"))
const ShapeRecShift: u8 = 6
const GlobalCellStride: int = SizeOf[protector.GlobalPropertyCell]()
const GlobalValOff: i32 = Trunc[i32](mem.OffsetOf[protector.GlobalPropertyCell]("val"))
const GlobalKeyOff: i32 = Trunc[i32](mem.OffsetOf[protector.GlobalPropertyCell]("key"))
const GlobalAttrsOff: i32 = Trunc[i32](mem.OffsetOf[protector.GlobalPropertyCell]("attrs"))
const GlobalStateOff: i32 = Trunc[i32](mem.OffsetOf[protector.GlobalPropertyCell]("state"))
const GlobalDeletedOff: i32 = Trunc[i32](mem.OffsetOf[protector.GlobalPropertyCell]("deleted"))
const GlobalStateMutable: i32 = Trunc[i32](u8(protector.GlobalCellState.Mutable))
const GlobalAttrWritable: i32 = Trunc[i32](shape.AttrWritable)
const GlobalAttrWritableOrAccessor: i32 = Trunc[i32](shape.AttrWritable | shape.AttrAccessor)
const ClosureRealmOff: i32 = Trunc[i32](closure.OffFunctionRealm)
const BigIntLimbCountOff: i32 = Trunc[i32](bigint.OffLimbCount)
const TaBufferOff: i32 = Trunc[i32](typedarray.OffTaBuffer)
const BufMetaOff: i32 = Trunc[i32](buffer.OffBufferMeta)
// Bit 31 of `buffer.OffBufferMeta` (`oct_exec.builtins.buffer:40`, `FlagBufferDetached`).
const BufDetachedMask: i32 = -0x8000_0000
// `cell.InstanceNativeClass` type code and `OffNativeClassMeta` displacement for `CheckBrandRange`.
const NativeClassInstType: i32 = Trunc[i32](cell.InstanceNativeClass)
const NativeClassMetaDisp: i32 = Trunc[i32](cage.ObjectHeaderBytes)

// ---- BoxMacro (7 NaN-box/unbox ops) ----

PipeEmitBoxMacro(ctx: mut PipeEmitCtx, ii: u32): layout.CompileError!void {
    ins := ctx.f.InstAt(ii)
    op := Cast[helios_ir.Op](Trunc[u16](ins.imm & 0xFFFF))
    tag_imm := Trunc[u8]((ins.imm >> 16) & 0xFF)
    e := mut ctx.code.enc
    f := ctx.f
    al := ctx.al
    v3 := ctx.opts.features.Has(cpu.Feature.Avx2)
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    r11 := masm_x64.Gpr.R11
    x15 := masm_x64.Xmm.X15
    a_loc := al.OperandLoc(f, ii, 0)
    d_loc := al.OperandLoc(f, ii, 1)

    match op {
        .BoxInt32 {
            // `0xFFF9_0000_0000_0000 | u32(a)`.
            try PipeLoadGpr(e, f, r11, a_loc, w32)
            k := e.Const64(u64(word.TagInt32) << 48)
            e.AluRM(masm_x64.AluOp.Or, w64, r11, masm_x64.Mem.Rip(k))
            try PipeStoreGpr(e, d_loc, r11, w64)
        }
        .BoxUint32 {
            // If u32(a) < 0x8000_0000 -> BoxInt32; else cvtsi2sd r64 -> double bits.
            try PipeLoadGpr(e, f, r11, a_loc, w32)
            as_dbl := e.NewLabel()
            done := e.NewLabel()
            e.TestRR(w32, r11, r11)
            e.JccRelax(masm_x64.Cond.S, as_dbl)
            k := e.Const64(u64(word.TagInt32) << 48)
            e.AluRM(masm_x64.AluOp.Or, w64, r11, masm_x64.Mem.Rip(k))
            e.JmpRelax(done)
            e.Bind(as_dbl)
            if v3 {
                e.Vcvtsi2sdXR(w64, x15, x15, r11)
                e.VmovdRX(w64, r11, x15)
            } else {
                e.Cvtsi2sdXR(w64, x15, r11)
                e.MovdRX(w64, r11, x15)
            }
            e.Bind(done)
            try PipeStoreGpr(e, d_loc, r11, w64)
        }
        .BoxFloat64 {
            // Canonicalize any NaN to `word.CanonicalNaN` (/J6) and prefer `BoxInt32` for exact
            // non-negative-zero int32-range doubles (`01-values-objects.md` V8).
            try PipeLoadXmm(e, f, x15, a_loc)
            k_nan := e.Const64(word.CanonicalNaN)
            k_i32 := e.Const64(u64(word.TagInt32) << 48)
            box_i32 := e.NewLabel()
            not_int := e.NewLabel()
            done := e.NewLabel()
            if v3 {
                e.VmovdRX(w64, r11, x15)
                e.VexUnRR(masm_x64.VecUn.Ucomisd, masm_x64.VecLen.L128, x15, x15)
            } else {
                e.MovdRX(w64, r11, x15)
                e.SseUnRR(masm_x64.VecUn.Ucomisd, x15, x15)
            }
            e.CmovRM(masm_x64.Cond.P, w64, r11, masm_x64.Mem.Rip(k_nan))
            e.JccRelax(masm_x64.Cond.P, done)
            e.MovMR(w64, PipeRspMem(PipeAuxTmp0Off), r11)
            if v3 {
                e.Vcvttsd2siRX(w32, r11, x15)
                e.Vcvtsi2sdXR(w32, x15, x15, r11)
                e.VexUnRM(masm_x64.VecUn.Ucomisd, masm_x64.VecLen.L128, x15, PipeRspMem(PipeAuxTmp0Off))
            } else {
                e.Cvttsd2siRX(w32, r11, x15)
                e.Cvtsi2sdXR(w32, x15, r11)
                e.SseUnRM(masm_x64.VecUn.Ucomisd, x15, PipeRspMem(PipeAuxTmp0Off))
            }
            e.JccRelax(masm_x64.Cond.Ne, not_int)
            e.TestRR(w32, r11, r11)
            e.JccRelax(masm_x64.Cond.Ne, box_i32)
            // Reject `-0.0` (`0x8000_0000_0000_0000`): only `+0.0` (`0`) canonicalizes to `BoxInt32(0)` (V8).
            e.AluMI(masm_x64.AluOp.Cmp, w64, PipeRspMem(PipeAuxTmp0Off), 0)
            e.JccRelax(masm_x64.Cond.Ne, not_int)
            e.Bind(box_i32)
            e.AluRM(masm_x64.AluOp.Or, w64, r11, masm_x64.Mem.Rip(k_i32))
            e.JmpRelax(done)
            e.Bind(not_int)
            e.MovRM(w64, r11, PipeRspMem(PipeAuxTmp0Off))
            e.Bind(done)
            try PipeStoreGpr(e, d_loc, r11, w64)
        }
        .BoxBit {
            // `word.False + (a != 0 ? 1 : 0)` since `word.True == word.False + 1`!
            try PipeLoadGpr(e, f, r11, a_loc, w32)
            e.TestRR(w32, r11, r11)
            e.SetccR(masm_x64.Cond.Ne, r11)
            e.MovzxRR(w32, r11, masm_x64.Width.W8, r11)
            k := e.Const64(word.False)
            e.AluRM(masm_x64.AluOp.Add, w64, r11, masm_x64.Mem.Rip(k))
            try PipeStoreGpr(e, d_loc, r11, w64)
        }
        .BoxIndex {
            tag := match Cast[helios_ir.TagKind](tag_imm) {
                .String { word.TagString }
                .Symbol { word.TagSymbol }
                .BigInt { word.TagBigInt }
                _ { word.TagObject }
            }
            try PipeLoadGpr(e, f, r11, a_loc, w32)
            k := e.Const64(u64(tag) << 48)
            e.AluRM(masm_x64.AluOp.Or, w64, r11, masm_x64.Mem.Rip(k))
            try PipeStoreGpr(e, d_loc, r11, w64)
        }
        .UnboxFloat64 {
            // Int32 word -> cvtsi2sd32; else double word -> movq to xmm.
            try PipeLoadGpr(e, f, r11, a_loc, w64)
            is_dbl := e.NewLabel()
            done := e.NewLabel()
            k_lim := e.Const64(word.DoubleLimit)
            e.AluRM(masm_x64.AluOp.Cmp, w64, r11, masm_x64.Mem.Rip(k_lim))
            e.JccRelax(masm_x64.Cond.B, is_dbl)
            if v3 {
                e.Vcvtsi2sdXR(w32, x15, x15, r11)
            } else {
                e.Cvtsi2sdXR(w32, x15, r11)
            }
            e.JmpRelax(done)
            e.Bind(is_dbl)
            if v3 {
                e.VmovdXR(w64, x15, r11)
            } else {
                e.MovdXR(w64, x15, r11)
            }
            e.Bind(done)
            try PipeStoreXmm(e, d_loc, x15)
        }
        .UnboxBit {
            try PipeLoadGpr(e, f, r11, a_loc, w64)
            k := e.Const64(word.True)
            e.AluRM(masm_x64.AluOp.Cmp, w64, r11, masm_x64.Mem.Rip(k))
            e.SetccR(masm_x64.Cond.E, r11)
            e.MovzxRR(w32, r11, masm_x64.Width.W8, r11)
            try PipeStoreGpr(e, d_loc, r11, w32)
        }
        _ { fail layout.CompileError.Internal() }
    }
}

// Emits a tag test on value word in `r11`, returning the x86 `Cond` that holds iff `r11` matches `kind`.
// Clobbers `r11` and arithmetic flags!
PipeEmitTagCond(e: mut masm_x64.Enc, kind: helios_ir.TagKind): masm_x64.Cond {
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    r11 := masm_x64.Gpr.R11
    return match kind {
        .Double {
            k := e.Const64(word.DoubleLimit)
            e.AluRM(masm_x64.AluOp.Cmp, w64, r11, masm_x64.Mem.Rip(k))
            masm_x64.Cond.B
        }
        .Number {
            k := e.Const64(word.NumberLimit)
            e.AluRM(masm_x64.AluOp.Cmp, w64, r11, masm_x64.Mem.Rip(k))
            masm_x64.Cond.B
        }
        .Int32 {
            e.ShiftRI(masm_x64.ShiftOp.Shr, w64, r11, 32)
            e.AluRI(masm_x64.AluOp.Cmp, w32, r11, Trunc[i32](word.HiInt32))
            masm_x64.Cond.E
        }
        .Object {
            e.ShiftRI(masm_x64.ShiftOp.Shr, w64, r11, 32)
            e.AluRI(masm_x64.AluOp.Cmp, w32, r11, Trunc[i32](word.HiObject))
            masm_x64.Cond.E
        }
        .String {
            e.ShiftRI(masm_x64.ShiftOp.Shr, w64, r11, 32)
            e.AluRI(masm_x64.AluOp.Cmp, w32, r11, Trunc[i32](word.HiString))
            masm_x64.Cond.E
        }
        .Symbol {
            e.ShiftRI(masm_x64.ShiftOp.Shr, w64, r11, 32)
            e.AluRI(masm_x64.AluOp.Cmp, w32, r11, Trunc[i32](word.HiSymbol))
            masm_x64.Cond.E
        }
        .BigInt {
            e.ShiftRI(masm_x64.ShiftOp.Shr, w64, r11, 32)
            e.AluRI(masm_x64.AluOp.Cmp, w32, r11, Trunc[i32](word.HiBigInt))
            masm_x64.Cond.E
        }
        .Undefined {
            k := e.Const64(word.Undefined)
            e.AluRM(masm_x64.AluOp.Cmp, w64, r11, masm_x64.Mem.Rip(k))
            masm_x64.Cond.E
        }
        .Null {
            k := e.Const64(word.Null)
            e.AluRM(masm_x64.AluOp.Cmp, w64, r11, masm_x64.Mem.Rip(k))
            masm_x64.Cond.E
        }
        .Nullish {
            // `word.Undefined` (..0) and `word.Null` (..1) differ only in bit 0!
            k := e.Const64(word.Undefined)
            e.AluRM(masm_x64.AluOp.Sub, w64, r11, masm_x64.Mem.Rip(k))
            e.AluRI(masm_x64.AluOp.Cmp, w64, r11, 1)
            masm_x64.Cond.Be
        }
        .Boolean {
            // `word.False` (..2) and `word.True` (..3)!
            k := e.Const64(word.False)
            e.AluRM(masm_x64.AluOp.Sub, w64, r11, masm_x64.Mem.Rip(k))
            e.AluRI(masm_x64.AluOp.Cmp, w64, r11, 1)
            masm_x64.Cond.Be
        }
        .Hole {
            k := e.Const64(word.Hole)
            e.AluRM(masm_x64.AluOp.Cmp, w64, r11, masm_x64.Mem.Rip(k))
            masm_x64.Cond.E
        }
        .Sentinel {
            e.AluRI(masm_x64.AluOp.Cmp, w64, r11, -2)
            masm_x64.Cond.Ae
        }
        .Term {
            e.AluRI(masm_x64.AluOp.Cmp, w64, r11, -1)
            masm_x64.Cond.E
        }
        .Reference {
            e.ShiftRI(masm_x64.ShiftOp.Shr, w64, r11, 48)
            e.AluRI(masm_x64.AluOp.Sub, w32, r11, Trunc[i32](word.RefBase >> 48))
            e.AluRI(masm_x64.AluOp.Cmp, w32, r11, Trunc[i32]((word.RefSpan >> 48) - 1))
            masm_x64.Cond.Be
        }
    }
}

// ---- TagMacro (`TagTest`, `ToBoolean`, `TypeOf`) ----

PipeEmitTagMacro(ctx: mut PipeEmitCtx, ii: u32): layout.CompileError!void {
    ins := ctx.f.InstAt(ii)
    op := Cast[helios_ir.Op](Trunc[u16](ins.imm & 0xFFFF))
    tag_imm := Trunc[u8]((ins.imm >> 16) & 0xFF)
    f := ctx.f
    al := ctx.al
    v3 := ctx.opts.features.Has(cpu.Feature.Avx2)
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    r11 := masm_x64.Gpr.R11
    r14 := masm_x64.Gpr.R14
    r15 := masm_x64.Gpr.R15
    x15 := masm_x64.Xmm.X15
    a_loc := al.OperandLoc(f, ii, 0)
    d_loc := al.OperandLoc(f, ii, 1)

    if op == helios_ir.Op.TypeOf {
        ctx.code.enc.MovMR(w64, PipeRspMem(PipeAuxTmp0Off), r15)
        try PipeLoadGpr(mut ctx.code.enc, f, r11, a_loc, w64)
        ctx.code.enc.MovMR(w64, PipeRspMem(PipeAuxTmp1Off), r11)
        PipeEmitLeafCallFromTmps(ctx, HeliosClusterTypeOf, 2)
        try PipeStoreGpr(mut ctx.code.enc, d_loc, r11, w64)
        return
    }
    e := mut ctx.code.enc
    match op {
        .TagTest {
            if int(tag_imm) >= helios_ir.TagKindCount {
                fail layout.CompileError.Verify()
            }
            try PipeLoadGpr(e, f, r11, a_loc, w64)
            cc := PipeEmitTagCond(e, Cast[helios_ir.TagKind](tag_imm))
            e.SetccR(cc, r11)
            e.MovzxRR(w32, r11, masm_x64.Width.W8, r11)
            try PipeStoreGpr(e, d_loc, r11, w32)
        }
        .ToBoolean {
            // Exact ECMA-262 7.1.2 `ToBoolean` + `[[IsHTMLDDA]]` (B.3.6).
            try PipeLoadGpr(e, f, r11, a_loc, w64)
            e.MovMR(w64, PipeRspMem(PipeAuxTmp0Off), r11)
            ret_true := e.NewLabel()
            ret_false := e.NewLabel()
            done := e.NewLabel()
            not_dbl := e.NewLabel()
            not_int := e.NewLabel()
            not_obj := e.NewLabel()
            not_str := e.NewLabel()

            // 1. Double (`w < DoubleLimit`): true iff `!NaN && x != 0.0`.
            k_dlim := e.Const64(word.DoubleLimit)
            e.AluRM(masm_x64.AluOp.Cmp, w64, r11, masm_x64.Mem.Rip(k_dlim))
            e.JccRelax(masm_x64.Cond.Ae, not_dbl)
            if v3 {
                e.VmovdXR(w64, x15, r11)
                e.VexUnRR(masm_x64.VecUn.Ucomisd, masm_x64.VecLen.L128, x15, x15)
            } else {
                e.MovdXR(w64, x15, r11)
                e.SseUnRR(masm_x64.VecUn.Ucomisd, x15, x15)
            }
            e.JccRelax(masm_x64.Cond.P, ret_false)
            k_abs := e.Const64(0x7FFF_FFFF_FFFF_FFFF)
            e.AluRM(masm_x64.AluOp.And, w64, r11, masm_x64.Mem.Rip(k_abs))
            e.TestRR(w64, r11, r11)
            e.JccRelax(masm_x64.Cond.Ne, ret_true)
            e.JmpRelax(ret_false)

            // 2. Int32 (`w < NumberLimit`): true iff low 32 bits != 0.
            e.Bind(not_dbl)
            k_nlim := e.Const64(word.NumberLimit)
            e.AluRM(masm_x64.AluOp.Cmp, w64, r11, masm_x64.Mem.Rip(k_nlim))
            e.JccRelax(masm_x64.Cond.Ae, not_int)
            e.TestRR(w32, r11, r11)
            e.JccRelax(masm_x64.Cond.Ne, ret_true)
            e.JmpRelax(ret_false)

            // 3. Specials (`True`, `False`, `Undefined`, `Null`): `w == word.True` -> true; else if `< RefBase` -> false.
            e.Bind(not_int)
            k_true := e.Const64(word.True)
            e.AluRM(masm_x64.AluOp.Cmp, w64, r11, masm_x64.Mem.Rip(k_true))
            e.JccRelax(masm_x64.Cond.E, ret_true)
            k_ref := e.Const64(word.RefBase)
            e.AluRM(masm_x64.AluOp.Cmp, w64, r11, masm_x64.Mem.Rip(k_ref))
            e.JccRelax(masm_x64.Cond.B, ret_false)

            // 4. Object: check `ShapeRecord.flags & ShapeFlagIsHtmlDda == 0`!
            e.ShiftRI(masm_x64.ShiftOp.Shr, w64, r11, 32)
            e.AluRI(masm_x64.AluOp.Cmp, w32, r11, Trunc[i32](word.HiObject))
            e.JccRelax(masm_x64.Cond.Ne, not_obj)
            e.MovRM(w32, r11, PipeRspMem(PipeAuxTmp0Off))
            e.MovRM(w32, r11, masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)))
            e.AluRI(masm_x64.AluOp.And, w32, r11, 0x00FF_FFFF)
            e.ShiftRI(masm_x64.ShiftOp.Shl, w64, r11, ShapeRecShift)
            e.AluRM(masm_x64.AluOp.Add, w64, r11, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxShapeTable)))
            e.TestMI(masm_x64.Width.W16, masm_x64.Mem.Plus(r11, ShapeRecFlagsOff), i32(shape.ShapeFlagIsHtmlDda))
            e.JccRelax(masm_x64.Cond.E, ret_true)
            e.JmpRelax(ret_false)

            // 5. String: true iff `StrUnits != 0`.
            e.Bind(not_obj)
            e.AluRI(masm_x64.AluOp.Cmp, w32, r11, Trunc[i32](word.HiString))
            e.JccRelax(masm_x64.Cond.Ne, not_str)
            e.MovRM(w32, r11, PipeRspMem(PipeAuxTmp0Off))
            e.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S8, Trunc[i32](layout.StrUnits)), 0)
            e.JccRelax(masm_x64.Cond.Ne, ret_true)
            e.JmpRelax(ret_false)

            // 6. BigInt: true iff `OffLimbCount != 0`; Symbol: always true.
            e.Bind(not_str)
            e.AluRI(masm_x64.AluOp.Cmp, w32, r11, Trunc[i32](word.HiBigInt))
            e.JccRelax(masm_x64.Cond.Ne, ret_true)
            e.MovRM(w32, r11, PipeRspMem(PipeAuxTmp0Off))
            e.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S8, BigIntLimbCountOff), 0)
            e.JccRelax(masm_x64.Cond.Ne, ret_true)

            e.Bind(ret_false)
            e.AluRR(masm_x64.AluOp.Xor, w32, r11, r11)
            e.JmpRelax(done)
            e.Bind(ret_true)
            e.MovRI(w32, r11, 1)
            e.Bind(done)
            try PipeStoreGpr(e, d_loc, r11, w32)
        }
        _ { fail layout.CompileError.Internal() }
    }
}

// ---- CheckGuard (all 7 remaining guard ops) ----

PipeEmitCheckGuard(ctx: mut PipeEmitCtx, ii: u32): layout.CompileError!void {
    ins := ctx.f.InstAt(ii)
    desc := ctx.exits.DescriptorOf(ii)
    if desc == helios_ir.NoMachIndex || int(desc) >= ctx.exit_labels.Len() || ins.node == helios_ir.NoNode {
        fail layout.CompileError.Verify()
    }
    ctx.exit_used[int(desc)] = true
    ex_lbl := ctx.exit_labels[int(desc)]
    op := ctx.g.Op(ins.node)
    e := mut ctx.code.enc
    f := ctx.f
    al := ctx.al
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    r11 := masm_x64.Gpr.R11
    r14 := masm_x64.Gpr.R14
    r15 := masm_x64.Gpr.R15
    a_loc := al.OperandLoc(f, ii, 0)

    match op {
        .CheckTag {
            if ins.imm >= u64(Trunc[u32](helios_ir.TagKindCount)) {
                fail layout.CompileError.Verify()
            }
            try PipeLoadGpr(e, f, r11, a_loc, w64)
            cc := PipeEmitTagCond(e, Cast[helios_ir.TagKind](Trunc[u8](ins.imm)))
            // Exit when condition does NOT hold (`cc ^ 1`).
            e.JccRelax(Cast[masm_x64.Cond](u8(cc) ^ 1), ex_lbl)
        }
        .CheckElementsKind {
            try PipeLoadGpr(e, f, r11, a_loc, w32)
            e.MovzxRM(w32, r11, masm_x64.Width.W8, masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S8, Trunc[i32](layout.ObjAux8)))
            e.AluRI(masm_x64.AluOp.And, w32, r11, i32(cage.KindMask))
            e.AluRI(masm_x64.AluOp.Cmp, w32, r11, Trunc[i32](ins.imm))
            e.JccRelax(masm_x64.Cond.Ne, ex_lbl)
        }
        .CheckNotHole {
            try PipeLoadGpr(e, f, r11, a_loc, w64)
            k := e.Const64(word.Hole)
            e.AluRM(masm_x64.AluOp.Cmp, w64, r11, masm_x64.Mem.Rip(k))
            e.JccRelax(masm_x64.Cond.E, ex_lbl)
        }
        .CheckFunction {
            // `a` is Tagged (closure value word): check Object tag + function_index == imm!
            try PipeLoadGpr(e, f, r11, a_loc, w64)
            e.MovMR(w64, PipeRspMem(PipeAuxTmp0Off), r11)
            e.ShiftRI(masm_x64.ShiftOp.Shr, w64, r11, 32)
            e.AluRI(masm_x64.AluOp.Cmp, w32, r11, Trunc[i32](word.HiObject))
            e.JccRelax(masm_x64.Cond.Ne, ex_lbl)
            e.MovRM(w32, r11, PipeRspMem(PipeAuxTmp0Off))
            e.TestRR(w32, r11, r11)
            e.JccRelax(masm_x64.Cond.E, ex_lbl)
            e.AluMI(masm_x64.AluOp.Cmp, w64, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxShapeTable)), 0)
            e.JccRelax(masm_x64.Cond.E, ex_lbl)
            e.MovRM(w32, r11, masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)))
            e.AluRI(masm_x64.AluOp.And, w32, r11, HeliosShapeIndexMask)
            e.ShiftRI(masm_x64.ShiftOp.Shl, w64, r11, HeliosShapeSlotShift)
            e.AluRM(masm_x64.AluOp.Add, w64, r11, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxShapeTable)))
            e.MovzxRM(w32, r11, masm_x64.Width.W16, masm_x64.Mem.Plus(r11, HeliosShapeInstTypeDisp))
            e.AluRI(masm_x64.AluOp.Sub, w32, r11, HeliosInstanceFunction)
            e.AluRI(masm_x64.AluOp.Cmp, w32, r11, HeliosCallableDirectRange)
            e.JccRelax(masm_x64.Cond.A, ex_lbl)
            e.MovRM(w32, r11, PipeRspMem(PipeAuxTmp0Off))
            e.MovRM(w32, r11, masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S8, Trunc[i32](layout.ClosureFunctionIndex)))
            e.AluRI(masm_x64.AluOp.And, w32, r11, Trunc[i32](layout.DescriptorIndexMask))
            e.AluRI(masm_x64.AluOp.Cmp, w32, r11, Trunc[i32](ins.imm))
            e.JccRelax(masm_x64.Cond.Ne, ex_lbl)
        }
        .CheckSameRealm {
            // `a` is Tagged closure: check `[r14 + idx*8 + OffFunctionRealm] == [[r15 + CxRealm] + RealmIndex]`.
            try PipeLoadGpr(e, f, r11, a_loc, w32)
            e.MovRM(w32, r11, masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S8, ClosureRealmOff))
            // During builtin installation FunctionOwner can be implicit.
            // Only accept a zero owner for a checked builtin in subspace
            // zero when the active record is itself the primary record.
            done := e.NewLabel()
            if ins.imm != 0 {
                explicit := e.NewLabel()
                e.TestRR(w32, r11, r11)
                e.Jcc(masm_x64.Cond.Ne, explicit)
                try PipeLoadGpr(e, f, r11, a_loc, w32)
                e.MovRM(w32, r11, masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)))
                e.AluRI(masm_x64.AluOp.And, w32, r11, HeliosShapeIndexMask)
                e.ShiftRI(masm_x64.ShiftOp.Shl, w64, r11, HeliosShapeSlotShift)
                e.AluRM(masm_x64.AluOp.Add, w64, r11, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxShapeTable)))
                e.MovzxRM(w32, r11, masm_x64.Width.W16, masm_x64.Mem.Plus(r11, ShapeRecSubspaceOff))
                e.TestRR(w32, r11, r11)
                e.JccRelax(masm_x64.Cond.Ne, ex_lbl)
                e.MovRM(w64, r11, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxRealm)))
                e.AluRM(masm_x64.AluOp.Cmp, w64, r11, masm_x64.Mem.Plus(r11, Trunc[i32](layout.RealmPrimary)))
                e.JccRelax(masm_x64.Cond.Ne, ex_lbl)
                e.Jmp(done)
                e.Bind(explicit)
            }
            e.MovMR(w32, PipeRspMem(PipeAuxTmp0Off), r11)
            e.MovRM(w64, r11, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxRealm)))
            e.MovRM(w32, r11, masm_x64.Mem.Plus(r11, Trunc[i32](layout.RealmIndex)))
            e.AluRM(masm_x64.AluOp.Cmp, w32, r11, PipeRspMem(PipeAuxTmp0Off))
            e.JccRelax(masm_x64.Cond.Ne, ex_lbl)
            e.Bind(done)
        }
        .CheckNotDetached {
            // `a` is TypedArray Index32: load `OffTaBuffer` (Object), check `OffBufferMeta & FlagBufferDetached == 0`.
            try PipeLoadGpr(e, f, r11, a_loc, w32)
            e.MovRM(w32, r11, masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S8, TaBufferOff))
            e.TestRR(w32, r11, r11)
            e.JccRelax(masm_x64.Cond.E, ex_lbl)
            e.TestMI(w32, masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S8, BufMetaOff), BufDetachedMask)
            e.JccRelax(masm_x64.Cond.Ne, ex_lbl)
        }
        .CheckBrandRange {
            // `a` is Index32: verify `ShapeRecord.instance_type == InstanceNativeClass` and internal word 0
            // `class_id` (`[r14 + a*8 + OffNativeClassMeta] & 0xFFFF_FFFF`) lies in `[lo, hi]` (`06 B10/B11`).
            lo := Trunc[u32](ins.imm >> 32)
            hi := Trunc[u32](ins.imm & 0xFFFF_FFFF)
            if hi < lo {
                e.JmpRelax(ex_lbl)
            } else {
                span := hi -% lo
                e.AluMI(masm_x64.AluOp.Cmp, w64, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxShapeTable)), 0)
                e.JccRelax(masm_x64.Cond.E, ex_lbl)
                try PipeLoadGpr(e, f, r11, a_loc, w32)
                e.MovRM(w32, r11, masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)))
                e.AluRI(masm_x64.AluOp.And, w32, r11, HeliosShapeIndexMask)
                e.ShiftRI(masm_x64.ShiftOp.Shl, w64, r11, ShapeRecShift)
                e.AluRM(masm_x64.AluOp.Add, w64, r11, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxShapeTable)))
                e.MovzxRM(w32, r11, masm_x64.Width.W16, masm_x64.Mem.Plus(r11, ShapeRecInstanceOff))
                e.AluRI(masm_x64.AluOp.Cmp, w32, r11, NativeClassInstType)
                e.JccRelax(masm_x64.Cond.Ne, ex_lbl)
                try PipeLoadGpr(e, f, r11, a_loc, w32)
                e.MovRM(w32, r11, masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S8, NativeClassMetaDisp))
                if lo != 0 {
                    e.AluRI(masm_x64.AluOp.Sub, w32, r11, Trunc[i32](lo))
                }
                e.AluRI(masm_x64.AluOp.Cmp, w32, r11, Trunc[i32](span))
                e.JccRelax(masm_x64.Cond.A, ex_lbl)
            }
        }
        _ { fail layout.CompileError.Internal() }
    }
}

// ---- GlobalMacro (`DataAddr`, `LoadGlobal`, `StoreGlobal`, `LoadIntrinsic`, `LoadShapePrototype`, `StringLength`, `StringCodeUnit`) ----

PipeEmitGlobalMacro(ctx: mut PipeEmitCtx, ii: u32): layout.CompileError!void {
    ins := ctx.f.InstAt(ii)
    op := ctx.g.Op(ins.node)
    f := ctx.f
    al := ctx.al
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    r11 := masm_x64.Gpr.R11
    r14 := masm_x64.Gpr.R14
    r15 := masm_x64.Gpr.R15

    if op == helios_ir.Op.StringCodeUnit {
        // Fast inline path for flat ASCII strings; fallback leaf helper for non-ASCII WTF-8, ropes and slices.
        s_loc := al.OperandLoc(f, ii, 0)
        i_loc := al.OperandLoc(f, ii, 1)
        d_loc := al.OperandLoc(f, ii, 2)
        slow := ctx.code.enc.NewLabel()
        done := ctx.code.enc.NewLabel()
        try PipeLoadGpr(mut ctx.code.enc, f, r11, s_loc, w32)
        ctx.code.enc.MovMR(w64, PipeRspMem(PipeAuxTmp1Off), r11)
        try PipeLoadGpr(mut ctx.code.enc, f, r11, i_loc, w32)
        ctx.code.enc.MovMR(w64, PipeRspMem(PipeAuxTmp2Off), r11)
        ctx.code.enc.MovRM(w32, r11, PipeRspMem(PipeAuxTmp1Off))
        masm.EmitFlatAsciiIndex(mut ctx.code.enc, slow)
        ctx.code.enc.ShiftRI(masm_x64.ShiftOp.Shl, w64, r11, 3)
        ctx.code.enc.AluRM(masm_x64.AluOp.Add, w64, r11, PipeRspMem(PipeAuxTmp2Off))
        ctx.code.enc.MovzxRM(w32, r11, masm_x64.Width.W8, masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S1, Trunc[i32](layout.StrData)))
        ctx.code.enc.JmpRelax(done)
        ctx.code.enc.Bind(slow)
        ctx.code.enc.MovMR(w64, PipeRspMem(PipeAuxTmp0Off), r15)
        ctx.code.enc.MovRM(w32, r11, PipeRspMem(PipeAuxTmp1Off))
        ctx.code.enc.MovMR(w64, PipeRspMem(PipeAuxTmp1Off), r11)
        ctx.code.enc.MovRM(w32, r11, PipeRspMem(PipeAuxTmp2Off))
        ctx.code.enc.MovMR(w64, PipeRspMem(PipeAuxTmp2Off), r11)
        PipeEmitLeafCallFromTmps(ctx, HeliosClusterStrCodeUnit, 3)
        ctx.code.enc.Bind(done)
        try PipeStoreGpr(mut ctx.code.enc, d_loc, r11, w32)
        return
    }
    if op == helios_ir.Op.StoreGlobal {
        v_loc := al.OperandLoc(f, ii, 0)
        is_scope := (ins.imm & helios_ir.GlobalScopeSlotBit) != 0
        raw_slot := ins.imm & ~helios_ir.GlobalScopeSlotBit
        byte_off := raw_slot *% Cast[u64](GlobalCellStride)
        tbl_off := if is_scope { layout.RealmScriptScope } else { layout.RealmGlobalDict }
        non_ref := ins.node != helios_ir.NoNode && int(ins.node) < ctx.g.NodeCount() &&
            ctx.g.InputCount(ins.node) >= 1 && PipeIsStaticNonRef(ctx.g, ctx.g.Input(ins.node, 0))
        slow_gl := ctx.code.enc.NewLabel()
        done_gl := ctx.code.enc.NewLabel()
        // Check active marking (SATB requires logging old global value) and dynamic ref tag only if not statically primitive!
        ctx.code.enc.TestMI(masm_x64.Width.W8, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxBarrierState)), Trunc[i32](barrier.BarrierStateMarkingMask))
        ctx.code.enc.JccRelax(masm_x64.Cond.Ne, slow_gl)
        if !non_ref {
            try PipeLoadGpr(mut ctx.code.enc, f, r11, v_loc, w64)
            ctx.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, w64, r11, 48)
            ctx.code.enc.AluRI(masm_x64.AluOp.Sub, w32, r11, Trunc[i32](word.RefBase >> 48))
            ctx.code.enc.AluRI(masm_x64.AluOp.Cmp, w32, r11, Trunc[i32]((word.RefSpan >> 48) - 1))
            ctx.code.enc.JccRelax(masm_x64.Cond.Be, slow_gl)
        }
        // Fast inline store with ZERO stack spills when `v_loc` is already in a GPR!
        ctx.code.enc.MovRM(w64, r11, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxRealm)))
        ctx.code.enc.MovRM(w64, r11, masm_x64.Mem.Plus(r11, Trunc[i32](tbl_off)))
        var dst_mem := masm_x64.Mem.At(r11)
        if byte_off != 0 {
            if byte_off <= 0x7FFF_FFFF {
                dst_mem = masm_x64.Mem.Plus(r11, Trunc[i32](byte_off))
            } else {
                k := ctx.code.enc.Const64(byte_off)
                ctx.code.enc.AluRM(masm_x64.AluOp.Add, w64, r11, masm_x64.Mem.Rip(k))
            }
        }
        if v_loc.kind == helios_ir.LocKind.Gpr {
            ctx.code.enc.MovMR(w64, dst_mem, PipeMasmGpr(v_loc.Gpr()))
        } else {
            ctx.code.enc.MovMR(w64, PipeRspMem(PipeAuxTmp0Off), masm_x64.Gpr.Rax)
            try PipeLoadGpr(mut ctx.code.enc, f, masm_x64.Gpr.Rax, v_loc, w64)
            ctx.code.enc.MovMR(w64, dst_mem, masm_x64.Gpr.Rax)
            ctx.code.enc.MovRM(w64, masm_x64.Gpr.Rax, PipeRspMem(PipeAuxTmp0Off))
        }
        ctx.code.enc.JmpRelax(done_gl)
        // Slow helper: `HeliosClusterStoreGlobalRef(cx, slot, val)` updates cell, SATB, and `trusted_rem`.
        ctx.code.enc.Bind(slow_gl)
        try PipeLoadGpr(mut ctx.code.enc, f, r11, v_loc, w64)
        ctx.code.enc.MovMR(w64, PipeRspMem(PipeAuxTmp2Off), r11)
        ctx.code.enc.MovMR(w64, PipeRspMem(PipeAuxTmp0Off), r15)
        ctx.code.enc.MovImm64(r11, Trunc[i64](ins.imm))
        ctx.code.enc.MovMR(w64, PipeRspMem(PipeAuxTmp1Off), r11)
        PipeEmitLeafCallFromTmps(ctx, HeliosClusterStoreGlobalRef, 3)
        ctx.code.enc.Bind(done_gl)
        return
    }
    e := mut ctx.code.enc
    match op {
        .DataAddr {
            a_loc := al.OperandLoc(f, ii, 0)
            d_loc := al.OperandLoc(f, ii, 1)
            try PipeLoadGpr(e, f, r11, a_loc, w64)
            dc := e.Abs64(masm_x64.RelocKind.Abs64Cluster, HeliosClusterDataCage)
            e.AluRM(masm_x64.AluOp.Add, w64, r11, masm_x64.Mem.Rip(dc))
            try PipeStoreGpr(e, d_loc, r11, w64)
        }
        .LoadGlobal {
            d_loc := al.OperandLoc(f, ii, 0)
            is_scope := (ins.imm & helios_ir.GlobalScopeSlotBit) != 0
            raw_slot := ins.imm & ~helios_ir.GlobalScopeSlotBit
            byte_off := raw_slot *% Cast[u64](GlobalCellStride)
            tbl_off := if is_scope { layout.RealmScriptScope } else { layout.RealmGlobalDict }
            e.MovRM(w64, r11, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxRealm)))
            e.MovRM(w64, r11, masm_x64.Mem.Plus(r11, Trunc[i32](tbl_off)))
            if byte_off <= 0x7FFF_FFFF {
                e.MovRM(w64, r11, masm_x64.Mem.Plus(r11, Trunc[i32](byte_off)))
            } else {
                k := e.Const64(byte_off)
                e.AluRM(masm_x64.AluOp.Add, w64, r11, masm_x64.Mem.Rip(k))
                e.MovRM(w64, r11, masm_x64.Mem.At(r11))
            }
            try PipeStoreGpr(e, d_loc, r11, w64)
        }
        .LoadIntrinsic {
            d_loc := al.OperandLoc(f, ii, 0)
            byte_off := Cast[u64](layout.RealmIntrinsics) +% (ins.imm *% Cast[u64](layout.RealmIntrinsicBytes))
            e.MovRM(w64, r11, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxRealm)))
            e.MovRM(w64, r11, masm_x64.Mem.Plus(r11, Trunc[i32](byte_off)))
            try PipeStoreGpr(e, d_loc, r11, w64)
        }
        .LoadShapePrototype {
            // Use the checked shape ID, never an index from the cage. Reload
            // the tagged holder from trusted memory to follow a moving GC.
            d_loc := al.OperandLoc(f, ii, 0)
            rec_off := (Trunc[i32](ins.imm) & HeliosShapeIndexMask) << ShapeRecShift
            no_table := e.NewLabel()
            e.MovRM(w64, r11, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxShapeTable)))
            e.TestRR(w64, r11, r11)
            e.JccRelax(masm_x64.Cond.E, no_table)
            e.MovRM(w64, r11, masm_x64.Mem.Plus(r11, rec_off +% ShapeRecPrototypeOff))
            e.Bind(no_table)
            try PipeStoreGpr(e, d_loc, r11, w64)
        }
        .StringLength {
            s_loc := al.OperandLoc(f, ii, 0)
            d_loc := al.OperandLoc(f, ii, 1)
            try PipeLoadGpr(e, f, r11, s_loc, w32)
            e.MovRM(w32, r11, masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S8, Trunc[i32](layout.StrUnits)))
            try PipeStoreGpr(e, d_loc, r11, w32)
        }
        _ { fail layout.CompileError.Internal() }
    }
}

// ---- MemMacro (TypedArrays with DataCageBase, 4B scale-4 elements, Float64 fields, dual-spill mem ops) ----
