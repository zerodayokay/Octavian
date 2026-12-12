// Why: Guards in unrolled loops can branch without writing a temporary boolean.
// What: Tag checks and the signed zero check for integer multiplication.
// How: Fuse only adjacent predicate, test and exit instructions with a dead
// result and no intervening moves. Keep all deoptimization inputs intact.

import helios_ir
import layout
import masm_x64
import oct_heap.word

// A successful overflow check makes a zero product equivalent to at
// least one zero input. Reuse the product only if the exact operands
// and result are still in their registers after that check.
PipeCheckedProduct(f: &helios_ir.MachFunc, al: &helios_ir.MachAlloc, k: int, ii: u32): ?masm_x64.Gpr {
    if k < 2 || f.InstAt(ii - 2).op != u16(MopX64.Imul32) { return none }
    guard := f.InstAt(ii - 1)
    if guard.op != u16(MopX64.ExitIf) || guard.imm != u64(u8(masm_x64.Cond.O)) ||
        al.MovesAt(helios_ir.PointAfter(ii - 2)).Len() != 0 ||
        al.MovesAt(helios_ir.PointBefore(ii - 1)).Len() != 0 ||
        al.MovesAt(helios_ir.PointAfter(ii - 1)).Len() != 0 ||
        al.MovesAt(helios_ir.PointBefore(ii)).Len() != 0 {
        return none
    }
    m := f.Operands(ii - 2)
    p := f.Operands(ii)
    if m.Len() != 3 || m[1].vreg != p[0].vreg || m[2].vreg != p[1].vreg {
        return none
    }
    dst := al.OperandLoc(f, ii - 2, 0)
    if dst.kind != helios_ir.LocKind.Gpr || dst.Gpr() == helios_ir.Gpr.R11 || IselBadLocation(dst) {
        return none
    }
    for j in 0..2 {
        input := al.OperandLoc(f, ii, j)
        if input.Same(dst) || !input.Same(al.OperandLoc(f, ii - 2, j + 1)) { return none }
    }
    return some(PipeMasmGpr(dst.Gpr()))
}

PipeTryEmitGuard3Op(ctx: mut PipeEmitCtx, blk: &helios_ir.MachBlock, k: int, ii: u32): layout.CompileError!bool {
    if k + 2 >= int(blk.ninsts) {
        return false
    }
    f := ctx.f
    al := ctx.al
    ins0 := f.InstAt(ii)
    mul := ins0.op == u16(MopX64.IntDivMod) && ins0.imm == u64(u16(helios_ir.Op.Int32MulNotMinusZero))
    if !mul && ins0.op != u16(MopX64.TagMacro) {
        return false
    }
    ins1 := f.InstAt(ii + 1)
    ins2 := f.InstAt(ii + 2)
    if ins1.op != u16(MopX64.Test32) || ins2.op != u16(MopX64.ExitIf) || ins2.imm != u64(u8(masm_x64.Cond.E)) {
        return false
    }
    if al.MovesAt(helios_ir.PointAfter(ii)).Len() != 0 ||
        al.MovesAt(helios_ir.PointBefore(ii + 1)).Len() != 0 ||
        al.MovesAt(helios_ir.PointAfter(ii + 1)).Len() != 0 ||
        al.MovesAt(helios_ir.PointBefore(ii + 2)).Len() != 0 {
        return false
    }
    ops0 := f.Operands(ii)
    ops1 := f.Operands(ii + 1)
    ops2 := f.Operands(ii + 2)
    d := if mul { 2 } else { 1 }
    if ops0.Len() != d + 1 || ops1.Len() != 2 {
        return false
    }
    a_loc := al.OperandLoc(f, ii, 0)
    d_loc := al.OperandLoc(f, ii, d)
    if a_loc.kind != helios_ir.LocKind.Gpr || d_loc.kind != helios_ir.LocKind.Gpr ||
        a_loc.Gpr() == helios_ir.Gpr.R11 || d_loc.Gpr() == helios_ir.Gpr.R11 ||
        (!mul && a_loc.Same(d_loc)) || IselBadLocation(a_loc) || IselBadLocation(d_loc) {
        return false
    }
    if !ops1[0].loc.Same(d_loc) || !ops1[1].loc.Same(d_loc) {
        return false
    }
    // J27 soundness: `d_loc` must not hold any live value in `ExitIf`'s frame-state operands or a sunk box source.
    for ko in 0..ops2.Len() {
        if al.OperandLoc(f, ii + 2, ko).Same(d_loc) {
            return false
        }
    }
    if PipeLazyBoxSourceGprAtExit(f, al, ctx.lazy_boxes, ii + 2, PipeMasmGpr(d_loc.Gpr())) {
        return false
    }
    // `d_vreg` must be dead after `ExitIf` (no subsequent instruction or move reads the 0/1 bool result).
    d_vreg := ops0[d].vreg
    pa := helios_ir.PointAfter(ii + 2)
    if !al.LocationAt(d_vreg, pa).IsNone() {
        return false
    }
    for m in al.MovesAt(pa) {
        if m.src.Same(d_loc) {
            return false
        }
    }
    desc := ctx.exits.DescriptorOf(ii + 2)
    if desc == helios_ir.NoMachIndex || int(desc) >= ctx.exit_labels.Len() {
        return false
    }
    a_gpr := PipeMasmGpr(a_loc.Gpr())
    if mul {
        b_loc := al.OperandLoc(f, ii, 1)
        if b_loc.kind != helios_ir.LocKind.Gpr || b_loc.Gpr() == helios_ir.Gpr.R11 || IselBadLocation(b_loc) {
            return false
        }
        // Neither input is overwritten. A zero operand needs a sign test
        // on the other input. Both non-zero operands skip the cold arms.
        b_gpr := PipeMasmGpr(b_loc.Gpr())
        exit_lbl := try PipeExitLabelFor(ctx, ii + 2, false)
        e := mut ctx.code.enc
        done := e.NewLabel()
        w := masm_x64.Width.W32
        if product := PipeCheckedProduct(f, al, k, ii) {
            e.TestRR(w, product, product)
            e.JccRelax(masm_x64.Cond.Ne, done)
            e.TestRR(w, a_gpr, a_gpr)
            e.JccRelax(masm_x64.Cond.L, exit_lbl)
            e.TestRR(w, b_gpr, b_gpr)
            e.JccRelax(masm_x64.Cond.L, exit_lbl)
            e.Bind(done)
            return true
        }
        check_b := e.NewLabel()
        e.TestRR(w, a_gpr, a_gpr)
        e.JccRelax(masm_x64.Cond.E, check_b)
        e.TestRR(w, b_gpr, b_gpr)
        e.JccRelax(masm_x64.Cond.Ne, done)
        e.TestRR(w, a_gpr, a_gpr)
        e.JccRelax(masm_x64.Cond.L, exit_lbl)
        e.JmpRelax(done)
        e.Bind(check_b)
        e.TestRR(w, b_gpr, b_gpr)
        e.JccRelax(masm_x64.Cond.L, exit_lbl)
        e.Bind(done)
        return true
    }
    op0 := Cast[helios_ir.Op](Trunc[u16](ins0.imm & 0xFFFF))
    if op0 != helios_ir.Op.TagTest {
        return false
    }
    tag_imm := Trunc[u8]((ins0.imm >> 16) & 0xFF)
    if int(tag_imm) >= helios_ir.TagKindCount {
        return false
    }
    hi_word := match Cast[helios_ir.TagKind](tag_imm) {
        .Int32 { word.HiInt32 }
        .Object { word.HiObject }
        .String { word.HiString }
        .Symbol { word.HiSymbol }
        .BigInt { word.HiBigInt }
        _ { return false }
    }
    exit_lbl := try PipeExitLabelFor(ctx, ii + 2, false)
    d_gpr := PipeMasmGpr(d_loc.Gpr())
    e := mut ctx.code.enc
    e.MovRR(masm_x64.Width.W64, d_gpr, a_gpr)
    e.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, d_gpr, 32)
    e.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, d_gpr, Trunc[i32](hi_word))
    e.JccRelax(masm_x64.Cond.Ne, exit_lbl)
    if ctx.elem_base_valid && d_gpr == ctx.elem_base_gpr {
        ctx.elem_base_valid = false
    }
    return true
}
