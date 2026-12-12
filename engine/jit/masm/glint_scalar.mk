// Scalar comparisons and reads from the lexical closure do not need an
// exit to the interpreter. Leave coercion, dynamic storage and errors to
// the generic operation, which sees the original unmodified registers.

import layout
import masm_x64
import oct_heap.word
import oct_object.closure

/// Store a verified public, pinned atom as a tagged string. Record the
/// atom relocation, so code installation can remap the cage index.
export Glint.StoreAtomCell(mut self, dst: i32, atom: u32) {
    if self.Cell(dst) {
        self.code.enc.MovMImm32(masm_x64.RelocKind.Imm32Atom, Width.W32, Mem.Plus(Gpr.Rbx, dst), Trunc[i32](atom))
        self.code.enc.MovMI(Width.W32, Mem.Plus(Gpr.Rbx, dst + Trunc[i32](layout.ValueHighHalf)), Trunc[i32](word.HiString))
    }
}

/// With a tagged Int32, singleton or object on the left, raw equality
/// works against any tagged right operand. Doubles (including two NaNs or
/// mixed representations of zero), strings and BigInts can require more.
export Glint.StrictEquality(mut self, op: u16, ops: &Operands, equal: bool) {
    dst := ops.cell[0]
    lhs := ops.cell[1]
    rhs := ops.cell[2]
    if !self.Cell(dst) || !self.Cell(lhs) || !self.Cell(rhs) { return }
    d := self.Defer(op, ops)
    high := Trunc[i32](layout.ValueHighHalf)
    self.code.enc.MovRM(Width.W32, Gpr.Rcx, Mem.Plus(Gpr.Rbx, lhs + high))
    self.code.enc.AluRI(AluOp.Cmp, Width.W32, Gpr.Rcx, Trunc[i32](word.HiInt32))
    self.Jcc(Cond.B, d.entry)
    self.code.enc.AluRI(AluOp.Cmp, Width.W32, Gpr.Rcx, Trunc[i32](word.HiString))
    self.Jcc(Cond.Ae, d.entry)
    self.code.enc.AluMI(AluOp.Cmp, Width.W32, Mem.Plus(Gpr.Rbx, rhs + high), Trunc[i32](word.HiInt32))
    self.Jcc(Cond.B, d.entry)
    self.LoadCell(Gpr.Rcx, lhs)
    self.code.enc.AluRM(AluOp.Cmp, Width.W64, Gpr.Rcx, Mem.Plus(Gpr.Rbx, rhs))
    self.code.enc.MovAbs(Gpr.Rax, GlintFalseBits)
    self.code.enc.MovAbs(Gpr.Rdx, GlintTrueBits)
    self.code.enc.CmovRR(if equal { Cond.E } else { Cond.Ne }, Width.W64, Gpr.Rax, Gpr.Rdx)
    self.StoreCell(dst, Gpr.Rax)
    self.Bind(d.resume)
}

/// LV7 verifies the kind and index of each lexical read. An overflowing
/// closure holds a list in its first slot, even for a read of slot zero.
/// LV14 leaves imports and TDZ checks to the checked load operation.
export Glint.LoadCapture(mut self, op: u16, ops: &Operands, count: int, cell: bool) {
    slot := ops.imm[1]
    if slot < 0 || slot >= i64(count) || count > Cast[int](closure.MaxInlineCaptures) {
        _ = self.CallGeneric(op, ops)
        return
    }
    d := self.Defer(op, ops)
    self.TestCellHigh(Trunc[i32](layout.LumenCallee), word.HiObject, d.entry)
    self.LoadCellU32(Gpr.Rax, Trunc[i32](layout.LumenCallee))
    self.code.enc.TestRR(Width.W32, Gpr.Rax, Gpr.Rax)
    self.Jcc(Cond.E, d.entry)
    off := Trunc[i32](closure.CaptureOffset(Trunc[u32](slot)))
    self.code.enc.MovRM(Width.W64, Gpr.Rcx, Mem.Indexed(Gpr.R14, Gpr.Rax, Scale.S8, off))
    if cell {
        self.GuardObjectCagePtr(Gpr.Rax, Gpr.Rcx, Gpr.Rdx, d.entry)
        self.code.enc.MovRM(Width.W64, Gpr.Rcx, Mem.Plus(Gpr.Rax, Trunc[i32](layout.CaptureCellValue)))
    }
    dst := ops.cell[0]
    self.StoreCell(dst, Gpr.Rcx)
    self.Bind(d.resume)
}
