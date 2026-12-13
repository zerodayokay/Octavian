// Advance an engine-private packed iterator while its original receiver
// shape still proves that the next key is present.

import layout
import masm_x64
import oct_exec.ic
import oct_heap.word

const IteratorObjectOff: i32 = Trunc[i32](layout.ElemsHeaderBytes) + ic.ForInObject * Trunc[i32](layout.LumenCellBytes)
const IteratorPosOff: i32 = Trunc[i32](layout.ElemsHeaderBytes) + ic.ForInPos * Trunc[i32](layout.LumenCellBytes)
const IteratorShapeOff: i32 = Trunc[i32](layout.ElemsHeaderBytes) + ic.ForInShape * Trunc[i32](layout.LumenCellBytes)

// The fast state has no prefix slack or unused tail capacity. A different
// layout is legal and goes through ForInNextAt.
Glint.IteratorStore(mut self, state: i32, slow: Label) {
    self.LoadCell(Gpr.Rax, state)
    self.GuardObjectCagePtr(Gpr.R9, Gpr.Rax, Gpr.Rcx, slow)
    self.GuardElementsAnyStore(Gpr.R8, Gpr.R9, Gpr.Rdx, slow)
    self.code.enc.MovzxRM(Width.W32, Gpr.Rdx, Width.W8, Mem.Plus(Gpr.R9, Trunc[i32](layout.ObjAux8)))
    self.code.enc.AluRI(AluOp.And, Width.W32, Gpr.Rdx, GlintAux8ElemsKindMask)
    self.code.enc.AluRI(AluOp.Cmp, Width.W32, Gpr.Rdx, Trunc[i32](layout.ElemsKindPackedAny))
    self.Jcc(Cond.Ne, slow)
    self.code.enc.AluMI(AluOp.Cmp, Width.W32, Mem.Plus(Gpr.R8, Trunc[i32](layout.ElemsStart)), 0)
    self.Jcc(Cond.Ne, slow)
    self.code.enc.MovRM(Width.W32, Gpr.Rax, Mem.Plus(Gpr.R8, Trunc[i32](layout.ElemsLength)))
    self.code.enc.AluRI(AluOp.Cmp, Width.W32, Gpr.Rax, ic.ForInKeys)
    self.Jcc(Cond.L, slow)
    self.code.enc.AluRM(AluOp.Cmp, Width.W32, Gpr.Rax, Mem.Plus(Gpr.R8, Trunc[i32](layout.ElemsCapacity)))
    self.Jcc(Cond.Ne, slow)
}

// On success r8 holds the validated backing array, edx the current position.
Glint.IteratorPosition(mut self, exhausted: Label, slow: Label) {
    high := Trunc[i32](layout.ValueHighHalf)
    self.code.enc.AluMI(AluOp.Cmp, Width.W32, Mem.Plus(Gpr.R8, IteratorPosOff + high), Trunc[i32](word.HiInt32))
    self.Jcc(Cond.Ne, slow)
    self.code.enc.MovRM(Width.W32, Gpr.Rdx, Mem.Plus(Gpr.R8, IteratorPosOff))
    self.code.enc.AluRI(AluOp.Cmp, Width.W32, Gpr.Rdx, ic.ForInKeys)
    self.Jcc(Cond.L, slow)
    self.BoundsCheckMask(Gpr.Rdx, Gpr.Rax, Gpr.Rax, Gpr.R10, Gpr.Rcx, exhausted)
    self.code.enc.AluMI(AluOp.Cmp, Width.W32, Mem.Plus(Gpr.R8, IteratorShapeOff + high), Trunc[i32](word.HiInt32))
    self.Jcc(Cond.Ne, slow)
    self.code.enc.MovRM(Width.W32, Gpr.R10, Mem.Plus(Gpr.R8, IteratorShapeOff))
    self.code.enc.TestRR(Width.W32, Gpr.R10, Gpr.R10)
    self.Jcc(Cond.E, slow)
    self.code.enc.MovRM(Width.W64, Gpr.Rax, Mem.Plus(Gpr.R8, IteratorObjectOff))
    self.GuardObjectCagePtr(Gpr.R9, Gpr.Rax, Gpr.Rcx, slow)
    self.code.enc.AluRM(AluOp.Cmp, Width.W32, Gpr.R10, Mem.Plus(Gpr.R9, Trunc[i32](layout.ObjShapeId)))
    self.Jcc(Cond.Ne, slow)
}

/// On deletion, exotic enumeration, or an active marking barrier, keep
/// both registers and the cursor intact for the generic iterator. Its
/// return value encodes whether to branch to the exhaustion target.
export Glint.ForInNext(mut self, op: u16, ops: &Operands) {
    exhausted := ops.target[2]
    state := ops.cell[1]
    dst := ops.cell[0]
    slow := self.NewLabel()
    next := self.NewLabel()
    self.IteratorStore(state, slow)
    self.IteratorPosition(exhausted, slow)
    self.code.enc.MovRM(Width.W64, Gpr.Rax, Mem.Indexed(Gpr.R8, Gpr.Rdx, Scale.S8, Trunc[i32](layout.ElemsHeaderBytes)))
    self.TestHigh(Gpr.Rax, Gpr.Rcx, word.HiString, slow)
    self.code.enc.StepR(masm_x64.StepOp.Inc, Width.W32, Gpr.Rdx)
    self.BoxInt32(Gpr.R9, Gpr.Rdx)
    self.GuardPreStoreBarrier(Gpr.R8, Gpr.R9, Gpr.R10, slow)
    self.code.enc.MovMR(Width.W64, Mem.Plus(Gpr.R8, IteratorPosOff), Gpr.R9)
    self.StoreCell(dst, Gpr.Rax)
    self.Jmp(next)
    self.Bind(slow)
    _ = self.CallGeneric(op, ops)
    self.code.enc.TestRR(Width.W32, Gpr.Rax, Gpr.Rax)
    self.Jcc(Cond.Ne, exhausted)
    self.Bind(next)
}
