// The generic bytecode shim has already staged its operands. Complete a
// leaf operation in volatile registers or leave every operand unchanged
// for the exact same bytecode exit, including pending polls.

import layout
import masm_x64
import oct_heap.word
import oct_object.string

GuardFlatUtf8(e: mut masm_x64.Enc, off: i32, str_idx: masm_x64.Gpr, slow: masm_x64.Label) {
    w := masm_x64.Width.W32
    rbp := masm_x64.Gpr.Rbp
    r14 := masm_x64.Gpr.R14
    e.AluMI(masm_x64.AluOp.Cmp, w, masm_x64.Mem.Plus(rbp, off + IndexTagOff), Trunc[i32](word.HiString))
    e.JccRelax(masm_x64.Cond.Ne, slow)
    e.MovRM(w, str_idx, masm_x64.Mem.Plus(rbp, off))
    e.AluMI(masm_x64.AluOp.Cmp, w, masm_x64.Mem.Indexed(r14, str_idx, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)), PipeFormFlat)
    e.JccRelax(masm_x64.Cond.Ne, slow)
    e.TestMI(masm_x64.Width.W8, masm_x64.Mem.Indexed(r14, str_idx, masm_x64.Scale.S8, Trunc[i32](layout.ObjAux8)), i32(string.FlagUtf8))
    e.JccRelax(masm_x64.Cond.E, slow)
}

// Valid UTF-8 has only one encoding for a given string. A nonempty flat
// payload is rounded up to a full word. Shift away any padding before
// comparing, even though most allocators initialize the tail to zero.
PipeShortEqual(e: mut masm_x64.Enc, off: i32, negate: bool, slow: masm_x64.Label, done: masm_x64.Label) {
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    rax := masm_x64.Gpr.Rax
    rcx := masm_x64.Gpr.Rcx
    rdx := masm_x64.Gpr.Rdx
    r14 := masm_x64.Gpr.R14
    r15 := masm_x64.Gpr.R15
    eq := e.NewLabel()
    neq := e.NewLabel()
    e.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxInterrupt)), 0)
    e.JccRelax(masm_x64.Cond.Ne, slow)
    GuardFlatUtf8(e, off, rax, slow)
    GuardFlatUtf8(e, off + i32(layout.FrameWordBytes), rdx, slow)
    e.MovRM(w32, rcx, masm_x64.Mem.Indexed(r14, rax, masm_x64.Scale.S8, Trunc[i32](layout.StrByteLen)))
    e.AluRM(masm_x64.AluOp.Cmp, w32, rcx, masm_x64.Mem.Indexed(r14, rdx, masm_x64.Scale.S8, Trunc[i32](layout.StrByteLen)))
    e.JccRelax(masm_x64.Cond.Ne, neq)
    e.TestRR(w32, rcx, rcx)
    e.JccRelax(masm_x64.Cond.E, eq)
    e.AluRI(masm_x64.AluOp.Cmp, w32, rcx, i32(layout.FrameWordBytes))
    e.JccRelax(masm_x64.Cond.A, slow)
    e.MovRM(w64, rax, masm_x64.Mem.Indexed(r14, rax, masm_x64.Scale.S8, Trunc[i32](layout.StrData)))
    e.AluRM(masm_x64.AluOp.Xor, w64, rax, masm_x64.Mem.Indexed(r14, rdx, masm_x64.Scale.S8, Trunc[i32](layout.StrData)))
    // x64 masks the shift count to 6 bits, so (-length * 8) mod 64
    // discards high padding bytes and leaves a full word untouched.
    e.UnaryR(masm_x64.UnOp.Neg, w32, rcx)
    e.ShiftRI(masm_x64.ShiftOp.Shl, w32, rcx, 3)
    e.ShiftRCl(masm_x64.ShiftOp.Shl, w64, rax)
    e.TestRR(w64, rax, rax)
    e.JccRelax(masm_x64.Cond.E, eq)
    e.Bind(neq)
    e.MovImm64(rax, Trunc[i64](word.BoxBool(negate)))
    e.JmpRelax(done)
    e.Bind(eq)
    e.MovImm64(rax, Trunc[i64](word.BoxBool(!negate)))
    e.JmpRelax(done)
}

// All strings of at most nine decimal digits fit a nonnegative Int32.
// Signs, separators and non-decimal forms go through StringToNumber.
const DecimalSmallDigits: i32 = 9
const DecimalBase: i32 = 10
const DecimalZeroByte: i32 = 0x30

PipeShortDecimal(e: mut masm_x64.Enc, off: i32, slow: masm_x64.Label, done: masm_x64.Label) {
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    rax := masm_x64.Gpr.Rax
    rcx := masm_x64.Gpr.Rcx
    rdx := masm_x64.Gpr.Rdx
    r8 := masm_x64.Gpr.R8
    r14 := masm_x64.Gpr.R14
    r15 := masm_x64.Gpr.R15
    next := e.NewLabel()
    emit := e.NewLabel()
    e.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxInterrupt)), 0)
    e.JccRelax(masm_x64.Cond.Ne, slow)
    GuardFlatUtf8(e, off, rdx, slow)
    e.MovRM(w32, rcx, masm_x64.Mem.Indexed(r14, rdx, masm_x64.Scale.S8, Trunc[i32](layout.StrByteLen)))
    e.AluRI(masm_x64.AluOp.Cmp, w32, rcx, DecimalSmallDigits)
    e.JccRelax(masm_x64.Cond.A, slow)
    e.AluRR(masm_x64.AluOp.Xor, w32, rax, rax)
    e.TestRR(w32, rcx, rcx)
    e.JccRelax(masm_x64.Cond.E, emit)
    e.Lea(w64, rdx, masm_x64.Mem.Indexed(r14, rdx, masm_x64.Scale.S8, Trunc[i32](layout.StrData)))
    e.Bind(next)
    e.MovzxRM(w32, r8, masm_x64.Width.W8, masm_x64.Mem.Plus(rdx, IselNoDisp))
    e.AluRI(masm_x64.AluOp.Sub, w32, r8, DecimalZeroByte)
    e.AluRI(masm_x64.AluOp.Cmp, w32, r8, DecimalBase)
    e.JccRelax(masm_x64.Cond.Ae, slow)
    e.ImulRRI(w32, rax, rax, DecimalBase)
    e.AluRR(masm_x64.AluOp.Add, w32, rax, r8)
    e.AluRI(masm_x64.AluOp.Add, w64, rdx, 1)
    e.AluRI(masm_x64.AluOp.Sub, w32, rcx, 1)
    e.JccRelax(masm_x64.Cond.Ne, next)
    e.Bind(emit)
    tag := e.Const64(word.BoxInt32(0))
    e.AluRM(masm_x64.AluOp.Or, w64, rax, masm_x64.Mem.Rip(tag))
    e.JmpRelax(done)
}
