// GetKeyed on a flat ASCII primitive can read the agent's cached result
// without crossing into the VM. Only an existing character in a populated
// slot is a hit. In particular a missing property can consult the prototype.

import layout
import masm_x64
import oct_heap.cage
import oct_heap.word
import oct_object.string

PipeAsciiIndex(e: mut masm_x64.Enc, off: i32, slow: masm_x64.Label, done: masm_x64.Label) {
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    rbp := masm_x64.Gpr.Rbp
    rax := masm_x64.Gpr.Rax
    rcx := masm_x64.Gpr.Rcx
    rdx := masm_x64.Gpr.Rdx
    r8 := masm_x64.Gpr.R8
    r14 := masm_x64.Gpr.R14
    r15 := masm_x64.Gpr.R15
    key := off + i32(layout.FrameWordBytes)
    e.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Plus(rbp, off + IndexTagOff), Trunc[i32](word.HiString))
    e.JccRelax(masm_x64.Cond.Ne, slow)
    e.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Plus(rbp, key + IndexTagOff), Trunc[i32](word.HiInt32))
    e.JccRelax(masm_x64.Cond.Ne, slow)
    e.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxInterrupt)), 0)
    e.JccRelax(masm_x64.Cond.Ne, slow)
    e.MovRM(w64, r8, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxAsciiUnits)))
    e.TestRR(w64, r8, r8)
    e.JccRelax(masm_x64.Cond.E, slow)
    e.MovRM(w32, rax, masm_x64.Mem.Plus(rbp, off))
    e.MovRM(w32, rcx, masm_x64.Mem.Plus(rbp, key))
    e.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Indexed(r14, rax, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)), PipeFormFlat)
    e.JccRelax(masm_x64.Cond.Ne, slow)
    e.TestMI(masm_x64.Width.W8, masm_x64.Mem.Indexed(r14, rax, masm_x64.Scale.S8, Trunc[i32](layout.ObjAux8)), i32(string.FlagAscii))
    e.JccRelax(masm_x64.Cond.E, slow)
    e.MovRM(w32, rdx, masm_x64.Mem.Indexed(r14, rax, masm_x64.Scale.S8, Trunc[i32](layout.StrByteLen)))
    IndexBelow(e, rcx, rdx, slow)
    e.Lea(w64, rax, masm_x64.Mem.Indexed(rcx, rax, masm_x64.Scale.S8, Trunc[i32](layout.StrData)))
    mask := e.Const64(cage.UsableCageSize -% 1)
    e.AluRM(masm_x64.AluOp.And, w64, rax, masm_x64.Mem.Rip(mask))
    e.MovzxRM(w32, rax, masm_x64.Width.W8, masm_x64.Mem.Indexed(r14, rax, masm_x64.Scale.S1, IselNoDisp))
    // The source is in the cage. Keep every control-dependent address into
    // the trusted root array bounded, even on a mispredicted ASCII guard.
    e.AluRI(masm_x64.AluOp.Cmp, w32, rax, layout.AsciiUnitMask)
    e.JccRelax(masm_x64.Cond.A, slow)
    e.AluRI(masm_x64.AluOp.And, w32, rax, layout.AsciiUnitMask)
    e.MovRM(w64, rax, masm_x64.Mem.Indexed(r8, rax, masm_x64.Scale.S8, IselNoDisp))
    empty := e.Const64(word.Undefined)
    e.AluRM(masm_x64.AluOp.Cmp, w64, rax, masm_x64.Mem.Rip(empty))
    e.JccRelax(masm_x64.Cond.Ne, done)
}
