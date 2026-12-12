// Primitive string reads. The IC validates the method lookup, while
// the call independently validates the function after evaluating arguments.

import layout
import masm_x64
import oct_exec.ic
import oct_heap.word
import oct_object.realm
import oct_object.string

const StringPrototypeOff: i32 = Trunc[i32](layout.RealmIntrinsics + layout.RealmIntrinsicBytes * Cast[int](realm.IntrinsicIndex(realm.IntrinsicId.StringProto)))

// Every string form stores its length in UTF-16 code units. Objects,
// including String wrappers and proxies, still use the property IC.
Glint.StringLength(mut self, dst: i32, recv: i32, d: Deferred) {
    object := self.NewLabel()
    self.TestCellHigh(recv, word.HiString, object)
    self.LoadCellU32(Gpr.Rax, recv)
    self.code.enc.TestRR(Width.W32, Gpr.Rax, Gpr.Rax)
    self.Jcc(Cond.E, d.entry)
    self.code.enc.MovRM(Width.W32, Gpr.Rax, Mem.Indexed(Gpr.R14, Gpr.Rax, Scale.S8, Trunc[i32](layout.StrUnits)))
    self.StoreInt32Cell(dst, Gpr.Rax)
    self.Jmp(d.resume)
    self.Bind(object)
}

// NamedSite has left the active realm in rcx. Only the immediate
// prototype's own data slots use this arm. Read the live slot even
// when its shape has not changed since the last access.
Glint.StringPrototypeSlot(mut self, recv: i32, ready: Label, miss: Label) {
    object := self.NewLabel()
    self.TestCellHigh(recv, word.HiString, object)
    self.code.enc.AluMI(AluOp.Cmp, Width.W8, Mem.Plus(Gpr.R8, PropKind), i32(ic.PropKindStringProto))
    self.Jcc(Cond.Ne, miss)
    self.code.enc.MovRM(Width.W64, Gpr.Rax, Mem.Plus(Gpr.Rcx, StringPrototypeOff))
    self.GuardObjectCagePtr(Gpr.R9, Gpr.Rax, Gpr.Rcx, miss)
    self.code.enc.MovRM(Width.W32, Gpr.Rdx, Mem.Plus(Gpr.R9, Trunc[i32](layout.ObjShapeId)))
    self.code.enc.AluRM(AluOp.Cmp, Width.W32, Gpr.Rdx, Mem.Plus(Gpr.R8, PropFirstShape))
    self.Jcc(Cond.Ne, miss)
    self.code.enc.MovRM(Width.W32, Gpr.Rdx, Mem.Plus(Gpr.R8, PropByteOff))
    self.Jmp(ready)
    self.Bind(object)
}

/// Resolve the string index in r11 to flat ASCII, retaining the index in
/// r11. T6/T14 permit a flattened rope to forward to a flat string that
/// was itself interned. An atom is final, so two hops suffice.
export EmitFlatAsciiIndex(e: mut masm_x64.Enc, miss: Label) {
    flat := e.NewLabel()
    idx := Gpr.R11
    form := Mem.Indexed(Gpr.R14, idx, Scale.S8, Trunc[i32](layout.ObjShapeId))
    for _ in 0..2 {
        e.AluMI(AluOp.Cmp, Width.W32, form, Trunc[i32](string.FormFlat))
        e.JccShort(Cond.E, flat)
        e.AluMI(AluOp.Cmp, Width.W32, form, Trunc[i32](string.FormThin))
        e.Jcc(Cond.Ne, miss)
        e.MovRM(Width.W32, idx, Mem.Indexed(Gpr.R14, idx, Scale.S8, Trunc[i32](layout.StrRef)))
        e.TestRR(Width.W32, idx, idx)
        e.Jcc(Cond.E, miss)
    }
    e.AluMI(AluOp.Cmp, Width.W32, form, Trunc[i32](string.FormFlat))
    e.Jcc(Cond.Ne, miss)
    e.Bind(flat)
    e.TestMI(Width.W8, Mem.Indexed(Gpr.R14, idx, Scale.S8, Trunc[i32](layout.ObjAux8)), i32(string.FlagAscii))
    e.Jcc(Cond.E, miss)
}

// edx holds the actual closure function index. Leave it intact if
// a user function has replaced the builtin. Only flat ASCII strings
// support a byte load here. Other forms retain the full UTF-16 lookup.
Glint.StringCharCodeAt(mut self, builtin: u32, dst: i32, recv: i32, arg: i32, d: Deferred) {
    other := self.NewLabel()
    out_of_bounds := self.NewLabel()
    self.code.enc.AluRImm32(masm_x64.RelocKind.Imm32Function, AluOp.Cmp, Width.W32, Gpr.Rdx, Trunc[i32](builtin))
    self.Jcc(Cond.Ne, other)
    self.TestCellHigh(recv, word.HiString, d.entry)
    self.TestCellHigh(arg, word.HiInt32, d.entry)
    self.LoadCellU32(Gpr.R11, recv)
    self.code.enc.TestRR(Width.W32, Gpr.R11, Gpr.R11)
    self.Jcc(Cond.E, d.entry)
    self.code.enc.MovRM(Width.W32, Gpr.Rax, Mem.Indexed(Gpr.R14, Gpr.R11, Scale.S8, Trunc[i32](layout.StrUnits)))
    self.LoadCellU32(Gpr.Rdx, arg)
    self.BoundsCheckMask(Gpr.Rdx, Gpr.Rax, Gpr.Rax, Gpr.R10, Gpr.Rcx, out_of_bounds)
    EmitFlatAsciiIndex(mut self.code.enc, d.entry)
    self.DecodeCageIndex(Gpr.R11, Gpr.R11)
    self.code.enc.MovzxRM(Width.W32, Gpr.Rax, Width.W8, Mem.Indexed(Gpr.R11, Gpr.Rdx, Scale.S1, Trunc[i32](layout.StrData)))
    self.StoreInt32Cell(dst, Gpr.Rax)
    self.Jmp(d.resume)
    self.Bind(out_of_bounds)
    self.code.enc.MovAbs(Gpr.Rax, Trunc[i64](word.CanonicalNaN))
    self.StoreCell(dst, Gpr.Rax)
    self.Jmp(d.resume)
    self.Bind(other)
}
