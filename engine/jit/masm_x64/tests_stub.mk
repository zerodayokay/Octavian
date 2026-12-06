// Why: Verifies that stub mode (`Enc.NewStub`) rejects writes to `rbx`, `rbp`, `r14`, `r15`, and `rsp` while permitting reads and memory stores through them.
// What: Unit tests sweeping every integer form in stub mode, checking `rsp` refusal, and verifying `Asm` refusal over a stub-mode `Enc`.
// How: Tests every register/memory/immediate/one-operand form from `tests_forms.mk` and confirms `Fault.PinnedWrite` with zero emitted bytes on forbidden writes.

const Pinned: [4]Gpr = [Gpr.Rbx, Gpr.Rbp, Gpr.R14, Gpr.R15]

// The registers stub mode refuses to write: the pinned ones and rsp.
const StubRefused: [5]Gpr = [Gpr.Rbx, Gpr.Rbp, Gpr.R14, Gpr.R15, Gpr.Rsp]

// The sample immediate of the stub checks: it fits every width.
const StubImm: i32 = 5

// IsCmp is true for the ALU operation that writes no register.
IsCmp(op: AluOp): bool {
    return op == AluOp.Cmp
}

// RRForm.WritesFirst is true when the form writes its first register; Xchg also writes its second.
RRForm.WritesFirst(&self): bool {
    return match self {
        .Test | .Bt { false }
        .Alu(op) { !IsCmp(*op) }
        _ { true }
    }
}

RRForm.WritesSecond(&self): bool {
    return match self {
        .Xchg { true }
        _ { false }
    }
}

RMForm.Writes(&self): bool {
    return match self {
        .Alu(op) { !IsCmp(*op) }
        _ { true }
    }
}

MRForm.Writes(&self): bool {
    return match self {
        .Xchg | .Xadd { true }
        _ { false }
    }
}

IForm.WritesReg(&self): bool {
    return match self {
        .Test | .Bt { false }
        .Alu(op) { !IsCmp(*op) }
        _ { true }
    }
}

OneForm.WritesReg(&self): bool {
    return match self {
        .Unary(op) { *op == UnOp.Not || *op == UnOp.Neg }
        .Push | .Jmp | .Call { false }
        _ { true }
    }
}

// Obeys is true when a stub-mode encoder did what stub mode requires of one form: refused it with nothing emitted
// (a locked form's prefix included) when it writes a pinned register, else emitted it.
Obeys(e: &Enc, refused: bool): bool {
    if refused {
        return e.Failure() == Fault.PinnedWrite && e.Offset() == 0
    }
    return e.Failure() == Fault.None && e.Offset() > 0
}

// StubRegForms checks every register, register and register, memory form on every pinned register.
StubRegForms(a: &Arena, fs: &Forms, p: Gpr): bool {
    for f in fs.rr.Items() {
        for w in AllWidths {
            if !f.WidthOk(w) {
                continue
            }
            var e := Enc.NewStub(a)
            f.Emit(mut e, w, p, Gpr.Rax)
            var e2 := Enc.NewStub(a)
            f.Emit(mut e2, w, Gpr.Rax, p)
            if !Obeys(&e, f.WritesFirst()) || !Obeys(&e2, f.WritesSecond()) {
                return false
            }
        }
    }
    for f in fs.rm.Items() {
        for w in AllWidths {
            if !f.WidthOk(w) {
                continue
            }
            // rsp is never an index, so it is only the base of its operand.
            m := if p == Gpr.Rsp { Mem.Plus(p, DispWord) } else { Mem.Indexed(p, p, Scale.S8, DispWord) }
            var e := Enc.NewStub(a)
            f.Emit(mut e, w, p, m)
            // A load into rax through the pinned base and index only reads them.
            var e2 := Enc.NewStub(a)
            f.Emit(mut e2, w, Gpr.Rax, m)
            if !Obeys(&e, f.Writes()) || !Obeys(&e2, false) {
                return false
            }
        }
    }
    return true
}

// StubImul checks the three-operand imul on pinned register p, which the IForm table's rows do not (their
// destination is Rsi or R13): it writes its first register, also with a memory source, and only reads its second.
StubImul(a: &Arena, p: Gpr): bool {
    for w in [Width.W16, Width.W32, Width.W64] {
        var e := Enc.NewStub(a)
        e.ImulRMI(w, p, Mem.At(Gpr.Rax), StubImm)
        var e2 := Enc.NewStub(a)
        e2.ImulRRI(w, Gpr.Rax, p, StubImm)
        if !Obeys(&e, true) || !Obeys(&e2, false) {
            return false
        }
    }
    return true
}

// StubOtherForms checks every memory, register, immediate and one-operand form on pinned register p.
StubOtherForms(a: &Arena, fs: &Forms, p: Gpr): bool {
    for f in fs.mr.Items() {
        for w in AllWidths {
            var e := Enc.NewStub(a)
            f.Emit(mut e, w, Mem.Plus(p, DispWord), p)
            if f.WidthOk(w) && !Obeys(&e, f.Writes()) {
                return false
            }
        }
    }
    for f in fs.imm.Items() {
        for w in AllWidths {
            var e := Enc.NewStub(a)
            f.EmitR(mut e, w, p, StubImm)
            var e2 := Enc.NewStub(a)
            f.EmitM(mut e2, w, Mem.At(p), StubImm)
            if f.WidthOk(w) && (!Obeys(&e, f.WritesReg()) || !Obeys(&e2, false)) {
                return false
            }
        }
    }
    for f in fs.one.Items() {
        for w in AllWidths {
            var s := Asm(enc: Enc.NewStub(a))
            f.EmitR(mut s, w, p)
            var s2 := Asm(enc: Enc.NewStub(a))
            f.EmitM(mut s2, w, Mem.At(p))
            if f.IsCall() {
                // An Asm around a stub-mode Enc refuses a call whatever its operand.
                if s.enc.Failure() != Fault.BadForm || s2.enc.Failure() != Fault.BadForm || s.enc.Offset() != 0 {
                    return false
                }
                continue
            }
            if f.WidthOk(w, false) && !Obeys(&s.enc, f.WritesReg()) {
                return false
            }
            if f.WidthOk(w, true) && !Obeys(&s2.enc, false) {
                return false
            }
        }
    }
    return true
}

OneForm.IsCall(&self): bool {
    return match self {
        .Call { true }
        _ { false }
    }
}

test "masm_x64 J21: stub mode refuses every write to rbx, rbp, r14 and r15 and allows every read" (sys: &System) {
    a := sys.arena
    fs := try AllForms(a)
    for p in StubRefused {
        Assert(IsPinned(p) == (p != Gpr.Rsp))
        Assert(StubRegForms(a, &fs, p))
        Assert(StubOtherForms(a, &fs, p))
        Assert(StubImul(a, p))
        var e := Enc.NewStub(a)
        e.MovImm64(p, 1)
        Assert(Obeys(&e, true))
        e = Enc.NewStub(a)
        e.MovAbs(p, 1)
        Assert(Obeys(&e, true))
        e = Enc.NewStub(a)
        e.PopR(p)
        Assert(Obeys(&e, true))
        e = Enc.NewStub(a)
        e.PushR(p)
        Assert(Obeys(&e, false))
        // A refusal is sticky: a later allowed form emits nothing.
        e = Enc.NewStub(a)
        e.MovRR(Width.W64, p, Gpr.Rax)
        e.MovRR(Width.W64, Gpr.Rax, p)
        Assert(Obeys(&e, true))
    }
    // r13 (the IC stub's r0), r12 and every other register are not pinned.
    for i in 0..16 {
        r := RegAt(i)
        Assert(IsPinned(r) == (r == Gpr.Rbx || r == Gpr.Rbp || r == Gpr.R14 || r == Gpr.R15))
        var e := Enc.NewStub(a)
        e.MovRR(Width.W64, r, Gpr.Rax)
        Assert(Obeys(&e, IsPinned(r) || r == Gpr.Rsp))
    }
}

test "masm_x64 L-399: stub mode refuses explicit writes to rsp and keeps push and pop of other registers" (sys: &System) {
    a := sys.arena
    // Each explicit write the ruling names: mov, add, sub, lea, xchg and pop into rsp.
    var e := Enc.NewStub(a)
    e.MovRR(Width.W64, Gpr.Rsp, Gpr.Rax)
    Assert(Obeys(&e, true))
    e = Enc.NewStub(a)
    e.AluRI(AluOp.Add, Width.W64, Gpr.Rsp, DispWord)
    Assert(Obeys(&e, true))
    e = Enc.NewStub(a)
    e.AluRI(AluOp.Sub, Width.W64, Gpr.Rsp, DispWord)
    Assert(Obeys(&e, true))
    e = Enc.NewStub(a)
    e.Lea(Width.W64, Gpr.Rsp, Mem.Plus(Gpr.Rsp, DispWord))
    Assert(Obeys(&e, true))
    e = Enc.NewStub(a)
    e.XchgRR(Width.W64, Gpr.Rax, Gpr.Rsp)
    Assert(Obeys(&e, true))
    e = Enc.NewStub(a)
    e.PopR(Gpr.Rsp)
    Assert(Obeys(&e, true))
    // Reading rsp, addressing through it and comparing it stay allowed, and so do push and pop of other registers.
    e = Enc.NewStub(a)
    e.MovRR(Width.W64, Gpr.Rax, Gpr.Rsp)
    e.MovRM(Width.W64, Gpr.Rax, Mem.Plus(Gpr.Rsp, DispWord))
    e.AluRR(AluOp.Cmp, Width.W64, Gpr.Rsp, Gpr.Rax)
    e.PushR(Gpr.Rax)
    e.PopR(Gpr.Rcx)
    e.PushR(Gpr.Rsp)
    Assert(Emitted(&e, b"\x48\x89\xE0\x48\x8B\x44\x24\x08\x48\x39\xC4\x50\x59\x54"))
    // Outside stub mode rsp is written as any register.
    var g := Enc.New(a)
    g.AluRI(AluOp.Sub, Width.W64, Gpr.Rsp, DispWord)
    g.PopR(Gpr.Rsp)
    Assert(Emitted(&g, b"\x48\x83\xEC\x08\x5C"))
}

test "masm_x64 J21: outside stub mode the pinned registers are written, and Asm calls" (sys: &System) {
    a := sys.arena
    for p in Pinned {
        var s := Asm.New(a)
        Assert(!s.enc.IsStub())
        s.enc.MovRR(Width.W64, p, Gpr.Rax)
        s.enc.PopR(p)
        s.CallR(p)
        s.CallM(Mem.Plus(p, DispWord))
        Assert(s.enc.Failure() == Fault.None && s.enc.Offset() > 0)
    }
    Assert(Enc.NewStub(a).IsStub())
}
