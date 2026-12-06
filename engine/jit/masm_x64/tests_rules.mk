// Why: Tests byte-exact x86-64 encoding rules (REX, ModRM, SIB, `disp8`, `imm8`, `MovImm64`, `xchg`, `nop`, `lock`) and encoder fault stickiness.
// What: Unit tests for `Enc.Refuse`, REX/SIB/disp8 boundaries, `ShortImm` and `rax` short forms, `Lock` validation, `OutOfMemory` preservation, and `BadForm` stickiness.
// How: Asserts exact byte sequences for edge cases invisible to disassembly alone and verifies that refused forms emit zero bytes.

import std.mem

// Emitted is true when e emitted exactly want and recorded no failure.
Emitted(e: &Enc, want: []u8): bool {
    got := e.Bytes()
    if e.Failure() != Fault.None || got.Len() != want.Len() {
        return false
    }
    for i in 0..want.Len() {
        if got[i] != want[i] {
            return false
        }
    }
    return true
}

test "masm_x64: Enc.Refuse records the first refusal in the one sticky fault; Finish then fails with no code" (sys: &System) {
    a := sys.arena
    var e := Enc.New(a)
    e.Refuse(Fault.None)
    e.Refuse(Fault.Finished)
    Assert(e.Failure() == Fault.None)
    e.Ret()
    e.Refuse(Fault.PinnedWrite)
    e.Refuse(Fault.BadForm)
    e.Ret()
    // The first refusal wins, nothing is emitted after it, and the buffer reads as empty.
    Assert(e.Failure() == Fault.PinnedWrite && e.Offset() == 1 && e.Bytes().Len() == 0)
    Assert(!Fin(mut e) && e.Bytes().Len() == 0 && e.Failure() == Fault.PinnedWrite)
    // After Finish a refusal leaves the code object.
    var f := Enc.New(a)
    f.Ret()
    Assert(Fin(mut f))
    f.Refuse(Fault.BadForm)
    Assert(f.Failure() == Fault.Finished && f.Bytes().Len() == 1 && f.Bytes()[0] == 0xC3)
}

// Refused is true when e recorded f and emitted nothing.
Refused(e: &Enc, f: Fault): bool {
    return e.Failure() == f && e.Offset() == 0
}

test "masm_x64 3.3: REX exactly for r8-r15, 64-bit size and the byte registers spl, bpl, sil, dil" (sys: &System) {
    a := sys.arena
    var e := Enc.New(a)
    e.MovRR(Width.W64, Gpr.Rax, Gpr.Rbx)
    Assert(Emitted(&e, b"\x48\x89\xD8"))
    e = Enc.New(a)
    e.MovRR(Width.W32, Gpr.Rax, Gpr.Rbx)
    Assert(Emitted(&e, b"\x89\xD8"))
    e = Enc.New(a)
    e.MovRR(Width.W32, Gpr.R8, Gpr.Rax)
    Assert(Emitted(&e, b"\x41\x89\xC0"))
    e = Enc.New(a)
    e.MovRR(Width.W32, Gpr.Rax, Gpr.R15)
    Assert(Emitted(&e, b"\x44\x89\xF8"))
    e = Enc.New(a)
    e.MovRR(Width.W16, Gpr.Rax, Gpr.Rbx)
    Assert(Emitted(&e, b"\x66\x89\xD8"))
    e = Enc.New(a)
    e.MovRR(Width.W8, Gpr.Rax, Gpr.Rbx)
    Assert(Emitted(&e, b"\x88\xD8"))
    // Without the bare REX, 88 C6 would be `mov dh, al`.
    e = Enc.New(a)
    e.MovRR(Width.W8, Gpr.Rsi, Gpr.Rax)
    Assert(Emitted(&e, b"\x40\x88\xC6"))
    e = Enc.New(a)
    e.SetccR(Cond.E, Gpr.Rdi)
    Assert(Emitted(&e, b"\x40\x0F\x94\xC7"))
    e = Enc.New(a)
    e.MovzxRR(Width.W32, Gpr.Rax, Width.W8, Gpr.Rbp)
    Assert(Emitted(&e, b"\x40\x0F\xB6\xC5"))
    e = Enc.New(a)
    e.MovzxRR(Width.W32, Gpr.Rax, Width.W16, Gpr.Rbp)
    Assert(Emitted(&e, b"\x0F\xB7\xC5"))
}

test "masm_x64 3.3: rsp and r12 bases take a SIB byte; rbp and r13 take a disp8 of 0" (sys: &System) {
    a := sys.arena
    var e := Enc.New(a)
    e.MovRM(Width.W64, Gpr.Rax, Mem.At(Gpr.Rsp))
    Assert(Emitted(&e, b"\x48\x8B\x04\x24"))
    e = Enc.New(a)
    e.MovRM(Width.W64, Gpr.Rax, Mem.At(Gpr.R12))
    Assert(Emitted(&e, b"\x49\x8B\x04\x24"))
    e = Enc.New(a)
    e.MovRM(Width.W64, Gpr.Rax, Mem.At(Gpr.Rbx))
    Assert(Emitted(&e, b"\x48\x8B\x03"))
    e = Enc.New(a)
    e.MovRM(Width.W64, Gpr.Rax, Mem.At(Gpr.Rbp))
    Assert(Emitted(&e, b"\x48\x8B\x45\x00"))
    e = Enc.New(a)
    e.MovRM(Width.W64, Gpr.Rax, Mem.At(Gpr.R13))
    Assert(Emitted(&e, b"\x49\x8B\x45\x00"))
    e = Enc.New(a)
    e.MovRM(Width.W64, Gpr.Rax, Mem.Indexed(Gpr.R13, Gpr.Rcx, Scale.S8, DispZero))
    Assert(Emitted(&e, b"\x49\x8B\x44\xCD\x00"))
    e = Enc.New(a)
    e.MovRM(Width.W64, Gpr.Rax, Mem.Indexed(Gpr.Rax, Gpr.R9, Scale.S4, DispZero))
    Assert(Emitted(&e, b"\x4A\x8B\x04\x88"))
    // V3's cage decode: [r14 + rcx*8 + 8], one instruction.
    e = Enc.New(a)
    e.MovRM(Width.W64, Gpr.Rax, Mem.Indexed(Gpr.R14, Gpr.Rcx, Scale.S8, DispWord))
    Assert(Emitted(&e, b"\x49\x8B\x44\xCE\x08"))
}

test "masm_x64 3.3: disp8 exactly for -128..127, else disp32" (sys: &System) {
    a := sys.arena
    var e := Enc.New(a)
    e.MovMR(Width.W64, Mem.Plus(Gpr.Rbx, DispMax8), Gpr.Rax)
    Assert(Emitted(&e, b"\x48\x89\x43\x7F"))
    e = Enc.New(a)
    e.MovMR(Width.W64, Mem.Plus(Gpr.Rbx, DispMin8), Gpr.Rax)
    Assert(Emitted(&e, b"\x48\x89\x43\x80"))
    e = Enc.New(a)
    e.MovMR(Width.W64, Mem.Plus(Gpr.Rbx, DispMax8 + 1), Gpr.Rax)
    Assert(Emitted(&e, b"\x48\x89\x83\x80\x00\x00\x00"))
    e = Enc.New(a)
    e.MovMR(Width.W64, Mem.Plus(Gpr.Rbx, DispMin8 - 1), Gpr.Rax)
    Assert(Emitted(&e, b"\x48\x89\x83\x7F\xFF\xFF\xFF"))
}

test "masm_x64 3.3: the sign-extended imm8 form for -128..127, and the rax short forms" (sys: &System) {
    a := sys.arena
    var e := Enc.New(a)
    e.AluRI(AluOp.Add, Width.W64, Gpr.Rax, 127)
    Assert(Emitted(&e, b"\x48\x83\xC0\x7F"))
    e = Enc.New(a)
    e.AluRI(AluOp.Sub, Width.W64, Gpr.Rcx, -128)
    Assert(Emitted(&e, b"\x48\x83\xE9\x80"))
    e = Enc.New(a)
    e.AluRI(AluOp.Add, Width.W64, Gpr.Rax, 128)
    Assert(Emitted(&e, b"\x48\x05\x80\x00\x00\x00"))
    e = Enc.New(a)
    e.AluRI(AluOp.Cmp, Width.W32, Gpr.Rcx, 128)
    Assert(Emitted(&e, b"\x81\xF9\x80\x00\x00\x00"))
    e = Enc.New(a)
    e.AluRI(AluOp.And, Width.W16, Gpr.Rdx, 0x1234)
    Assert(Emitted(&e, b"\x66\x81\xE2\x34\x12"))
    e = Enc.New(a)
    e.AluRI(AluOp.Xor, Width.W8, Gpr.Rax, 0xFF)
    Assert(Emitted(&e, b"\x34\xFF"))
    e = Enc.New(a)
    e.AluMI(AluOp.Or, Width.W32, Mem.Plus(Gpr.Rbx, DispMax8), 1)
    Assert(Emitted(&e, b"\x83\x4B\x7F\x01"))
    e = Enc.New(a)
    e.TestRI(Width.W32, Gpr.Rax, 1)
    Assert(Emitted(&e, b"\xA9\x01\x00\x00\x00"))
    e = Enc.New(a)
    e.ImulRRI(Width.W32, Gpr.Rax, Gpr.Rcx, 3)
    Assert(Emitted(&e, b"\x6B\xC1\x03"))
    e = Enc.New(a)
    e.PushI(-1)
    Assert(Emitted(&e, b"\x6A\xFF"))
    e = Enc.New(a)
    e.ShiftRI(ShiftOp.Shl, Width.W64, Gpr.Rax, 1)
    Assert(Emitted(&e, b"\x48\xD1\xE0"))
    // At W16, 0xFF80..0xFFFF is -128..-1 as the width sees it, so it takes the imm8 form as well.
    e = Enc.New(a)
    e.AluRI(AluOp.Add, Width.W16, Gpr.Rcx, 0xFFFF)
    Assert(Emitted(&e, b"\x66\x83\xC1\xFF"))
    e = Enc.New(a)
    e.AluRI(AluOp.Cmp, Width.W16, Gpr.Rax, 0xFF80)
    Assert(Emitted(&e, b"\x66\x83\xF8\x80"))
    e = Enc.New(a)
    e.AluMI(AluOp.Sub, Width.W16, Mem.At(Gpr.Rbx), 0xFFFE)
    Assert(Emitted(&e, b"\x66\x83\x2B\xFE"))
    e = Enc.New(a)
    e.ImulRRI(Width.W16, Gpr.Rax, Gpr.Rsi, 0xFFFF)
    Assert(Emitted(&e, b"\x66\x6B\xC6\xFF"))
    // 0xFF7F is -129 as 16 bits: the imm16 form.
    e = Enc.New(a)
    e.ImulRMI(Width.W16, Gpr.Rcx, Mem.At(Gpr.Rbx), 0xFF7F)
    Assert(Emitted(&e, b"\x66\x69\x0B\x7F\xFF"))
    // W8 has no sign-extended form.
    e = Enc.New(a)
    e.AluRI(AluOp.Add, Width.W8, Gpr.Rcx, -1)
    Assert(Emitted(&e, b"\x80\xC1\xFF"))
}

test "masm_x64 3.3: a 64-bit constant takes the shortest move; MovAbs is always 10 bytes" (sys: &System) {
    a := sys.arena
    var e := Enc.New(a)
    e.MovImm64(Gpr.Rax, 0xFFFF_FFFF)
    Assert(Emitted(&e, b"\xB8\xFF\xFF\xFF\xFF"))
    e = Enc.New(a)
    e.MovImm64(Gpr.R9, 0)
    Assert(Emitted(&e, b"\x41\xB9\x00\x00\x00\x00"))
    e = Enc.New(a)
    e.MovImm64(Gpr.Rax, -1)
    Assert(Emitted(&e, b"\x48\xC7\xC0\xFF\xFF\xFF\xFF"))
    e = Enc.New(a)
    e.MovImm64(Gpr.Rax, 0x1_0000_0000)
    Assert(Emitted(&e, b"\x48\xB8\x00\x00\x00\x00\x01\x00\x00\x00"))
    e = Enc.New(a)
    e.MovAbs(Gpr.R10, 1)
    Assert(Emitted(&e, b"\x49\xBA\x01\x00\x00\x00\x00\x00\x00\x00"))
}

test "masm_x64: xchg with rax takes the one-byte 90+r form, but eax with itself keeps 87 C0" (sys: &System) {
    a := sys.arena
    var e := Enc.New(a)
    e.XchgRR(Width.W64, Gpr.Rcx, Gpr.Rax)
    Assert(Emitted(&e, b"\x48\x91"))
    e = Enc.New(a)
    e.XchgRR(Width.W64, Gpr.Rax, Gpr.R9)
    Assert(Emitted(&e, b"\x49\x91"))
    e = Enc.New(a)
    e.XchgRR(Width.W32, Gpr.Rax, Gpr.Rdx)
    Assert(Emitted(&e, b"\x92"))
    e = Enc.New(a)
    e.XchgRR(Width.W16, Gpr.Rbx, Gpr.Rax)
    Assert(Emitted(&e, b"\x66\x93"))
    // 90 is `nop`, which leaves bits 63..32 of rax, where `xchg eax, eax` zeroes them.
    e = Enc.New(a)
    e.XchgRR(Width.W32, Gpr.Rax, Gpr.Rax)
    Assert(Emitted(&e, b"\x87\xC0"))
    e = Enc.New(a)
    e.XchgRR(Width.W8, Gpr.Rcx, Gpr.Rax)
    Assert(Emitted(&e, b"\x86\xC1"))
    e = Enc.New(a)
    e.XchgRR(Width.W64, Gpr.Rcx, Gpr.Rdx)
    Assert(Emitted(&e, b"\x48\x87\xD1"))
}

test "masm_x64: the nops pad exactly n bytes with the fewest forms" (sys: &System) {
    a := sys.arena
    for n in 0..30 {
        var e := Enc.New(a)
        e.Nop(n)
        Assert(e.Failure() == Fault.None && e.Offset() == n)
    }
    var e := Enc.New(a)
    e.Nop(11)
    Assert(Emitted(&e, b"\x66\x0F\x1F\x84\x00\x00\x00\x00\x00\x66\x90"))
}

test "masm_x64: lock prefixes each read-modify-write of memory in the same instruction" (sys: &System) {
    a := sys.arena
    m := Mem.At(Gpr.Rbx)
    var e := Enc.New(a)
    e.Lock()
    e.AluMR(AluOp.Add, Width.W64, m, Gpr.Rcx)
    Assert(Emitted(&e, b"\xF0\x48\x01\x0B"))
    e = Enc.New(a)
    e.Lock()
    e.AluMI(AluOp.Sub, Width.W32, m, 1)
    Assert(Emitted(&e, b"\xF0\x83\x2B\x01"))
    e = Enc.New(a)
    e.Lock()
    e.AluMI(AluOp.Xor, Width.W8, m, 1)
    Assert(Emitted(&e, b"\xF0\x80\x33\x01"))
    e = Enc.New(a)
    e.Lock()
    e.StepM(StepOp.Dec, Width.W64, m)
    Assert(Emitted(&e, b"\xF0\x48\xFF\x0B"))
    e = Enc.New(a)
    e.Lock()
    e.UnaryM(UnOp.Neg, Width.W32, m)
    Assert(Emitted(&e, b"\xF0\xF7\x1B"))
    e = Enc.New(a)
    e.Lock()
    e.XchgMR(Width.W64, m, Gpr.Rcx)
    Assert(Emitted(&e, b"\xF0\x48\x87\x0B"))
    e = Enc.New(a)
    e.Lock()
    e.CmpxchgMR(Width.W64, m, Gpr.Rcx)
    Assert(Emitted(&e, b"\xF0\x48\x0F\xB1\x0B"))
    e = Enc.New(a)
    e.Lock()
    e.XaddMR(Width.W16, m, Gpr.Rcx)
    Assert(Emitted(&e, b"\xF0\x66\x0F\xC1\x0B"))
    // Each opcode the prefix takes: the imm32 and byte forms of the ALU, inc/dec, the unary group and xchg.
    e = Enc.New(a)
    e.Lock()
    e.AluMI(AluOp.Add, Width.W64, m, 1000)
    Assert(Emitted(&e, b"\xF0\x48\x81\x03\xE8\x03\x00\x00"))
    e = Enc.New(a)
    e.Lock()
    e.AluMR(AluOp.Or, Width.W8, m, Gpr.Rcx)
    Assert(Emitted(&e, b"\xF0\x08\x0B"))
    e = Enc.New(a)
    e.Lock()
    e.StepM(StepOp.Inc, Width.W8, m)
    Assert(Emitted(&e, b"\xF0\xFE\x03"))
    e = Enc.New(a)
    e.Lock()
    e.UnaryM(UnOp.Not, Width.W8, m)
    Assert(Emitted(&e, b"\xF0\xF6\x13"))
    e = Enc.New(a)
    e.Lock()
    e.XchgMR(Width.W8, m, Gpr.Rcx)
    Assert(Emitted(&e, b"\xF0\x86\x0B"))
}

test "masm_x64: a lock before any form the prefix does not take is BadForm, with nothing emitted" (sys: &System) {
    a := sys.arena
    m := Mem.At(Gpr.Rbx)
    // The processor raises #UD for a lock before anything else: cmp, a register destination, a load, a plain store,
    // mul, test, bt, push, jmp and call through memory (the same opcodes as inc/dec and not/neg, other digits), an
    // immediate form built by hand, a no-operand form, or a second lock.
    var e := Enc.New(a)
    e.Lock()
    e.AluMR(AluOp.Cmp, Width.W64, m, Gpr.Rcx)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.New(a)
    e.Lock()
    e.AluMI(AluOp.Cmp, Width.W32, m, 1)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.New(a)
    e.Lock()
    e.AluRR(AluOp.Add, Width.W64, Gpr.Rax, Gpr.Rcx)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.New(a)
    e.Lock()
    e.AluRM(AluOp.Add, Width.W64, Gpr.Rax, m)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.New(a)
    e.Lock()
    e.MovMR(Width.W64, m, Gpr.Rcx)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.New(a)
    e.Lock()
    e.UnaryM(UnOp.Mul, Width.W64, m)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.New(a)
    e.Lock()
    e.BtMI(Width.W32, m, 3)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.New(a)
    e.Lock()
    e.TestMI(Width.W32, m, 1)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.New(a)
    e.Lock()
    e.PushM(m)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.New(a)
    e.Lock()
    e.JmpM(m)
    Assert(Refused(&e, Fault.BadForm))
    var s := Asm.New(a)
    s.enc.Lock()
    s.CallM(m)
    Assert(Refused(&s.enc, Fault.BadForm))
    e = Enc.New(a)
    e.Lock()
    e.AluRI(AluOp.Add, Width.W32, Gpr.Rax, 1000)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.New(a)
    e.Lock()
    e.Ret()
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.New(a)
    e.Lock()
    e.Lock()
    e.XaddMR(Width.W32, m, Gpr.Rcx)
    Assert(Refused(&e, Fault.BadForm))
}

test "masm_x64: an exhausted arena faults OutOfMemory, keeps the whole forms emitted, and emits nothing more" {
    var heap: [16384]u8 = [0; 16384]
    fh := mem.FixedHeap.New(mut heap[0..16384])
    var a := try Arena.NewIn(fh.Alloc())
    defer a.Free()
    var e := Enc.New(&a)
    var kept := 0
    var whole := true
    for _ in 0..20000 {
        kept = e.Offset()
        // Bytes and Offset name the code only, not the buffer's zeroed room.
        b := e.Bytes()
        whole = whole && b.Len() == kept && (kept == 0 || (b[kept - 3] == 0x48 && b[kept - 2] == 0x89 && b[kept - 1] == 0xC8))
        e.MovRR(Width.W64, Gpr.Rax, Gpr.Rcx)
        if e.Failure() != Fault.None {
            break
        }
    }
    Assert(whole && e.Failure() == Fault.OutOfMemory && kept > 0 && kept % 3 == 0)
    // The failed form emitted nothing, and a faulted buffer is never read as code.
    Assert(e.Offset() == kept && e.Bytes().Len() == 0)
    e.Ret()
    Assert(e.Offset() == kept && e.Failure() == Fault.OutOfMemory)
    // A pad stops at the fault: 2^40 bytes return at once rather than run 2^40 / 9 empty rounds.
    e.Nop(1 << 40)
    Assert(e.Offset() == kept && e.Failure() == Fault.OutOfMemory)
}

test "masm_x64: forms with no encoding fault BadForm, emit nothing, and the fault is sticky" (sys: &System) {
    a := sys.arena
    var e := Enc.New(a)
    e.Lea(Width.W8, Gpr.Rax, Mem.At(Gpr.Rbx))
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.New(a)
    e.ImulRR(Width.W8, Gpr.Rax, Gpr.Rcx)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.New(a)
    e.MovRI(Width.W8, Gpr.Rax, 256)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.New(a)
    e.AluRI(AluOp.Add, Width.W16, Gpr.Rax, 65536)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.New(a)
    e.MovzxRR(Width.W8, Gpr.Rax, Width.W8, Gpr.Rcx)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.New(a)
    e.MovsxRR(Width.W64, Gpr.Rax, Width.W32, Gpr.Rcx)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.New(a)
    e.Bswap(Width.W16, Gpr.Rax)
    Assert(Refused(&e, Fault.BadForm))
    e = Enc.New(a)
    e.Nop(-1)
    Assert(Refused(&e, Fault.BadForm))
    // SIB.index 100 means no index, so rsp is never one.
    e = Enc.New(a)
    e.MovRM(Width.W64, Gpr.Rax, Mem.Indexed(Gpr.Rax, Gpr.Rsp, Scale.S1, DispZero))
    Assert(Refused(&e, Fault.BadForm))
    // A memory operand without a base is RIP-relative and needs a label (no absolute disp32 form).
    e = Enc.New(a)
    e.MovRM(Width.W64, Gpr.Rax, Mem(base: none, index: none, scale: Scale.S1, disp: DispZero, target: none))
    Assert(Refused(&e, Fault.BadForm))
    // Sticky: a later valid form emits nothing, and a later fault does not replace the first.
    e.Ret()
    e.MovRR(Width.W64, Gpr.Rax, Gpr.Rcx)
    Assert(Refused(&e, Fault.BadForm))
}
