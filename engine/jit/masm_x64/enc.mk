// Why: Implements the `Enc` buffer, sticky fault state, and x86-64 prefix, ModRM, SIB, RIP-relative, and immediate encoding primitives.
// What: `Enc` (`New`, `NewStub`, `Bytes`, `Offset`, `Failure`, `IsStub`, `Refuse`) plus internal instruction-assembly helpers (`Ins`, `Put`, `RR`, `RM`, `PutRip`, `OpReg`, `FitsImm`, `ShortImm`).
// How: Assembles each instruction on the stack inside a 15-byte `Ins` before a single capacity check and copy, checking sticky faults, pending `lock` prefixes, and pinned-register write guards.

import oct_platform.cpu

// The longest x86-64 instruction is 15 bytes (Intel SDM vol. 2 2.3.11).
const MaxIns: int = 15

// The least room a growth of the code buffer adds past what it needs.
const GrowMin: int = 256

// The ModRM.mod values.
const ModNoDisp: u8 = 0x00
const ModDisp8: u8 = 0x40
const ModDisp32: u8 = 0x80
const ModReg: u8 = 0xC0

// ModRM.rm 100 means a SIB byte follows; SIB.index 100 means no index.
const RmSib: u8 = 4
const SibNoIndex: u8 = 0x20

// The REX prefix's fixed high nibble and its W bit.
const RexBase: u8 = 0x40
const RexW: u8 = 0x08

// The operand-size prefix that makes a form 16-bit.
const OpSize16: u8 = 0x66

// The lock prefix (Intel SDM vol. 2 LOCK).
const LockPrefix: u8 = 0xF0

// Opcodes above 0xFF carry the 0x0F escape in their high byte (`0x0FAF` is `imul r, r/m`).
const Escape: u16 = 0x0F00

// One instruction being assembled.
struct Ins {
    b: [MaxIns]u8
    n: int
}

// An empty instruction.
NewIns(): Ins {
    return Ins(b: [0; MaxIns], n: 0)
}

// Ins.Byte appends one byte. Every form writes at most 15 bytes by construction (lock, 0x66, REX, two opcode
// bytes, ModRM, SIB, disp32 and imm32; or REX, opcode and imm64; a vector form at most 12: 0x66, REX, 0F 3A, the
// opcode, ModRM, SIB, disp32 and imm8, vec.mk), so the index stays in bounds.
Ins.Byte(mut self, x: u8) {
    self.b[self.n] = x
    self.n += 1
}

// Ins.Le appends the low `n` bytes of v, little-endian (an immediate or a displacement).
Ins.Le(mut self, v: i64, n: int) {
    u := Trunc[u64](v)
    for i in 0..n {
        self.Byte(Trunc[u8](u >> Cast[u64](i * 8)))
    }
}

// Ins.Prefix appends the operand-size prefix for W16 and the REX prefix: REX.W for W64, REX.R, REX.X and REX.B for
// the high halves of the ModRM.reg, SIB.index and ModRM.rm/SIB.base numbers, and a bare REX when `byte_rex` asks
// for one so that 4..7 name spl, bpl, sil and dil rather than ah..bh.
Ins.Prefix(mut self, w: Width, reg: u8, index: u8, base: u8, byte_rex: bool) {
    if w == Width.W16 {
        self.Byte(OpSize16)
    }
    var rex := RexBase | ((reg >> 3) << 2) | ((index >> 3) << 1) | (base >> 3)
    if w == Width.W64 {
        rex |= RexW
    }
    if rex != RexBase || byte_rex {
        self.Byte(rex)
    }
}

// Ins.Opcode appends a one-byte opcode, or the 0x0F escape and the second byte.
Ins.Opcode(mut self, op: u16) {
    if op >= Escape {
        self.Byte(0x0F)
    }
    self.Byte(Trunc[u8](op))
}

// Ins.ModRR appends a register-direct ModRM.
Ins.ModRR(mut self, reg: u8, rm: u8) {
    self.Byte(ModReg | ((reg & 7) << 3) | (rm & 7))
}

// Ins.ModMem appends the ModRM, SIB and displacement of m with ModRM.reg = reg: `rsp` and `r12` as a base take a
// SIB byte; `rbp` and `r13` take a disp8 of 0 where the displacement is 0, since mod 00 with rm 101 is RIP-relative;
// a displacement in -128..127 takes the disp8 form. `base` is m's base number, already checked.
Ins.ModMem(mut self, reg: u8, m: &Mem, base: u8) {
    low := base & 7
    mode := if m.disp == 0 && low != 5 {
        ModNoDisp
    } else if m.disp >= -128 && m.disp <= 127 {
        ModDisp8
    } else {
        ModDisp32
    }
    r := (reg & 7) << 3
    if ix := m.index {
        self.Byte(mode | r | RmSib)
        self.Byte((u8(m.scale) << 6) | ((u8(ix) & 7) << 3) | low)
    } else if low == RmSib {
        self.Byte(mode | r | RmSib)
        self.Byte(SibNoIndex | low)
    } else {
        self.Byte(mode | r | low)
    }
    if mode == ModDisp8 {
        self.Le(i64(m.disp), 1)
    } else if mode == ModDisp32 {
        self.Le(i64(m.disp), 4)
    }
}

/// The x86-64 encoder: one method per integer form, appending to a code buffer in the compile's arena
/// with labels, the constant pool, jump tables and relocation sites; `Finish` makes the code object. A failure
/// is sticky (`Fault`): the first is kept and nothing is emitted after it. In stub mode (`Enc.NewStub`) it refuses
/// a write to a pinned register or rsp, and it has no call form, which only `Asm` has.
export view struct Enc {
    // The code is buf[0..len]; the rest of buf is zeroed room for the next forms, so that a form costs one capacity
    // compare and one copy (Enc.Put).
    // The arena List lacks bulk append, so the encoder tracks its active length beside the zeroed buffer.
    buf: List[u8]
    len: int
    fault: Fault
    mode: HrdEncoderMode
    // A `Lock` waiting for the next form, which must take it (Enc.RM).
    lock_next: bool
    // The feature set the code object assumes; every form beyond SSE2 asserts its feature against it (Enc.Needs).
    features: cpu.FeatureSet
    // Labels, fixups, relaxable items, the pool and the relocation records (labels.mk); empty for code that has none.
    sites: Sites
}

/// An unguarded encoder for general code, empty. O(1); allocates nothing until the first form.
export Enc.New(a: &Arena): Enc {
    return Enc(buf: List[u8].New(a), len: 0, fault: Fault.None, mode: HrdEncoderMode.General, lock_next: false, features: cpu.FeatureSet.Baseline, sites: Sites.New(a))
}

/// An encoder in stub mode for IC machine templates: a form that writes rbx, rbp, r14 or r15, or writes rsp
/// explicitly, faults with `PinnedWrite` and emits nothing. O(1); allocates nothing until the first form.
export Enc.NewStub(a: &Arena): Enc {
    return Enc(buf: List[u8].New(a), len: 0, fault: Fault.None, mode: HrdEncoderMode.Stub, lock_next: false, features: cpu.FeatureSet.Baseline, sites: Sites.New(a))
}

/// The bytes emitted so far, whose label, pool and jump-table fields `Finish` has not filled yet; after a successful
/// `Finish`, the finished code object (the code, then the pool); after any other failure, nothing, so a faulted
/// buffer is never read as code. O(1).
export Enc.Bytes(&self): []u8 {
    if self.fault == Fault.Finished && self.sites.moved {
        return self.sites.out.Items()[0..self.len]
    }
    if self.fault != Fault.None && self.fault != Fault.Finished {
        return self.buf.Items()[0..0]
    }
    return self.buf.Items()[0..self.len]
}

/// The number of bytes emitted so far, the offset of the next form; after `Finish`, the code object's size. A raw
/// offset is final only when no relaxable branch or alignment directive precedes it (labels.mk); a label's final
/// offset is `LabelOffset`'s. O(1).
export Enc.Offset(&self): int {
    return self.len
}

/// The first failure, or `Fault.None`. O(1).
export Enc.Failure(&self): Fault {
    return self.fault
}

/// True in stub mode. O(1).
export Enc.IsStub(&self): bool {
    return self.mode == HrdEncoderMode.Stub
}

// Enc.Fail records f unless a failure is already recorded.
Enc.Fail(mut self, f: Fault) {
    if self.fault == Fault.None {
        self.fault = f
    }
}

/// Records refusal f from a layer above the encoder (the macro layer's pinned-register, frame and operand checks),
/// unless a failure is already recorded: the encoder's one sticky fault, which `Failure` and `Finish` read, so a
/// refused macro stops all later emission and fails the compile. `Fault.None` and `Fault.Finished` record
/// nothing. O(1).
export Enc.Refuse(mut self, f: Fault) {
    if f != Fault.None && f != Fault.Finished {
        self.Fail(f)
    }
}

// Enc.Writes checks explicit register destinations. Stub mode also pins Glint's rbx; in Helios it is allocatable.
// Calls and the stack effects implicit in push, pop and ret do not go through this check.
Enc.Writes(mut self, r: Gpr): bool {
    if self.mode != HrdEncoderMode.General && (HrdFrameRegister(r) || (self.IsStub() && r == Gpr.Rbx)) {
        self.Fail(Fault.PinnedWrite)
        return false
    }
    return true
}

// Enc.Put appends ins with one capacity compare and one copy, after the fault and pending-lock compares, unless a
// failure is recorded. A `Lock` that ins did not take is `BadForm`, since the processor raises #UD for a lock before
// anything but a read-modify-write of memory.
// Amortized O(ins.n); growth allocates from the buffer's arena (Enc.Grow).
Enc.Put(mut self, ins: &Ins) {
    if self.fault != Fault.None {
        return
    }
    if self.lock_next {
        self.fault = Fault.BadForm
        return
    }
    end := self.len + ins.n
    if end > self.buf.Len() && !self.Grow(end) {
        return
    }
    (mut self.buf.ItemsMut()[self.len..end]).CopyFrom(ins.b[0..ins.n])
    self.len = end
}

// Enc.Grow makes zeroed room for end bytes: twice the room, and at least GrowMin past end, so a byte is zeroed once
// and growth is amortized O(1) per byte. False, with `OutOfMemory` recorded, when the arena cannot grow.
Enc.Grow(mut self, end: int): bool {
    var room := 2 * self.buf.Len()
    if room < end + GrowMin {
        room = end + GrowMin
    }
    self.buf.Resize(room, 0) else {
        self.fault = Fault.OutOfMemory
        return false
    }
    return true
}

// Enc.Raw appends fixed bytes (forms with no operand).
Enc.Raw(mut self, bytes: []u8) {
    var ins := NewIns()
    for x in bytes {
        ins.Byte(x)
    }
    self.Put(&ins)
}

// ByteRex is true when an 8-bit operand in register r needs a bare REX to name spl, bpl, sil or dil.
ByteRex(w: Width, r: Gpr): bool {
    return w == Width.W8 && u8(r) >= 4 && u8(r) < 8
}

// Op8 picks a form's opcode by width: `op8` for W8, else `op8 + 1`, the encoding pattern of every one-byte integer
// opcode pair (Intel SDM vol. 2 B.1.4.3, the `w` bit).
Op8(w: Width, op8: u16): u16 {
    return if w == Width.W8 { op8 } else { op8 + 1 }
}

// Enc.RR emits `[66] [REX] opcode ModRM(reg, rm)` and then `imm_len` bytes of imm. `byte_rex` forces a REX for an
// 8-bit register operand in 4..7.
Enc.RR(mut self, w: Width, op: u16, reg: u8, rm: u8, byte_rex: bool, imm: i64, imm_len: int) {
    var ins := NewIns()
    ins.Prefix(w, reg, 0, rm, byte_rex)
    ins.Opcode(op)
    ins.ModRR(reg, rm)
    ins.Le(imm, imm_len)
    self.Put(&ins)
}

// Lockable is true for the forms the lock prefix takes, each a read-modify-write of memory (Intel SDM vol. 2 LOCK):
// add, or, adc, sbb, and, sub and xor (not cmp) as `r/m, r` and `r/m, imm`; not, neg, inc, dec; xchg, cmpxchg and
// xadd. `digit` is the ModRM.reg field.
Lockable(op: u16, digit: u8): bool {
    return match op {
        0x80 | 0x81 | 0x83 { digit != u8(AluOp.Cmp) }
        0xF6 | 0xF7 { digit == u8(UnOp.Not) || digit == u8(UnOp.Neg) }
        0xFE | 0xFF { digit <= u8(StepOp.Dec) }
        0x86 | 0x87 | 0x0FB0 | 0x0FB1 | 0x0FC0 | 0x0FC1 { true }
        // The ALU rows' `r/m, r` opcodes (row+0/1) below cmp's row.
        _ { op < AluRow(AluOp.Cmp) && (op & 6) == 0 }
    }
}

// Enc.RM emits `[F0] [66] [REX] opcode ModRM(reg, m) [SIB] [disp]` and then `imm_len` bytes of imm; a pending
// `Lock` becomes its F0 when the form is `Lockable`. A memory operand with no base is RIP-relative (Enc.RipRM); one
// with `rsp` as its index is `BadForm`. The based form, every integer memory form's hot path, is written out here,
// with no operand record between the checks and the bytes: going through the vector forms' Enc.MemOf made the
// encoder's bench (tests_bench.mk) measurably slower.
Enc.RM(mut self, w: Width, op: u16, reg: u8, m: &Mem, byte_rex: bool, imm: i64, imm_len: int) {
    base := m.base else {
        self.RipRM(w, op, reg, m, byte_rex, imm, imm_len)
        return
    }
    var index: u8 = 0
    if ix := m.index {
        if ix == Gpr.Rsp {
            self.Fail(Fault.BadForm)
            return
        }
        index = u8(ix)
    }
    var ins := NewIns()
    self.LockFor(mut ins, op, reg)
    ins.Prefix(w, reg, index, u8(base), byte_rex)
    ins.Opcode(op)
    ins.ModMem(reg, m, u8(base))
    ins.Le(imm, imm_len)
    self.Put(&ins)
}

// Enc.RipRM is Enc.RM's RIP-relative form, checked and ended as every memory form's is (Enc.RipOk, Enc.PutRip).
Enc.RipRM(mut self, w: Width, op: u16, reg: u8, m: &Mem, byte_rex: bool, imm: i64, imm_len: int) {
    if !self.RipOk(m) {
        return
    }
    var ins := NewIns()
    self.LockFor(mut ins, op, reg)
    ins.Prefix(w, reg, 0, 0, byte_rex)
    ins.Opcode(op)
    self.PutRip(mut ins, reg, m, imm, imm_len)
}

// Enc.LockFor makes a pending `Lock` the F0 that starts ins when the form (op, ModRM.reg) is `Lockable`.
Enc.LockFor(mut self, ins: mut Ins, op: u16, reg: u8) {
    if self.lock_next && Lockable(op, reg) {
        self.lock_next = false
        ins.Byte(LockPrefix)
    }
}

// ModRM.rm 101 with mod 00 is RIP-relative in 64-bit mode (Intel SDM vol. 2 2.2.1.6).
const RmRip: u8 = 5

// A vector form's memory operand's register numbers, checked (Enc.MemOf); `rip` marks the RIP-relative form, whose
// target is the operand's own. Four bytes, so that it is returned in a register.
struct MemNums {
    ok: bool
    rip: bool
    base: u8
    index: u8
}

// Enc.MemOf checks a vector form's memory operand m as Enc.RM does: one with `rsp` as its index is `BadForm`; one
// with no base is RIP-relative (Enc.RipOk). `ok` is false after a refusal.
Enc.MemOf(mut self, m: &Mem): MemNums {
    base := m.base else {
        return MemNums(ok: self.RipOk(m), rip: true, base: 0, index: 0)
    }
    var index: u8 = 0
    if ix := m.index {
        if ix == Gpr.Rsp {
            self.Fail(Fault.BadForm)
            return MemNums(ok: false, rip: false, base: 0, index: 0)
        }
        index = u8(ix)
    }
    return MemNums(ok: true, rip: false, base: u8(base), index: index)
}

// Enc.RipOk is true when base-less operand m names a label of this encoder (Enc.Kind) and no index; else false, with
// `BadForm` recorded (x86-64's absolute disp32 form is not offered).
Enc.RipOk(mut self, m: &Mem): bool {
    l := m.target else {
        self.Fail(Fault.BadForm)
        return false
    }
    if m.index.IsSome() {
        self.Fail(Fault.BadForm)
        return false
    }
    return self.Kind(l).IsSome()
}

// Enc.PutMem ends a vector form whose prefixes and opcode are in ins: the ModRM, SIB and displacement of m (or its
// RIP-relative form, Enc.PutRip), then `imm_len` bytes of imm; it appends the form.
Enc.PutMem(mut self, ins: mut Ins, reg: u8, m: &Mem, n: &MemNums, imm: i64, imm_len: int) {
    if n.rip {
        self.PutRip(ins, reg, m, imm, imm_len)
        return
    }
    ins.ModMem(reg, m, n.base)
    ins.Le(imm, imm_len)
    self.Put(&*ins)
}

// Enc.PutRip ends a RIP-relative form: ModRM mod 00 with rm 101 and a disp32 that `Finish` fills with the target's
// final offset + m.disp - the end of the instruction, which is after the `imm_len` bytes of the immediate; then the
// immediate. It appends the form and records the disp32's fixup.
Enc.PutRip(mut self, ins: mut Ins, reg: u8, m: &Mem, imm: i64, imm_len: int) {
    // Enc.RipOk found the target, so the else never runs.
    l := m.target else {
        return
    }
    ins.Byte(ModNoDisp | ((reg & 7) << 3) | RmRip)
    ins.Le(0, 4)
    ins.Le(imm, imm_len)
    self.Put(&*ins)
    self.AddFixup(l, 4, Trunc[u8](imm_len), m.disp)
}

// Enc.OpReg emits `[66] [REX] (op + reg)` and then `imm_len` bytes of imm: the forms that carry their register in
// the opcode's low three bits (push, pop, bswap, mov with an immediate).
Enc.OpReg(mut self, w: Width, op: u16, r: Gpr, byte_rex: bool, imm: i64, imm_len: int) {
    var ins := NewIns()
    ins.Prefix(w, 0, 0, u8(r), byte_rex)
    ins.Opcode(op + u16(u8(r) & 7))
    ins.Le(imm, imm_len)
    self.Put(&ins)
}

// ImmLen is the size of a full immediate at width w: 1, 2 or 4 bytes (W64 sign-extends an imm32).
ImmLen(w: Width): int {
    return match w {
        .W8 { 1 }
        .W16 { 2 }
        .W32 { 4 }
        .W64 { 4 }
    }
}

// FitsImm is true when imm is encodable at width w: an 8-bit or 16-bit immediate as signed or unsigned, a 32-bit
// one always, since the parameter is an i32.
FitsImm(w: Width, imm: i32): bool {
    return match w {
        .W8 { imm >= -128 && imm <= 255 }
        .W16 { imm >= -32768 && imm <= 65535 }
        .W32 { true }
        .W64 { true }
    }
}

// FitsI8 is true when imm is in -128..127.
FitsI8(imm: i32): bool {
    return imm >= -128 && imm <= 127
}

// ShortImm is true when imm takes a sign-extended imm8 form at width w (`83 /n ib`, `6B /r ib`): its
// value as the width sees it is in -128..127, so at W16 0xFF80..0xFFFF (-128..-1 as 16 bits) takes it too. W8 has
// no such form.
ShortImm(w: Width, imm: i32): bool {
    return match w {
        .W8 { false }
        .W16 { FitsI8(i32(Trunc[i16](imm))) }
        _ { FitsI8(imm) }
    }
}
