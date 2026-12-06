// Why: Provides x86-64 integer ALU, test, unary, multiply, sign-extend, shift/rotate, bit-test/scan, `lock`, and atomic RMW forms.
// What: `AluOp`, `UnOp`, `StepOp`, `ShiftOp`, `ScanOp`, and `Enc` methods (`Alu*`, `Test*`, `Unary*`, `Step*`, `Imul*`, `Cdq`, `Cqo`, `Shift*`, `Bt*`, `Scan*`, `Lock`, `CmpxchgMR`, `XaddMR`).
// How: Picks short `rax` or sign-extended `imm8` encodings where valid, enforces `Enc.Writes` and `Enc.Wide` checks, and validates lockable RMW memory instructions.

/// The eight ALU operations; the tag is the ModRM.reg digit of 80/81/83 and the row of their r/m forms.
export enum AluOp: u8 {
    Add
    Or
    Adc
    Sbb
    And
    Sub
    Xor
    Cmp
}

/// The unary group of F6/F7; the tag is its ModRM.reg digit. Mul, Imul, Div and Idiv take rax (and rdx) as their
/// implicit operands.
export enum UnOp: u8 {
    Not = 2
    Neg
    Mul
    Imul
    Div
    Idiv
}

/// Increment and decrement (FE/FF /0, /1).
export enum StepOp: u8 {
    Inc
    Dec
}

/// Shifts and rotates; the tag is the ModRM.reg digit of C0/C1, D0/D1 and D2/D3.
export enum ShiftOp: u8 {
    Rol
    Ror
    Shl = 4
    Shr
    Sar = 7
}

/// Bit scans; the tag is the opcode.
export enum ScanOp: u16 {
    Bsf = 0x0FBC
    Bsr
}

// AluRow is the first opcode of op's row (00, 08, ... 38).
AluRow(op: AluOp): u16 {
    return u16(u8(op)) << 3
}

/// `op dst, src` at width w (row+0/1 /r); Cmp writes nothing.
export Enc.AluRR(mut self, op: AluOp, w: Width, dst: Gpr, src: Gpr) {
    if op != AluOp.Cmp && !self.Writes(dst) {
        return
    }
    self.RR(w, Op8(w, AluRow(op)), u8(src), u8(dst), ByteRex(w, src) || ByteRex(w, dst), 0, 0)
}

/// `op dst, [m]` at width w (row+2/3 /r); Cmp writes nothing.
export Enc.AluRM(mut self, op: AluOp, w: Width, dst: Gpr, m: Mem) {
    if op != AluOp.Cmp && !self.Writes(dst) {
        return
    }
    self.RM(w, Op8(w, AluRow(op) + 2), u8(dst), &m, ByteRex(w, dst), 0, 0)
}

/// `op [m], src` at width w (row+0/1 /r).
export Enc.AluMR(mut self, op: AluOp, w: Width, m: Mem, src: Gpr) {
    self.RM(w, Op8(w, AluRow(op)), u8(src), &m, ByteRex(w, src), 0, 0)
}

/// `op dst, imm` at width w: the sign-extended `83 /op ib` when imm is -128..127 as the width sees it,
/// else the rax short form (row+4/5) or `80/81 /op`. W64 sign-extends an imm32; an imm that does not fit W8
/// or W16 is `BadForm`.
export Enc.AluRI(mut self, op: AluOp, w: Width, dst: Gpr, imm: i32) {
    if op != AluOp.Cmp && !self.Writes(dst) {
        return
    }
    if !FitsImm(w, imm) {
        self.Fail(Fault.BadForm)
        return
    }
    if ShortImm(w, imm) {
        self.RR(w, 0x83, u8(op), u8(dst), false, i64(imm), 1)
    } else if dst == Gpr.Rax {
        var ins := NewIns()
        ins.Prefix(w, 0, 0, 0, false)
        ins.Opcode(Op8(w, AluRow(op) + 4))
        ins.Le(i64(imm), ImmLen(w))
        self.Put(&ins)
    } else {
        self.RR(w, Op8(w, 0x80), u8(op), u8(dst), ByteRex(w, dst), i64(imm), ImmLen(w))
    }
}

/// `op [m], imm` at width w: `83 /op ib` when imm is -128..127 as the width sees it (not at W8), else `80/81 /op`.
export Enc.AluMI(mut self, op: AluOp, w: Width, m: Mem, imm: i32) {
    if !FitsImm(w, imm) {
        self.Fail(Fault.BadForm)
        return
    }
    if ShortImm(w, imm) {
        self.RM(w, 0x83, u8(op), &m, false, i64(imm), 1)
    } else {
        self.RM(w, Op8(w, 0x80), u8(op), &m, false, i64(imm), ImmLen(w))
    }
}

/// `test a, b` at width w (84/85 /r); writes nothing.
export Enc.TestRR(mut self, w: Width, a: Gpr, b: Gpr) {
    self.RR(w, Op8(w, 0x84), u8(b), u8(a), ByteRex(w, a) || ByteRex(w, b), 0, 0)
}

/// `test [m], r` at width w (84/85 /r).
export Enc.TestMR(mut self, w: Width, m: Mem, r: Gpr) {
    self.RM(w, Op8(w, 0x84), u8(r), &m, ByteRex(w, r), 0, 0)
}

/// `test r, imm` at width w: the rax short form A8/A9, else `F6/F7 /0`; test has no imm8 form.
export Enc.TestRI(mut self, w: Width, r: Gpr, imm: i32) {
    if !FitsImm(w, imm) {
        self.Fail(Fault.BadForm)
        return
    }
    if r == Gpr.Rax {
        var ins := NewIns()
        ins.Prefix(w, 0, 0, 0, false)
        ins.Opcode(Op8(w, 0xA8))
        ins.Le(i64(imm), ImmLen(w))
        self.Put(&ins)
    } else {
        self.RR(w, Op8(w, 0xF6), 0, u8(r), ByteRex(w, r), i64(imm), ImmLen(w))
    }
}

/// `test [m], imm` at width w (F6/F7 /0).
export Enc.TestMI(mut self, w: Width, m: Mem, imm: i32) {
    if !FitsImm(w, imm) {
        self.Fail(Fault.BadForm)
        return
    }
    self.RM(w, Op8(w, 0xF6), 0, &m, false, i64(imm), ImmLen(w))
}

/// `op r` at width w (F6/F7 /op); Not and Neg write r, the others write rax and rdx.
export Enc.UnaryR(mut self, op: UnOp, w: Width, r: Gpr) {
    if (op == UnOp.Not || op == UnOp.Neg) && !self.Writes(r) {
        return
    }
    self.RR(w, Op8(w, 0xF6), u8(op), u8(r), ByteRex(w, r), 0, 0)
}

/// `op [m]` at width w (F6/F7 /op).
export Enc.UnaryM(mut self, op: UnOp, w: Width, m: Mem) {
    self.RM(w, Op8(w, 0xF6), u8(op), &m, false, 0, 0)
}

/// `inc r` or `dec r` at width w (FE/FF /0, /1).
export Enc.StepR(mut self, op: StepOp, w: Width, r: Gpr) {
    if self.Writes(r) {
        self.RR(w, Op8(w, 0xFE), u8(op), u8(r), ByteRex(w, r), 0, 0)
    }
}

/// `inc [m]` or `dec [m]` at width w (FE/FF /0, /1).
export Enc.StepM(mut self, op: StepOp, w: Width, m: Mem) {
    self.RM(w, Op8(w, 0xFE), u8(op), &m, false, 0, 0)
}

/// `imul dst, src` at width W16, W32 or W64 (0F AF /r).
export Enc.ImulRR(mut self, w: Width, dst: Gpr, src: Gpr) {
    if self.Wide(w) && self.Writes(dst) {
        self.RR(w, 0x0FAF, u8(dst), u8(src), false, 0, 0)
    }
}

/// `imul dst, [m]` at width W16, W32 or W64 (0F AF /r).
export Enc.ImulRM(mut self, w: Width, dst: Gpr, m: Mem) {
    if self.Wide(w) && self.Writes(dst) {
        self.RM(w, 0x0FAF, u8(dst), &m, false, 0, 0)
    }
}

/// `imul dst, src, imm` at width W16, W32 or W64: 6B /r ib when imm is -128..127 as the width sees it, else 69 /r iw
/// or id.
export Enc.ImulRRI(mut self, w: Width, dst: Gpr, src: Gpr, imm: i32) {
    if !self.Wide(w) || !self.Writes(dst) {
        return
    }
    if !FitsImm(w, imm) {
        self.Fail(Fault.BadForm)
    } else if ShortImm(w, imm) {
        self.RR(w, 0x6B, u8(dst), u8(src), false, i64(imm), 1)
    } else {
        self.RR(w, 0x69, u8(dst), u8(src), false, i64(imm), ImmLen(w))
    }
}

/// `imul dst, [m], imm` at width W16, W32 or W64: 6B /r ib or 69 /r iw or id.
export Enc.ImulRMI(mut self, w: Width, dst: Gpr, m: Mem, imm: i32) {
    if !self.Wide(w) || !self.Writes(dst) {
        return
    }
    if !FitsImm(w, imm) {
        self.Fail(Fault.BadForm)
    } else if ShortImm(w, imm) {
        self.RM(w, 0x6B, u8(dst), &m, false, i64(imm), 1)
    } else {
        self.RM(w, 0x69, u8(dst), &m, false, i64(imm), ImmLen(w))
    }
}

/// `cdq`: sign-extends eax into edx (99).
export Enc.Cdq(mut self) {
    self.Raw(b"\x99")
}

/// `cqo`: sign-extends rax into rdx (REX.W 99).
export Enc.Cqo(mut self) {
    self.Raw(b"\x48\x99")
}

/// `op r, n` at width w: D0/D1 /op when n is 1, else C0/C1 /op ib. The processor masks the count.
export Enc.ShiftRI(mut self, op: ShiftOp, w: Width, r: Gpr, n: u8) {
    if !self.Writes(r) {
        return
    }
    if n == 1 {
        self.RR(w, Op8(w, 0xD0), u8(op), u8(r), ByteRex(w, r), 0, 0)
    } else {
        self.RR(w, Op8(w, 0xC0), u8(op), u8(r), ByteRex(w, r), i64(n), 1)
    }
}

/// `op r, cl` at width w (D2/D3 /op).
export Enc.ShiftRCl(mut self, op: ShiftOp, w: Width, r: Gpr) {
    if self.Writes(r) {
        self.RR(w, Op8(w, 0xD2), u8(op), u8(r), ByteRex(w, r), 0, 0)
    }
}

/// `op [m], n` at width w: D0/D1 /op when n is 1, else C0/C1 /op ib.
export Enc.ShiftMI(mut self, op: ShiftOp, w: Width, m: Mem, n: u8) {
    if n == 1 {
        self.RM(w, Op8(w, 0xD0), u8(op), &m, false, 0, 0)
    } else {
        self.RM(w, Op8(w, 0xC0), u8(op), &m, false, i64(n), 1)
    }
}

/// `op [m], cl` at width w (D2/D3 /op).
export Enc.ShiftMCl(mut self, op: ShiftOp, w: Width, m: Mem) {
    self.RM(w, Op8(w, 0xD2), u8(op), &m, false, 0, 0)
}

/// `bt r, bit` at width W16, W32 or W64 (0F A3 /r); writes only the carry flag.
export Enc.BtRR(mut self, w: Width, r: Gpr, bit: Gpr) {
    if self.Wide(w) {
        self.RR(w, 0x0FA3, u8(bit), u8(r), false, 0, 0)
    }
}

/// `bt r, n` at width W16, W32 or W64 (0F BA /4 ib).
export Enc.BtRI(mut self, w: Width, r: Gpr, n: u8) {
    if self.Wide(w) {
        self.RR(w, 0x0FBA, 4, u8(r), false, i64(n), 1)
    }
}

/// `bt [m], n` at width W16, W32 or W64 (0F BA /4 ib); the processor masks n to the width. The encoder has no
/// `bt [m], r`: its register is a bit offset the processor does not mask, which reads up to 2^60 bytes from `[m]`
/// (Intel SDM vol. 2 BT), so register bit offsets require a proved-bounds form.
export Enc.BtMI(mut self, w: Width, m: Mem, n: u8) {
    if self.Wide(w) {
        self.RM(w, 0x0FBA, 4, &m, false, i64(n), 1)
    }
}

/// `bsf` or `bsr dst, src` at width W16, W32 or W64 (0F BC/BD /r).
export Enc.ScanRR(mut self, op: ScanOp, w: Width, dst: Gpr, src: Gpr) {
    if self.Wide(w) && self.Writes(dst) {
        self.RR(w, u16(op), u8(dst), u8(src), false, 0, 0)
    }
}

/// `bsf` or `bsr dst, [m]` at width W16, W32 or W64 (0F BC/BD /r).
export Enc.ScanRM(mut self, op: ScanOp, w: Width, dst: Gpr, m: Mem) {
    if self.Wide(w) && self.Writes(dst) {
        self.RM(w, u16(op), u8(dst), &m, false, 0, 0)
    }
}

/// The `lock` prefix (F0) of the next form, emitted in the same instruction. That form must be a read-modify-write
/// of memory: `AluMR` or `AluMI` but Cmp, `StepM`, `UnaryM` with Not or Neg, `XchgMR`, `CmpxchgMR` or `XaddMR`;
/// any other form, or a second `Lock`, is `BadForm`, since the processor raises #UD for it. O(1).
export Enc.Lock(mut self) {
    if self.lock_next {
        self.Fail(Fault.BadForm)
    }
    self.lock_next = true
}

/// `cmpxchg [m], r` at width w (0F B0/B1 /r): compares rax with [m]; writes [m] or rax.
export Enc.CmpxchgMR(mut self, w: Width, m: Mem, r: Gpr) {
    self.RM(w, Op8(w, 0x0FB0), u8(r), &m, ByteRex(w, r), 0, 0)
}

/// `xadd [m], r` at width w (0F C0/C1 /r): writes [m] and r.
export Enc.XaddMR(mut self, w: Width, m: Mem, r: Gpr) {
    if self.Writes(r) {
        self.RM(w, Op8(w, 0x0FC0), u8(r), &m, ByteRex(w, r), 0, 0)
    }
}
