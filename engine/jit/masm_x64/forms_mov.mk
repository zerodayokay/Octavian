// Why: Provides x86-64 data movement, sign/zero extension, address calculation, stack push/pop, conditional move/set, and byte-swap forms.
// What: `Enc.Mov*`, `Enc.MovImm64`, `Enc.MovAbs`, `Enc.Movzx*`, `Enc.Movsx*`, `Enc.Movsxd*`, `Enc.Lea`, `Enc.Xchg*`, `Enc.Push*`, `Enc.Pop*`, `Enc.Cmov*`, `Enc.Setcc*`, and `Enc.Bswap`.
// How: Selects shortest immediate and `xchg rax` encodings where semantics match, enforces REX for `spl`/`bpl`/`sil`/`dil`, and guards register destinations via `Enc.Writes`.

Enc.Wide(mut self, w: Width): bool {
    if w == Width.W8 {
        self.Fail(Fault.BadForm)
        return false
    }
    return true
}

/// `mov dst, src` at width w (88/89 /r).
export Enc.MovRR(mut self, w: Width, dst: Gpr, src: Gpr) {
    if !self.Writes(dst) {
        return
    }
    self.RR(w, Op8(w, 0x88), u8(src), u8(dst), ByteRex(w, src) || ByteRex(w, dst), 0, 0)
}

/// `mov dst, [m]`, a load (8A/8B /r).
export Enc.MovRM(mut self, w: Width, dst: Gpr, m: Mem) {
    if !self.Writes(dst) {
        return
    }
    self.RM(w, Op8(w, 0x8A), u8(dst), &m, ByteRex(w, dst), 0, 0)
}

/// `mov [m], src`, a store (88/89 /r).
export Enc.MovMR(mut self, w: Width, m: Mem, src: Gpr) {
    self.RM(w, Op8(w, 0x88), u8(src), &m, ByteRex(w, src), 0, 0)
}

/// `mov dst, imm` at width w: B0+r ib, B8+r iw or id, and for W64 `C7 /0 id`, which sign-extends. An imm that does
/// not fit W8 or W16 (as signed or unsigned) is `BadForm`. `MovImm64` picks the shortest form for a 64-bit value.
export Enc.MovRI(mut self, w: Width, dst: Gpr, imm: i32) {
    if !self.Writes(dst) {
        return
    }
    if !FitsImm(w, imm) {
        self.Fail(Fault.BadForm)
        return
    }
    match w {
        .W8 { self.OpReg(w, 0xB0, dst, ByteRex(w, dst), i64(imm), 1) }
        .W64 { self.RR(w, 0xC7, 0, u8(dst), false, i64(imm), 4) }
        _ { self.OpReg(w, 0xB8, dst, false, i64(imm), ImmLen(w)) }
    }
}

/// `mov [m], imm` at width w (C6/C7 /0); W64 sign-extends an imm32.
export Enc.MovMI(mut self, w: Width, m: Mem, imm: i32) {
    if !FitsImm(w, imm) {
        self.Fail(Fault.BadForm)
        return
    }
    self.RM(w, Op8(w, 0xC6), 0, &m, false, i64(imm), ImmLen(w))
}

/// Materializes the 64-bit value v in dst by the shortest form: `mov r32, imm32` for any u32 (the
/// upper half is zeroed), `mov r64, imm32` sign-extended for a negative i32, else `mov r64, imm64` (10 bytes).
export Enc.MovImm64(mut self, dst: Gpr, v: i64) {
    if v >= 0 && v <= 0xFFFF_FFFF {
        if self.Writes(dst) {
            self.OpReg(Width.W32, 0xB8, dst, false, v, 4)
        }
    } else if v >= -0x8000_0000 && v < 0 {
        self.MovRI(Width.W64, dst, Trunc[i32](v))
    } else {
        self.MovAbs(dst, v)
    }
}

/// `mov dst, imm64` (REX.W B8+r io), always 10 bytes, for a site patched later.
export Enc.MovAbs(mut self, dst: Gpr, v: i64) {
    if !self.Writes(dst) {
        return
    }
    self.OpReg(Width.W64, 0xB8, dst, false, v, 8)
}

// ExtendOp is the opcode of movzx (base 0x0FB6) or movsx (base 0x0FBE) from source width sw, or 0 when the pair
// of widths has no form: the source is W8 or W16 and the destination wider.
ExtendOp(base: u16, dw: Width, sw: Width): u16 {
    if u8(dw) <= u8(sw) || u8(sw) > u8(Width.W16) {
        return 0
    }
    return if sw == Width.W8 { base } else { base + 1 }
}

/// `movzx dst, src`: zero-extends the W8 or W16 register src to width dw (0F B6/B7 /r).
export Enc.MovzxRR(mut self, dw: Width, dst: Gpr, sw: Width, src: Gpr) {
    self.ExtendRR(ExtendOp(0x0FB6, dw, sw), dw, dst, sw, src)
}

/// `movzx dst, [m]`: zero-extends the W8 or W16 value at m to width dw (0F B6/B7 /r).
export Enc.MovzxRM(mut self, dw: Width, dst: Gpr, sw: Width, m: Mem) {
    self.ExtendRM(ExtendOp(0x0FB6, dw, sw), dw, dst, m)
}

/// `movsx dst, src`: sign-extends the W8 or W16 register src to width dw (0F BE/BF /r).
export Enc.MovsxRR(mut self, dw: Width, dst: Gpr, sw: Width, src: Gpr) {
    self.ExtendRR(ExtendOp(0x0FBE, dw, sw), dw, dst, sw, src)
}

/// `movsx dst, [m]`: sign-extends the W8 or W16 value at m to width dw (0F BE/BF /r).
export Enc.MovsxRM(mut self, dw: Width, dst: Gpr, sw: Width, m: Mem) {
    self.ExtendRM(ExtendOp(0x0FBE, dw, sw), dw, dst, m)
}

// Enc.ExtendRR emits a movzx or movsx from a register; op 0 is a pair of widths with no form.
Enc.ExtendRR(mut self, op: u16, dw: Width, dst: Gpr, sw: Width, src: Gpr) {
    if op == 0 {
        self.Fail(Fault.BadForm)
        return
    }
    if self.Writes(dst) {
        self.RR(dw, op, u8(dst), u8(src), ByteRex(sw, src), 0, 0)
    }
}

// Enc.ExtendRM emits a movzx or movsx from memory; op 0 is a pair of widths with no form.
Enc.ExtendRM(mut self, op: u16, dw: Width, dst: Gpr, m: Mem) {
    if op == 0 {
        self.Fail(Fault.BadForm)
        return
    }
    if self.Writes(dst) {
        self.RM(dw, op, u8(dst), &m, false, 0, 0)
    }
}

/// `movsxd dst, src`: sign-extends the 32-bit src into the 64-bit dst (REX.W 63 /r).
export Enc.MovsxdRR(mut self, dst: Gpr, src: Gpr) {
    if self.Writes(dst) {
        self.RR(Width.W64, 0x63, u8(dst), u8(src), false, 0, 0)
    }
}

/// `movsxd dst, [m]`: sign-extends the 32-bit value at m into the 64-bit dst (REX.W 63 /r).
export Enc.MovsxdRM(mut self, dst: Gpr, m: Mem) {
    if self.Writes(dst) {
        self.RM(Width.W64, 0x63, u8(dst), &m, false, 0, 0)
    }
}

/// `lea dst, [m]` at width W16, W32 or W64 (8D /r).
export Enc.Lea(mut self, w: Width, dst: Gpr, m: Mem) {
    if self.Wide(w) && self.Writes(dst) {
        self.RM(w, 0x8D, u8(dst), &m, false, 0, 0)
    }
}

/// `xchg a, b` at width w: 90+r when exactly one of them is rax and w is not W8, else 86/87 /r; writes both
/// registers.
export Enc.XchgRR(mut self, w: Width, a: Gpr, b: Gpr) {
    if !self.Writes(a) || !self.Writes(b) {
        return
    }
    // 90+r is one byte shorter. `xchg eax, eax` keeps 87 C0: 90 is `nop`, which leaves bits 63..32 of rax.
    if w != Width.W8 && a != b && (a == Gpr.Rax || b == Gpr.Rax) {
        self.OpReg(w, 0x90, if a == Gpr.Rax { b } else { a }, false, 0, 0)
    } else {
        self.RR(w, Op8(w, 0x86), u8(b), u8(a), ByteRex(w, a) || ByteRex(w, b), 0, 0)
    }
}

/// `xchg [m], r` at width w (86/87 /r), implicitly locked by the processor; writes r.
export Enc.XchgMR(mut self, w: Width, m: Mem, r: Gpr) {
    if self.Writes(r) {
        self.RM(w, Op8(w, 0x86), u8(r), &m, ByteRex(w, r), 0, 0)
    }
}

/// `push r`, 64-bit (50+r).
export Enc.PushR(mut self, r: Gpr) {
    self.OpReg(Width.W32, 0x50, r, false, 0, 0)
}

/// `pop r`, 64-bit (58+r).
export Enc.PopR(mut self, r: Gpr) {
    if self.Writes(r) {
        self.OpReg(Width.W32, 0x58, r, false, 0, 0)
    }
}

/// `push imm`, sign-extended to 64 bits: 6A ib when imm fits in 8 bits, else 68 id.
export Enc.PushI(mut self, imm: i32) {
    var ins := NewIns()
    if FitsI8(imm) {
        ins.Byte(0x6A)
        ins.Le(i64(imm), 1)
    } else {
        ins.Byte(0x68)
        ins.Le(i64(imm), 4)
    }
    self.Put(&ins)
}

/// `push qword [m]` (FF /6).
export Enc.PushM(mut self, m: Mem) {
    self.RM(Width.W32, 0xFF, 6, &m, false, 0, 0)
}

/// `pop qword [m]` (8F /0).
export Enc.PopM(mut self, m: Mem) {
    self.RM(Width.W32, 0x8F, 0, &m, false, 0, 0)
}

/// `cmov<cc> dst, src` at width W16, W32 or W64 (0F 40+cc /r).
export Enc.CmovRR(mut self, cc: Cond, w: Width, dst: Gpr, src: Gpr) {
    if self.Wide(w) && self.Writes(dst) {
        self.RR(w, 0x0F40 + u16(u8(cc)), u8(dst), u8(src), false, 0, 0)
    }
}

/// `cmov<cc> dst, [m]` at width W16, W32 or W64 (0F 40+cc /r).
export Enc.CmovRM(mut self, cc: Cond, w: Width, dst: Gpr, m: Mem) {
    if self.Wide(w) && self.Writes(dst) {
        self.RM(w, 0x0F40 + u16(u8(cc)), u8(dst), &m, false, 0, 0)
    }
}

/// `set<cc> dst`, the low byte of dst (0F 90+cc /0); spl, bpl, sil and dil take a REX.
export Enc.SetccR(mut self, cc: Cond, dst: Gpr) {
    if self.Writes(dst) {
        self.RR(Width.W8, 0x0F90 + u16(u8(cc)), 0, u8(dst), ByteRex(Width.W8, dst), 0, 0)
    }
}

/// `set<cc> byte [m]` (0F 90+cc /0).
export Enc.SetccM(mut self, cc: Cond, m: Mem) {
    self.RM(Width.W8, 0x0F90 + u16(u8(cc)), 0, &m, false, 0, 0)
}

/// `bswap r` at width W32 or W64 (0F C8+r).
export Enc.Bswap(mut self, w: Width, r: Gpr) {
    if u8(w) < u8(Width.W32) {
        self.Fail(Fault.BadForm)
        return
    }
    if self.Writes(r) {
        self.OpReg(w, 0x0FC8, r, false, 0, 0)
    }
}
