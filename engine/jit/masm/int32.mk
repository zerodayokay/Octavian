// Why: Speculative 32-bit integer arithmetic in JIT code must branch to an overflow slow path on signed 32-bit overflow or `-0` products while leaving operand cells untouched.
// What: `Glint.AddInt32`, `Glint.SubInt32`, `Glint.AddInt32Imm`, `Glint.SubInt32Imm`, and `Glint.MulInt32`.
// How: Emits 32-bit ALU operations branching on `Cond.O`, routes constant immediates through `Glint.ScriptImm` for blinding, and guards `MulInt32` against `0 * negative` or `negative * 0`.

/// `add dst32, src32; jo overflow`. Clobbers the flags. O(1).
export Glint.AddInt32(mut self, dst: Gpr, src: Gpr, overflow: Label) {
    if self.Free(dst) {
        self.code.enc.AluRR(AluOp.Add, Width.W32, dst, src)
        self.Jcc(Cond.O, overflow)
    }
}

/// `sub dst32, src32; jo overflow`. Clobbers the flags. O(1).
export Glint.SubInt32(mut self, dst: Gpr, src: Gpr, overflow: Label) {
    if self.Free(dst) {
        self.code.enc.AluRR(AluOp.Sub, Width.W32, dst, src)
        self.Jcc(Cond.O, overflow)
    }
}

/// `add dst32, k; jo overflow`, k a constant from script, through `ScriptImm` (the imm8 form for -128..127).
/// Clobbers the flags. O(1).
export Glint.AddInt32Imm(mut self, dst: Gpr, k: i32, overflow: Label) {
    if self.Free(dst) {
        self.ScriptImm(some(AluOp.Add), Width.W32, dst, i64(k))
        self.Jcc(Cond.O, overflow)
    }
}

/// `sub dst32, k; jo overflow`, k a constant from script, through `ScriptImm`. Clobbers the flags. O(1).
export Glint.SubInt32Imm(mut self, dst: Gpr, k: i32, overflow: Label) {
    if self.Free(dst) {
        self.ScriptImm(some(AluOp.Sub), Width.W32, dst, i64(k))
        self.Jcc(Cond.O, overflow)
    }
}

/// dst32 = dst32 * src32, jumping to `overflow` when the product is not an int32: outside the range, or -0 (a zero
/// product with a negative operand). t is scratch, distinct from dst and src. Clobbers the flags. O(1):
///     mov  t32, dst32
///     or   t32, src32          ; sign set when an operand is negative
///     imul dst32, src32
///     jo   overflow
///     test dst32, dst32
///     jnz  done                ; rel8: it skips at most 9 bytes
///     test t32, t32
///     js   overflow            ; 0 * negative, or negative * 0
///   done:
export Glint.MulInt32(mut self, dst: Gpr, src: Gpr, t: Gpr, overflow: Label) {
    if !self.Free(dst) || !self.Free(t) || !self.Distinct(t, dst) || !self.Distinct(t, src) {
        return
    }
    done := self.NewLabel()
    self.code.enc.MovRR(Width.W32, t, dst)
    self.code.enc.AluRR(AluOp.Or, Width.W32, t, src)
    self.code.enc.ImulRR(Width.W32, dst, src)
    self.Jcc(Cond.O, overflow)
    self.code.enc.TestRR(Width.W32, dst, dst)
    self.code.enc.JccShort(Cond.Ne, done)
    self.code.enc.TestRR(Width.W32, t, t)
    self.Jcc(Cond.S, overflow)
    self.Bind(done)
}
