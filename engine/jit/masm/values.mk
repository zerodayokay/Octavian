// Why: JIT value manipulation requires checked access to Lumen frame cells, NaN-boxed tag checks, Int32/double boxing and unboxing, and a single blinding bottleneck for script immediates.
// What: `Glint.LoadCell`, `Glint.StoreCell`, `Glint.TestCellHigh`, `Glint.StoreInt32Cell`, `Glint.TestHigh`, `Glint.TestDouble`, `Glint.TestNumber`, `Glint.UnboxInt32`, `Glint.UnboxDouble`, `Glint.BoxInt32`, `Glint.BoxUnsafeDouble`, `Glint.LoadConst`, and `Glint.LoadGlintSingleton`.
// How: Validates Lumen cell displacements and `word.Hi*` tags, canonicalizes arbitrary NaNs in GPRs via branchless `lea`+`cmp`+`cmova` against shifted `+Infinity`, and funnels all script immediates through `Glint.ScriptImm`.

import layout
import oct_heap.word
import masm_x64

// The tag word of an Int32: its high half `FFF9_0000`, its low half zero.
const Int32Word: word.Value = u64(word.HiInt32) << 32

// +Infinity's bits shifted left by one, dropping the sign: the largest shifted magnitude that is not a NaN
// (IEEE 754-2019 3.4: exponent all ones with a zero significand is an infinity, with a nonzero one a NaN).
const ShiftedInfinity: word.Value = 0x7FF0_0000_0000_0000 << 1

// A register-plus-register operand has no displacement, which is not a structure offset (`masm_x64`'s `NoDisp`).
const NoDisp: i32 = 0

// Imm64 is the bit pattern v as the encoder's i64 immediate.
Imm64(v: word.Value): i64 {
    return Trunc[i64](v)
}

// Glint.Cell checks that disp is a Lumen cell's displacement from rbx: a whole cell at or above the frame base,
// refusing anything else with `BadForm`.
Glint.Cell(mut self, disp: i32): bool {
    if disp < 0 || disp % Trunc[i32](layout.LumenCellBytes) != 0 {
        self.Refuse(Fault.BadForm)
        return false
    }
    return true
}

// Glint.TagHigh keeps these comparisons limited to the engine's value tags. Script immediates go through ScriptImm.
Glint.TagHigh(mut self, hi: u32): bool {
    if hi == word.HiInt32 || hi == word.HiSpecial || hi == word.HiObject || hi == word.HiString || hi == word.HiSymbol || hi == word.HiBigInt {
        return true
    }
    self.Refuse(Fault.BadForm)
    return false
}

/// `mov dst, [rbx + disp]`: loads the Lumen cell at byte displacement `disp`, a `layout.Lumen*` offset or one the
/// driver derives from them; disp8 through 120. O(1).
export Glint.LoadCell(mut self, dst: Gpr, disp: i32) {
    if self.Free(dst) && self.Cell(disp) {
        self.code.enc.MovRM(Width.W64, dst, Mem.Plus(Gpr.Rbx, disp))
    }
}

/// `mov [rbx + disp], src`: stores the value word in src to the Lumen cell at byte displacement `disp`. O(1).
export Glint.StoreCell(mut self, disp: i32, src: Gpr) {
    if self.Cell(disp) {
        self.code.enc.MovMR(Width.W64, Mem.Plus(Gpr.Rbx, disp), src)
    }
}

/// Falls through when the high half of the Lumen cell at byte displacement `disp` is `hi`, one of `oct_heap.word`'s
/// `Hi*` tags, else jumps to `miss`: `cmp dword [rbx + disp + ValueHighHalf], hi; jne miss`, with no scratch
/// register. Other values of `hi` are refused (`BadForm`). Clobbers the flags. O(1).
export Glint.TestCellHigh(mut self, disp: i32, hi: u32, miss: Label) {
    if self.Cell(disp) && self.TagHigh(hi) {
        self.code.enc.AluMI(AluOp.Cmp, Width.W32, Mem.Plus(Gpr.Rbx, disp + Trunc[i32](layout.ValueHighHalf)), Trunc[i32](hi))
        self.Jcc(Cond.Ne, miss)
    }
}

/// Stores the int32 in src boxed into the Lumen cell at byte displacement `disp`:
/// `mov dword [rbx + disp], src32; mov dword [rbx + disp + ValueHighHalf], FFF9_0000`, no scratch register and no
/// flag. O(1).
export Glint.StoreInt32Cell(mut self, disp: i32, src: Gpr) {
    if self.Cell(disp) {
        self.code.enc.MovMR(Width.W32, Mem.Plus(Gpr.Rbx, disp), src)
        self.code.enc.MovMI(Width.W32, Mem.Plus(Gpr.Rbx, disp + Trunc[i32](layout.ValueHighHalf)), Trunc[i32](word.HiInt32))
    }
}
/// Falls through when the high half of the value word w is `hi`, one of `oct_heap.word`'s `Hi*` tags (Int32,
/// Special, Object, String, Symbol, BigInt), else jumps to `miss` (`w >> 32 == hi`):
/// `mov s, w; shr s, 32; cmp s32, hi; jne fail`. Clobbers s and the flags. On a number, test `HiInt32` first, so the
/// int32 path falls through and the double path is the taken branch. Other values of `hi` are refused (`BadForm`).
/// O(1).
export Glint.TestHigh(mut self, w: Gpr, s: Gpr, hi: u32, miss: Label) {
    if self.TagHigh(hi) {
        self.CompareHigh(w, s, hi, miss)
    }
}

// Glint.CompareHigh emits TestHigh's comparison for a known value tag.
Glint.CompareHigh(mut self, w: Gpr, s: Gpr, hi: u32, miss: Label) {
    if !self.Free(s) || !self.Distinct(w, s) {
        return
    }
    self.code.enc.MovRR(Width.W64, s, w)
    self.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, Width.W64, s, 32)
    self.code.enc.AluRI(AluOp.Cmp, Width.W32, s, Trunc[i32](hi))
    self.Jcc(Cond.Ne, miss)
}

// Glint.TestBelow falls through when the value word w is below `limit` (unsigned), else jumps to `miss`:
// `mov s, limit; cmp w, s; jae fail`.
Glint.TestBelow(mut self, w: Gpr, s: Gpr, limit: word.Value, miss: Label) {
    if !self.Free(s) || !self.Distinct(w, s) {
        return
    }
    self.code.enc.MovAbs(s, Imm64(limit))
    self.code.enc.AluRR(AluOp.Cmp, Width.W64, w, s)
    self.Jcc(Cond.Ae, miss)
}

/// Falls through when w is a double (below `FFF9_0000_0000_0000`), else jumps to `not_double`. Clobbers s and
/// the flags. O(1).
export Glint.TestDouble(mut self, w: Gpr, s: Gpr, not_double: Label) {
    self.TestBelow(w, s, word.DoubleLimit, not_double)
}

/// Falls through when w is a number, Int32 or double (below `FFFA_0000_0000_0000`), else jumps to
/// `not_number`. Clobbers s and the flags. O(1).
export Glint.TestNumber(mut self, w: Gpr, s: Gpr, not_number: Label) {
    self.TestBelow(w, s, word.NumberLimit, not_number)
}

/// Unboxes the Int32 word w into dst, or jumps to `not_int32`: `TestHigh(w, s, HiInt32)`, then `mov dst32, w32`,
/// which leaves the integer in bits 31..0 and bits 63..32 clear, so dst indexes and boxes as is.
/// dst may be w. Clobbers s and the flags. O(1).
export Glint.UnboxInt32(mut self, dst: Gpr, w: Gpr, s: Gpr, not_int32: Label) {
    if !self.Free(dst) {
        return
    }
    self.CompareHigh(w, s, word.HiInt32, not_int32)
    self.code.enc.MovRR(Width.W32, dst, w)
}

/// Unboxes the double word w into dst, or jumps to `not_double`. The tag test comes first, so no tagged word is
/// ever taken as a double; a boxed double's bits are the double itself, so the unbox is the test and, when
/// dst differs from w, one move. Clobbers s and the flags. O(1).
export Glint.UnboxDouble(mut self, dst: Gpr, w: Gpr, s: Gpr, not_double: Label) {
    if !self.Free(dst) {
        return
    }
    self.TestDouble(w, s, not_double)
    if dst != w {
        self.code.enc.MovRR(Width.W64, dst, w)
    }
}

/// Boxes the int32 in src (bits 63..32 clear, as every 32-bit form and `UnboxInt32` leave them) into dst:
/// `mov dst, FFF9_0000_0000_0000; lea dst, [dst + src]`, which sets no flag. dst and src differ.
/// O(1).
export Glint.BoxInt32(mut self, dst: Gpr, src: Gpr) {
    if !self.Free(dst) || !self.Distinct(dst, src) {
        return
    }
    self.code.enc.MovAbs(dst, Imm64(Int32Word))
    self.code.enc.Lea(Width.W64, dst, Mem.Indexed(dst, src, Scale.S1, NoDisp))
}

/// Boxes, in place, an unvalidated double whose bits are in r (such as a typed-array, `DataView`, or
/// host double): a NaN of any sign and payload becomes canonical `FFF8_0000_0000_0000`; every other double is
/// its own boxed word. A safe double needs no code. t and k are scratch, distinct from r and each other. Clobbers
/// the flags. O(1), branch-free:
///     lea   t, [r + r]                    ; the magnitude, shifted left past the sign
///     mov   k, 0xFFE0_0000_0000_0000      ; +Infinity's, shifted the same way
///     cmp   t, k                          ; above it exactly when r is a NaN
///     mov   k, 0xFFF8_0000_0000_0000      ; canonical NaN (mov sets no flag)
///     cmova r, k
// OCT: canonicalizes bits already in a general register (such as from typed-array loads), branch-free,
// with two `movabs` rather than pool operands so no memory read sits on that path (XMM inputs use `BoxUnsafeDoubleXmm`).
export Glint.BoxUnsafeDouble(mut self, r: Gpr, t: Gpr, k: Gpr) {
    if !self.Free(r) || !self.Free(t) || !self.Free(k) {
        return
    }
    if !self.Distinct(r, t) || !self.Distinct(r, k) || !self.Distinct(t, k) {
        return
    }
    self.code.enc.Lea(Width.W64, t, Mem.Indexed(r, r, Scale.S1, NoDisp))
    self.code.enc.MovAbs(k, Imm64(ShiftedInfinity))
    self.code.enc.AluRR(AluOp.Cmp, Width.W64, t, k)
    self.code.enc.MovAbs(k, Imm64(word.CanonicalNaN))
    self.code.enc.CmovRR(Cond.A, Width.W64, r, k)
}

/// Loads the value word v, a constant from script (a literal or a folded value), into dst by the shortest form
/// through `ScriptImm`. A double constant is safe because folded NaNs are already canonical. O(1).
export Glint.LoadConst(mut self, dst: Gpr, v: word.Value) {
    if self.Free(dst) {
        self.ScriptImm(none, Width.W64, dst, Imm64(v))
    }
}

/// Loads the fixed value of LdUndef, LdNull, LdFalse, LdTrue or LdHole. The opcode supplies the value.
export Glint.LoadGlintSingleton(mut self, dst: Gpr, v: word.Value) {
    if v != word.Undefined && v != word.Null && v != word.False && v != word.True && v != word.Hole {
        self.Refuse(Fault.BadForm)
        return
    }
    if self.Free(dst) {
        self.code.enc.MovImm64(dst, Imm64(v))
    }
}

// Glint.ScriptImm is the one emitter of an immediate that can carry a JavaScript constant: with no op, k into dst
// by the shortest form; with an op, `op dst, k` at width w, k an int32. Constant blinding hooks here and
// nowhere else: each 4- and 8-byte immediate becomes `mov s, k ^ key; xor s, key`, and an
// 8-bit one stays in clear, since no 4-byte pattern fits it. Callers: `LoadConst`, `AddInt32Imm`, `SubInt32Imm`.
Glint.ScriptImm(mut self, op: ?AluOp, w: Width, dst: Gpr, k: i64) {
    if o := op {
        if k < -0x8000_0000 || k > 0x7FFF_FFFF {
            self.Refuse(Fault.BadForm)
            return
        }
        if self.record_constants && (w == Width.W32 || w == Width.W64) && (k < -128 || k > 127) {
            self.DrvRecordGlintScriptConstant(u64(Trunc[u32](k)))
        }
        self.code.enc.AluRI(o, w, dst, Trunc[i32](k))
    } else {
        if self.record_constants {
            bits := if k >= -0x8000_0000 && k <= 0xFFFF_FFFF { u64(Trunc[u32](k)) } else { Trunc[u64](k) }
            self.DrvRecordGlintScriptConstant(bits)
        }
        self.code.enc.MovImm64(dst, k)
    }
}
