// Why: Regex bytecode lowering needs shared helpers for blinded literal byte comparisons, step/interrupt polling, yield-stub registration, inline ASCII decoding, and character/set matching.
// What: `RxComp.EmitPrefixTailCompare`, `EmitBytesEqualAt`, `EmitPrefilterPoll`, `AddYield`, `EmitStepPoll`, `CallUnitAt`, `CallUnitBack`, `CallSetVal`, `EmitUnitHereFast`, and `EmitTakesTest`.
// How: Blinds 4- and 8-byte literal chunks, preserves `rcx` (`next_loc`) across inline ASCII/small-set checks, and invokes shared subroutines via `JumpTable` return IDs.

import oct_exec.regex
import masm_x64

// Compares `tail` bytes at `[r12 + rsi + 1 ..]` against literal bytes; jumps to `on_fail` on mismatch.
RxComp.EmitPrefixTailCompare(mut self, tail: []u8, on_fail: masm_x64.Label): InternalCompileError!void {
    self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.R8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.Rsi, masm_x64.Scale.S1, DispOne))
    try self.EmitBytesEqualAt(masm_x64.Gpr.R8, tail, on_fail)
}

// Emits literal byte comparison of `lit` against `[ptr_reg + 0..]`, blinding 4- and 8-byte chunks.
// Clobbers `rax` and `rcx`.
RxComp.EmitBytesEqualAt(mut self, ptr_reg: masm_x64.Gpr, lit: []u8, on_fail: masm_x64.Label): InternalCompileError!void {
    var off := 0
    for off < lit.Len() {
        if self.em.Offset() > MaxJitCodeBytes {
            fail ErrLimit()
        }
        rem := lit.Len() - off
        if rem >= 8 {
            var v: u64 = 0
            for k in 0..8 {
                v |= u64(lit[off + k]) << Cast[u64](k * 8)
            }
            k64 := self.em.Mask64For(v)
            self.em.enc.MovImm64(masm_x64.Gpr.Rcx, Trunc[i64](v ^ k64))
            self.em.enc.MovImm64(masm_x64.Gpr.Rax, Trunc[i64](k64))
            self.em.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Gpr.Rax)
            self.em.enc.AluRM(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Mem.At(ptr_reg))
            self.em.enc.JccRelax(masm_x64.Cond.Ne, on_fail)
            off += 8
            if off < lit.Len() {
                self.em.enc.AluRI(masm_x64.AluOp.Add, masm_x64.Width.W64, ptr_reg, 8)
            }
        } else if rem >= 4 {
            var v: u32 = 0
            for k in 0..4 {
                v |= u32(lit[off + k]) << Cast[u32](k * 8)
            }
            k32 := self.em.Mask32For(v)
            self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rax, Trunc[i32](v ^ k32))
            self.em.enc.AluRI(masm_x64.AluOp.Xor, masm_x64.Width.W32, masm_x64.Gpr.Rax, Trunc[i32](k32))
            self.em.enc.AluRM(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Mem.At(ptr_reg))
            self.em.enc.JccRelax(masm_x64.Cond.Ne, on_fail)
            off += 4
            if off < lit.Len() {
                self.em.enc.AluRI(masm_x64.AluOp.Add, masm_x64.Width.W64, ptr_reg, 4)
            }
        } else if rem >= 2 {
            v := u16(lit[off]) | (u16(lit[off + 1]) << 8)
            self.em.enc.AluMI(masm_x64.AluOp.Cmp, masm_x64.Width.W16, masm_x64.Mem.At(ptr_reg), i32(v))
            self.em.enc.JccRelax(masm_x64.Cond.Ne, on_fail)
            off += 2
            if off < lit.Len() {
                self.em.enc.AluRI(masm_x64.AluOp.Add, masm_x64.Width.W64, ptr_reg, 2)
            }
        } else {
            self.em.enc.AluMI(masm_x64.AluOp.Cmp, masm_x64.Width.W8, masm_x64.Mem.At(ptr_reg), i32(lit[off]))
            self.em.enc.JccRelax(masm_x64.Cond.Ne, on_fail)
            off += 1
        }
    }
}

// Emits a prefilter step-budget & interrupt poll preserving `state.phase` and `state.scan_at`.
RxComp.EmitPrefilterPoll(mut self) {
    on_b := self.em.NewLabel()
    on_i := self.em.NewLabel()
    ok := self.em.NewLabel()
    self.em.EmitPollCheck(on_b, on_i, true)
    self.em.enc.JmpRelax(ok)

    self.em.Bind(on_b)
    self.em.enc.StepR(masm_x64.StepOp.Inc, masm_x64.Width.W64, RegBudget)
    self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rax, Trunc[i32](u32(MatchResult.Budget)))
    self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateBudget), RegBudget)
    self.em.enc.JmpRelax(self.epilogue_lbl)

    self.em.Bind(on_i)
    self.em.enc.StepR(masm_x64.StepOp.Inc, masm_x64.Width.W64, RegBudget)
    self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rax, Trunc[i32](u32(MatchResult.Interrupted)))
    self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateBudget), RegBudget)
    self.em.enc.JmpRelax(self.epilogue_lbl)

    self.em.Bind(ok)
}

// Adds an out-of-line yield stub for `pc` and returns its label.
RxComp.AddYield(mut self, pc: u32, kind: u8): OutOfMemory!masm_x64.Label {
    lbl := self.em.NewLabel()
    try self.yield_stubs.Push(YieldStub(lbl: lbl, pc: pc, kind: kind))
    return lbl
}

// Emits per-instruction step budget check and (on control/loop/fail/periodic instructions) `poll_ptr` check.
RxComp.EmitStepPoll(mut self, pc: u32, check_poll: bool): OutOfMemory!void {
    b_lbl := try self.AddYield(pc, YieldBudgetUndo)
    if check_poll {
        i_lbl := try self.AddYield(pc, YieldIntUndo)
        self.em.EmitPollCheck(b_lbl, i_lbl, true)
    } else {
        self.em.EmitPollCheck(b_lbl, b_lbl, false)
    }
}

// Emits a jump to `sub_unit_at` (`rax` = loc -> `rax` = u, `rcx` = next_loc) and binds its return label.
RxComp.CallUnitAt(mut self): OutOfMemory!void {
    ret := self.em.NewLabel()
    id := self.unit_at_rets.Len()
    try self.unit_at_rets.Push(ret)
    self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rdx, Trunc[i32](id))
    self.em.enc.JmpRelax(self.sub_unit_at)
    self.em.Bind(ret)
    if self.opts.ibt {
        self.em.enc.Endbr64()
    }
}

// Emits a jump to `sub_unit_back` (`rax` = loc -> `rax` = u, `rcx` = prev_loc) and binds its return label.
RxComp.CallUnitBack(mut self): OutOfMemory!void {
    ret := self.em.NewLabel()
    id := self.unit_back_rets.Len()
    try self.unit_back_rets.Push(ret)
    self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rdx, Trunc[i32](id))
    self.em.enc.JmpRelax(self.sub_unit_back)
    self.em.Bind(ret)
    if self.opts.ibt {
        self.em.enc.Endbr64()
    }
}

// Emits a jump to `sub_set_val` (`esi` = val_idx, `rdi` = new_val, `r11d` = pc) and binds its return label.
RxComp.CallSetVal(mut self): OutOfMemory!void {
    ret := self.em.NewLabel()
    id := self.set_val_rets.Len()
    try self.set_val_rets.Push(ret)
    self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rdx, Trunc[i32](id))
    self.em.enc.JmpRelax(self.sub_set_val)
    self.em.Bind(ret)
    if self.opts.ibt {
        self.em.enc.Endbr64()
    }
}

// Emits the inline ASCII fast-path decode at `RegLoc` (`rbx`), falling back to `sub_unit_at` on non-ASCII/odd/EOF.
// Returns `eax = u`, `rcx = next_loc`.
RxComp.EmitUnitHereFast(mut self): OutOfMemory!void {
    slow := self.em.NewLabel()
    done := self.em.NewLabel()
    self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rax, RegLoc)
    self.em.enc.TestRI(masm_x64.Width.W32, masm_x64.Gpr.Rax, 1)
    self.em.enc.JccRelax(masm_x64.Cond.Ne, slow)
    self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Gpr.Rax)
    self.em.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, masm_x64.Gpr.Rcx, 1)
    self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rcx, RegLen)
    self.em.enc.JccRelax(masm_x64.Cond.Ae, slow)
    self.em.enc.MovzxRM(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Width.W8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.Rcx, masm_x64.Scale.S1, DispZero))
    self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rax, 0x80)
    self.em.enc.JccRelax(masm_x64.Cond.Ae, slow)
    self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Mem.Plus(RegLoc, DispTwo))
    self.em.enc.JmpRelax(done)

    self.em.Bind(slow)
    self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rax, RegLoc)
    try self.CallUnitAt()
    self.em.Bind(done)
}

// Emits a check that `eax` matches `is_char ? val : set(val)`. Branches to `on_match` or `on_miss`.
// Clobbers `r8`, `r9`, `rdx` (note: preserves `rcx` = `next_loc`!).
RxComp.EmitTakesTest(
    mut self,
    is_char: bool,
    val: u32,
    on_match: masm_x64.Label,
    on_miss: masm_x64.Label,
): OutOfMemory!void {
    self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rax, Trunc[i32](regex.NoUnit))
    self.em.enc.JccRelax(masm_x64.Cond.E, on_miss)
    if is_char {
        self.em.EmitCmpBlindedImm32(masm_x64.Gpr.Rax, masm_x64.Gpr.R8, val)
        self.em.enc.JccRelax(masm_x64.Cond.E, on_match)
        self.em.enc.JmpRelax(on_miss)
        return
    }
    si := Cast[int](val)
    st := self.p.sets[si]
    if st.len <= 4 {
        // Inline ASCII bitmap check + up to 4 non-ASCII range checks.
        non_ascii := self.em.NewLabel()
        self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rax, 128)
        self.em.enc.JccRelax(masm_x64.Cond.Ae, non_ascii)
        // Use `r8` and `r9` so `rcx` (`next_loc`) stays intact!
        self.em.EmitAsciiBitmapTest(masm_x64.Gpr.Rax, masm_x64.Gpr.R8, masm_x64.Gpr.R9, st.ascii_lo, st.ascii_hi, on_match, on_miss)

        self.em.Bind(non_ascii)
        start_i := Cast[int](st.start)
        end_i := start_i + Cast[int](st.len)
        for ri in start_i..end_i {
            r := self.p.ranges[ri]
            self.em.EmitRangeTest(masm_x64.Gpr.Rax, masm_x64.Gpr.R8, r.lo, r.hi, on_match)
        }
        self.em.enc.JmpRelax(on_miss)
        return
    }

    // Large set (> 4 ranges): preserve `rcx` (`next_loc`) in `r11`, jump to shared `sub_set_<s>`.
    self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.R11, masm_x64.Gpr.Rcx)
    ret := self.em.NewLabel()
    id := self.set_rets.Items()[si].Len()
    try self.set_rets.ItemsMut()[si].Push(ret)
    self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rdx, Trunc[i32](id))
    self.em.enc.JmpRelax(self.set_subs[si])
    self.em.Bind(ret)
    if self.opts.ibt {
        self.em.enc.Endbr64()
    }
    self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Gpr.R11)
    self.em.enc.TestRR(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Gpr.Rax)
    self.em.enc.JccRelax(masm_x64.Cond.Ne, on_match)
    self.em.enc.JmpRelax(on_miss)
}

// Emits all bytecode instructions (`0 .. insts.Len() - 1`).
