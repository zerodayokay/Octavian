// Why: Sharing UTF-8 decoding, capture-slot updates, large character-set binary search trees, yield undo stubs, and exit blocks keeps compiled regex code compact and within `rel32` reach.
// What: `RxComp.EmitYieldStubs`, `EmitSubroutines`, `EmitSubUnitAt`, `EmitSubUnitBack`, `EmitSubSetVal`, `EmitSubLargeSet`, `EmitRangeTree`, and `EmitExits`.
// How: Uses `JumpTable`-backed indirect dispatch (with `endbr64` targets when IBT is enabled) for subroutine returns, emits balanced binary decision trees over sorted codepoint ranges, and shares one epilogue across all exit results.

import oct_exec.regex
import masm_x64

RxComp.EmitYieldStubs(mut self) {
    for st in self.yield_stubs.Items() {
        self.em.Bind(st.lbl)
        self.em.enc.StepR(masm_x64.StepOp.Inc, masm_x64.Width.W64, RegBudget)
        self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rdx, Trunc[i32](st.pc))
        if st.kind == YieldBudgetUndo {
            self.em.enc.JmpRelax(self.yield_budget)
        } else if st.kind == YieldIntUndo {
            self.em.enc.JmpRelax(self.yield_interrupted)
        } else {
            self.em.enc.JmpRelax(self.yield_stack_full)
        }
    }
}

// Emits shared `pc_dispatch`, `UnitAt`, `UnitBack`, `SetValue`, and large-`Set` subroutines via `JumpTable`.
RxComp.EmitSubroutines(mut self): InternalCompileError!void {
    // Dynamic PC dispatch table (`eax` = target pc).
    self.em.Bind(self.pc_dispatch)
    _ = self.em.enc.Switch(masm_x64.Gpr.Rax, masm_x64.Gpr.R8, masm_x64.Gpr.R9, self.pc_labels, self.exit_no_match)

    if self.unit_at_rets.Len() > 0 {
        self.EmitSubUnitAt()
    }
    if self.unit_back_rets.Len() > 0 {
        self.EmitSubUnitBack()
    }
    if self.set_val_rets.Len() > 0 {
        self.EmitSubSetVal()
    }
    for si in 0..self.p.sets.Len() {
        if self.set_rets.Items()[si].Len() > 0 {
            try self.EmitSubLargeSet(si)
        }
    }
}

// Emits `sub_unit_at`: input `rax = loc`, `rdx = ret_id`; output `rax = u`, `rcx = next_loc`. Preserves `rsi/rdi/r10/r11`.
RxComp.EmitSubUnitAt(mut self) {
    unicode := self.p.flags.IsUnicode()
    multi := self.em.NewLabel()
    three_or_four := self.em.NewLabel()
    four_byte := self.em.NewLabel()
    no_unit := self.em.NewLabel()
    ret_switch := self.em.NewLabel()

    self.em.Bind(self.sub_unit_at)
    self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Gpr.Rax)
    self.em.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, masm_x64.Gpr.Rcx, 1)
    self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rcx, RegLen)
    self.em.enc.JccRelax(masm_x64.Cond.Ae, no_unit)
    self.em.enc.MovzxRM(masm_x64.Width.W32, masm_x64.Gpr.R8, masm_x64.Width.W8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.Rcx, masm_x64.Scale.S1, DispZero))
    self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.R8, 0x80)
    self.em.enc.JccRelax(masm_x64.Cond.Ae, multi)
    // ASCII.
    self.em.enc.MovRR(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Gpr.R8)
    self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Mem.Indexed(masm_x64.Gpr.Rcx, masm_x64.Gpr.Rcx, masm_x64.Scale.S1, DispTwo))
    self.em.enc.JmpRelax(ret_switch)

    // 2-byte UTF-8.
    self.em.Bind(multi)
    self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.R8, 0xE0)
    self.em.enc.JccRelax(masm_x64.Cond.Ae, three_or_four)
    self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.R9, masm_x64.Mem.Plus(masm_x64.Gpr.Rcx, DispTwo))
    self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.R9, RegLen)
    self.em.enc.JccRelax(masm_x64.Cond.A, no_unit)
    self.em.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, masm_x64.Gpr.R8, 0x1F)
    self.em.enc.ShiftRI(masm_x64.ShiftOp.Shl, masm_x64.Width.W32, masm_x64.Gpr.R8, 6)
    self.em.enc.MovzxRM(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Width.W8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.Rcx, masm_x64.Scale.S1, DispOne))
    self.em.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, masm_x64.Gpr.Rax, 0x3F)
    self.em.enc.AluRR(masm_x64.AluOp.Or, masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Gpr.R8)
    self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Mem.Indexed(masm_x64.Gpr.R9, masm_x64.Gpr.R9, masm_x64.Scale.S1, DispZero))
    self.em.enc.JmpRelax(ret_switch)

    // 3-byte UTF-8.
    self.em.Bind(three_or_four)
    self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.R8, 0xF0)
    self.em.enc.JccRelax(masm_x64.Cond.Ae, four_byte)
    self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.R9, masm_x64.Mem.Plus(masm_x64.Gpr.Rcx, DispThree))
    self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.R9, RegLen)
    self.em.enc.JccRelax(masm_x64.Cond.A, no_unit)
    self.em.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, masm_x64.Gpr.R8, 0x0F)
    self.em.enc.ShiftRI(masm_x64.ShiftOp.Shl, masm_x64.Width.W32, masm_x64.Gpr.R8, 12)
    self.em.enc.MovzxRM(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Width.W8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.Rcx, masm_x64.Scale.S1, DispOne))
    self.em.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, masm_x64.Gpr.Rax, 0x3F)
    self.em.enc.ShiftRI(masm_x64.ShiftOp.Shl, masm_x64.Width.W32, masm_x64.Gpr.Rax, 6)
    self.em.enc.AluRR(masm_x64.AluOp.Or, masm_x64.Width.W32, masm_x64.Gpr.R8, masm_x64.Gpr.Rax)
    self.em.enc.MovzxRM(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Width.W8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.Rcx, masm_x64.Scale.S1, DispTwo))
    self.em.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, masm_x64.Gpr.Rax, 0x3F)
    self.em.enc.AluRR(masm_x64.AluOp.Or, masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Gpr.R8)
    self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Mem.Indexed(masm_x64.Gpr.R9, masm_x64.Gpr.R9, masm_x64.Scale.S1, DispZero))
    self.em.enc.JmpRelax(ret_switch)

    // 4-byte UTF-8.
    self.em.Bind(four_byte)
    self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.R9, masm_x64.Mem.Plus(masm_x64.Gpr.Rcx, DispFour))
    self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.R9, RegLen)
    self.em.enc.JccRelax(masm_x64.Cond.A, no_unit)
    self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.R9, masm_x64.Gpr.Rax)
    self.em.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, masm_x64.Gpr.R8, 0x07)
    self.em.enc.ShiftRI(masm_x64.ShiftOp.Shl, masm_x64.Width.W32, masm_x64.Gpr.R8, 18)
    self.em.enc.MovzxRM(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Width.W8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.Rcx, masm_x64.Scale.S1, DispOne))
    self.em.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, masm_x64.Gpr.Rax, 0x3F)
    self.em.enc.ShiftRI(masm_x64.ShiftOp.Shl, masm_x64.Width.W32, masm_x64.Gpr.Rax, 12)
    self.em.enc.AluRR(masm_x64.AluOp.Or, masm_x64.Width.W32, masm_x64.Gpr.R8, masm_x64.Gpr.Rax)
    self.em.enc.MovzxRM(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Width.W8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.Rcx, masm_x64.Scale.S1, DispTwo))
    self.em.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, masm_x64.Gpr.Rax, 0x3F)
    self.em.enc.ShiftRI(masm_x64.ShiftOp.Shl, masm_x64.Width.W32, masm_x64.Gpr.Rax, 6)
    self.em.enc.AluRR(masm_x64.AluOp.Or, masm_x64.Width.W32, masm_x64.Gpr.R8, masm_x64.Gpr.Rax)
    self.em.enc.MovzxRM(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Width.W8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.Rcx, masm_x64.Scale.S1, DispThree))
    self.em.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, masm_x64.Gpr.Rax, 0x3F)
    self.em.enc.AluRR(masm_x64.AluOp.Or, masm_x64.Width.W32, masm_x64.Gpr.R8, masm_x64.Gpr.Rax)
    if unicode {
        self.em.enc.MovRR(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Gpr.R8)
        self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Mem.Indexed(masm_x64.Gpr.Rcx, masm_x64.Gpr.Rcx, masm_x64.Scale.S1, DispEight))
        self.em.enc.JmpRelax(ret_switch)
    } else {
        low_half := self.em.NewLabel()
        self.em.enc.AluRI(masm_x64.AluOp.Sub, masm_x64.Width.W32, masm_x64.Gpr.R8, 0x10000)
        self.em.enc.TestRI(masm_x64.Width.W32, masm_x64.Gpr.R9, 1)
        self.em.enc.JccRelax(masm_x64.Cond.Ne, low_half)
        self.em.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W32, masm_x64.Gpr.R8, 10)
        self.em.enc.AluRI(masm_x64.AluOp.Or, masm_x64.Width.W32, masm_x64.Gpr.R8, 0xD800)
        self.em.enc.MovRR(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Gpr.R8)
        self.em.enc.AluRI(masm_x64.AluOp.Or, masm_x64.Width.W64, masm_x64.Gpr.R9, 1)
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Gpr.R9)
        self.em.enc.JmpRelax(ret_switch)

        self.em.Bind(low_half)
        self.em.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, masm_x64.Gpr.R8, 0x3FF)
        self.em.enc.AluRI(masm_x64.AluOp.Or, masm_x64.Width.W32, masm_x64.Gpr.R8, 0xDC00)
        self.em.enc.MovRR(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Gpr.R8)
        self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Mem.Indexed(masm_x64.Gpr.Rcx, masm_x64.Gpr.Rcx, masm_x64.Scale.S1, DispEight))
        self.em.enc.JmpRelax(ret_switch)
    }

    self.em.Bind(no_unit)
    self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Gpr.Rax)
    self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rax, Trunc[i32](regex.NoUnit))

    self.em.Bind(ret_switch)
    _ = self.em.enc.Switch(masm_x64.Gpr.Rdx, masm_x64.Gpr.R8, masm_x64.Gpr.R9, self.unit_at_rets.Items(), self.exit_no_match)
}

// Emits `sub_unit_back`: input `rax = loc`, `rdx = ret_id`; output `rax = u`, `rcx = prev_loc`. Preserves `rsi/rdi/r10/r11`.
RxComp.EmitSubUnitBack(mut self) {
    unicode := self.p.flags.IsUnicode()
    back_odd := self.em.NewLabel()
    find_lead := self.em.NewLabel()
    lead_found := self.em.NewLabel()
    chk2 := self.em.NewLabel()
    chk3 := self.em.NewLabel()
    chk4 := self.em.NewLabel()
    no_unit := self.em.NewLabel()
    ret_switch := self.em.NewLabel()

    self.em.Bind(self.sub_unit_back)
    self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Gpr.Rax)
    self.em.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, masm_x64.Gpr.Rcx, 1)
    self.em.enc.TestRI(masm_x64.Width.W32, masm_x64.Gpr.Rax, 1)
    self.em.enc.JccRelax(masm_x64.Cond.Ne, back_odd)

    // Even `loc`: check `0 < byte <= b_len`, then back up over up to 3 continuation bytes to lead `r8`.
    self.em.enc.TestRR(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Gpr.Rcx)
    self.em.enc.JccRelax(masm_x64.Cond.E, no_unit)
    self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rcx, RegLen)
    self.em.enc.JccRelax(masm_x64.Cond.A, no_unit)
    self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.R8, masm_x64.Mem.Plus(masm_x64.Gpr.Rcx, -DispOne))

    self.em.Bind(find_lead)
    self.em.enc.TestRR(masm_x64.Width.W64, masm_x64.Gpr.R8, masm_x64.Gpr.R8)
    self.em.enc.JccRelax(masm_x64.Cond.E, lead_found)
    self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.R9, masm_x64.Gpr.Rcx)
    self.em.enc.AluRR(masm_x64.AluOp.Sub, masm_x64.Width.W64, masm_x64.Gpr.R9, masm_x64.Gpr.R8)
    self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.R9, 4)
    self.em.enc.JccRelax(masm_x64.Cond.Ae, lead_found)
    self.em.enc.MovzxRM(masm_x64.Width.W32, masm_x64.Gpr.R9, masm_x64.Width.W8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.R8, masm_x64.Scale.S1, DispZero))
    self.em.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, masm_x64.Gpr.R9, 0xC0)
    self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.R9, 0x80)
    self.em.enc.JccRelax(masm_x64.Cond.Ne, lead_found)
    self.em.enc.StepR(masm_x64.StepOp.Dec, masm_x64.Width.W64, masm_x64.Gpr.R8)
    self.em.enc.JmpRelax(find_lead)

    self.em.Bind(lead_found)
    self.em.enc.MovzxRM(masm_x64.Width.W32, masm_x64.Gpr.R9, masm_x64.Width.W8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.R8, masm_x64.Scale.S1, DispZero))
    self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.R9, 0x80)
    self.em.enc.JccRelax(masm_x64.Cond.Ae, chk2)
    self.em.enc.MovRR(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Gpr.R9)
    self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Mem.Indexed(masm_x64.Gpr.R8, masm_x64.Gpr.R8, masm_x64.Scale.S1, DispZero))
    self.em.enc.JmpRelax(ret_switch)

    self.em.Bind(chk2)
    self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.R9, 0xE0)
    self.em.enc.JccRelax(masm_x64.Cond.Ae, chk3)
    self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Mem.Plus(masm_x64.Gpr.R8, DispTwo))
    self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rcx, RegLen)
    self.em.enc.JccRelax(masm_x64.Cond.A, no_unit)
    self.em.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, masm_x64.Gpr.R9, 0x1F)
    self.em.enc.ShiftRI(masm_x64.ShiftOp.Shl, masm_x64.Width.W32, masm_x64.Gpr.R9, 6)
    self.em.enc.MovzxRM(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Width.W8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.R8, masm_x64.Scale.S1, DispOne))
    self.em.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, masm_x64.Gpr.Rax, 0x3F)
    self.em.enc.AluRR(masm_x64.AluOp.Or, masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Gpr.R9)
    self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Mem.Indexed(masm_x64.Gpr.R8, masm_x64.Gpr.R8, masm_x64.Scale.S1, DispZero))
    self.em.enc.JmpRelax(ret_switch)

    self.em.Bind(chk3)
    self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.R9, 0xF0)
    self.em.enc.JccRelax(masm_x64.Cond.Ae, chk4)
    self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Mem.Plus(masm_x64.Gpr.R8, DispThree))
    self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rcx, RegLen)
    self.em.enc.JccRelax(masm_x64.Cond.A, no_unit)
    self.em.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, masm_x64.Gpr.R9, 0x0F)
    self.em.enc.ShiftRI(masm_x64.ShiftOp.Shl, masm_x64.Width.W32, masm_x64.Gpr.R9, 12)
    self.em.enc.MovzxRM(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Width.W8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.R8, masm_x64.Scale.S1, DispOne))
    self.em.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, masm_x64.Gpr.Rax, 0x3F)
    self.em.enc.ShiftRI(masm_x64.ShiftOp.Shl, masm_x64.Width.W32, masm_x64.Gpr.Rax, 6)
    self.em.enc.AluRR(masm_x64.AluOp.Or, masm_x64.Width.W32, masm_x64.Gpr.R9, masm_x64.Gpr.Rax)
    self.em.enc.MovzxRM(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Width.W8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.R8, masm_x64.Scale.S1, DispTwo))
    self.em.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, masm_x64.Gpr.Rax, 0x3F)
    self.em.enc.AluRR(masm_x64.AluOp.Or, masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Gpr.R9)
    self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Mem.Indexed(masm_x64.Gpr.R8, masm_x64.Gpr.R8, masm_x64.Scale.S1, DispZero))
    self.em.enc.JmpRelax(ret_switch)

    self.em.Bind(chk4)
    self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Mem.Plus(masm_x64.Gpr.R8, DispFour))
    self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rcx, RegLen)
    self.em.enc.JccRelax(masm_x64.Cond.A, no_unit)
    self.em.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, masm_x64.Gpr.R9, 0x07)
    self.em.enc.ShiftRI(masm_x64.ShiftOp.Shl, masm_x64.Width.W32, masm_x64.Gpr.R9, 18)
    self.em.enc.MovzxRM(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Width.W8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.R8, masm_x64.Scale.S1, DispOne))
    self.em.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, masm_x64.Gpr.Rax, 0x3F)
    self.em.enc.ShiftRI(masm_x64.ShiftOp.Shl, masm_x64.Width.W32, masm_x64.Gpr.Rax, 12)
    self.em.enc.AluRR(masm_x64.AluOp.Or, masm_x64.Width.W32, masm_x64.Gpr.R9, masm_x64.Gpr.Rax)
    self.em.enc.MovzxRM(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Width.W8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.R8, masm_x64.Scale.S1, DispTwo))
    self.em.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, masm_x64.Gpr.Rax, 0x3F)
    self.em.enc.ShiftRI(masm_x64.ShiftOp.Shl, masm_x64.Width.W32, masm_x64.Gpr.Rax, 6)
    self.em.enc.AluRR(masm_x64.AluOp.Or, masm_x64.Width.W32, masm_x64.Gpr.R9, masm_x64.Gpr.Rax)
    self.em.enc.MovzxRM(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Width.W8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.R8, masm_x64.Scale.S1, DispThree))
    self.em.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, masm_x64.Gpr.Rax, 0x3F)
    self.em.enc.AluRR(masm_x64.AluOp.Or, masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Gpr.R9)
    if unicode {
        self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Mem.Indexed(masm_x64.Gpr.R8, masm_x64.Gpr.R8, masm_x64.Scale.S1, DispZero))
    } else {
        self.em.enc.AluRI(masm_x64.AluOp.Sub, masm_x64.Width.W32, masm_x64.Gpr.Rax, 0x10000)
        self.em.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, masm_x64.Gpr.Rax, 0x3FF)
        self.em.enc.AluRI(masm_x64.AluOp.Or, masm_x64.Width.W32, masm_x64.Gpr.Rax, 0xDC00)
        self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Mem.Indexed(masm_x64.Gpr.R8, masm_x64.Gpr.R8, masm_x64.Scale.S1, DispOne))
    }
    self.em.enc.JmpRelax(ret_switch)

    // Odd `loc`: high half of the 4-byte pair at `byte`, `prev = loc - 1`.
    self.em.Bind(back_odd)
    self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.R8, masm_x64.Mem.Plus(masm_x64.Gpr.Rcx, DispFour))
    self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.R8, RegLen)
    self.em.enc.JccRelax(masm_x64.Cond.A, no_unit)
    self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.R9, masm_x64.Gpr.Rax)
    self.em.enc.MovzxRM(masm_x64.Width.W32, masm_x64.Gpr.R8, masm_x64.Width.W8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.Rcx, masm_x64.Scale.S1, DispZero))
    self.em.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, masm_x64.Gpr.R8, 0x07)
    self.em.enc.ShiftRI(masm_x64.ShiftOp.Shl, masm_x64.Width.W32, masm_x64.Gpr.R8, 18)
    self.em.enc.MovzxRM(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Width.W8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.Rcx, masm_x64.Scale.S1, DispOne))
    self.em.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, masm_x64.Gpr.Rax, 0x3F)
    self.em.enc.ShiftRI(masm_x64.ShiftOp.Shl, masm_x64.Width.W32, masm_x64.Gpr.Rax, 12)
    self.em.enc.AluRR(masm_x64.AluOp.Or, masm_x64.Width.W32, masm_x64.Gpr.R8, masm_x64.Gpr.Rax)
    self.em.enc.MovzxRM(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Width.W8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.Rcx, masm_x64.Scale.S1, DispTwo))
    self.em.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, masm_x64.Gpr.Rax, 0x3F)
    self.em.enc.ShiftRI(masm_x64.ShiftOp.Shl, masm_x64.Width.W32, masm_x64.Gpr.Rax, 6)
    self.em.enc.AluRR(masm_x64.AluOp.Or, masm_x64.Width.W32, masm_x64.Gpr.R8, masm_x64.Gpr.Rax)
    self.em.enc.MovzxRM(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Width.W8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.Rcx, masm_x64.Scale.S1, DispThree))
    self.em.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, masm_x64.Gpr.Rax, 0x3F)
    self.em.enc.AluRR(masm_x64.AluOp.Or, masm_x64.Width.W32, masm_x64.Gpr.R8, masm_x64.Gpr.Rax)
    self.em.enc.AluRI(masm_x64.AluOp.Sub, masm_x64.Width.W32, masm_x64.Gpr.R8, 0x10000)
    self.em.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W32, masm_x64.Gpr.R8, 10)
    self.em.enc.AluRI(masm_x64.AluOp.Or, masm_x64.Width.W32, masm_x64.Gpr.R8, 0xD800)
    self.em.enc.MovRR(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Gpr.R8)
    self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Mem.Plus(masm_x64.Gpr.R9, -DispOne))
    self.em.enc.JmpRelax(ret_switch)

    self.em.Bind(no_unit)
    self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Gpr.Rax)
    self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rax, Trunc[i32](regex.NoUnit))

    self.em.Bind(ret_switch)
    _ = self.em.enc.Switch(masm_x64.Gpr.Rdx, masm_x64.Gpr.R8, masm_x64.Gpr.R9, self.unit_back_rets.Items(), self.exit_no_match)
}

// Emits `sub_set_val`: input `esi = idx`, `rdi = new_val`, `edx = ret_id`, `r11d = pc`. Preserves `rsi, rdi, r11`.
// When `stack_top == 0` (zero active choice/lookaround frames), skips pushing `KindRestore` and sets
// `StateFlagDirtyVals` in `OffStateSticky` so `OpFail`'s `restart` cleans `vals` before any subsequent start attempt.
RxComp.EmitSubSetVal(mut self) {
    done := self.em.NewLabel()
    write_no_undo := self.em.NewLabel()
    full := self.em.NewLabel()
    self.em.Bind(self.sub_set_val)
    self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R8, masm_x64.Mem.Plus(RegState, OffStateValsPtr))
    self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R10, masm_x64.Mem.Indexed(masm_x64.Gpr.R8, masm_x64.Gpr.Rsi, masm_x64.Scale.S8, DispZero))
    self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.R10, masm_x64.Gpr.Rdi)
    self.em.enc.JccRelax(masm_x64.Cond.E, done)

    self.em.enc.AluMI(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateStackTop), DispZero)
    self.em.enc.JccRelax(masm_x64.Cond.E, write_no_undo)

    self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rax, Trunc[i32](KindRestore))
    self.em.EmitStackPush(masm_x64.Gpr.Rax, masm_x64.Gpr.Rsi, masm_x64.Gpr.R10, masm_x64.Gpr.R8, masm_x64.Gpr.R9, full)
    self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R8, masm_x64.Mem.Plus(RegState, OffStateValsPtr))
    self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Indexed(masm_x64.Gpr.R8, masm_x64.Gpr.Rsi, masm_x64.Scale.S8, DispZero), masm_x64.Gpr.Rdi)
    self.em.enc.JmpRelax(done)

    self.em.Bind(write_no_undo)
    self.em.enc.AluMI(masm_x64.AluOp.Or, masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStateSticky), StateFlagDirtyVals)
    self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Indexed(masm_x64.Gpr.R8, masm_x64.Gpr.Rsi, masm_x64.Scale.S8, DispZero), masm_x64.Gpr.Rdi)

    self.em.Bind(done)
    _ = self.em.enc.Switch(masm_x64.Gpr.Rdx, masm_x64.Gpr.R8, masm_x64.Gpr.R9, self.set_val_rets.Items(), self.exit_no_match)

    self.em.Bind(full)
    self.em.enc.StepR(masm_x64.StepOp.Inc, masm_x64.Width.W64, RegBudget)
    self.em.enc.MovRR(masm_x64.Width.W32, masm_x64.Gpr.Rdx, masm_x64.Gpr.R11)
    self.em.enc.JmpRelax(self.yield_stack_full)
}

// Emits a shared balanced-binary-search subroutine for large `Set` `si`.
// Input: `eax = u`, `edx = ret_id`; output: `eax = 1` (match) or `0` (miss). Preserves `r10, r11, rsi, rdi`.
RxComp.EmitSubLargeSet(mut self, si: int): InternalCompileError!void {
    st := self.p.sets[si]
    on_match := self.em.NewLabel()
    on_miss := self.em.NewLabel()
    non_ascii := self.em.NewLabel()
    ret_switch := self.em.NewLabel()

    self.em.Bind(self.set_subs[si])
    self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rax, 128)
    self.em.enc.JccRelax(masm_x64.Cond.Ae, non_ascii)
    self.em.EmitAsciiBitmapTest(masm_x64.Gpr.Rax, masm_x64.Gpr.R8, masm_x64.Gpr.R9, st.ascii_lo, st.ascii_hi, on_match, on_miss)

    self.em.Bind(non_ascii)
    start_i := Cast[int](st.start)
    end_i := start_i + Cast[int](st.len)
    try self.EmitRangeTree(start_i, end_i, on_match, on_miss)

    self.em.Bind(on_match)
    self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rax, 1)
    self.em.enc.JmpRelax(ret_switch)

    self.em.Bind(on_miss)
    self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rax, 0)

    self.em.Bind(ret_switch)
    _ = self.em.enc.Switch(masm_x64.Gpr.Rdx, masm_x64.Gpr.R8, masm_x64.Gpr.R9, self.set_rets[si].Items(), self.exit_no_match)
}

// Emits a balanced binary decision tree over sorted disjoint `Program.ranges[lo_idx..hi_idx]`.
RxComp.EmitRangeTree(mut self, lo_idx: int, hi_idx: int, on_match: masm_x64.Label, on_miss: masm_x64.Label): InternalCompileError!void {
    if self.em.Offset() > MaxJitCodeBytes {
        fail ErrLimit()
    }
    if lo_idx >= hi_idx {
        self.em.enc.JmpRelax(on_miss)
        return
    }
    if hi_idx - lo_idx <= 3 {
        for ri in lo_idx..hi_idx {
            r := self.p.ranges[ri]
            self.em.EmitRangeTest(masm_x64.Gpr.Rax, masm_x64.Gpr.R8, r.lo, r.hi, on_match)
        }
        self.em.enc.JmpRelax(on_miss)
        return
    }
    mid := lo_idx + (hi_idx - lo_idx) / 2
    r := self.p.ranges[mid]
    left := self.em.NewLabel()
    self.em.EmitCmpBlindedImm32(masm_x64.Gpr.Rax, masm_x64.Gpr.R8, r.lo)
    self.em.enc.JccRelax(masm_x64.Cond.B, left)
    self.em.EmitCmpBlindedImm32(masm_x64.Gpr.Rax, masm_x64.Gpr.R8, r.hi)
    self.em.enc.JccRelax(masm_x64.Cond.Be, on_match)
    try self.EmitRangeTree(mid + 1, hi_idx, on_match, on_miss)
    self.em.Bind(left)
    try self.EmitRangeTree(lo_idx, mid, on_match, on_miss)
}

// Emits all terminal/yield exit blocks and the shared epilogue. Returns `epilogue_offset`.
RxComp.EmitExits(mut self): int {
    store_and_exit := self.em.NewLabel()

    self.em.Bind(self.exit_match)
    self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rax, Trunc[i32](u32(MatchResult.Match)))
    self.em.enc.JmpRelax(store_and_exit)

    self.em.Bind(self.exit_no_match)
    self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rax, Trunc[i32](u32(MatchResult.NoMatch)))
    self.em.enc.JmpRelax(store_and_exit)

    self.em.Bind(self.yield_budget)
    self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rax, Trunc[i32](u32(MatchResult.Budget)))
    self.em.enc.MovMR(masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStateResumePc), masm_x64.Gpr.Rdx)
    self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateResumeLoc), RegLoc)
    self.em.enc.JmpRelax(store_and_exit)

    self.em.Bind(self.yield_interrupted)
    self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rax, Trunc[i32](u32(MatchResult.Interrupted)))
    self.em.enc.MovMR(masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStateResumePc), masm_x64.Gpr.Rdx)
    self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateResumeLoc), RegLoc)
    self.em.enc.JmpRelax(store_and_exit)

    self.em.Bind(self.yield_stack_full)
    self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rax, Trunc[i32](u32(MatchResult.StackFull)))
    self.em.enc.MovMR(masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStateResumePc), masm_x64.Gpr.Rdx)
    self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateResumeLoc), RegLoc)

    self.em.Bind(store_and_exit)
    self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateBudget), RegBudget)
    self.em.Bind(self.epilogue_lbl)
    return self.em.EmitEpilogue(self.opts.abi)
}
