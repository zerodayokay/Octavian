// Why: Each regex backtracker instruction in `oct_exec.regex.Program` must lower to call-free x86-64 code operating on `MatchState` stacks, registers, and capture slots identically to the interpreter.
// What: `RxComp.EmitInstructions`, `EmitJumpNext`, `EmitOpFail`, `EmitOpAssert`, `EmitIsLineTerminator`, `EmitIsWordChar`, `EmitOpString`, `EmitOpBackref`, `EmitOpLoop`, `EmitOpLoopEnd`, `EmitOpStar`, `EmitOpLook`, and `EmitOpLookEnd`.
// How: Binds per-PC labels (with `endbr64` when IBT is enabled), emits step-budget and periodic `poll_ptr` checks, pushes/pops typed `StackEntry` frames, and yields cleanly on budget, interrupt, or stack-full conditions.

import oct_exec.regex
import masm_x64

RxComp.EmitInstructions(mut self): InternalCompileError!void {
    fail_lbl := self.pc_labels[0]
    for pc_i in 0..self.p.insts.Len() {
        if self.em.Offset() > MaxJitCodeBytes {
            fail ErrLimit()
        }
        pc := Trunc[u32](pc_i)
        ins := self.p.insts[pc_i]
        self.em.Bind(self.pc_labels[pc_i])
        if self.opts.ibt {
            self.em.enc.Endbr64()
        }
        op := ins.op
        // Poll interrupt pointer on control-flow / backtracking / loop instructions and periodically on linear runs.
        check_poll := op == regex.OpFail || op == regex.OpSplit || op == regex.OpJmp || op == regex.OpLoop || op == regex.OpLoopEnd || op == regex.OpStar || (pc_i & 15) == 0

        if op == regex.OpFail {
            try self.EmitStepPoll(pc, true)
            try self.EmitOpFail()
        } else if op == regex.OpMatch {
            try self.EmitStepPoll(pc, false)
            self.em.enc.JmpRelax(self.exit_match)
        } else if op == regex.OpChar || op == regex.OpSet {
            try self.EmitStepPoll(pc, check_poll)
            try self.EmitUnitHereFast()
            matched := self.em.NewLabel()
            try self.EmitTakesTest(op == regex.OpChar, ins.x, matched, fail_lbl)
            self.em.Bind(matched)
            self.em.enc.MovRR(masm_x64.Width.W64, RegLoc, masm_x64.Gpr.Rcx)
            self.EmitJumpNext(pc_i, ins.y)
        } else if op == regex.OpSplit {
            try self.EmitStepPoll(pc, true)
            s_lbl := try self.AddYield(pc, YieldStackUndo)
            choice_op := KindChoice | (ins.y << 3)
            self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rax, Trunc[i32](choice_op))
            self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rdx, 0)
            self.em.EmitStackPush(masm_x64.Gpr.Rax, masm_x64.Gpr.Rdx, RegLoc, masm_x64.Gpr.R8, masm_x64.Gpr.R9, s_lbl)
            self.EmitJumpNext(pc_i, ins.x)
        } else if op == regex.OpJmp {
            try self.EmitStepPoll(pc, true)
            self.EmitJumpNext(pc_i, ins.x)
        } else if op == regex.OpSave {
            try self.EmitStepPoll(pc, check_poll)
            if pc == self.p.start && ins.x == 0 {
                // Entry `OpSave(0)` runs with an empty backtrack stack before any choice/lookaround;
                // writing `vals[0] = RegLoc` directly avoids `CallSetVal` and per-position `FrameRestore` churn.
                self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R8, masm_x64.Mem.Plus(RegState, OffStateValsPtr))
                self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.At(masm_x64.Gpr.R8), RegLoc)
            } else {
                self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.R11, Trunc[i32](pc))
                self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rsi, Trunc[i32](ins.x))
                self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rdi, RegLoc)
                try self.CallSetVal()
            }
            self.EmitJumpNext(pc_i, ins.y)
        } else if op == regex.OpReset {
            try self.EmitStepPoll(pc, check_poll)
            if ins.x < ins.z {
                self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.R11, Trunc[i32](pc))
                self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rsi, Trunc[i32](ins.x))
                self.em.enc.MovImm64(masm_x64.Gpr.Rdi, Trunc[i64](regex.NoLoc))
                loop_lbl := self.em.NewLabel()
                done_lbl := self.em.NewLabel()
                self.em.Bind(loop_lbl)
                self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rsi, Trunc[i32](ins.z))
                self.em.enc.JccRelax(masm_x64.Cond.Ae, done_lbl)
                try self.CallSetVal()
                self.em.enc.StepR(masm_x64.StepOp.Inc, masm_x64.Width.W32, masm_x64.Gpr.Rsi)
                self.em.enc.JmpRelax(loop_lbl)
                self.em.Bind(done_lbl)
            }
            self.EmitJumpNext(pc_i, ins.y)
        } else if op == regex.OpAssert {
            try self.EmitStepPoll(pc, check_poll)
            try self.EmitOpAssert(pc_i, ins)
        } else if op == regex.OpCharBack || op == regex.OpSetBack {
            try self.EmitStepPoll(pc, check_poll)
            self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rax, RegLoc)
            try self.CallUnitBack()
            matched := self.em.NewLabel()
            try self.EmitTakesTest(op == regex.OpCharBack, ins.x, matched, fail_lbl)
            self.em.Bind(matched)
            self.em.enc.MovRR(masm_x64.Width.W64, RegLoc, masm_x64.Gpr.Rcx)
            self.EmitJumpNext(pc_i, ins.y)
        } else if op == regex.OpString {
            try self.EmitStepPoll(pc, check_poll)
            try self.EmitOpString(pc_i, ins)
        } else if op == regex.OpBackref {
            try self.EmitStepPoll(pc, check_poll)
            try self.EmitOpBackref(pc_i, ins)
        } else if op == regex.OpCntInit {
            try self.EmitStepPoll(pc, check_poll)
            self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.R11, Trunc[i32](pc))
            self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rsi, Trunc[i32](self.p.slots + ins.x))
            self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rdi, 0)
            try self.CallSetVal()
            self.EmitJumpNext(pc_i, ins.y)
        } else if op == regex.OpMark {
            try self.EmitStepPoll(pc, check_poll)
            self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.R11, Trunc[i32](pc))
            self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rsi, Trunc[i32](self.p.slots + ins.x))
            self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rdi, RegLoc)
            try self.CallSetVal()
            self.EmitJumpNext(pc_i, ins.y)
        } else if op == regex.OpLoop {
            try self.EmitStepPoll(pc, true)
            try self.EmitOpLoop(pc, ins)
        } else if op == regex.OpLoopEnd {
            try self.EmitStepPoll(pc, true)
            try self.EmitOpLoopEnd(pc, pc_i, ins)
        } else if op == regex.OpStar {
            try self.EmitOpStar(pc, pc_i, ins)
        } else if op == regex.OpLook {
            try self.EmitStepPoll(pc, check_poll)
            try self.EmitOpLook(pc, pc_i, ins)
        } else if op == regex.OpLookEnd {
            try self.EmitStepPoll(pc, check_poll)
            self.EmitOpLookEnd(ins)
        }
    }
}

// Emits a jump to `target` unless `target == pc_i + 1` (fall-through).
RxComp.EmitJumpNext(mut self, pc_i: int, target: u32) {
    if Cast[int](target) != pc_i + 1 {
        self.em.enc.JmpRelax(self.pc_labels[Cast[int](target)])
    }
}

// Emits `OpFail` (pc 0): pop one backtrack frame or restart at next position.
RxComp.EmitOpFail(mut self): OutOfMemory!void {
    restart := self.em.NewLabel()
    is_restore := self.em.NewLabel()
    is_look := self.em.NewLabel()
    is_give := self.em.NewLabel()

    self.em.EmitStackPop(masm_x64.Gpr.Rax, masm_x64.Gpr.Rsi, masm_x64.Gpr.Rdi, masm_x64.Gpr.R8, restart)
    self.em.enc.MovRR(masm_x64.Width.W32, masm_x64.Gpr.Rcx, masm_x64.Gpr.Rax)
    self.em.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, masm_x64.Gpr.Rcx, 7)
    self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rcx, Trunc[i32](KindRestore))
    self.em.enc.JccRelax(masm_x64.Cond.E, is_restore)
    self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rcx, Trunc[i32](KindLook))
    self.em.enc.JccRelax(masm_x64.Cond.E, is_look)
    self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rcx, Trunc[i32](KindGive))
    self.em.enc.JccRelax(masm_x64.Cond.E, is_give)

    // FrameChoice: resume at `op >> 3` with `loc = rdi`.
    self.em.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W32, masm_x64.Gpr.Rax, 3)
    self.em.enc.MovRR(masm_x64.Width.W64, RegLoc, masm_x64.Gpr.Rdi)
    self.em.enc.JmpRelax(self.pc_dispatch)

    // FrameRestore: restore `vals[idx] = loc` and continue failing.
    self.em.Bind(is_restore)
    self.em.enc.AluRM(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rsi, masm_x64.Mem.Plus(RegState, OffStateValsLen))
    self.em.enc.JccRelax(masm_x64.Cond.Ae, self.pc_labels[0])
    self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R8, masm_x64.Mem.Plus(RegState, OffStateValsPtr))
    self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Indexed(masm_x64.Gpr.R8, masm_x64.Gpr.Rsi, masm_x64.Scale.S8, DispZero), masm_x64.Gpr.Rdi)
    self.em.enc.JmpRelax(self.pc_labels[0])

    // FrameLook: `idx == 0` -> positive (keep failing); `idx != 0` -> negative succeeded at `cont_pc = idx - 1`.
    self.em.Bind(is_look)
    self.em.enc.TestRR(masm_x64.Width.W32, masm_x64.Gpr.Rsi, masm_x64.Gpr.Rsi)
    self.em.enc.JccRelax(masm_x64.Cond.E, self.pc_labels[0])
    self.em.enc.StepR(masm_x64.StepOp.Dec, masm_x64.Width.W32, masm_x64.Gpr.Rsi)
    self.em.enc.MovRR(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Gpr.Rsi)
    self.em.enc.MovRR(masm_x64.Width.W64, RegLoc, masm_x64.Gpr.Rdi)
    self.em.enc.JmpRelax(self.pc_dispatch)

    // FrameGive: if `idx > 0`, step back one unit, re-push `(op, idx - 1, prev)`, and resume at `op >> 3`.
    self.em.Bind(is_give)
    self.em.enc.TestRR(masm_x64.Width.W32, masm_x64.Gpr.Rsi, masm_x64.Gpr.Rsi)
    self.em.enc.JccRelax(masm_x64.Cond.E, self.pc_labels[0])
    self.em.enc.MovRR(masm_x64.Width.W32, masm_x64.Gpr.R10, masm_x64.Gpr.Rax)
    self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Gpr.Rdi)
    try self.CallUnitBack()
    self.em.enc.StepR(masm_x64.StepOp.Dec, masm_x64.Width.W32, masm_x64.Gpr.Rsi)
    self.em.EmitStackPush(masm_x64.Gpr.R10, masm_x64.Gpr.Rsi, masm_x64.Gpr.Rcx, masm_x64.Gpr.R8, masm_x64.Gpr.R9, self.exit_no_match)
    self.em.enc.MovRR(masm_x64.Width.W64, RegLoc, masm_x64.Gpr.Rcx)
    self.em.enc.MovRR(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Gpr.R10)
    self.em.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W32, masm_x64.Gpr.Rax, 3)
    self.em.enc.JmpRelax(self.pc_dispatch)

    // Stack empty: Restart at next start position (with dirty-vals reset, anchor fast-skip, and inline ASCII advance).
    self.em.Bind(restart)
    if self.p.analysis.anchored_start {
        self.em.enc.JmpRelax(self.exit_no_match)
        return
    }
    self.em.enc.TestMI(masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStateSticky), StateFlagSticky)
    self.em.enc.JccRelax(masm_x64.Cond.Ne, self.exit_no_match)

    // Clean `vals[0..slots]` (`NoLoc`) and `vals[slots..slots+regs]` (`0`) if `sub_set_val` wrote while `stack_top == 0`.
    vals_clean := self.em.NewLabel()
    self.em.enc.TestMI(masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStateSticky), StateFlagDirtyVals)
    self.em.enc.JccRelax(masm_x64.Cond.E, vals_clean)
    self.em.enc.AluMI(masm_x64.AluOp.And, masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStateSticky), StateMaskClearDirty)
    self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R8, masm_x64.Mem.Plus(RegState, OffStateValsPtr))
    self.em.enc.MovImm64(masm_x64.Gpr.Rax, Trunc[i64](regex.NoLoc))
    self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rcx, 0)
    clr_slots := self.em.NewLabel()
    clr_slots_done := self.em.NewLabel()
    self.em.Bind(clr_slots)
    self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rcx, Trunc[i32](self.p.slots))
    self.em.enc.JccRelax(masm_x64.Cond.Ae, clr_slots_done)
    self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Indexed(masm_x64.Gpr.R8, masm_x64.Gpr.Rcx, masm_x64.Scale.S8, DispZero), masm_x64.Gpr.Rax)
    self.em.enc.StepR(masm_x64.StepOp.Inc, masm_x64.Width.W32, masm_x64.Gpr.Rcx)
    self.em.enc.JmpRelax(clr_slots)
    self.em.Bind(clr_slots_done)
    if self.p.regs > 0 {
        total_v := Trunc[i32](self.p.slots + self.p.regs)
        self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rax, 0)
        clr_regs := self.em.NewLabel()
        clr_regs_done := self.em.NewLabel()
        self.em.Bind(clr_regs)
        self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rcx, total_v)
        self.em.enc.JccRelax(masm_x64.Cond.Ae, clr_regs_done)
        self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Indexed(masm_x64.Gpr.R8, masm_x64.Gpr.Rcx, masm_x64.Scale.S8, DispZero), masm_x64.Gpr.Rax)
        self.em.enc.StepR(masm_x64.StepOp.Inc, masm_x64.Width.W32, masm_x64.Gpr.Rcx)
        self.em.enc.JmpRelax(clr_regs)
        self.em.Bind(clr_regs_done)
    }
    self.em.Bind(vals_clean)

    // Anchor-aware fast restarts when `PhaseAnchor` is active (`StateFlagAnchorActive`).
    if self.plan.kind == regex.PrefilterKind.AnchorLeadClass {
        normal_restart := self.em.NewLabel()
        self.em.enc.TestMI(masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStateSticky), StateFlagAnchorActive)
        self.em.enc.JccRelax(masm_x64.Cond.E, normal_restart)
        if self.plan.skip_on_fail {
            // Safe to skip straight past the failed anchor byte to SIMD-scan for the next occurrence!
            self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rsi, masm_x64.Mem.Plus(RegState, OffStateScanAt))
            self.em.enc.StepR(masm_x64.StepOp.Inc, masm_x64.Width.W64, masm_x64.Gpr.Rsi)
            self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rsi, RegLen)
            self.em.enc.JccRelax(masm_x64.Cond.Ae, self.exit_no_match)
            self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Mem.Indexed(masm_x64.Gpr.Rsi, masm_x64.Gpr.Rsi, masm_x64.Scale.S1, DispZero))
            self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateStartLoc), masm_x64.Gpr.Rax)
            self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateScanAt), masm_x64.Gpr.Rsi)
            self.em.enc.MovMI(masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStatePhase), PhaseAnchor)
            self.em.enc.JmpRelax(self.phase_anchor_lbl)
        } else {
            next_anchor := self.em.NewLabel()
            self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Mem.Plus(RegState, OffStateStartLoc))
            self.em.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, masm_x64.Gpr.Rcx, 1)
            self.em.enc.StepR(masm_x64.StepOp.Inc, masm_x64.Width.W64, masm_x64.Gpr.Rcx)
            self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R10, masm_x64.Mem.Plus(RegState, OffStateScanAt))
            self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.R11, masm_x64.Gpr.R10)
            self.em.enc.AluRI(masm_x64.AluOp.Sub, masm_x64.Width.W64, masm_x64.Gpr.R11, Trunc[i32](self.plan.min_before))
            self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Gpr.R11)
            self.em.enc.JccRelax(masm_x64.Cond.A, next_anchor)
            self.em.enc.Lea(masm_x64.Width.W64, RegLoc, masm_x64.Mem.Indexed(masm_x64.Gpr.Rcx, masm_x64.Gpr.Rcx, masm_x64.Scale.S1, DispZero))
            self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateStartLoc), RegLoc)
            self.em.enc.JmpRelax(self.pc_labels[Cast[int](self.p.start)])

            self.em.Bind(next_anchor)
            self.em.enc.StepR(masm_x64.StepOp.Inc, masm_x64.Width.W64, masm_x64.Gpr.R10)
            self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.R10, RegLen)
            self.em.enc.JccRelax(masm_x64.Cond.Ae, self.exit_no_match)
            self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Mem.Indexed(masm_x64.Gpr.R10, masm_x64.Gpr.R10, masm_x64.Scale.S1, DispZero))
            self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateStartLoc), masm_x64.Gpr.Rax)
            self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateScanAt), masm_x64.Gpr.R10)
            self.em.enc.MovMI(masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStatePhase), PhaseAnchor)
            self.em.enc.JmpRelax(self.phase_anchor_lbl)
        }
        self.em.Bind(normal_restart)
    } else if self.plan.kind == regex.PrefilterKind.AnchorLit {
        normal_restart := self.em.NewLabel()
        next_anchor := self.em.NewLabel()
        lit_loop := self.em.NewLabel()
        lit_inc := self.em.NewLabel()
        lit_ok := self.em.NewLabel()
        min_b := Trunc[i32](self.plan.min_before)

        self.em.enc.TestMI(masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStateSticky), StateFlagAnchorActive)
        self.em.enc.JccRelax(masm_x64.Cond.E, normal_restart)
        self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Mem.Plus(RegState, OffStateStartLoc))
        self.em.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, masm_x64.Gpr.Rcx, 1)
        self.em.enc.StepR(masm_x64.StepOp.Inc, masm_x64.Width.W64, masm_x64.Gpr.Rcx)
        self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R10, masm_x64.Mem.Plus(RegState, OffStateScanAt))
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.R11, masm_x64.Gpr.R10)
        self.em.enc.AluRI(masm_x64.AluOp.Sub, masm_x64.Width.W64, masm_x64.Gpr.R11, min_b)

        if self.plan.has_first_ascii {
            self.EmitLoadAsciiBitmap(self.plan.ascii_lo, self.plan.ascii_hi, masm_x64.Gpr.R8, masm_x64.Gpr.R9, masm_x64.Gpr.Rax)
            self.em.Bind(lit_loop)
            self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Gpr.R11)
            self.em.enc.JccRelax(masm_x64.Cond.A, next_anchor)
            self.em.enc.MovzxRM(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Width.W8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.Rcx, masm_x64.Scale.S1, DispZero))
            self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rax, 128)
            self.em.enc.JccRelax(masm_x64.Cond.Ae, lit_inc)
            self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rdx, masm_x64.Gpr.R8)
            self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rax, 64)
            self.em.enc.CmovRR(masm_x64.Cond.Ae, masm_x64.Width.W64, masm_x64.Gpr.Rdx, masm_x64.Gpr.R9)
            self.em.enc.BtRR(masm_x64.Width.W64, masm_x64.Gpr.Rdx, masm_x64.Gpr.Rax)
            self.em.enc.JccRelax(masm_x64.Cond.B, lit_ok)
            self.em.Bind(lit_inc)
            self.em.enc.StepR(masm_x64.StepOp.Inc, masm_x64.Width.W64, masm_x64.Gpr.Rcx)
            self.em.enc.JmpRelax(lit_loop)
        } else {
            self.em.Bind(lit_loop)
            self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Gpr.R11)
            self.em.enc.JccRelax(masm_x64.Cond.A, next_anchor)
            self.em.enc.MovzxRM(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Width.W8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.Rcx, masm_x64.Scale.S1, DispZero))
            self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rax, 128)
            self.em.enc.JccRelax(masm_x64.Cond.B, lit_ok)
            self.em.enc.StepR(masm_x64.StepOp.Inc, masm_x64.Width.W64, masm_x64.Gpr.Rcx)
            self.em.enc.JmpRelax(lit_loop)
        }

        self.em.Bind(lit_ok)
        self.em.enc.Lea(masm_x64.Width.W64, RegLoc, masm_x64.Mem.Indexed(masm_x64.Gpr.Rcx, masm_x64.Gpr.Rcx, masm_x64.Scale.S1, DispZero))
        self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateStartLoc), RegLoc)
        self.em.enc.JmpRelax(self.pc_labels[Cast[int](self.p.start)])

        self.em.Bind(next_anchor)
        self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Mem.Plus(masm_x64.Gpr.R11, DispOne))
        self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Mem.Indexed(masm_x64.Gpr.Rax, masm_x64.Gpr.Rax, masm_x64.Scale.S1, DispZero))
        self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateStartLoc), masm_x64.Gpr.Rax)
        self.em.enc.StepR(masm_x64.StepOp.Inc, masm_x64.Width.W64, masm_x64.Gpr.R10)
        self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateScanAt), masm_x64.Gpr.R10)
        self.em.enc.MovMI(masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStatePhase), PhaseAnchor)
        self.em.enc.JmpRelax(self.phase_anchor_lbl)

        self.em.Bind(normal_restart)
    }

    restart_slow := self.em.NewLabel()
    self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Mem.Plus(RegState, OffStateStartLoc))
    self.em.enc.TestRI(masm_x64.Width.W32, masm_x64.Gpr.Rax, 1)
    self.em.enc.JccRelax(masm_x64.Cond.Ne, restart_slow)
    self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Gpr.Rax)
    self.em.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, masm_x64.Gpr.Rcx, 1)
    self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rcx, RegLen)
    self.em.enc.JccRelax(masm_x64.Cond.Ae, self.exit_no_match)
    self.em.enc.MovzxRM(masm_x64.Width.W32, masm_x64.Gpr.R8, masm_x64.Width.W8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.Rcx, masm_x64.Scale.S1, DispZero))
    self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.R8, 0x80)
    self.em.enc.JccRelax(masm_x64.Cond.Ae, restart_slow)
    self.em.enc.Lea(masm_x64.Width.W64, RegLoc, masm_x64.Mem.Plus(masm_x64.Gpr.Rax, DispTwo))
    self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateStartLoc), RegLoc)
    self.em.enc.JmpRelax(self.enter_attempt_lbl)

    self.em.Bind(restart_slow)
    try self.CallUnitAt()
    self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rax, Trunc[i32](regex.NoUnit))
    self.em.enc.JccRelax(masm_x64.Cond.E, self.exit_no_match)
    self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateStartLoc), masm_x64.Gpr.Rcx)
    self.em.enc.MovRR(masm_x64.Width.W64, RegLoc, masm_x64.Gpr.Rcx)
    self.em.enc.JmpRelax(self.enter_attempt_lbl)
}

// Emits `OpAssert` (`^`, `$`, `\b`, `\B`, multiline and fold variants).
RxComp.EmitOpAssert(mut self, pc_i: int, ins: regex.Inst): OutOfMemory!void {
    fail_lbl := self.pc_labels[0]
    kind := ins.x
    if kind == regex.AssertBegin {
        self.em.enc.TestRR(masm_x64.Width.W64, RegLoc, RegLoc)
        self.em.enc.JccRelax(masm_x64.Cond.Ne, fail_lbl)
        self.EmitJumpNext(pc_i, ins.y)
        return
    }
    if kind == regex.AssertBeginLine {
        ok := self.em.NewLabel()
        self.em.enc.TestRR(masm_x64.Width.W64, RegLoc, RegLoc)
        self.em.enc.JccRelax(masm_x64.Cond.E, ok)
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rax, RegLoc)
        try self.CallUnitBack()
        self.EmitIsLineTerminator(masm_x64.Gpr.Rax, ok, fail_lbl)
        self.em.Bind(ok)
        self.EmitJumpNext(pc_i, ins.y)
        return
    }
    if kind == regex.AssertEnd {
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rax, RegLoc)
        try self.CallUnitAt()
        self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rax, Trunc[i32](regex.NoUnit))
        self.em.enc.JccRelax(masm_x64.Cond.Ne, fail_lbl)
        self.EmitJumpNext(pc_i, ins.y)
        return
    }
    if kind == regex.AssertEndLine {
        ok := self.em.NewLabel()
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rax, RegLoc)
        try self.CallUnitAt()
        self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rax, Trunc[i32](regex.NoUnit))
        self.em.enc.JccRelax(masm_x64.Cond.E, ok)
        self.EmitIsLineTerminator(masm_x64.Gpr.Rax, ok, fail_lbl)
        self.em.Bind(ok)
        self.EmitJumpNext(pc_i, ins.y)
        return
    }

    // Word boundary (`\b`, `\B`, and `i`+`u`/`v` fold variants).
    fold := kind == regex.AssertWordFold || kind == regex.AssertNotWordFold
    want_eq := kind == regex.AssertNotWord || kind == regex.AssertNotWordFold
    self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rax, RegLoc)
    try self.CallUnitBack()
    self.EmitIsWordChar(masm_x64.Gpr.Rax, masm_x64.Gpr.Rsi, fold)
    self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rax, RegLoc)
    try self.CallUnitAt()
    self.EmitIsWordChar(masm_x64.Gpr.Rax, masm_x64.Gpr.Rdi, fold)
    self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rsi, masm_x64.Gpr.Rdi)
    self.em.enc.JccRelax(if want_eq { masm_x64.Cond.Ne } else { masm_x64.Cond.E }, fail_lbl)
    self.EmitJumpNext(pc_i, ins.y)
}

RxComp.EmitIsLineTerminator(mut self, reg: masm_x64.Gpr, on_yes: masm_x64.Label, on_no: masm_x64.Label) {
    self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, reg, 0x0A)
    self.em.enc.JccRelax(masm_x64.Cond.E, on_yes)
    self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, reg, 0x0D)
    self.em.enc.JccRelax(masm_x64.Cond.E, on_yes)
    self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, reg, 0x2028)
    self.em.enc.JccRelax(masm_x64.Cond.E, on_yes)
    self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, reg, 0x2029)
    self.em.enc.JccRelax(masm_x64.Cond.E, on_yes)
    self.em.enc.JmpRelax(on_no)
}

// Sets `dst` to 1 if `src` is a WordChar (`0-9`, `A-Z`, `a-z`, `_`, plus `0x17F`/`0x212A` when `fold`), else 0.
// Clobbers `r8` via `EmitRangeTest`.
RxComp.EmitIsWordChar(mut self, src: masm_x64.Gpr, dst: masm_x64.Gpr, fold: bool) {
    yes := self.em.NewLabel()
    self.em.enc.MovRI(masm_x64.Width.W32, dst, 1)
    self.em.EmitRangeTest(src, masm_x64.Gpr.R8, 0x30, 0x39, yes)
    self.em.EmitRangeTest(src, masm_x64.Gpr.R8, 0x41, 0x5A, yes)
    self.em.EmitRangeTest(src, masm_x64.Gpr.R8, 0x61, 0x7A, yes)
    self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, src, 0x5F)
    self.em.enc.JccRelax(masm_x64.Cond.E, yes)
    if fold {
        self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, src, 0x17F)
        self.em.enc.JccRelax(masm_x64.Cond.E, yes)
        self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, src, 0x212A)
        self.em.enc.JccRelax(masm_x64.Cond.E, yes)
    }
    self.em.enc.MovRI(masm_x64.Width.W32, dst, 0)
    self.em.Bind(yes)
}

// Emits `OpString`: compares `ins.z` bytes from `Program.bytes[ins.x..]` at `RegLoc` when even.
RxComp.EmitOpString(mut self, pc_i: int, ins: regex.Inst): InternalCompileError!void {
    fail_lbl := self.pc_labels[0]
    self.em.enc.TestRI(masm_x64.Width.W32, RegLoc, 1)
    self.em.enc.JccRelax(masm_x64.Cond.Ne, fail_lbl)
    self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rax, RegLoc)
    self.em.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, masm_x64.Gpr.Rax, 1)
    self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Mem.Plus(masm_x64.Gpr.Rax, Trunc[i32](ins.z)))
    self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rcx, RegLen)
    self.em.enc.JccRelax(masm_x64.Cond.A, fail_lbl)

    x := Cast[int](ins.x)
    n := Cast[int](ins.z)
    self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.R8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.Rax, masm_x64.Scale.S1, DispZero))
    try self.EmitBytesEqualAt(masm_x64.Gpr.R8, self.p.bytes[x..x + n], fail_lbl)
    self.em.enc.AluRI(masm_x64.AluOp.Add, masm_x64.Width.W64, RegLoc, Trunc[i32](n * 2))
    self.EmitJumpNext(pc_i, ins.y)
}

// Emits case-sensitive `OpBackref` (forward and backward), matching `Backtracker.BackrefHere`.
RxComp.EmitOpBackref(mut self, pc_i: int, ins: regex.Inst): InternalCompileError!void {
    fail_lbl := self.pc_labels[0]
    count := Cast[int](ins.z >> 2)
    base := Cast[int](ins.x)
    back := (ins.z & 1) != 0

    found_group := self.em.NewLabel()
    no_group := self.em.NewLabel()
    self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R8, masm_x64.Mem.Plus(RegState, OffStateValsPtr))
    self.em.enc.MovImm64(masm_x64.Gpr.Rcx, Trunc[i64](regex.NoLoc))
    for k in 0..count {
        if self.em.Offset() > MaxJitCodeBytes {
            fail ErrLimit()
        }
        g := self.p.pool[base + k]
        s_off := Trunc[i32](Cast[int](2 * g) * SizeOfU64)
        e_off := Trunc[i32](Cast[int](2 * g + 1) * SizeOfU64)
        next_g := self.em.NewLabel()
        self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rsi, masm_x64.Mem.Plus(masm_x64.Gpr.R8, s_off))
        self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rsi, masm_x64.Gpr.Rcx)
        self.em.enc.JccRelax(masm_x64.Cond.E, next_g)
        self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rdi, masm_x64.Mem.Plus(masm_x64.Gpr.R8, e_off))
        self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rdi, masm_x64.Gpr.Rcx)
        self.em.enc.JccRelax(masm_x64.Cond.Ne, found_group)
        self.em.Bind(next_g)
    }
    self.em.enc.JmpRelax(no_group)

    self.em.Bind(found_group)
    // `rsi = s`, `rdi = e`, `r10 = y = loc`.
    self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.R10, RegLoc)
    cmp_loop := self.em.NewLabel()
    cmp_done := self.em.NewLabel()
    if back {
        // Backward: walk `x` from `e` (`rdi`) down to `s` (`rsi`).
        self.em.Bind(cmp_loop)
        self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rdi, masm_x64.Gpr.Rsi)
        self.em.enc.JccRelax(masm_x64.Cond.E, cmp_done)
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Gpr.Rdi)
        try self.CallUnitBack()
        self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rax, Trunc[i32](regex.NoUnit))
        self.em.enc.JccRelax(masm_x64.Cond.E, fail_lbl)
        self.em.enc.MovRR(masm_x64.Width.W32, masm_x64.Gpr.R11, masm_x64.Gpr.Rax)
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rdi, masm_x64.Gpr.Rcx)
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Gpr.R10)
        try self.CallUnitBack()
        self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rax, Trunc[i32](regex.NoUnit))
        self.em.enc.JccRelax(masm_x64.Cond.E, fail_lbl)
        self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.R11, masm_x64.Gpr.Rax)
        self.em.enc.JccRelax(masm_x64.Cond.Ne, fail_lbl)
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.R10, masm_x64.Gpr.Rcx)
        self.em.enc.JmpRelax(cmp_loop)
    } else {
        // Forward: walk `x` from `s` (`rsi`) up to `e` (`rdi`).
        self.em.Bind(cmp_loop)
        self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rsi, masm_x64.Gpr.Rdi)
        self.em.enc.JccRelax(masm_x64.Cond.E, cmp_done)
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Gpr.Rsi)
        try self.CallUnitAt()
        self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rax, Trunc[i32](regex.NoUnit))
        self.em.enc.JccRelax(masm_x64.Cond.E, fail_lbl)
        self.em.enc.MovRR(masm_x64.Width.W32, masm_x64.Gpr.R11, masm_x64.Gpr.Rax)
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rsi, masm_x64.Gpr.Rcx)
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Gpr.R10)
        try self.CallUnitAt()
        self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rax, Trunc[i32](regex.NoUnit))
        self.em.enc.JccRelax(masm_x64.Cond.E, fail_lbl)
        self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.R11, masm_x64.Gpr.Rax)
        self.em.enc.JccRelax(masm_x64.Cond.Ne, fail_lbl)
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.R10, masm_x64.Gpr.Rcx)
        self.em.enc.JmpRelax(cmp_loop)
    }
    self.em.Bind(cmp_done)
    self.em.enc.MovRR(masm_x64.Width.W64, RegLoc, masm_x64.Gpr.R10)
    self.em.Bind(no_group)
    self.EmitJumpNext(pc_i, ins.y)
}

// Emits `OpLoop`: min/max check + greedy or lazy `FrameChoice`.
RxComp.EmitOpLoop(mut self, pc: u32, ins: regex.Inst): OutOfMemory!void {
    info := Cast[int](ins.x)
    cnt_idx := Cast[int](self.p.slots + self.p.pool[info + PoolLoopCount])
    min_cnt := self.p.pool[info + PoolLoopMin]
    max_cnt := self.p.pool[info + PoolLoopMax]
    flags := self.p.pool[info + PoolLoopFlags]
    exit_pc := self.p.pool[info + PoolLoopExit]

    cnt_off := Trunc[i32](cnt_idx * SizeOfU64)
    self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R8, masm_x64.Mem.Plus(RegState, OffStateValsPtr))
    self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Mem.Plus(masm_x64.Gpr.R8, cnt_off))

    if min_cnt > 0 {
        self.em.enc.MovImm64(masm_x64.Gpr.Rcx, i64(min_cnt))
        self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Gpr.Rcx)
        self.em.enc.JccRelax(masm_x64.Cond.B, self.pc_labels[Cast[int](ins.y)])
    }
    if (flags & LoopFlagUnbounded) == 0 {
        self.em.enc.MovImm64(masm_x64.Gpr.Rcx, i64(max_cnt))
        self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Gpr.Rcx)
        self.em.enc.JccRelax(masm_x64.Cond.Ae, self.pc_labels[Cast[int](exit_pc)])
    }

    s_lbl := try self.AddYield(pc, YieldStackUndo)
    greedy := (flags & LoopFlagGreedy) != 0
    alt_pc := if greedy { exit_pc } else { ins.y }
    first_pc := if greedy { ins.y } else { exit_pc }
    self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rax, Trunc[i32](KindChoice | (alt_pc << 3)))
    self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rdx, 0)
    self.em.EmitStackPush(masm_x64.Gpr.Rax, masm_x64.Gpr.Rdx, RegLoc, masm_x64.Gpr.R8, masm_x64.Gpr.R9, s_lbl)
    self.em.enc.JmpRelax(self.pc_labels[Cast[int](first_pc)])
}

// Emits `OpLoopEnd`: nullable empty check and counter increment.
RxComp.EmitOpLoopEnd(mut self, pc: u32, pc_i: int, ins: regex.Inst): OutOfMemory!void {
    info := Cast[int](ins.x)
    ci := self.p.slots + self.p.pool[info + PoolLoopCount]
    mi := self.p.slots + self.p.pool[info + PoolLoopMark]
    min_cnt := self.p.pool[info + PoolLoopMin]
    flags := self.p.pool[info + PoolLoopFlags]
    unbounded := (flags & LoopFlagUnbounded) != 0
    nullable := (flags & LoopFlagNullable) != 0

    cnt_off := Trunc[i32](Cast[int](ci) * SizeOfU64)
    self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R8, masm_x64.Mem.Plus(RegState, OffStateValsPtr))
    self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rdi, masm_x64.Mem.Plus(masm_x64.Gpr.R8, cnt_off))

    if nullable {
        skip_empty := self.em.NewLabel()
        if min_cnt > 0 {
            self.em.enc.MovImm64(masm_x64.Gpr.Rcx, i64(min_cnt))
            self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rdi, masm_x64.Gpr.Rcx)
            self.em.enc.JccRelax(masm_x64.Cond.B, skip_empty)
        }
        mark_off := Trunc[i32](Cast[int](mi) * SizeOfU64)
        self.em.enc.AluRM(masm_x64.AluOp.Cmp, masm_x64.Width.W64, RegLoc, masm_x64.Mem.Plus(masm_x64.Gpr.R8, mark_off))
        self.em.enc.JccRelax(masm_x64.Cond.E, self.pc_labels[0])
        self.em.Bind(skip_empty)
    }

    if unbounded {
        if min_cnt > 0 {
            no_inc := self.em.NewLabel()
            self.em.enc.MovImm64(masm_x64.Gpr.Rcx, i64(min_cnt))
            self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rdi, masm_x64.Gpr.Rcx)
            self.em.enc.JccRelax(masm_x64.Cond.Ae, no_inc)
            self.em.enc.StepR(masm_x64.StepOp.Inc, masm_x64.Width.W64, masm_x64.Gpr.Rdi)
            self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.R11, Trunc[i32](pc))
            self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rsi, Trunc[i32](ci))
            try self.CallSetVal()
            self.em.Bind(no_inc)
        }
    } else {
        self.em.enc.StepR(masm_x64.StepOp.Inc, masm_x64.Width.W64, masm_x64.Gpr.Rdi)
        self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.R11, Trunc[i32](pc))
        self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rsi, Trunc[i32](ci))
        try self.CallSetVal()
    }
    self.EmitJumpNext(pc_i, ins.y)
}

// Emits `OpStar`: greedy single-unit loop with mid-loop budget polling, register-resident ASCII fast loop,
// and `FrameGive` push (omitted when auto-possessified via `Program.IsPossessiveStarSet`).
RxComp.EmitOpStar(mut self, pc: u32, pc_i: int, ins: regex.Inst): OutOfMemory!void {
    info := Cast[int](ins.x)
    is_char := self.p.pool[info + PoolStarOp] == u32(regex.OpChar)
    val := self.p.pool[info + PoolStarVal]
    min_cnt := self.p.pool[info + PoolStarMin]
    max_cnt := self.p.pool[info + PoolStarMax]
    unbounded := self.p.pool[info + PoolStarUnbounded] != 0

    star_resume := self.em.NewLabel()
    after_init := self.em.NewLabel()
    loop_top := self.em.NewLabel()
    loop_break := self.em.NewLabel()
    star_budget := self.em.NewLabel()
    star_int_resume := self.em.NewLabel()

    // On fresh entry (`star_live == 0`), take 1 step + poll check for OpStar and set `star_n = 0`.
    // On resume (`star_live != 0`), clear `star_live`, restore `r10 = star_n`, and poll `poll_ptr` once before re-entering.
    self.em.enc.AluMI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStateStarLive), 0)
    self.em.enc.JccRelax(masm_x64.Cond.Ne, star_resume)
    try self.EmitStepPoll(pc, true)
    self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.R10, 0)
    self.em.enc.JmpRelax(after_init)

    self.em.Bind(star_resume)
    self.em.enc.MovMI(masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStateStarLive), 0)
    self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R10, masm_x64.Mem.Plus(RegState, OffStateStarN))
    self.em.EmitInterruptTest(star_int_resume)

    self.em.Bind(after_init)
    if is_char && val < 128 {
        // Tight flat-ASCII byte-index loop (`a+`, `a*`): single `rcx < r8` limit merges bounds, max_cnt, and budget!
        self.em.enc.TestRI(masm_x64.Width.W32, RegLoc, 1)
        self.em.enc.JccRelax(masm_x64.Cond.Ne, loop_break)
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rcx, RegLoc)
        self.em.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, masm_x64.Gpr.Rcx, 1)
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.R11, masm_x64.Gpr.Rcx)
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.R8, RegLen)
        if !unbounded {
            max_ok := self.em.NewLabel()
            self.em.enc.MovImm64(masm_x64.Gpr.Rax, i64(max_cnt))
            self.em.enc.AluRR(masm_x64.AluOp.Sub, masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Gpr.R10)
            self.em.enc.JccRelax(masm_x64.Cond.Be, loop_break)
            self.em.enc.AluRR(masm_x64.AluOp.Add, masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Gpr.Rcx)
            self.em.enc.JccRelax(masm_x64.Cond.B, max_ok)
            self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Gpr.R8)
            self.em.enc.JccRelax(masm_x64.Cond.Ae, max_ok)
            self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.R8, masm_x64.Gpr.Rax)
            self.em.Bind(max_ok)
        }
        bud_zero := self.em.NewLabel()
        bud_ok := self.em.NewLabel()
        self.em.enc.TestRR(masm_x64.Width.W64, RegBudget, RegBudget)
        self.em.enc.JccRelax(masm_x64.Cond.Le, bud_zero)
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Gpr.Rcx)
        self.em.enc.AluRR(masm_x64.AluOp.Add, masm_x64.Width.W64, masm_x64.Gpr.Rax, RegBudget)
        self.em.enc.JccRelax(masm_x64.Cond.B, bud_ok)
        self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Gpr.R8)
        self.em.enc.JccRelax(masm_x64.Cond.Ae, bud_ok)
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.R8, masm_x64.Gpr.Rax)
        self.em.enc.JmpRelax(bud_ok)
        self.em.Bind(bud_zero)
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.R8, masm_x64.Gpr.Rcx)
        self.em.Bind(bud_ok)

        ascii_done := self.em.NewLabel()
        self.em.Bind(loop_top)
        self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Gpr.R8)
        self.em.enc.JccRelax(masm_x64.Cond.Ae, ascii_done)
        self.em.EmitByteTest(RegInput, masm_x64.Gpr.Rcx, Trunc[u8](val), ascii_done)
        self.em.enc.StepR(masm_x64.StepOp.Inc, masm_x64.Width.W64, masm_x64.Gpr.Rcx)
        self.em.enc.JmpRelax(loop_top)

        self.em.Bind(ascii_done)
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rdx, masm_x64.Gpr.Rcx)
        self.em.enc.AluRR(masm_x64.AluOp.Sub, masm_x64.Width.W64, masm_x64.Gpr.Rdx, masm_x64.Gpr.R11)
        self.em.enc.AluRR(masm_x64.AluOp.Add, masm_x64.Width.W64, masm_x64.Gpr.R10, masm_x64.Gpr.Rdx)
        self.em.enc.AluRR(masm_x64.AluOp.Sub, masm_x64.Width.W64, RegBudget, masm_x64.Gpr.Rdx)
        self.em.enc.Lea(masm_x64.Width.W64, RegLoc, masm_x64.Mem.Indexed(masm_x64.Gpr.Rcx, masm_x64.Gpr.Rcx, masm_x64.Scale.S1, DispZero))
        self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Gpr.R8)
        self.em.enc.JccRelax(masm_x64.Cond.B, loop_break)
        // Reached `r8`: check if budget ran out before EOF / max_cnt and the next byte matches.
        self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rcx, RegLen)
        self.em.enc.JccRelax(masm_x64.Cond.Ae, loop_break)
        if !unbounded {
            self.em.enc.MovImm64(masm_x64.Gpr.Rax, i64(max_cnt))
            self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.R10, masm_x64.Gpr.Rax)
            self.em.enc.JccRelax(masm_x64.Cond.Ae, loop_break)
        }
        self.em.EmitByteTest(RegInput, masm_x64.Gpr.Rcx, Trunc[u8](val), loop_break)
        self.em.EmitPollCheck(star_budget, star_budget, false)
        self.em.enc.AluRI(masm_x64.AluOp.Add, masm_x64.Width.W64, RegLoc, DispTwo)
        self.em.enc.StepR(masm_x64.StepOp.Inc, masm_x64.Width.W64, masm_x64.Gpr.R10)
        self.em.enc.JmpRelax(loop_break)
    } else if !is_char && (self.p.sets[Cast[int](val)].ascii_lo != 0 || self.p.sets[Cast[int](val)].ascii_hi != 0) {
        // Tight flat-ASCII byte-index loop for `OpSet` (`[a-zA-Z0-9._%+-]+`, `\d+`, `[^\s]*`, etc.):
        // unblinds the 128-bit ASCII bitmap ONCE into `rsi`/`rdi`, amortizes `RegBudget`, and uses branchless `cmovae`.
        st := self.p.sets[Cast[int](val)]
        self.EmitLoadAsciiBitmap(st.ascii_lo, st.ascii_hi, masm_x64.Gpr.Rsi, masm_x64.Gpr.Rdi, masm_x64.Gpr.R9)

        ascii_entry := self.em.NewLabel()
        ascii_done := self.em.NewLabel()
        ascii_non_ascii := self.em.NewLabel()
        slow_unit := self.em.NewLabel()
        non_ascii_target := if st.len == 0 { loop_break } else { slow_unit }

        self.em.Bind(ascii_entry)
        self.em.enc.TestRI(masm_x64.Width.W32, RegLoc, 1)
        self.em.enc.JccRelax(masm_x64.Cond.Ne, non_ascii_target)
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rcx, RegLoc)
        self.em.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, masm_x64.Gpr.Rcx, 1)
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.R11, masm_x64.Gpr.Rcx)
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.R8, RegLen)
        if !unbounded {
            max_ok := self.em.NewLabel()
            self.em.enc.MovImm64(masm_x64.Gpr.Rax, i64(max_cnt))
            self.em.enc.AluRR(masm_x64.AluOp.Sub, masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Gpr.R10)
            self.em.enc.JccRelax(masm_x64.Cond.Be, loop_break)
            self.em.enc.AluRR(masm_x64.AluOp.Add, masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Gpr.Rcx)
            self.em.enc.JccRelax(masm_x64.Cond.B, max_ok)
            self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Gpr.R8)
            self.em.enc.JccRelax(masm_x64.Cond.Ae, max_ok)
            self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.R8, masm_x64.Gpr.Rax)
            self.em.Bind(max_ok)
        }
        bud_zero := self.em.NewLabel()
        bud_ok := self.em.NewLabel()
        self.em.enc.TestRR(masm_x64.Width.W64, RegBudget, RegBudget)
        self.em.enc.JccRelax(masm_x64.Cond.Le, bud_zero)
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Gpr.Rcx)
        self.em.enc.AluRR(masm_x64.AluOp.Add, masm_x64.Width.W64, masm_x64.Gpr.Rax, RegBudget)
        self.em.enc.JccRelax(masm_x64.Cond.B, bud_ok)
        self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Gpr.R8)
        self.em.enc.JccRelax(masm_x64.Cond.Ae, bud_ok)
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.R8, masm_x64.Gpr.Rax)
        self.em.enc.JmpRelax(bud_ok)
        self.em.Bind(bud_zero)
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.R8, masm_x64.Gpr.Rcx)
        self.em.Bind(bud_ok)

        self.em.Bind(loop_top)
        self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Gpr.R8)
        self.em.enc.JccRelax(masm_x64.Cond.Ae, ascii_done)
        self.em.enc.MovzxRM(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Width.W8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.Rcx, masm_x64.Scale.S1, DispZero))
        self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rax, 128)
        self.em.enc.JccRelax(masm_x64.Cond.Ae, if st.len == 0 { ascii_done } else { ascii_non_ascii })
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.R9, masm_x64.Gpr.Rsi)
        self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rax, 64)
        self.em.enc.CmovRR(masm_x64.Cond.Ae, masm_x64.Width.W64, masm_x64.Gpr.R9, masm_x64.Gpr.Rdi)
        self.em.enc.BtRR(masm_x64.Width.W64, masm_x64.Gpr.R9, masm_x64.Gpr.Rax)
        self.em.enc.JccRelax(masm_x64.Cond.Ae, ascii_done)
        self.em.enc.StepR(masm_x64.StepOp.Inc, masm_x64.Width.W64, masm_x64.Gpr.Rcx)
        self.em.enc.JmpRelax(loop_top)

        self.em.Bind(ascii_done)
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rdx, masm_x64.Gpr.Rcx)
        self.em.enc.AluRR(masm_x64.AluOp.Sub, masm_x64.Width.W64, masm_x64.Gpr.Rdx, masm_x64.Gpr.R11)
        self.em.enc.AluRR(masm_x64.AluOp.Add, masm_x64.Width.W64, masm_x64.Gpr.R10, masm_x64.Gpr.Rdx)
        self.em.enc.AluRR(masm_x64.AluOp.Sub, masm_x64.Width.W64, RegBudget, masm_x64.Gpr.Rdx)
        self.em.enc.Lea(masm_x64.Width.W64, RegLoc, masm_x64.Mem.Indexed(masm_x64.Gpr.Rcx, masm_x64.Gpr.Rcx, masm_x64.Scale.S1, DispZero))
        self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Gpr.R8)
        self.em.enc.JccRelax(masm_x64.Cond.B, loop_break)
        // Reached `r8`: check if budget ran out before EOF / max_cnt and the next character matches.
        self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rcx, RegLen)
        self.em.enc.JccRelax(masm_x64.Cond.Ae, loop_break)
        if !unbounded {
            self.em.enc.MovImm64(masm_x64.Gpr.Rax, i64(max_cnt))
            self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.R10, masm_x64.Gpr.Rax)
            self.em.enc.JccRelax(masm_x64.Cond.Ae, loop_break)
        }
        self.em.enc.MovzxRM(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Width.W8, masm_x64.Mem.Indexed(RegInput, masm_x64.Gpr.Rcx, masm_x64.Scale.S1, DispZero))
        self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rax, 128)
        self.em.enc.JccRelax(masm_x64.Cond.Ae, non_ascii_target)
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.R9, masm_x64.Gpr.Rsi)
        self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rax, 64)
        self.em.enc.CmovRR(masm_x64.Cond.Ae, masm_x64.Width.W64, masm_x64.Gpr.R9, masm_x64.Gpr.Rdi)
        self.em.enc.BtRR(masm_x64.Width.W64, masm_x64.Gpr.R9, masm_x64.Gpr.Rax)
        self.em.enc.JccRelax(masm_x64.Cond.Ae, loop_break)
        self.em.EmitPollCheck(star_budget, star_budget, false)
        self.em.enc.AluRI(masm_x64.AluOp.Add, masm_x64.Width.W64, RegLoc, DispTwo)
        self.em.enc.StepR(masm_x64.StepOp.Inc, masm_x64.Width.W64, masm_x64.Gpr.R10)
        self.em.enc.JmpRelax(ascii_entry)

        if st.len > 0 {
            self.em.Bind(ascii_non_ascii)
            self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rdx, masm_x64.Gpr.Rcx)
            self.em.enc.AluRR(masm_x64.AluOp.Sub, masm_x64.Width.W64, masm_x64.Gpr.Rdx, masm_x64.Gpr.R11)
            self.em.enc.AluRR(masm_x64.AluOp.Add, masm_x64.Width.W64, masm_x64.Gpr.R10, masm_x64.Gpr.Rdx)
            self.em.enc.AluRR(masm_x64.AluOp.Sub, masm_x64.Width.W64, RegBudget, masm_x64.Gpr.Rdx)
            self.em.enc.Lea(masm_x64.Width.W64, RegLoc, masm_x64.Mem.Indexed(masm_x64.Gpr.Rcx, masm_x64.Gpr.Rcx, masm_x64.Scale.S1, DispZero))

            slow_match := self.em.NewLabel()
            self.em.Bind(slow_unit)
            if !unbounded {
                self.em.enc.MovImm64(masm_x64.Gpr.Rax, i64(max_cnt))
                self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.R10, masm_x64.Gpr.Rax)
                self.em.enc.JccRelax(masm_x64.Cond.Ae, loop_break)
            }
            self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rax, RegLoc)
            try self.CallUnitAt()
            try self.EmitTakesTest(false, val, slow_match, loop_break)
            self.em.Bind(slow_match)
            self.em.EmitPollCheck(star_budget, star_budget, false)
            self.em.enc.MovRR(masm_x64.Width.W64, RegLoc, masm_x64.Gpr.Rcx)
            self.em.enc.StepR(masm_x64.StepOp.Inc, masm_x64.Width.W64, masm_x64.Gpr.R10)
            self.em.enc.JmpRelax(ascii_entry)
        }
    } else {
        // Non-ASCII literal or non-ASCII-only set.
        unit_match := self.em.NewLabel()
        self.em.Bind(loop_top)
        if !unbounded {
            self.em.enc.MovImm64(masm_x64.Gpr.Rax, i64(max_cnt))
            self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.R10, masm_x64.Gpr.Rax)
            self.em.enc.JccRelax(masm_x64.Cond.Ae, loop_break)
        }
        try self.EmitUnitHereFast()
        try self.EmitTakesTest(is_char, val, unit_match, loop_break)

        self.em.Bind(unit_match)
        self.em.EmitPollCheck(star_budget, star_budget, false)
        self.em.enc.MovRR(masm_x64.Width.W64, RegLoc, masm_x64.Gpr.Rcx)
        self.em.enc.StepR(masm_x64.StepOp.Inc, masm_x64.Width.W64, masm_x64.Gpr.R10)
        self.em.enc.JmpRelax(loop_top)
    }

    self.em.Bind(loop_break)
    if min_cnt > 0 {
        self.em.enc.MovImm64(masm_x64.Gpr.Rax, i64(min_cnt))
        self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.R10, masm_x64.Gpr.Rax)
        self.em.enc.JccRelax(masm_x64.Cond.B, self.pc_labels[0])
    }
    possessive := !is_char && self.p.IsPossessiveStarSet(val, ins.y)
    var star_full: ?masm_x64.Label = none
    if !possessive {
        push_done := self.em.NewLabel()
        sf := self.em.NewLabel()
        star_full = some(sf)
        if min_cnt > 0 {
            self.em.enc.MovImm64(masm_x64.Gpr.Rax, i64(min_cnt))
            self.em.enc.AluRR(masm_x64.AluOp.Sub, masm_x64.Width.W64, masm_x64.Gpr.R10, masm_x64.Gpr.Rax)
        }
        self.em.enc.TestRR(masm_x64.Width.W64, masm_x64.Gpr.R10, masm_x64.Gpr.R10)
        self.em.enc.JccRelax(masm_x64.Cond.E, push_done)
        self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rax, Trunc[i32](KindGive | (ins.y << 3)))
        self.em.EmitStackPush(masm_x64.Gpr.Rax, masm_x64.Gpr.R10, RegLoc, masm_x64.Gpr.R8, masm_x64.Gpr.R9, sf)
        self.em.Bind(push_done)
    }
    // Always jump explicitly since cold yield blocks immediately follow before `pc_labels[pc_i + 1]`.
    self.em.enc.JmpRelax(self.pc_labels[Cast[int](ins.y)])

    // Mid-loop yields save `star_live = 1` and `star_n = r10`.
    self.em.Bind(star_budget)
    self.em.enc.StepR(masm_x64.StepOp.Inc, masm_x64.Width.W64, RegBudget)
    self.em.enc.MovMI(masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStateStarLive), 1)
    self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateStarN), masm_x64.Gpr.R10)
    self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rdx, Trunc[i32](pc))
    self.em.enc.JmpRelax(self.yield_budget)

    self.em.Bind(star_int_resume)
    self.em.enc.MovMI(masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStateStarLive), 1)
    self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateStarN), masm_x64.Gpr.R10)
    self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rdx, Trunc[i32](pc))
    self.em.enc.JmpRelax(self.yield_interrupted)

    if sf := star_full {
        self.em.Bind(sf)
        if min_cnt > 0 {
            self.em.enc.MovImm64(masm_x64.Gpr.Rax, i64(min_cnt))
            self.em.enc.AluRR(masm_x64.AluOp.Add, masm_x64.Width.W64, masm_x64.Gpr.R10, masm_x64.Gpr.Rax)
        }
        self.em.enc.MovMI(masm_x64.Width.W32, masm_x64.Mem.Plus(RegState, OffStateStarLive), 1)
        self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateStarN), masm_x64.Gpr.R10)
        self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rdx, Trunc[i32](pc))
        self.em.enc.JmpRelax(self.yield_stack_full)
    }
}

// Emits `OpLook`: saves stack height in `vals[nslots + reg]` and pushes `FrameLook`.
RxComp.EmitOpLook(mut self, pc: u32, pc_i: int, ins: regex.Inst): OutOfMemory!void {
    info := Cast[int](ins.x)
    reg := self.p.slots + self.p.pool[info + PoolLookReg]
    cont_pc := self.p.pool[info + PoolLookCont]
    negative := self.p.pool[info + PoolLookNeg] != 0

    s_lbl := try self.AddYield(pc, YieldStackUndo)
    // Check stack room BEFORE writing `vals[reg]` so `StackFull` leaves state clean.
    self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Mem.Plus(RegState, OffStateStackTop))
    self.em.enc.AluRM(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Mem.Plus(RegState, OffStateStackCap))
    self.em.enc.JccRelax(masm_x64.Cond.Ae, s_lbl)

    reg_off := Trunc[i32](Cast[int](reg) * SizeOfU64)
    self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R8, masm_x64.Mem.Plus(RegState, OffStateValsPtr))
    self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R8, reg_off), masm_x64.Gpr.Rcx)

    // Store `0` in `idx` for positive lookaround, or `cont_pc + 1` for negative (`EmitOpFail` checks `idx`).
    idx_val := if negative { cont_pc + 1 } else { 0 }
    self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rax, Trunc[i32](KindLook))
    self.em.enc.MovRI(masm_x64.Width.W32, masm_x64.Gpr.Rdx, Trunc[i32](idx_val))
    self.em.EmitStackPush(masm_x64.Gpr.Rax, masm_x64.Gpr.Rdx, RegLoc, masm_x64.Gpr.R8, masm_x64.Gpr.R9, s_lbl)
    self.EmitJumpNext(pc_i, ins.y)
}

// Emits `OpLookEnd`: commits positive lookaround (keeping only `FrameRestore`s) or undoes negative lookaround.
RxComp.EmitOpLookEnd(mut self, ins: regex.Inst) {
    info := Cast[int](ins.x)
    reg := self.p.slots + self.p.pool[info + PoolLookReg]
    cont_pc := self.p.pool[info + PoolLookCont]
    negative := self.p.pool[info + PoolLookNeg] != 0

    reg_off := Trunc[i32](Cast[int](reg) * SizeOfU64)
    self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R8, masm_x64.Mem.Plus(RegState, OffStateValsPtr))
    self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rsi, masm_x64.Mem.Plus(masm_x64.Gpr.R8, reg_off))
    self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rdi, masm_x64.Mem.Plus(RegState, OffStateStackTop))
    self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rsi, masm_x64.Gpr.Rdi)
    self.em.enc.JccRelax(masm_x64.Cond.Ae, self.pc_labels[0])

    self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R8, masm_x64.Mem.Plus(RegState, OffStateStackPtr))
    if !negative {
        // Positive lookaround: restore `RegLoc` from `stack[h].loc`, compact `FrameRestore` entries above `h`.
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Gpr.Rsi)
        self.em.enc.ShiftRI(masm_x64.ShiftOp.Shl, masm_x64.Width.W64, masm_x64.Gpr.Rax, 4)
        self.em.enc.AluRR(masm_x64.AluOp.Add, masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Gpr.R8)
        self.em.enc.MovRM(masm_x64.Width.W64, RegLoc, masm_x64.Mem.Plus(masm_x64.Gpr.Rax, OffEntryLoc))

        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.R9, masm_x64.Gpr.Rsi)
        self.em.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Mem.Plus(masm_x64.Gpr.Rsi, DispOne))
        comp_loop := self.em.NewLabel()
        comp_next := self.em.NewLabel()
        comp_done := self.em.NewLabel()
        self.em.Bind(comp_loop)
        self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Gpr.Rdi)
        self.em.enc.JccRelax(masm_x64.Cond.Ae, comp_done)
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Gpr.Rcx)
        self.em.enc.ShiftRI(masm_x64.ShiftOp.Shl, masm_x64.Width.W64, masm_x64.Gpr.Rax, 4)
        self.em.enc.AluRR(masm_x64.AluOp.Add, masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Gpr.R8)
        self.em.enc.MovRM(masm_x64.Width.W32, masm_x64.Gpr.R10, masm_x64.Mem.Plus(masm_x64.Gpr.Rax, OffEntryOp))
        self.em.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, masm_x64.Gpr.R10, 7)
        self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.R10, Trunc[i32](KindRestore))
        self.em.enc.JccRelax(masm_x64.Cond.Ne, comp_next)

        // Copy `Entry` at `rax` to `stack[w]` (`r9`).
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rdx, masm_x64.Gpr.R9)
        self.em.enc.ShiftRI(masm_x64.ShiftOp.Shl, masm_x64.Width.W64, masm_x64.Gpr.Rdx, 4)
        self.em.enc.AluRR(masm_x64.AluOp.Add, masm_x64.Width.W64, masm_x64.Gpr.Rdx, masm_x64.Gpr.R8)
        self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R10, masm_x64.Mem.Plus(masm_x64.Gpr.Rax, OffEntryOp))
        self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R11, masm_x64.Mem.Plus(masm_x64.Gpr.Rax, OffEntryLoc))
        self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.Rdx, OffEntryOp), masm_x64.Gpr.R10)
        self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.Rdx, OffEntryLoc), masm_x64.Gpr.R11)
        self.em.enc.StepR(masm_x64.StepOp.Inc, masm_x64.Width.W64, masm_x64.Gpr.R9)

        self.em.Bind(comp_next)
        self.em.enc.StepR(masm_x64.StepOp.Inc, masm_x64.Width.W64, masm_x64.Gpr.Rcx)
        self.em.enc.JmpRelax(comp_loop)

        self.em.Bind(comp_done)
        self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateStackTop), masm_x64.Gpr.R9)
        self.em.enc.JmpRelax(self.pc_labels[Cast[int](cont_pc)])
    } else {
        // Negative lookaround: body matched -> undo all writes above `h` and fail.
        neg_loop := self.em.NewLabel()
        neg_next := self.em.NewLabel()
        neg_done := self.em.NewLabel()
        self.em.Bind(neg_loop)
        self.em.enc.AluRR(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rdi, masm_x64.Gpr.Rsi)
        self.em.enc.JccRelax(masm_x64.Cond.Be, neg_done)
        self.em.enc.StepR(masm_x64.StepOp.Dec, masm_x64.Width.W64, masm_x64.Gpr.Rdi)
        self.em.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Gpr.Rdi)
        self.em.enc.ShiftRI(masm_x64.ShiftOp.Shl, masm_x64.Width.W64, masm_x64.Gpr.Rax, 4)
        self.em.enc.AluRR(masm_x64.AluOp.Add, masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Gpr.R8)
        self.em.enc.MovRM(masm_x64.Width.W32, masm_x64.Gpr.R10, masm_x64.Mem.Plus(masm_x64.Gpr.Rax, OffEntryOp))
        self.em.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, masm_x64.Gpr.R10, 7)
        self.em.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.R10, Trunc[i32](KindRestore))
        self.em.enc.JccRelax(masm_x64.Cond.Ne, neg_next)

        self.em.enc.MovRM(masm_x64.Width.W32, masm_x64.Gpr.Rcx, masm_x64.Mem.Plus(masm_x64.Gpr.Rax, OffEntryIdx))
        self.em.enc.AluRM(masm_x64.AluOp.Cmp, masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Mem.Plus(RegState, OffStateValsLen))
        self.em.enc.JccRelax(masm_x64.Cond.Ae, neg_next)
        self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R10, masm_x64.Mem.Plus(masm_x64.Gpr.Rax, OffEntryLoc))
        self.em.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R11, masm_x64.Mem.Plus(RegState, OffStateValsPtr))
        self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Indexed(masm_x64.Gpr.R11, masm_x64.Gpr.Rcx, masm_x64.Scale.S8, DispZero), masm_x64.Gpr.R10)

        self.em.Bind(neg_next)
        self.em.enc.JmpRelax(neg_loop)

        self.em.Bind(neg_done)
        self.em.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(RegState, OffStateStackTop), masm_x64.Gpr.Rsi)
        self.em.enc.JmpRelax(self.pc_labels[0])
    }
}

// Emits out-of-line yield stubs for per-instruction `Budget`/`Interrupted`/`StackFull` returns.
