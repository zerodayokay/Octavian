// Why: Glint functions need a tier-specific frame prologue and argument-repair slow path that initializes all scanned Lumen cells before clearing the args-only bit and handles tier-up polls.
// What: `TierCheckInvocationPc`, `Glint.NewFor`, `GlintFrameSize`, `GlintProloguePaths`, `Glint.LoadGlintFrameSlots`, `Glint.EmitGlintPrologueBody`, `Glint.EmitGlintPrologueSlow`, `Glint.ReturnGlintCell`, `Glint.RecordGlintScriptConstants`, and `Glint.GlintScriptConstants`.
// How: Emits `Frame.Prologue`, caches `GlintIcTable` and `GlintLumenFp`, runs `argc < A` fill or `argc > A` shift out of line before clearing `LumenArgsOnlyBit`, and calls `ShimId.TierCheck` when invocation budget underflows.

import layout
import oct_heap.word
import oct_platform.cpu
import masm_x64

// Register count threshold switching between unrolled initialization and `rep stosq`.
const DrvUnrolledFill: int = 16

/// The TierCheck shim's loop-pc argument for an invocation. A loop uses its actual bytecode pc.
export const TierCheckInvocationPc: u32 = 0xFFFF_FFFF

/// An empty Glint emitter for the requesting cluster's instruction feature set.
export Glint.NewFor(a: &Arena, features: cpu.FeatureSet): Glint {
    return Glint(code: masm_x64.Asm.NewFor(a, features), frame: Frame.New(layout.FrameKindGlint),
        slow: List[CallSlow].New(a), record_constants: false, script_constants: List[u64].New(a),
        spectre_index_mask: false, spectre_mask_sites: List[SpectreMaskSite].New(a))
}

/// Glint's fixed reservation below the descriptor, aligned for calls.
export GlintFrameSize(scratch_slots: u16): int {
    slots := -layout.GlintScratch - layout.FrameWordBytes + int(scratch_slots) * layout.FrameWordBytes
    depth := ((slots + ShimShadowBytes + CallAlign - 1) / CallAlign) * CallAlign
    return depth - layout.FrameWordBytes
}

/// Out-of-line entries and their rejoin points for Glint's prologue.
export struct GlintProloguePaths {
    missing: Label
    excess: Label
    fill: Label
    tier: Label
    body: Label
}

/// Loads the two Glint frame slots (`GlintIcTable` and `GlintLumenFp`).
/// The caller has already published cx.lumen_fp. The installer resolves the IC-table address.
export Glint.LoadGlintFrameSlots(mut self, ic_table: u32) {
    ic := self.code.enc.Abs64(masm_x64.RelocKind.Abs64Record, ic_table)
    self.code.enc.MovRM(Width.W64, Gpr.Rax, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxLumenFp)))
    self.code.enc.MovMR(Width.W64, Mem.Plus(Gpr.Rbp, Trunc[i32](layout.GlintLumenOffset)), Gpr.Rax)
    self.code.enc.MovRM(Width.W64, Gpr.Rdx, Mem.Rip(ic))
    self.code.enc.MovMR(Width.W64, Mem.Plus(Gpr.Rbp, Trunc[i32](layout.GlintIcTable)), Gpr.Rdx)
}

/// Glint's prologue body after the shared Frame.Prologue.
/// Callers preallocate the full VM frame. Its scanned cells are initialized before its args-only bit is cleared.
export Glint.EmitGlintPrologueBody(mut self, function_index: u32, ic_table: u32, params: u16, regs: u16): GlintProloguePaths {
    self.LoadGlintFrameSlots(ic_table)
    paths := GlintProloguePaths(
        missing: self.NewLabel(), excess: self.NewLabel(), fill: self.NewLabel(), tier: self.NewLabel(), body: self.NewLabel(),
    )
    if params != 0 || regs != 0 {
        self.code.enc.MovRM(Width.W64, Gpr.Rcx, Mem.Plus(Gpr.Rbx, Trunc[i32](layout.LumenArgc)))
        self.code.enc.AluRI(AluOp.Cmp, Width.W64, Gpr.Rcx, i32(params))
    }
    if params != 0 {
        self.Jcc(Cond.B, paths.missing)
    }
    if regs != 0 {
        self.Jcc(Cond.A, paths.excess)
    }
    self.Bind(paths.fill)
    self.DrvFillGlintRegisters(params, regs)
    self.code.enc.BtrM64(Mem.Plus(Gpr.Rbx, Trunc[i32](layout.LumenCodeRecord)), Trunc[u8](layout.LumenArgsOnlyBit))

    self.code.enc.MovImm32(masm_x64.RelocKind.Imm32Function, Gpr.Rdx, function_index)
    self.code.enc.MovRM(Width.W64, Gpr.Rax, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxTierBudget)))
    self.code.enc.ShiftRI(masm_x64.ShiftOp.Shl, Width.W64, Gpr.Rdx, Trunc[u8](layout.BudgetEntryShift))
    self.code.enc.AluMI(AluOp.Sub, Width.W32, Mem.Indexed(Gpr.Rax, Gpr.Rdx, Scale.S1, Trunc[i32](layout.BudgetValue)), 1)
    self.Jcc(Cond.S, paths.tier)
    self.Bind(paths.body)
    return paths
}

Glint.DrvFillGlintRegisters(mut self, params: u16, regs: u16) {
    if regs == 0 {
        return
    }
    first := layout.LumenArgs + int(params) * layout.LumenCellBytes
    self.code.enc.MovImm64(Gpr.Rax, Trunc[i64](word.Undefined))
    if int(regs) <= DrvUnrolledFill {
        for r in 0..int(regs) {
            self.code.enc.MovMR(Width.W64, Mem.Plus(Gpr.Rbx, Trunc[i32](first + r * layout.LumenCellBytes)), Gpr.Rax)
        }
    } else {
        self.code.enc.Lea(Width.W64, Gpr.Rdi, Mem.Plus(Gpr.Rbx, Trunc[i32](first)))
        self.code.enc.MovRI(Width.W32, Gpr.Rcx, i32(regs))
        self.code.enc.Cld()
        self.code.enc.RepStosq()
    }
}

/// Places the argument repair and tier-check paths after the bytecode body.
/// The fill and move paths perform no calls. Only the tier path reaches a safepoint.
export Glint.EmitGlintPrologueSlow(mut self, paths: &GlintProloguePaths, params: u16, regs: u16) {
    self.Bind(paths.missing)
    if params != 0 {
        // argc < A: write the argument tail up to A, then initialize the R registers.
        self.code.enc.MovImm64(Gpr.Rax, Trunc[i64](word.Undefined))
        again := self.NewLabel()
        self.Bind(again)
        self.code.enc.MovMR(Width.W64, Mem.Indexed(Gpr.Rbx, Gpr.Rcx, Scale.S8, Trunc[i32](layout.LumenArgs)), Gpr.Rax)
        self.code.enc.StepR(masm_x64.StepOp.Inc, Width.W64, Gpr.Rcx)
        self.code.enc.AluRI(AluOp.Cmp, Width.W64, Gpr.Rcx, i32(params))
        self.Jcc(Cond.B, again)
        self.Jmp(paths.fill)
    }

    self.Bind(paths.excess)
    if regs != 0 {
        // argc > A: shift excess arguments up by R cells. Copy highest first, since the ranges may overlap.
        again := self.NewLabel()
        self.Bind(again)
        self.code.enc.StepR(masm_x64.StepOp.Dec, Width.W64, Gpr.Rcx)
        self.code.enc.MovRM(Width.W64, Gpr.Rax, Mem.Indexed(Gpr.Rbx, Gpr.Rcx, Scale.S8, Trunc[i32](layout.LumenArgs)))
        dest := layout.LumenArgs + int(regs) * layout.LumenCellBytes
        self.code.enc.MovMR(Width.W64, Mem.Indexed(Gpr.Rbx, Gpr.Rcx, Scale.S8, Trunc[i32](dest)), Gpr.Rax)
        self.code.enc.AluRI(AluOp.Cmp, Width.W64, Gpr.Rcx, i32(params))
        self.Jcc(Cond.A, again)
        self.Jmp(paths.fill)
    }

    self.Bind(paths.tier)
    // Recover the function index from the budget byte offset in rdx. Under SysV rdx is argument 2, so the index
    // moves to argument 1 (rsi) before the pc overwrites rdx; under Win64 rdx is argument 1 already.
    a1 := self.ShimArg(1) else {
        self.Refuse(Fault.BadForm)
        return
    }
    a2 := self.ShimArg(2) else {
        self.Refuse(Fault.BadForm)
        return
    }
    self.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, Width.W64, Gpr.Rdx, Trunc[u8](layout.BudgetEntryShift))
    if a1 != Gpr.Rdx {
        self.code.enc.MovRR(Width.W64, a1, Gpr.Rdx)
    }
    self.code.enc.MovRI(Width.W32, a2, Trunc[i32](TierCheckInvocationPc))
    // The frame and depth increment are complete. A sentinel uses the same balanced epilogue as Return.
    _ = self.CallShim(ShimId.TierCheck, some(self.Exit()))
    self.Jmp(paths.body)
}

/// Returns the value of a Lumen cell through the shared native epilogue.
export Glint.ReturnGlintCell(mut self, cell: i32) {
    _ = self.LoadCell(Gpr.Rax, cell)
    self.Jmp(self.Exit())
}

/// Records the plain immediate words in a checking compile for post-blinding verification.
export Glint.RecordGlintScriptConstants(mut self) {
    self.record_constants = true
}

/// A four-byte immediate is zero-extended. Every eight-byte immediate exceeds u32 under the shortest-form rule.
export Glint.GlintScriptConstants(&self): []u64 {
    return self.script_constants.Items()
}

Glint.DrvRecordGlintScriptConstant(mut self, bits: u64) {
    self.script_constants.Push(bits) else { self.Refuse(Fault.OutOfMemory) }
}
