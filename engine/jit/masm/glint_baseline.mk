// Why: Baseline Tier 1 Glint bytecode compilation needs inline x86-64 macros for integer/bitwise ops, comparisons, loop polls, GlobalCell ICs, direct JS calls, exception handlers, and OSR entry.
// What: `Glint.LoadCellU32`, `Glint.MovCell`, `Glint.StoreInt32ImmCell`, bitwise/shift/unary/comparison/jump macros (`Glint.BitAndInt32`..`Glint.NotCellFast`), `Glint.EmitGlintLoop`, `Glint.EmitGlintGetGlobalFast`, `Glint.EmitGlintSetGlobalFast`, `Glint.CallIcMiss`, `Glint.EmitGlintCallDirect`, `Glint.EmitHandlerTrampoline`, `Glint.EmitSwitchGeneric`, and `Glint.EmitGlintOsrEntry`.
// How: Accesses Lumen cells via `[rbx + disp]` using named layout displacements, guards direct closures and `GlobalPropertyCell` ICs inline, and defers misses and polls to `CallGeneric`, `ShimId.IcMiss`, `ShimId.Interrupt`, and `ShimId.TierCheck`.

// Baseline Tier 1 Glint inline x86-64 macros: bitwise, shifts, unary, comparisons, conditional jumps,
// loops + interrupt/budget polls, direct JS calls, GlobalCell ICs, exception handler routing (CT9.4), and OSR entry.
// Every memory displacement uses a named layout constant (`jit-disp` J4) and zero `unsafe`.

import layout
import oct_heap.barrier
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.protector
import oct_object.shape
import oct_heap.trusted
import masm_x64
import std.mem

const GlintZeroDisp: i32 = 0
const GlintTrueBits: i64 = Trunc[i64](word.True)
const GlintFalseBits: i64 = Trunc[i64](word.False)
const GlintUndefBits: i64 = Trunc[i64](word.Undefined)
const GlintNullBits: i64 = Trunc[i64](word.Null)
const GlintTermWord: i32 = -1
const GlintBudgetHeaderDisp: i32 = -64
const GlintIcEntryBytes: i32 = 16
const GlintIcCellOff: i32 = 0
const GlintIcRealmOff: i32 = 8
const GlintGlobalValDisp: i32 = Trunc[i32](mem.OffsetOf[protector.GlobalPropertyCell]("val"))
const GlintGlobalAttrsDisp: i32 = Trunc[i32](mem.OffsetOf[protector.GlobalPropertyCell]("attrs"))
const GlintGlobalStateDisp: i32 = Trunc[i32](mem.OffsetOf[protector.GlobalPropertyCell]("state"))
const GlintGlobalKindDisp: i32 = Trunc[i32](mem.OffsetOf[protector.GlobalPropertyCell]("value_kind"))
const GlintGlobalDeletedDisp: i32 = Trunc[i32](mem.OffsetOf[protector.GlobalPropertyCell]("deleted"))
const GlintAttrWritable: i32 = 1
const GlintAttrAccessor: i32 = 8
const GlintAttrWritableOrAccessor: i32 = 9
const GlintStateUninit: i32 = 0
const GlintStateConstType: i32 = 2
const GlintStateMutable: i32 = 3
const GlintKindInt32: i32 = 4
const GlintClosureRealmDisp: i32 = Trunc[i32](closure.OffFunctionRealm)
const GlintShapeFlagsDisp: i32 = Trunc[i32](mem.OffsetOf[trusted.ShapeRecord]("flags"))
const GlintShapeInstTypeDisp: i32 = Trunc[i32](mem.OffsetOf[trusted.ShapeRecord]("instance_type"))
const GlintShapeSlotShift: u8 = 6
const GlintShapeIndexMask: i32 = 0x00FF_FFFF
const GlintInstanceFunction: i32 = Trunc[i32](cell.InstanceFunction)
const GlintCallableDirectRange: i32 = Trunc[i32](cell.InstanceMethodFunction - cell.InstanceFunction)
const GlintCodeKindGlint: i32 = Trunc[i32](trusted.CodeKindFnGlint)
const GlintCodeKindDirectRange: i32 = Trunc[i32](trusted.CodeKindFnHeliosO2 - trusted.CodeKindFnGlint)
const GlintCodeKindMask: i32 = 0x0F
const GlintShiftHighHalf: u8 = 32
const GlintMaxNonRefHi32: i32 = Trunc[i32](word.HiSpecial)

/// Loads the low 32-bit Int32 payload of a Lumen cell into `dst` (zero-extended). O(1).
export Glint.LoadCellU32(mut self, dst: Gpr, disp: i32) {
    if self.Free(dst) && self.Cell(disp) {
        self.code.enc.MovRM(Width.W32, dst, Mem.Plus(Gpr.Rbx, disp))
    }
}

/// Copies a 64-bit Lumen cell `[rbx + src]` to `[rbx + dst]` through `rax`. O(1).
export Glint.MovCell(mut self, dst: i32, src: i32) {
    if dst == src {
        return
    }
    if self.Cell(dst) && self.Cell(src) {
        self.code.enc.MovRM(Width.W64, Gpr.Rax, Mem.Plus(Gpr.Rbx, src))
        self.code.enc.MovMR(Width.W64, Mem.Plus(Gpr.Rbx, dst), Gpr.Rax)
    }
}

/// Loads a 32-bit signed immediate boxed as Int32 into `[rbx + dst]` through `ScriptImm` (SX15/G8). O(1).
export Glint.StoreInt32ImmCell(mut self, dst: i32, val: i32) {
    if self.Cell(dst) {
        self.LoadConst(Gpr.Rax, word.BoxInt32(val))
        self.code.enc.MovMR(Width.W64, Mem.Plus(Gpr.Rbx, dst), Gpr.Rax)
    }
}

/// `and dst32, src32`. O(1).
export Glint.BitAndInt32(mut self, dst: Gpr, src: Gpr) {
    if self.Free(dst) {
        self.code.enc.AluRR(AluOp.And, Width.W32, dst, src)
    }
}

/// `or dst32, src32`. O(1).
export Glint.BitOrInt32(mut self, dst: Gpr, src: Gpr) {
    if self.Free(dst) {
        self.code.enc.AluRR(AluOp.Or, Width.W32, dst, src)
    }
}

/// `xor dst32, src32`. O(1).
export Glint.BitXorInt32(mut self, dst: Gpr, src: Gpr) {
    if self.Free(dst) {
        self.code.enc.AluRR(AluOp.Xor, Width.W32, dst, src)
    }
}

/// `not dst32`. O(1).
export Glint.BitNotInt32(mut self, dst: Gpr) {
    if self.Free(dst) {
        self.code.enc.UnaryR(masm_x64.UnOp.Not, Width.W32, dst)
    }
}

/// `shl dst32, cl` (count in `rcx` low 5 bits, matching JS ToUint32 & 0x1F). O(1).
export Glint.ShlInt32Cl(mut self, dst: Gpr) {
    if self.Free(dst) {
        self.code.enc.ShiftRCl(masm_x64.ShiftOp.Shl, Width.W32, dst)
    }
}

/// `sar dst32, cl` (signed right shift, matching JS `>>`). O(1).
export Glint.SarInt32Cl(mut self, dst: Gpr) {
    if self.Free(dst) {
        self.code.enc.ShiftRCl(masm_x64.ShiftOp.Sar, Width.W32, dst)
    }
}

/// `shr dst32, cl; test dst32, dst32; js overflow` (JS `>>>` yields unsigned; >= 2^31 must box as double). O(1).
export Glint.ShrInt32Cl(mut self, dst: Gpr, overflow: Label) {
    if self.Free(dst) {
        self.code.enc.ShiftRCl(masm_x64.ShiftOp.Shr, Width.W32, dst)
        self.code.enc.TestRR(Width.W32, dst, dst)
        self.Jcc(Cond.S, overflow)
    }
}

/// `neg dst32`, jumping to `overflow` on `0` (`-0.0` is a double, V8) or `INT32_MIN`. O(1).
export Glint.NegInt32(mut self, dst: Gpr, overflow: Label) {
    if self.Free(dst) {
        self.code.enc.TestRR(Width.W32, dst, dst)
        self.Jcc(Cond.E, overflow)
        self.code.enc.UnaryR(masm_x64.UnOp.Neg, Width.W32, dst)
        self.Jcc(Cond.O, overflow)
    }
}

/// `add dst32, 1; jo overflow`. O(1).
export Glint.IncInt32(mut self, dst: Gpr, overflow: Label) {
    if self.Free(dst) {
        self.code.enc.AluRI(AluOp.Add, Width.W32, dst, 1)
        self.Jcc(Cond.O, overflow)
    }
}

/// `sub dst32, 1; jo overflow`. O(1).
export Glint.DecInt32(mut self, dst: Gpr, overflow: Label) {
    if self.Free(dst) {
        self.code.enc.AluRI(AluOp.Sub, Width.W32, dst, 1)
        self.Jcc(Cond.O, overflow)
    }
}

/// Compares 32-bit `lhs` and `rhs`, storing `word.True` if `cc` holds else `word.False` into Lumen cell `dst`. O(1).
export Glint.CmpInt32ToBoolCell(mut self, dst: i32, lhs: Gpr, rhs: Gpr, cc: Cond) {
    if !self.Cell(dst) {
        return
    }
    self.code.enc.AluRR(AluOp.Cmp, Width.W32, lhs, rhs)
    self.code.enc.MovAbs(Gpr.Rax, GlintFalseBits)
    self.code.enc.MovAbs(Gpr.Rdx, GlintTrueBits)
    self.code.enc.CmovRR(cc, Width.W64, Gpr.Rax, Gpr.Rdx)
    self.code.enc.MovMR(Width.W64, Mem.Plus(Gpr.Rbx, dst), Gpr.Rax)
}

/// Stores `word.True` when `[rbx + src] == word.Undefined` else `word.False` into `[rbx + dst]`. O(1).
export Glint.IsUndefCell(mut self, dst: i32, src: i32) {
    if !self.Cell(dst) || !self.Cell(src) {
        return
    }
    self.code.enc.MovRM(Width.W64, Gpr.Rcx, Mem.Plus(Gpr.Rbx, src))
    self.code.enc.MovAbs(Gpr.Rdx, GlintUndefBits)
    self.code.enc.AluRR(AluOp.Cmp, Width.W64, Gpr.Rcx, Gpr.Rdx)
    self.code.enc.MovAbs(Gpr.Rax, GlintFalseBits)
    self.code.enc.MovAbs(Gpr.Rdx, GlintTrueBits)
    self.code.enc.CmovRR(Cond.E, Width.W64, Gpr.Rax, Gpr.Rdx)
    self.code.enc.MovMR(Width.W64, Mem.Plus(Gpr.Rbx, dst), Gpr.Rax)
}

/// Jumps to `target` when `[rbx + cell]` is `word.Undefined`. O(1).
export Glint.JmpIfUndefCell(mut self, cell_disp: i32, target: Label) {
    if !self.Cell(cell_disp) {
        return
    }
    self.code.enc.MovRM(Width.W64, Gpr.Rax, Mem.Plus(Gpr.Rbx, cell_disp))
    self.code.enc.MovAbs(Gpr.Rcx, GlintUndefBits)
    self.code.enc.AluRR(AluOp.Cmp, Width.W64, Gpr.Rax, Gpr.Rcx)
    self.Jcc(Cond.E, target)
}

/// Jumps to `target` when `[rbx + cell]` is `word.Undefined` or `word.Null`. O(1).
export Glint.JmpIfNullishCell(mut self, cell_disp: i32, target: Label) {
    if !self.Cell(cell_disp) {
        return
    }
    self.code.enc.MovRM(Width.W64, Gpr.Rax, Mem.Plus(Gpr.Rbx, cell_disp))
    self.code.enc.MovAbs(Gpr.Rcx, GlintUndefBits)
    self.code.enc.AluRR(AluOp.Cmp, Width.W64, Gpr.Rax, Gpr.Rcx)
    self.Jcc(Cond.E, target)
    self.code.enc.MovAbs(Gpr.Rcx, GlintNullBits)
    self.code.enc.AluRR(AluOp.Cmp, Width.W64, Gpr.Rax, Gpr.Rcx)
    self.Jcc(Cond.E, target)
}

// rax holds the value, ecx its high word. Only objects carrying
// [[IsHTMLDDA]] are false. Strings are false exactly when empty.
Glint.BranchReference(mut self, truthy: Label, falsy: Label, slow: Label) {
    not_object := self.NewLabel()
    self.code.enc.MovRR(Width.W32, Gpr.Rax, Gpr.Rax)
    self.code.enc.TestRR(Width.W32, Gpr.Rax, Gpr.Rax)
    self.Jcc(Cond.E, slow)
    self.code.enc.AluRI(AluOp.Cmp, Width.W32, Gpr.Rcx, Trunc[i32](word.HiObject))
    self.Jcc(Cond.Ne, not_object)
    self.code.enc.MovRM(Width.W64, Gpr.Rdx, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxShapeTable)))
    self.code.enc.TestRR(Width.W64, Gpr.Rdx, Gpr.Rdx)
    self.Jcc(Cond.E, slow)
    self.code.enc.MovRM(Width.W32, Gpr.Rax, Mem.Indexed(Gpr.R14, Gpr.Rax, Scale.S8, Trunc[i32](layout.ObjShapeId)))
    self.code.enc.AluRI(AluOp.And, Width.W32, Gpr.Rax, GlintShapeIndexMask)
    self.code.enc.ShiftRI(masm_x64.ShiftOp.Shl, Width.W64, Gpr.Rax, GlintShapeSlotShift)
    self.code.enc.TestMI(Width.W16, Mem.Indexed(Gpr.Rdx, Gpr.Rax, Scale.S1, GlintShapeFlagsDisp), i32(shape.ShapeFlagIsHtmlDda))
    self.Jcc(Cond.Ne, falsy)
    self.Jmp(truthy)
    self.Bind(not_object)
    self.code.enc.AluRI(AluOp.Cmp, Width.W32, Gpr.Rcx, Trunc[i32](word.HiSymbol))
    self.Jcc(Cond.E, truthy)
    self.code.enc.AluRI(AluOp.Cmp, Width.W32, Gpr.Rcx, Trunc[i32](word.HiString))
    self.Jcc(Cond.Ne, slow)
    self.code.enc.AluMI(AluOp.Cmp, Width.W32, Mem.Indexed(Gpr.R14, Gpr.Rax, Scale.S8, Trunc[i32](layout.StrUnits)), 0)
    self.Jcc(Cond.E, falsy)
    self.Jmp(truthy)
}

/// Branch on tagged values inline, deferring double and BigInt conversion.
export Glint.JmpTruthinessCell(mut self, op_code: u16, ops: &Operands, jump_on_true: bool) {
    cell_disp := ops.cell[0]
    target := ops.target[1]
    if !self.Cell(cell_disp) {
        return
    }
    fall := self.NewLabel()
    slow := self.NewLabel()
    not_bool := self.NewLabel()
    self.code.enc.MovRM(Width.W64, Gpr.Rax, Mem.Plus(Gpr.Rbx, cell_disp))
    self.code.enc.MovAbs(Gpr.Rcx, GlintTrueBits)
    self.code.enc.AluRR(AluOp.Cmp, Width.W64, Gpr.Rax, Gpr.Rcx)
    self.Jcc(Cond.E, if jump_on_true { target } else { fall })
    self.code.enc.MovAbs(Gpr.Rcx, GlintFalseBits)
    self.code.enc.AluRR(AluOp.Cmp, Width.W64, Gpr.Rax, Gpr.Rcx)
    self.Jcc(Cond.E, if jump_on_true { fall } else { target })
    // Check Int32 (high half == HiInt32): truthy iff low 32 bits != 0.
    self.code.enc.MovRR(Width.W64, Gpr.Rcx, Gpr.Rax)
    self.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, Width.W64, Gpr.Rcx, GlintShiftHighHalf)
    self.code.enc.AluRI(AluOp.Cmp, Width.W32, Gpr.Rcx, Trunc[i32](word.HiInt32))
    self.Jcc(Cond.Ne, not_bool)
    self.code.enc.TestRR(Width.W32, Gpr.Rax, Gpr.Rax)
    self.Jcc(if jump_on_true { Cond.Ne } else { Cond.E }, target)
    self.Jmp(fall)
    self.Bind(not_bool)
    reference := self.NewLabel()
    self.code.enc.AluRI(AluOp.Cmp, Width.W32, Gpr.Rcx, Trunc[i32](word.HiObject))
    self.Jcc(Cond.Ae, reference)
    self.code.enc.MovAbs(Gpr.Rcx, GlintUndefBits)
    self.code.enc.AluRR(AluOp.Cmp, Width.W64, Gpr.Rax, Gpr.Rcx)
    self.Jcc(Cond.E, if jump_on_true { fall } else { target })
    self.code.enc.MovAbs(Gpr.Rcx, GlintNullBits)
    self.code.enc.AluRR(AluOp.Cmp, Width.W64, Gpr.Rax, Gpr.Rcx)
    self.Jcc(Cond.E, if jump_on_true { fall } else { target })
    self.Jmp(slow)
    self.Bind(reference)
    if jump_on_true {
        self.BranchReference(target, fall, slow)
    } else {
        self.BranchReference(fall, target, slow)
    }
    self.Bind(slow)
    _ = self.CallGeneric(op_code, ops)
    self.code.enc.TestRR(Width.W32, Gpr.Rax, Gpr.Rax)
    self.Jcc(Cond.Ne, target)
    self.Bind(fall)
}

/// Fast path for `Not`: flips `True`/`False`/`Undefined`/`Null`/`Int32` inline, deferring other types.
export Glint.NotCellFast(mut self, op_code: u16, ops: &Operands) {
    dst := ops.cell[0]
    src := ops.cell[1]
    if !self.Cell(dst) || !self.Cell(src) {
        return
    }
    d := self.Defer(op_code, ops)
    not_int := self.NewLabel()
    self.code.enc.MovRM(Width.W64, Gpr.Rax, Mem.Plus(Gpr.Rbx, src))
    self.code.enc.MovAbs(Gpr.Rcx, GlintFalseBits)
    self.code.enc.MovAbs(Gpr.Rdx, GlintTrueBits)
    self.code.enc.AluRR(AluOp.Cmp, Width.W64, Gpr.Rax, Gpr.Rdx)
    set_done := self.NewLabel()
    self.code.enc.JccShort(Cond.Ne, not_int)
    self.code.enc.MovMR(Width.W64, Mem.Plus(Gpr.Rbx, dst), Gpr.Rcx)
    self.Jmp(set_done)
    self.Bind(not_int)
    self.code.enc.AluRR(AluOp.Cmp, Width.W64, Gpr.Rax, Gpr.Rcx)
    check_int := self.NewLabel()
    self.code.enc.JccShort(Cond.Ne, check_int)
    self.code.enc.MovMR(Width.W64, Mem.Plus(Gpr.Rbx, dst), Gpr.Rdx)
    self.Jmp(set_done)
    self.Bind(check_int)
    self.TestCellHigh(src, word.HiInt32, d.entry)
    self.LoadCellU32(Gpr.Rax, src)
    self.code.enc.TestRR(Width.W32, Gpr.Rax, Gpr.Rax)
    self.code.enc.MovAbs(Gpr.Rax, GlintFalseBits)
    self.code.enc.CmovRR(Cond.E, Width.W64, Gpr.Rax, Gpr.Rdx)
    self.code.enc.MovMR(Width.W64, Mem.Plus(Gpr.Rbx, dst), Gpr.Rax)
    self.Bind(set_done)
    self.Bind(d.resume)
}

/// Emits a Glint `Op.Loop` backedge: checks `cx.native_limit` interrupt poll and `cx.tier_budget` spend,
/// calling `ShimId.Interrupt` or `ShimId.TierCheck` only on the cold slow path, then jumps to `target`.
export Glint.EmitGlintLoop(mut self, fn_index: u32, loop_pc: u32, weight: i32, target: Label, sentinel: Label) {
    poll_slow := self.NewLabel()
    tier_slow := self.NewLabel()
    skip_budget := self.NewLabel()
    // 1. Interrupt / TERM / GC poll via cx.native_limit (CT11.7).
    self.code.enc.AluRM(AluOp.Cmp, Width.W64, Gpr.Rsp, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxNativeLimit)))
    self.Jcc(Cond.B, poll_slow)
    // 2. Spend loop weight from cx.tier_budget[fn_index] when installed and in bounds.
    self.code.enc.MovRM(Width.W64, Gpr.Rax, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxTierBudget)))
    self.code.enc.TestRR(Width.W64, Gpr.Rax, Gpr.Rax)
    self.code.enc.JccShort(Cond.E, skip_budget)
    self.code.enc.MovImm32(masm_x64.RelocKind.Imm32Function, Gpr.Rdx, fn_index)
    self.code.enc.AluRM(AluOp.Cmp, Width.W32, Gpr.Rdx, Mem.Plus(Gpr.Rax, GlintBudgetHeaderDisp))
    self.code.enc.JccShort(Cond.Ae, skip_budget)
    self.code.enc.ShiftRI(masm_x64.ShiftOp.Shl, Width.W64, Gpr.Rdx, Trunc[u8](layout.BudgetEntryShift))
    w := if weight > 0 { weight } else { 1 }
    self.code.enc.AluMI(AluOp.Sub, Width.W32, Mem.Indexed(Gpr.Rax, Gpr.Rdx, Scale.S1, Trunc[i32](layout.BudgetValue)), w)
    self.Jcc(Cond.S, tier_slow)
    self.Bind(skip_budget)
    self.Jmp(target)

    // Cold interrupt slow path.
    self.Bind(poll_slow)
    _ = self.CallShim(ShimId.Interrupt, some(sentinel))
    self.Jmp(target)

    // Cold tier-budget refill, safepoint & live Helios O2 OSR upgrade slow path (``).
    // Non-zero return from `TierCheck` carries a live Helios O2 OSR entry address in `rax`; invoke it directly
    // on the active native activation (preserving CT1.2 1:1 `NativeMarker` <-> `EntryRecord` pairing) and exit cleanly.
    self.Bind(tier_slow)
    a1 := self.ShimArg(1) else {
        self.Refuse(Fault.BadForm)
        return
    }
    a2 := self.ShimArg(2) else {
        self.Refuse(Fault.BadForm)
        return
    }
    self.code.enc.MovImm32(masm_x64.RelocKind.Imm32Function, a1, fn_index)
    self.code.enc.MovRI(Width.W32, a2, Trunc[i32](loop_pc))
    _ = self.CallShim(ShimId.TierCheck, some(sentinel))
    self.code.enc.TestRR(Width.W64, Gpr.Rax, Gpr.Rax)
    self.Jcc(Cond.E, target)
    self.code.CallR(Gpr.Rax)
    self.code.enc.AluRI(AluOp.Cmp, Width.W64, Gpr.Rax, Trunc[i32](word.Fallback))
    self.Jcc(Cond.E, target)
    self.code.enc.AluRI(AluOp.Cmp, Width.W64, Gpr.Rax, Trunc[i32](word.Exc))
    self.Jcc(Cond.Ae, sentinel)
    self.Jmp(self.Exit())
}

/// Emits an inline `GlobalPropertyCell` fast-hit read for `Op.GetGlobal`, using `[rbp - 24]` (`GlintIcTable`)
/// entry `site * 16`, deferring to `ShimId.IcMiss` on cache miss, realm change, deletion, TDZ, or accessor.
export Glint.EmitGlintGetGlobalFast(mut self, op_code: u16, ops: &Operands, site: u32) {
    dst := ops.cell[0]
    if !self.Cell(dst) {
        return
    }
    off := Trunc[i32](Cast[int](site) * Cast[int](GlintIcEntryBytes))
    miss := self.NewLabel()
    done := self.NewLabel()
    self.code.enc.MovRM(Width.W64, Gpr.Rax, Mem.Plus(Gpr.Rbp, Trunc[i32](layout.GlintIcTable)))
    self.code.enc.TestRR(Width.W64, Gpr.Rax, Gpr.Rax)
    self.Jcc(Cond.E, miss)
    self.code.enc.MovRM(Width.W64, Gpr.Rdx, Mem.Plus(Gpr.Rax, off + GlintIcRealmOff))
    self.code.enc.AluRM(AluOp.Cmp, Width.W64, Gpr.Rdx, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxRealm)))
    self.Jcc(Cond.Ne, miss)
    self.code.enc.MovRM(Width.W64, Gpr.Rcx, Mem.Plus(Gpr.Rax, off + GlintIcCellOff))
    self.code.enc.TestRR(Width.W64, Gpr.Rcx, Gpr.Rcx)
    self.Jcc(Cond.E, miss)
    self.code.enc.AluMI(AluOp.Cmp, Width.W8, Mem.Plus(Gpr.Rcx, GlintGlobalDeletedDisp), 0)
    self.Jcc(Cond.Ne, miss)
    self.code.enc.AluMI(AluOp.Cmp, Width.W8, Mem.Plus(Gpr.Rcx, GlintGlobalStateDisp), GlintStateUninit)
    self.Jcc(Cond.E, miss)
    self.code.enc.TestMI(Width.W8, Mem.Plus(Gpr.Rcx, GlintGlobalAttrsDisp), GlintAttrAccessor)
    self.Jcc(Cond.Ne, miss)
    self.code.enc.MovRM(Width.W64, Gpr.Rax, Mem.Plus(Gpr.Rcx, GlintGlobalValDisp))
    self.code.enc.MovMR(Width.W64, Mem.Plus(Gpr.Rbx, dst), Gpr.Rax)
    self.Jmp(done)
    self.Bind(miss)
    _ = self.CallIcMiss(op_code, ops)
    self.Bind(done)
}

/// Emits an inline `GlobalPropertyCell` fast-hit write for `Op.SetGlobal`, covering both `Mutable` (any non-ref)
/// and `ConstantType(Int32)` (Int32 value) with zero GC write barrier and zero VC7 violation.
export Glint.EmitGlintSetGlobalFast(mut self, op_code: u16, ops: &Operands, site: u32) {
    src := ops.cell[1]
    if !self.Cell(src) {
        return
    }
    off := Trunc[i32](Cast[int](site) * Cast[int](GlintIcEntryBytes))
    miss := self.NewLabel()
    ref_store := self.NewLabel()
    do_store := self.NewLabel()
    done := self.NewLabel()
    self.code.enc.MovRM(Width.W64, Gpr.Rax, Mem.Plus(Gpr.Rbp, Trunc[i32](layout.GlintIcTable)))
    self.code.enc.TestRR(Width.W64, Gpr.Rax, Gpr.Rax)
    self.Jcc(Cond.E, miss)
    self.code.enc.MovRM(Width.W64, Gpr.Rdx, Mem.Plus(Gpr.Rax, off + GlintIcRealmOff))
    self.code.enc.AluRM(AluOp.Cmp, Width.W64, Gpr.Rdx, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxRealm)))
    self.Jcc(Cond.Ne, miss)
    self.code.enc.MovRM(Width.W64, Gpr.Rcx, Mem.Plus(Gpr.Rax, off + GlintIcCellOff))
    self.code.enc.TestRR(Width.W64, Gpr.Rcx, Gpr.Rcx)
    self.Jcc(Cond.E, miss)
    self.code.enc.AluMI(AluOp.Cmp, Width.W8, Mem.Plus(Gpr.Rcx, GlintGlobalDeletedDisp), 0)
    self.Jcc(Cond.Ne, miss)
    // Require AttrWritable && !AttrAccessor.
    self.code.enc.MovzxRM(Width.W32, Gpr.R8, Width.W8, Mem.Plus(Gpr.Rcx, GlintGlobalAttrsDisp))
    self.code.enc.AluRI(AluOp.And, Width.W32, Gpr.R8, GlintAttrWritableOrAccessor)
    self.code.enc.AluRI(AluOp.Cmp, Width.W32, Gpr.R8, GlintAttrWritable)
    self.Jcc(Cond.Ne, miss)
    // Load new value word & its high 32-bit tag.
    self.code.enc.MovRM(Width.W64, Gpr.Rax, Mem.Plus(Gpr.Rbx, src))
    self.code.enc.MovRR(Width.W64, Gpr.Rdx, Gpr.Rax)
    self.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, Width.W64, Gpr.Rdx, GlintShiftHighHalf)
    // Fast case A: state == ConstantType && value_kind == Int32 && val is Int32.
    check_mut := self.NewLabel()
    self.code.enc.AluMI(AluOp.Cmp, Width.W8, Mem.Plus(Gpr.Rcx, GlintGlobalStateDisp), GlintStateConstType)
    self.code.enc.JccShort(Cond.Ne, check_mut)
    self.code.enc.AluMI(AluOp.Cmp, Width.W8, Mem.Plus(Gpr.Rcx, GlintGlobalKindDisp), GlintKindInt32)
    self.Jcc(Cond.Ne, miss)
    self.code.enc.AluRI(AluOp.Cmp, Width.W32, Gpr.Rdx, Trunc[i32](word.HiInt32))
    self.Jcc(Cond.Ne, miss)
    self.code.enc.JmpShort(do_store)
    // Fast case B: state == Mutable && !marking && val is non-heap-ref (hi32 <= HiSpecial, no GC barrier needed).
    // When the cell is already attached & Mutable but marking is active or val is a heap ref, route directly to
    // `ShimId.IcInterpret` (zero `state_lock` / `AttachGlobalIcAt` thrashing while preserving SATB + `trusted_rem`).
    self.Bind(check_mut)
    self.code.enc.AluMI(AluOp.Cmp, Width.W8, Mem.Plus(Gpr.Rcx, GlintGlobalStateDisp), GlintStateMutable)
    self.Jcc(Cond.Ne, miss)
    self.code.enc.TestMI(Width.W8, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxBarrierState)), Trunc[i32](barrier.BarrierStateMarkingMask))
    self.Jcc(Cond.Ne, ref_store)
    self.code.enc.AluRI(AluOp.Cmp, Width.W32, Gpr.Rdx, GlintMaxNonRefHi32)
    self.Jcc(Cond.A, ref_store)
    self.Bind(do_store)
    self.code.enc.MovMR(Width.W64, Mem.Plus(Gpr.Rcx, GlintGlobalValDisp), Gpr.Rax)
    self.Jmp(done)
    self.Bind(ref_store)
    _ = self.CallIcInterpret(op_code, ops)
    self.Jmp(done)
    self.Bind(miss)
    _ = self.CallIcMiss(op_code, ops)
    self.Bind(done)
}

/// Calls `ShimId.IcInterpret` with `(op_code, pc)`, executing the already-attached op without acquiring `state_lock`.
export Glint.CallIcInterpret(mut self, op_code: u16, ops: &Operands): Label {
    depth := self.frame.sp_off
    if !self.frame.CallBodyReady(depth) {
        self.Refuse(Fault.BadForm)
        return self.NewLabel()
    }
    a1 := self.ShimArg(1) else { return self.NewLabel() }
    a2 := self.ShimArg(2) else { return self.NewLabel() }
    self.code.enc.MovRI(Width.W32, a1, i32(op_code))
    self.code.enc.MovRI(Width.W32, a2, Trunc[i32](ops.pc))
    id := ShimId.IcInterpret
    return CallShimSeq(mut self.code, self.frame.abi, depth, id, id.Effects(), some(Trunc[i32](layout.GlintLumenOffset)), some(ops.sentinel))
}

/// Calls `ShimId.IcMiss` with `(op_code, pc)`, populating Glint's IC table and executing the op on miss.
export Glint.CallIcMiss(mut self, op_code: u16, ops: &Operands): Label {
    depth := self.frame.sp_off
    if !self.frame.CallBodyReady(depth) {
        self.Refuse(Fault.BadForm)
        return self.NewLabel()
    }
    a1 := self.ShimArg(1) else { return self.NewLabel() }
    a2 := self.ShimArg(2) else { return self.NewLabel() }
    self.code.enc.MovRI(Width.W32, a1, i32(op_code))
    self.code.enc.MovRI(Width.W32, a2, Trunc[i32](ops.pc))
    id := ShimId.IcMiss
    return CallShimSeq(mut self.code, self.frame.abi, depth, id, id.Effects(), some(Trunc[i32](layout.GlintLumenOffset)), some(ops.sentinel))
}

/// Emits an inline direct native `CallJs` for `Op.Call` / `Op.CallUndefThis` when the callee is a primary-realm,
/// non-class compiled Glint closure, falling back to deferred `CallGeneric` for all other callees.
export Glint.EmitGlintCallDirect(
    mut self,
    op_code: u16,
    ops: &Operands,
    dst_cell: i32,
    callee_cell: i32,
    this_cell_opt: ?i32,
    args_cell: i32,
    argc: int,
) {
    if !self.Cell(dst_cell) || !self.Cell(callee_cell) || !self.Cell(args_cell) || argc < 0 || argc > JsCallMaxArgs {
        _ = self.CallGeneric(op_code, ops)
        return
    }
    d := self.Defer(op_code, ops)
    // Guard 1: callee is a non-zero Object cage reference.
    self.TestCellHigh(callee_cell, word.HiObject, d.entry)
    self.LoadCellU32(Gpr.Rax, callee_cell)
    self.code.enc.TestRR(Width.W32, Gpr.Rax, Gpr.Rax)
    self.Jcc(Cond.E, d.entry)
    // Guard 2 (``): check `ObjShapeId` (`+0`, inside every valid 16B cell) and `instance_type` in
    // `[InstanceFunction..InstanceMethodFunction]` (`3..5`, excluding class constructors `6`, proxies, bound fns,
    // and non-function objects) STRICTLY BEFORE reading closure fields (`+16..+28`).
    self.code.enc.MovRM(Width.W64, Gpr.Rcx, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxShapeTable)))
    self.code.enc.TestRR(Width.W64, Gpr.Rcx, Gpr.Rcx)
    self.Jcc(Cond.E, d.entry)
    self.code.enc.MovRM(Width.W32, Gpr.Rdx, Mem.Indexed(Gpr.R14, Gpr.Rax, Scale.S8, Trunc[i32](layout.ObjShapeId)))
    self.code.enc.AluRI(AluOp.And, Width.W32, Gpr.Rdx, GlintShapeIndexMask)
    self.code.enc.ShiftRI(masm_x64.ShiftOp.Shl, Width.W64, Gpr.Rdx, GlintShapeSlotShift)
    self.code.enc.MovzxRM(Width.W32, Gpr.Rdx, Width.W16, Mem.Indexed(Gpr.Rcx, Gpr.Rdx, Scale.S1, GlintShapeInstTypeDisp))
    self.code.enc.AluRI(AluOp.Sub, Width.W32, Gpr.Rdx, GlintInstanceFunction)
    self.code.enc.AluRI(AluOp.Cmp, Width.W32, Gpr.Rdx, GlintCallableDirectRange)
    self.Jcc(Cond.A, d.entry)
    // Guard 3: same-realm JS closure (safe to read `+28` now that `instance_type` proved a full closure layout).
    same_realm_ok := self.NewLabel()
    self.code.enc.MovRM(Width.W32, Gpr.Rdx, Mem.Indexed(Gpr.R14, Gpr.Rax, Scale.S8, GlintClosureRealmDisp))
    self.code.enc.TestRR(Width.W32, Gpr.Rdx, Gpr.Rdx)
    self.code.enc.JccShort(Cond.E, same_realm_ok)
    self.code.enc.MovRM(Width.W64, Gpr.Rcx, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxRealm)))
    self.code.enc.TestRR(Width.W64, Gpr.Rcx, Gpr.Rcx)
    self.Jcc(Cond.E, d.entry)
    self.code.enc.AluRM(AluOp.Cmp, Width.W32, Gpr.Rdx, Mem.Plus(Gpr.Rcx, Trunc[i32](layout.RealmIndex)))
    self.Jcc(Cond.Ne, d.entry)
    self.Bind(same_realm_ok)
    // Guard 4: a partial entry must leave through the runtime to call
    // an agent-owned overlay. Live full entries already save XMM6..15.
    // Frame.CallJs rechecks the active overlay after reserving the frame.
    self.code.enc.MovRM(Width.W32, Gpr.Rdx, Mem.Indexed(Gpr.R14, Gpr.Rax, Scale.S8, Trunc[i32](layout.ClosureFunctionIndex)))
    if ops.has_own != 0 {
        if argc == 2 {
            self.HasOwn(ops.has_own, dst_cell, args_cell, args_cell +% Trunc[i32](layout.LumenCellBytes), d)
        } else if argc == 1 {
            if recv := this_cell_opt {
                self.HasOwn(ops.has_own, dst_cell, recv, args_cell, d)
            }
        }
    }
    if ops.char_code_at != 0 && argc == 1 {
        if recv := this_cell_opt {
            self.StringCharCodeAt(ops.char_code_at, dst_cell, recv, args_cell, d)
        }
    }
    self.code.enc.AluRI(AluOp.And, Width.W32, Gpr.Rdx, Trunc[i32](layout.DescriptorIndexMask))
    if !ops.full_entry {
        overlay_clear := self.NewLabel()
        self.code.enc.MovRM(Width.W64, Gpr.Rcx, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxTierBudget)))
        self.code.enc.TestRR(Width.W64, Gpr.Rcx, Gpr.Rcx)
        self.code.enc.JccShort(Cond.E, overlay_clear)
        self.code.enc.AluRM(AluOp.Cmp, Width.W32, Gpr.Rdx, Mem.Plus(Gpr.Rcx, GlintBudgetHeaderDisp))
        self.code.enc.JccShort(Cond.Ae, overlay_clear)
        self.code.enc.MovRR(Width.W32, Gpr.R8, Gpr.Rdx)
        self.code.enc.ShiftRI(masm_x64.ShiftOp.Shl, Width.W64, Gpr.R8, Trunc[u8](layout.BudgetEntryShift))
        self.code.enc.AluMI(AluOp.Cmp, Width.W64, Mem.Indexed(Gpr.Rcx, Gpr.R8, Scale.S1, Trunc[i32](layout.BudgetOverlay)), GlintZeroDisp)
        self.Jcc(Cond.Ne, d.entry)
        self.Bind(overlay_clear)
    }
    // Sample observed callee `fn_idx` into Glint's per-slot `ic_table` (2 atomic u64 words per feedback slot:
    // `[fn_idx + 1, target1 + 1]`, or `-1` when >2 targets) so Helios O2 inlines hot calls warmed in Glint (`V2`, `B3`).
    // Hot paths stay lock-free (`CMP` + `JE`); cold one-time `0 -> r8` transitions use `LOCK CMPXCHG` (with `Rax = 0`)
    // so concurrent agents racing on shared cluster Glint code can never clobber `GlintTermWord` (`-1`) or lose targets.
    if site := ops.ic_site {
        if site < 0x0080_0000 {
            ic_off := Trunc[i32](Cast[int](site) * Cast[int](GlintIcEntryBytes))
            sample_done := self.NewLabel()
            sample_s1 := self.NewLabel()
            sample_mega := self.NewLabel()
            self.code.enc.MovRM(Width.W64, Gpr.Rcx, Mem.Plus(Gpr.Rbp, Trunc[i32](layout.GlintIcTable)))
            self.code.enc.TestRR(Width.W64, Gpr.Rcx, Gpr.Rcx)
            self.Jcc(Cond.E, sample_done)
            self.code.enc.MovRR(Width.W32, Gpr.R8, Gpr.Rdx)
            self.code.enc.StepR(masm_x64.StepOp.Inc, Width.W64, Gpr.R8)
            self.code.enc.AluRM(AluOp.Cmp, Width.W64, Gpr.R8, Mem.Plus(Gpr.Rcx, ic_off))
            self.Jcc(Cond.E, sample_done)
            self.code.enc.AluMI(AluOp.Cmp, Width.W64, Mem.Plus(Gpr.Rcx, ic_off), GlintZeroDisp)
            self.Jcc(Cond.Ne, sample_s1)
            self.code.enc.AluRR(AluOp.Xor, Width.W32, Gpr.Rax, Gpr.Rax)
            self.code.enc.Lock()
            self.code.enc.CmpxchgMR(Width.W64, Mem.Plus(Gpr.Rcx, ic_off), Gpr.R8)
            self.Jcc(Cond.E, sample_done)
            self.code.enc.AluRR(AluOp.Cmp, Width.W64, Gpr.Rax, Gpr.R8)
            self.Jcc(Cond.E, sample_done)
            self.Bind(sample_s1)
            self.code.enc.AluMI(AluOp.Cmp, Width.W64, Mem.Plus(Gpr.Rcx, ic_off), GlintTermWord)
            self.Jcc(Cond.E, sample_done)
            self.code.enc.AluRM(AluOp.Cmp, Width.W64, Gpr.R8, Mem.Plus(Gpr.Rcx, ic_off + GlintIcRealmOff))
            self.Jcc(Cond.E, sample_done)
            self.code.enc.AluMI(AluOp.Cmp, Width.W64, Mem.Plus(Gpr.Rcx, ic_off + GlintIcRealmOff), GlintZeroDisp)
            self.Jcc(Cond.Ne, sample_mega)
            self.code.enc.AluRR(AluOp.Xor, Width.W32, Gpr.Rax, Gpr.Rax)
            self.code.enc.Lock()
            self.code.enc.CmpxchgMR(Width.W64, Mem.Plus(Gpr.Rcx, ic_off + GlintIcRealmOff), Gpr.R8)
            self.Jcc(Cond.E, sample_done)
            self.code.enc.AluRR(AluOp.Cmp, Width.W64, Gpr.Rax, Gpr.R8)
            self.Jcc(Cond.E, sample_done)
            self.Bind(sample_mega)
            self.code.enc.MovRI(Width.W64, Gpr.R8, GlintTermWord)
            self.code.enc.MovMR(Width.W64, Mem.Plus(Gpr.Rcx, ic_off), Gpr.R8)
            self.Bind(sample_done)
        }
    }
    self.code.enc.MovRM(Width.W64, Gpr.Rcx, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxCodeTable)))
    self.code.enc.TestRR(Width.W64, Gpr.Rcx, Gpr.Rcx)
    self.Jcc(Cond.E, d.entry)
    self.code.enc.ShiftRI(masm_x64.ShiftOp.Shl, Width.W64, Gpr.Rdx, Trunc[u8](layout.CodeEntryShift))
    self.code.enc.MovRM(Width.W32, Gpr.Rdx, Mem.Indexed(Gpr.Rcx, Gpr.Rdx, Scale.S1, Trunc[i32](layout.CodeEntryKindWord)))
    self.code.enc.AluRI(AluOp.And, Width.W32, Gpr.Rdx, GlintCodeKindMask)
    // Accept Glint, Helios O1, and Helios O2 directly (``; Glint enters via `entry_route_full` preserving XMM6..15).
    self.code.enc.AluRI(AluOp.Sub, Width.W32, Gpr.Rdx, GlintCodeKindGlint)
    self.code.enc.AluRI(AluOp.Cmp, Width.W32, Gpr.Rdx, GlintCodeKindDirectRange)
    self.Jcc(Cond.A, d.entry)

    // Scratch slot 0 holds callee Lumen offset (`save`), scratch slot 1 holds `undefined` for CallUndefThis.
    save_slot := Mem.Plus(Gpr.Rbp, Trunc[i32](layout.GlintScratch))
    this_mem := if tc := this_cell_opt {
        Mem.Plus(Gpr.Rbx, tc)
    } else {
        undef_slot := Mem.Plus(Gpr.Rbp, Trunc[i32](layout.GlintScratch - layout.FrameWordBytes))
        self.code.enc.MovAbs(Gpr.Rax, GlintUndefBits)
        self.code.enc.MovMR(Width.W64, undef_slot, Gpr.Rax)
        undef_slot
    }
    call := JsCall(
        callee: Mem.Plus(Gpr.Rbx, callee_cell),
        this: this_mem,
        args: Mem.Plus(Gpr.Rbx, args_cell),
        argc: argc,
        new_target: none,
        call_pc: ops.pc,
        save: save_slot,
        sentinel: ops.sentinel,
    )
    _ = self.CallJs(&call)
    self.StoreCell(dst_cell, Gpr.Rax)
    self.Bind(d.resume)
}

/// Emits a CT9.4 sentinel dispatch stub for one `try/catch/finally` handler: `TERM` (`-1`) bypasses the handler
/// and exits the frame directly; `EXC` (`-2`) jumps to `handler_label`.
export Glint.EmitHandlerTrampoline(mut self, stub_label: Label, handler_label: Label) {
    self.Bind(stub_label)
    self.code.enc.AluRI(AluOp.Cmp, Width.W64, Gpr.Rax, GlintTermWord)
    self.Jcc(Cond.E, self.Exit())
    self.Jmp(handler_label)
}

/// Emits a generic switch dispatch (`SwitchInt` / `SwitchStr` / `SwitchCompletion`) by calling `CallGeneric`
/// (which returns the target bytecode PC in `eax`) and jumping to the matching bytecode label.
export Glint.EmitSwitchGeneric(mut self, op_code: u16, ops: &Operands, target_pcs: []u32, target_labels: []Label) {
    _ = self.CallGeneric(op_code, ops)
    for i in 0..target_pcs.Len() {
        self.code.enc.AluRI(AluOp.Cmp, Width.W32, Gpr.Rax, Trunc[i32](target_pcs[i]))
        self.Jcc(Cond.E, target_labels[i])
    }
    // Defensive G1 fallback if target PC was not among table labels.
    self.code.enc.MovRI(Width.W64, Gpr.Rax, Trunc[i32](word.Exc))
    self.Jmp(self.Exit())
}

/// Emits the shared Glint OSR entry point after `Tail()`, returning its entry label and exact Win64 `FrameUnwind`
/// operation ends. Reads `cx.lumen_pc` and jumps straight to the matching `Op.Loop` header label.
export Glint.EmitGlintOsrEntry(
    mut self,
    code_object_index: u32,
    frame_size: int,
    ic_table: u32,
    loop_pcs: []u32,
    loop_labels: []Label,
): (label: Label, unwind: FrameUnwind) {
    osr_lbl := self.NewLabel()
    self.Bind(osr_lbl)
    start := self.code.enc.Offset()
    self.code.enc.PushR(Gpr.Rbp)
    push_rbp := self.code.enc.Offset() - start
    self.code.enc.FrameSetBase(false)
    set_rbp := self.code.enc.Offset() - start
    desc := Descriptor(layout.FrameKindGlint, code_object_index) else {
        self.Refuse(Fault.BadForm)
        return (label: osr_lbl, unwind: FrameUnwind(stack_bytes: 0, push_rbp: 0, set_rbp: 0, descriptor: 0, allocation: 0))
    }
    self.code.enc.PushImm32(masm_x64.RelocKind.Imm32CodeObject, Trunc[i32](desc))
    descriptor := self.code.enc.Offset() - start
    self.code.enc.FrameAdjustSp(true, Trunc[i32](frame_size))
    allocation := self.code.enc.Offset() - start
    uw := FrameUnwind(stack_bytes: frame_size, push_rbp: push_rbp, set_rbp: set_rbp, descriptor: descriptor, allocation: allocation)
    self.code.enc.StepM(masm_x64.StepOp.Inc, Width.W32, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxJsDepth)))
    self.LoadGlintFrameSlots(ic_table)
    self.code.enc.MovRM(Width.W32, Gpr.Rax, Mem.Plus(Gpr.R15, Trunc[i32](layout.CxLumenPc)))
    for i in 0..loop_pcs.Len() {
        self.code.enc.AluRI(AluOp.Cmp, Width.W32, Gpr.Rax, Trunc[i32](loop_pcs[i]))
        self.Jcc(Cond.E, loop_labels[i])
    }
    self.code.enc.MovRI(Width.W64, Gpr.Rax, Trunc[i32](word.Exc))
    self.Jmp(self.Exit())
    return (label: osr_lbl, unwind: uw)
}
