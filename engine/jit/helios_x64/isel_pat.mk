// Why: implements Helios O1 x86-64 instruction selection patterns for constants, moves,
// integer/bitwise/shift/compare/branch operations, min/max, and scalar Float64 ops.
// What: IselSelect and scalar/branch pattern helpers used by IselRun.
// How: selects immediate encodings when constants fit, emits 32-bit zero-extending ops
// for Int32, folds single-use compares into Jcc/ExitIf, and delegates memory/ext/SIMD ops.

import helios_ir
import layout
import oct_platform.cpu
import masm_x64

// Selects the current node.
IselSelect(st: mut IselSel): layout.CompileError!void {
    op := st.g.Op(st.node)
    match op {
        .ConstInt32 | .ConstUint32 | .ConstBit | .ConstIndex32 | .ConstWord64 | .ConstTagged | .ConstFloat64 {
            try IselConst(st)
        }
        .Param | .OsrValue {
            // Defined by the entry prologue where the allocation says; the `Nop` holds the def.
            _ = try st.Emit(MopX64.Nop, 0, false)
            try st.Def(st.Out())
        }
        .Copy | .Int32ToUint32 | .Uint32ToInt32 | .BitToInt32 | .Uint32ToWord64 | .Index32ToWord64 {
            // A 32-bit value is zero-extended in its register (every 32-bit op writes the full 64-bit register), so
            // widening it is a copy.
            try IselCopy(st)
        }
        .Word64ToInt32 | .UnboxInt32 | .UnboxIndex {
            // The low 32 bits, zero-extended: `mov r32, r32` even onto itself, which clears the high half.
            try IselUnary(st, MopX64.Mov32, false)
        }
        .Int32ToWord64 { try IselUnary(st, MopX64.Movsxd, false) }
        .Int32ToFloat64 { try IselUnary(st, MopX64.Cvtsi2sd32, false) }
        .Uint32ToFloat64 { try IselUnary(st, MopX64.Cvtsi2sd64, false) }
        .Int32Add { try IselBinary(st, MopX64.Add32, some(MopX64.Add32I), false) }
        .Int32Sub { try IselBinary(st, MopX64.Sub32, some(MopX64.Sub32I), false) }
        .Int32Mul { try IselBinary(st, MopX64.Imul32, some(MopX64.Imul32I), false) }
        .Int32And | .BitAnd { try IselBinary(st, MopX64.And32, some(MopX64.And32I), false) }
        .Int32Or | .BitOr { try IselBinary(st, MopX64.Or32, some(MopX64.Or32I), false) }
        .Int32Xor | .BitXor { try IselBinary(st, MopX64.Xor32, some(MopX64.Xor32I), false) }
        .Word64Add { try IselBinary(st, MopX64.Add64, some(MopX64.Add64I), false) }
        .Word64Sub { try IselBinary(st, MopX64.Sub64, some(MopX64.Sub64I), false) }
        .Word64Mul { try IselBinary(st, MopX64.Imul64, some(MopX64.Imul64I), false) }
        .Word64And { try IselBinary(st, MopX64.And64, some(MopX64.And64I), false) }
        .Word64Or { try IselBinary(st, MopX64.Or64, some(MopX64.Or64I), false) }
        .Word64Xor { try IselBinary(st, MopX64.Xor64, some(MopX64.Xor64I), false) }
        .Int32AddChecked { try IselBinary(st, MopX64.Add32, some(MopX64.Add32I), true) }
        .Int32SubChecked { try IselBinary(st, MopX64.Sub32, some(MopX64.Sub32I), true) }
        .Int32MulChecked { try IselBinary(st, MopX64.Imul32, some(MopX64.Imul32I), true) }
        .Int32Neg { try IselUnary(st, MopX64.Neg32, false) }
        .Int32NegChecked { try IselUnary(st, MopX64.Neg32, true) }
        .Int32Not { try IselUnary(st, MopX64.Not32, false) }
        .BitNot {
            // 1 - a for a in {0, 1}: a xor 1.
            try IselBinaryImm(st, MopX64.Xor32I, st.In(0), 1, false)
        }
        .Int32Shl { try IselShift(st, MopX64.Shl32, MopX64.Shl32I, MopX64.Shlx32, false) }
        .Int32Sar { try IselShift(st, MopX64.Sar32, MopX64.Sar32I, MopX64.Sarx32, false) }
        .Int32Shr { try IselShift(st, MopX64.Shr32, MopX64.Shr32I, MopX64.Shrx32, false) }
        .Word64Shl { try IselShift(st, MopX64.Shl64, MopX64.Shl64I, MopX64.Shlx64, true) }
        .Word64Shr { try IselShift(st, MopX64.Shr64, MopX64.Shr64I, MopX64.Shrx64, true) }
        .Int32Min { try IselMinMax(st, masm_x64.Cond.L) }
        .Int32Max { try IselMinMax(st, masm_x64.Cond.G) }
        .Int32Clz { try IselSelectInt32Clz(st) }
        .Select { try IselSelectOp(st) }
        _ { try IselSelectMore(st, op) }
    }
}

// The compares, the floating-point ops, memory, allocation, calls and terminators.
IselSelectMore(st: mut IselSel, op: helios_ir.Op): layout.CompileError!void {
    match op {
        .Int32Eq | .Uint32Eq { try IselCompare(st, false, masm_x64.Cond.E) }
        .Int32Ne { try IselCompare(st, false, masm_x64.Cond.Ne) }
        .Int32Lt { try IselCompare(st, false, masm_x64.Cond.L) }
        .Int32Le { try IselCompare(st, false, masm_x64.Cond.Le) }
        .Uint32Lt { try IselCompare(st, false, masm_x64.Cond.B) }
        .Uint32Le { try IselCompare(st, false, masm_x64.Cond.Be) }
        .Word64Eq | .TaggedEq { try IselCompare(st, true, masm_x64.Cond.E) }
        .Word64Lt { try IselCompare(st, true, masm_x64.Cond.B) }
        .Word64Le { try IselCompare(st, true, masm_x64.Cond.Be) }
        .Float64Lt { try IselFloatCompare(st, masm_x64.Cond.A) }
        .Float64Le { try IselFloatCompare(st, masm_x64.Cond.Ae) }
        .Float64Add { try IselFloat(st, MopX64.Addsd) }
        .Float64Sub { try IselFloat(st, MopX64.Subsd) }
        .Float64Mul { try IselFloat(st, MopX64.Mulsd) }
        .Float64Div { try IselFloat(st, MopX64.Divsd) }
        .Float64Sqrt { try IselUnary(st, MopX64.Sqrtsd, false) }
        .Float64Neg { try IselSignMaskOrMacro(st, MopX64.Xorpd, 0x8000_0000_0000_0000) }
        .Float64Abs { try IselSignMaskOrMacro(st, MopX64.Andpd, 0x7FFF_FFFF_FFFF_FFFF) }
        .Float64Floor | .Float64Ceil | .Float64Trunc { try IselSelectBaselineFloatRound(st, op) }
        _ { try IselSelectMem(st, op) }
    }
}

// ---- Values ----

// True for a representation held in 64 bits of a general register.
IselWide(rep: helios_ir.Rep): bool {
    return rep == helios_ir.Rep.Tagged || rep == helios_ir.Rep.Word64 || rep == helios_ir.Rep.Addr
}

// True for a representation held in an XMM register.
IselIsXmm(rep: helios_ir.Rep): bool {
    return rep.Class() == helios_ir.RegClass.Xmm
}

// A constant node: loaded into its register when the allocation gave it one (a rematerialized constant held in no
// register selects nothing; its uses read it as an immediate or load it themselves).
IselConst(st: mut IselSel): layout.CompileError!void {
    d := st.Out()
    if !d.loc.IsReg() && d.loc.kind != helios_ir.LocKind.Slot {
        st.m.dropped[int(d.v)] = true
        return
    }
    rep := st.g.RepOf(st.node)
    bits := st.g.NodeAt(st.node).imm
    try IselMaterialize(st, d, if IselWide(rep) || IselIsXmm(rep) { bits } else { bits & 0xFFFF_FFFF }, rep)
}

// `d = bits`, a constant of representation `rep`: one `mov` into a general register; through `r11` into an XMM
// register (`movq`, a double's bits being the same word) or into a slot (a 64-bit store, so the slot holds the word).
IselMaterialize(st: mut IselSel, d: IselV, bits: u64, rep: helios_ir.Rep): layout.CompileError!void {
    slot := d.loc.kind == helios_ir.LocKind.Slot
    if slot || IselIsXmm(rep) {
        g := try st.Temp(false, helios_ir.Rep.Word64)
        _ = try st.Emit(MopX64.Mov64I, bits, false)
        try st.Def(g)
        _ = try st.Emit(if slot { MopX64.Mov64 } else { MopX64.MovqToXmm }, 0, false)
        try st.Def(d)
        try st.Use(g)
        return
    }
    _ = try st.Emit(if IselWide(rep) { MopX64.Mov64I } else { MopX64.Mov32I }, bits, false)
    try st.Def(d)
}

// A copy: nothing but the def's holder when the allocation put both in one place.
IselCopy(st: mut IselSel): layout.CompileError!void {
    d := st.Out()
    x := st.In(0)
    if d.loc.Same(x.loc) {
        _ = try st.Emit(MopX64.Nop, 0, false)
        try st.Def(d)
        try st.Use(x)
        return
    }
    rep := st.g.RepOf(st.node)
    if rep == helios_ir.Rep.Vec {
        if !d.loc.IsReg() || !x.loc.IsReg() {
            fail IselUnsupported()
        }
        mop := if st.set.Has(cpu.Feature.Avx2) { MopX64.VMovdqa } else { MopX64.Movdqa }
        _ = try st.Emit(mop, 0, false)
        try st.Def(d)
        try st.Use(x)
        return
    }
    wide := IselIsXmm(rep) || (IselWide(rep) && IselWide(st.sf.VregAt(x.v).rep))
    if !x.loc.IsReg() {
        if bits := st.Bits(x) {
            try IselMaterialize(st, d, if wide { bits } else { bits & 0xFFFF_FFFF }, rep)
            return
        }
    }
    if IselIsXmm(rep) {
        _ = try st.Emit(MopX64.Movsd, 0, false)
        try st.Def(d)
        try st.Use(x)
        return
    }
    // A 32-bit source widens by a 32-bit move into a register, which zero-extends it, or from a slot, whose spill
    // wrote 4 bytes (`IselEncMove`). Into a slot the register is stored whole: its upper half is zero, so a widened
    // value's slot holds the whole word.
    _ = try st.Emit(if wide || d.loc.kind == helios_ir.LocKind.Slot { MopX64.Mov64 } else { MopX64.Mov32 }, 0, false)
    try st.Def(d)
    try st.Use(x)
}

// A one-input row `op def, use` (a conversion, `neg`, `not`, `sqrtsd`), the input in a register or a slot; with
// `checked`, the overflow exit follows (an `ExitIf` on OF).
IselUnary(st: mut IselSel, op: MopX64, checked: bool): layout.CompileError!void {
    d := st.Out()
    var x := st.In(0)
    if x.loc.kind == helios_ir.LocKind.Const || (x.loc.kind == helios_ir.LocKind.Slot && IselIsXmmRow(op)) {
        x = try st.Reg(x, IselIsXmm(st.sf.VregAt(x.v).rep))
    }
    target := if checked { try st.CheckedTarget(d) } else { d }
    _ = try st.Emit(op, 0, false)
    try st.Def(target)
    try st.Use(x)
    if checked {
        try st.OverflowExit(d, target)
    }
}

// Where a checked operation writes its result: the def's register, or the scratch when the def's register holds a
// value its exit reads (the exit runs after the result is written, so it must not have been overwritten).
IselSel.CheckedTarget(mut self, d: IselV): layout.CompileError!IselV {
    ops := self.lf.Operands(self.cur)
    for k in self.FirstStateOperand()..ops.Len() {
        if self.la.OperandLoc(self.lf, self.cur, k).Same(d.loc) {
            return try self.Temp(false, helios_ir.Rep.Int32)
        }
    }
    return d
}

// The overflow exit of a checked operation, then the copy from the scratch when the result was computed there.
IselSel.OverflowExit(mut self, d: IselV, target: IselV): layout.CompileError!void {
    _ = try self.Emit(MopX64.ExitIf, u64(u8(masm_x64.Cond.O)), true)
    try self.FrameUses()
    if target.v != d.v {
        _ = try self.Emit(MopX64.Mov32, 0, false)
        try self.Def(d)
        try self.Use(target)
    }
}

// A binary integer op: the immediate row when input 1 (or, for a commuting op, input 0) is a constant that fits;
// `lea` for an add or subtract whose def is in neither input's register; else the two-address row (isel_enc.mk).
IselBinary(st: mut IselSel, rr: MopX64, ri: ?MopX64, checked: bool): layout.CompileError!void {
    wide := rr == MopX64.Add64 || rr == MopX64.Sub64 || rr == MopX64.Imul64 || rr == MopX64.And64 || rr == MopX64.Or64 || rr == MopX64.Xor64
    sub := rr == MopX64.Sub32 || rr == MopX64.Sub64
    add := rr == MopX64.Add32 || rr == MopX64.Add64
    var a := st.In(0)
    var b := st.In(1)
    if !sub && st.Imm(a, wide).IsSome() && st.Imm(b, wide).IsNone() {
        t := a
        a = b
        b = t
    }
    d := st.Out()
    if rio := ri {
        if imm := st.Imm(b, wide) {
            if !checked && (add || (sub && imm != -0x8000_0000)) && a.loc.kind == helios_ir.LocKind.Gpr && !a.loc.Same(d.loc) {
                disp := if sub { -imm } else { imm }
                _ = try st.Emit(if wide { MopX64.Lea64 } else { MopX64.Lea32 }, MopDisp(disp, 0), false)
                try st.Def(d)
                try st.Use(a)
                return
            }
            try IselBinaryImm(st, rio, a, u64(Trunc[u32](i64(imm))), checked)
            return
        }
    }
    if !checked && add && a.loc.kind == helios_ir.LocKind.Gpr && b.loc.kind == helios_ir.LocKind.Gpr && !a.loc.Same(d.loc) && !b.loc.Same(d.loc) {
        _ = try st.Emit(if wide { MopX64.Lea64 } else { MopX64.Lea32 }, MopDisp(IselNoDisp, 0), false)
        try st.Def(d)
        try st.Use(a)
        try st.Use(b)
        return
    }
    if !a.loc.IsReg() && a.loc.kind != helios_ir.LocKind.Slot {
        a = try st.Reg(a, false)
    }
    if !b.loc.IsReg() && b.loc.kind != helios_ir.LocKind.Slot {
        b = try st.Reg(b, false)
    }
    target := if checked { try st.CheckedTarget(d) } else { d }
    _ = try st.Emit(rr, 0, false)
    try st.Def(target)
    try st.Use(a)
    try st.Use(b)
    if checked {
        try st.OverflowExit(d, target)
    }
}

// `def = x op imm` by immediate row `op` (the input moved into the def by the encoder).
IselBinaryImm(st: mut IselSel, op: MopX64, x: IselV, imm: u64, checked: bool): layout.CompileError!void {
    d := st.Out()
    var a := x
    if a.loc.kind == helios_ir.LocKind.Const {
        a = try st.Reg(a, false)
    }
    target := if checked { try st.CheckedTarget(d) } else { d }
    _ = try st.Emit(op, imm, false)
    try st.Def(target)
    try st.Use(a)
    if checked {
        try st.OverflowExit(d, target)
    }
}

// A shift: by a constant, the immediate row; else BMI2's three-operand row when the set has it, or the row by `cl`
// (the lifted form fixed the count in rcx).
IselShift(st: mut IselSel, by_cl: MopX64, by_imm: MopX64, bmi: MopX64, wide: bool): layout.CompileError!void {
    b := st.In(1)
    if bits := st.Bits(b) {
        try IselBinaryImm(st, by_imm, st.In(0), bits & (if wide { u64(63) } else { 31 }), false)
        return
    }
    d := st.Out()
    var a := st.In(0)
    if a.loc.kind == helios_ir.LocKind.Const {
        a = try st.Reg(a, false)
    }
    if st.set.Has(cpu.Feature.Bmi2) && b.loc.kind == helios_ir.LocKind.Gpr {
        _ = try st.Emit(bmi, 0, false)
    } else {
        if !b.loc.Same(helios_ir.Location.InGpr(helios_ir.Gpr.Rcx)) {
            // OCT: MachLift fixes a variable count in rcx; an allocation that broke it is refused.
            fail IselBad()
        }
        _ = try st.Emit(by_cl, 0, false)
    }
    try st.Def(d)
    try st.Use(a)
    try st.Use(b)
}

// Signed min or max: `cmp a, b; cmovcc` (def = a when a cc b, else b).
IselMinMax(st: mut IselSel, cc: masm_x64.Cond): layout.CompileError!void {
    d := st.Out()
    a := try st.Reg(st.In(0), false)
    b := st.In(1)
    bb := if b.loc.IsReg() || b.loc.kind == helios_ir.LocKind.Slot { b } else { try st.Reg(b, false) }
    _ = try st.Emit(MopX64.Cmp32, 0, false)
    try st.Use(a)
    try st.Use(bb)
    _ = try st.Emit(MopX64.Cmov32, u64(u8(cc)), false)
    try st.Def(d)
    try st.Use(bb)
    try st.Use(a)
}

// `Select(c, b, d)`: b when c is 1, else d: `test c, c; cmovne` on GPR, or `SelectMacro` for XMM/dual-const/spills.
IselSelectOp(st: mut IselSel): layout.CompileError!void {
    rep := st.g.RepOf(st.node)
    c0 := st.In(0)
    x0 := st.In(1)
    y0 := st.In(2)
    need_c_tmp := !c0.loc.IsReg()
    need_x_tmp := x0.loc.kind == helios_ir.LocKind.Const
    need_y_tmp := y0.loc.kind == helios_ir.LocKind.Const
    tmp_count := (if need_c_tmp { 1 } else { 0 }) + (if need_x_tmp { 1 } else { 0 }) + (if need_y_tmp { 1 } else { 0 })
    if IselIsXmm(rep) || tmp_count > 1 || (x0.loc.kind == helios_ir.LocKind.Slot && y0.loc.kind == helios_ir.LocKind.Slot) {
        try IselMacro(st, MopX64.SelectMacro, u64(u8(rep)))
        return
    }
    wide := IselWide(rep)
    d := st.Out()
    c := try st.Reg(c0, false)
    x := if need_x_tmp { try st.Reg(x0, false) } else { x0 }
    y := if need_y_tmp { try st.Reg(y0, false) } else { y0 }
    _ = try st.Emit(MopX64.Test32, 0, false)
    try st.Use(c)
    try st.Use(c)
    _ = try st.Emit(if wide { MopX64.Cmov64 } else { MopX64.Cmov32 }, u64(u8(masm_x64.Cond.Ne)), false)
    try st.Def(d)
    try st.Use(y)
    try st.Use(x)
}

// ---- Compares ----

// The condition that holds for `b cc a` when `cc` holds for `a cc b`.
IselSwapCc(cc: masm_x64.Cond): masm_x64.Cond {
    return match cc {
        .L { masm_x64.Cond.G }
        .G { masm_x64.Cond.L }
        .Le { masm_x64.Cond.Ge }
        .Ge { masm_x64.Cond.Le }
        .B { masm_x64.Cond.A }
        .A { masm_x64.Cond.B }
        .Be { masm_x64.Cond.Ae }
        .Ae { masm_x64.Cond.Be }
        _ { cc }
    }
}

// True when the current compare's def is used only by the branch or guard right after it in its block.
IselSel.FusesNext(&self, v: helios_ir.Vreg): bool {
    nx := self.cur + 1
    if self.m.uses[int(v)] != 1 || int(nx) >= self.lf.InstCount() {
        return false
    }
    n := self.lf.InstAt(nx).node
    if n == helios_ir.NoNode || int(n) >= self.g.NodeCount() || self.g.NodeAt(n).block != self.g.NodeAt(self.node).block {
        return false
    }
    op := self.g.Op(n)
    ops := self.lf.Operands(nx)
    return (op == helios_ir.Op.Branch || op == helios_ir.Op.Guard) && ops.Len() > 0 && ops[0].vreg == v
}

// The compare's result: fused into the next branch or guard (its def dropped), or `setcc` into its register.
IselSel.CompareResult(mut self, cc: masm_x64.Cond): layout.CompileError!void {
    d := self.Out()
    if self.FusesNext(d.v) {
        self.fused = true
        self.fused_v = d.v
        self.fused_cc = u8(cc)
        self.m.dropped[int(d.v)] = true
        return
    }
    _ = try self.Emit(MopX64.Setcc, u64(u8(cc)), false)
    try self.Def(d)
}

// An integer compare of the given width under condition `cc` (for input 0 against input 1).
IselCompare(st: mut IselSel, wide: bool, cc: masm_x64.Cond): layout.CompileError!void {
    a := st.In(0)
    b := st.In(1)
    if st.folded != helios_ir.NoVreg && (st.folded == a.v || st.folded == b.v) && a.v != b.v {
        // The folded load: `cmp other, [mem]`, swapped when the load was the left input.
        other := if st.folded == a.v { b } else { a }
        c := if st.folded == a.v { IselSwapCc(cc) } else { cc }
        o := try st.Reg(other, false)
        base := st.folded_base
        st.folded = helios_ir.NoVreg
        _ = try st.Emit(if wide { MopX64.Cmp64M } else { MopX64.Cmp32M }, st.folded_disp, false)
        try st.Use(o)
        try st.Use(base)
        try st.CompareResult(c)
        return
    }
    c := try IselEmitCmp(st, a, b, wide, cc)
    try st.CompareResult(c)
}

// Emits `cmp a, b` of the given width (an immediate row for a constant, swapping the inputs and the condition for a
// constant on the left; one memory operand at most) and returns the condition that holds when `a cc b` does.
IselEmitCmp(st: mut IselSel, a: IselV, b: IselV, wide: bool, cc: masm_x64.Cond): layout.CompileError!masm_x64.Cond {
    if imm := st.Imm(b, wide) {
        x := if a.loc.kind == helios_ir.LocKind.Const { try st.Reg(a, false) } else { a }
        try IselEmitCmpImm(st, x, imm, wide)
        return cc
    }
    if imm := st.Imm(a, wide) {
        y := if b.loc.kind == helios_ir.LocKind.Const { try st.Reg(b, false) } else { b }
        try IselEmitCmpImm(st, y, imm, wide)
        return IselSwapCc(cc)
    }
    x := if a.loc.IsReg() || (a.loc.kind == helios_ir.LocKind.Slot && b.loc.IsReg()) { a } else { try st.Reg(a, false) }
    y := if b.loc.IsReg() || (b.loc.kind == helios_ir.LocKind.Slot && x.loc.IsReg()) { b } else { try st.Reg(b, false) }
    _ = try st.Emit(if wide { MopX64.Cmp64 } else { MopX64.Cmp32 }, 0, false)
    try st.Use(x)
    try st.Use(y)
    return cc
}

// `cmp x, imm`; against 0 with `x` in a register, `test x, x`, which sets the same flags (ZF and SF of x, OF and CF
// clear) one byte shorter.
IselEmitCmpImm(st: mut IselSel, x: IselV, imm: i32, wide: bool): layout.CompileError!void {
    if imm == 0 && x.loc.IsReg() {
        _ = try st.Emit(if wide { MopX64.Test64 } else { MopX64.Test32 }, 0, false)
        try st.Use(x)
        try st.Use(x)
        return
    }
    _ = try st.Emit(if wide { MopX64.Cmp64I } else { MopX64.Cmp32I }, u64(Trunc[u32](i64(imm))), false)
    try st.Use(x)
}

// A double compare: `ucomisd b, a` and A (for <) or AE (for <=), which are false when either is NaN (CF set).
IselFloatCompare(st: mut IselSel, cc: masm_x64.Cond): layout.CompileError!void {
    a0 := st.In(0)
    b0 := st.In(1)
    if !a0.loc.IsReg() && !b0.loc.IsReg() {
        try IselMacro(st, MopX64.FloatMacro, u64(u16(st.g.Op(st.node))))
        return
    }
    a := try st.Reg(a0, true)
    bb := try st.Reg(b0, true)
    _ = try st.Emit(MopX64.Ucomisd, 0, false)
    try st.Use(bb)
    try st.Use(a)
    try st.CompareResult(cc)
}

// ---- Floating point ----

// A binary double row (two-address or VEX, isel_enc_vec.mk): both inputs in XMM registers or the right in a slot.
IselFloat(st: mut IselSel, op: MopX64): layout.CompileError!void {
    a0 := st.In(0)
    b0 := st.In(1)
    if !a0.loc.IsReg() && b0.loc.kind == helios_ir.LocKind.Const {
        try IselMacro(st, MopX64.FloatMacro, u64(u16(st.g.Op(st.node))))
        return
    }
    d := st.Out()
    a := try st.Reg(a0, true)
    bb := if b0.loc.IsReg() || b0.loc.kind == helios_ir.LocKind.Slot { b0 } else { try st.Reg(b0, true) }
    _ = try st.Emit(op, 0, false)
    try st.Def(d)
    try st.Use(a)
    try st.Use(bb)
}

// `def = a op mask` for the sign-bit ops: the mask through `r11` into `xmm15`.
IselSignMask(st: mut IselSel, op: MopX64, mask: u64): layout.CompileError!void {
    d := st.Out()
    a := st.In(0)
    if !a.loc.IsReg() {
        fail IselUnsupported()
    }
    g := try st.Temp(false, helios_ir.Rep.Word64)
    _ = try st.Emit(MopX64.Mov64I, mask, false)
    try st.Def(g)
    x := try st.Temp(true, helios_ir.Rep.Float64)
    _ = try st.Emit(MopX64.MovqToXmm, 0, false)
    try st.Def(x)
    try st.Use(g)
    _ = try st.Emit(op, 0, false)
    try st.Def(d)
    try st.Use(a)
    try st.Use(x)
}

// `roundsd def, a, mode` (round-to-nearest/floor/ceil/trunc mode immediate).
IselRound(st: mut IselSel, mode: u64): layout.CompileError!void {
    d := st.Out()
    a := try st.Reg(st.In(0), true)
    _ = try st.Emit(MopX64.Roundsd, mode, false)
    try st.Def(d)
    try st.Use(a)
}
