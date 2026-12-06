// Why: provides a single straight-line x86-64 encoder for both Helios O1 and O2,
// translating non-macro MopX64 instructions and parallel-move resolver moves to bytes.
// What: IselEncode(e, f, i) and IselEncMove(e, f, m).
// How: maps fixed operand locations to registers or [rbp + 8*slot] memory operands,
// handles two-address def/use collisions cleanly via scratch r11/xmm15 (or 3-operand VEX
// on v3), and delegates XMM/vector rows to isel_enc_vec.mk.

import helios_ir
import layout
import oct_platform.cpu
import masm_x64

// The displacement-free form `[r14 + idx*8]` of a cage decode (no structure offset).
const IselNoDisp: i32 = 0

// The scratch general register.
const IselScratch: masm_x64.Gpr = masm_x64.Gpr.R11

// The error a malformed selected instruction becomes: an internal selector bug, never a panic.
IselBad(): layout.CompileError {
    return layout.CompileError.Internal()
}

/// Encodes straight-line instruction `i` of the selected form `f` into `e`. Fails when the opcode is a branch, a call
/// or a macro, or when an operand is not where its row needs it; a form the encoder refuses leaves its
/// sticky fault in `e` (`masm_x64.Fault`), which the emitter's `Finish` reports.
export IselEncode(e: mut masm_x64.Enc, f: &helios_ir.MachFunc, i: u32): layout.CompileError!void {
    if int(i) >= f.InstCount() {
        fail IselBad()
    }
    ins := f.InstAt(i)
    info := MopInfoOfTag(ins.op) else { fail IselBad() }
    if info.terminator || info.call || info.macro {
        fail IselBad()
    }
    ops := f.Operands(i)
    for o in ops {
        if IselBadLocation(o.loc) {
            fail IselBad()
        }
    }
    if IselIsXmmRow(info.op) {
        try IselEncXmm(e, info.op, ops, ins.imm)
    } else {
        try IselEncInt(e, info.op, ops, ins.imm)
    }
}

// ---- Operands ----

// True for a location in a register generated code pins (`rsp`, `rbp`, `r14` cage base, `r15` cx): no
// operand or move may name one, so a bad allocation can never overwrite the cage base or index with it (a cage
// escape); it fails the compile instead.
IselBadLocation(l: helios_ir.Location): bool {
    return match l.kind {
        .Gpr { l.reg >= 16 || helios_ir.PinnedRegs().HasGpr(l.Gpr()) }
        .Xmm { l.reg >= 16 }
        .Slot {
            bytes := i64(l.at) * i64(layout.FrameWordBytes)
            bytes < -0x8000_0000 || bytes > 0x7FFF_FFFF
        }
        _ { false }
    }
}

// The general register of `l`, which must be one.
IselG(l: helios_ir.Location): layout.CompileError!masm_x64.Gpr {
    if l.kind != helios_ir.LocKind.Gpr {
        fail IselBad()
    }
    return Cast[masm_x64.Gpr](l.reg & 15)
}

// The memory form of spill slot `l`: `[rbp + 8 * slot]`.
IselSlotMem(l: helios_ir.Location): masm_x64.Mem {
    return masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, l.at *% Trunc[i32](layout.FrameWordBytes))
}

// The operand count a row's fixed layout needs, checked.
IselArity(ops: []helios_ir.MachOperand, n: int): layout.CompileError!void {
    if ops.Len() != n {
        fail IselBad()
    }
}

// The width of a row's 64-bit or 32-bit form.
IselW(wide: bool): masm_x64.Width {
    return if wide { masm_x64.Width.W64 } else { masm_x64.Width.W32 }
}

// The address of a `DA`/`UA`/`Var` row: base operand `at`, an index operand after it when the instruction has one
// more operand, and the `MopDisp` immediate.
IselAddr(ops: []helios_ir.MachOperand, at: int, imm: u64): layout.CompileError!masm_x64.Mem {
    if ops.Len() < at + 1 || ops.Len() > at + 2 {
        fail IselBad()
    }
    base := try IselG(ops[at].loc)
    disp := MopDispOffset(imm)
    if ops.Len() == at + 2 {
        idx := try IselG(ops[at + 1].loc)
        return masm_x64.Mem.Indexed(base, idx, Cast[masm_x64.Scale](MopDispScale(imm)), disp)
    }
    return masm_x64.Mem.Plus(base, disp)
}

// The cage operand `[r14 + idx*8 + disp]`.
IselCageMem(idx: helios_ir.Location, disp: u64): layout.CompileError!masm_x64.Mem {
    r := try IselG(idx)
    return masm_x64.Mem.Indexed(masm_x64.Gpr.R14, r, masm_x64.Scale.S8, Trunc[i32](disp))
}

// ---- Shared shapes ----

// `mov dst, src` at width w from a register or a slot; nothing for a 64-bit copy onto itself (a 32-bit one is kept:
// zero-extending into bits 63..32).
IselMovIn(e: mut masm_x64.Enc, w: masm_x64.Width, dst: masm_x64.Gpr, src: helios_ir.Location): layout.CompileError!void {
    if src.kind == helios_ir.LocKind.Slot {
        e.MovRM(w, dst, IselSlotMem(src))
        return
    }
    s := try IselG(src)
    if s != dst || w != masm_x64.Width.W64 {
        e.MovRR(w, dst, s)
    }
}

// The binary integer operations of the two-address rows: an ALU operation or `imul`.
enum IselBin: u8 {
    Add
    Sub
    And
    Or
    Xor
    Imul
}

// True when the operation commutes.
IselBin.Commutes(self): bool {
    return self != IselBin.Sub
}

// `op dst, src` from a register or a slot.
IselBinIn(e: mut masm_x64.Enc, op: IselBin, w: masm_x64.Width, dst: masm_x64.Gpr, src: helios_ir.Location): layout.CompileError!void {
    if op == IselBin.Imul {
        if src.kind == helios_ir.LocKind.Slot {
            e.ImulRM(w, dst, IselSlotMem(src))
        } else {
            e.ImulRR(w, dst, try IselG(src))
        }
        return
    }
    alu := match op {
        .Add { masm_x64.AluOp.Add }
        .Sub { masm_x64.AluOp.Sub }
        .And { masm_x64.AluOp.And }
        .Or { masm_x64.AluOp.Or }
        _ { masm_x64.AluOp.Xor }
    }
    if src.kind == helios_ir.LocKind.Slot {
        e.AluRM(alu, w, dst, IselSlotMem(src))
    } else {
        e.AluRR(alu, w, dst, try IselG(src))
    }
}

// `def = a op b` for a two-address row (the file comment's three cases).
IselTwoAddr(e: mut masm_x64.Enc, op: IselBin, w: masm_x64.Width, ops: []helios_ir.MachOperand): layout.CompileError!void {
    try IselArity(ops, 3)
    d := ops[0].loc
    a := ops[1].loc
    b := ops[2].loc
    dst := try IselG(d)
    if a.Same(d) {
        try IselBinIn(e, op, w, dst, b)
    } else if b.Same(d) {
        if op.Commutes() {
            try IselBinIn(e, op, w, dst, a)
        } else {
            try IselMovIn(e, w, IselScratch, a)
            try IselBinIn(e, op, w, IselScratch, b)
            e.MovRR(w, dst, IselScratch)
        }
    } else {
        try IselMovIn(e, w, dst, a)
        try IselBinIn(e, op, w, dst, b)
    }
}

// The def's register after `mov def, use` for a one-source two-address row (`neg`, `not`, `bswap`, the immediate
// rows): the def, holding the use.
IselOneAddr(e: mut masm_x64.Enc, w: masm_x64.Width, ops: []helios_ir.MachOperand): layout.CompileError!masm_x64.Gpr {
    try IselArity(ops, 2)
    dst := try IselG(ops[0].loc)
    if !ops[1].loc.Same(ops[0].loc) {
        try IselMovIn(e, w, dst, ops[1].loc)
    }
    return dst
}

// ---- Integer rows ----

// Encodes one general-register row.
IselEncInt(e: mut masm_x64.Enc, op: MopX64, ops: []helios_ir.MachOperand, imm: u64): layout.CompileError!void {
    match op {
        .Mov32 | .Mov64 {
            try IselArity(ops, 2)
            w := IselW(op == MopX64.Mov64)
            if ops[0].loc.kind == helios_ir.LocKind.Slot {
                e.MovMR(w, IselSlotMem(ops[0].loc), try IselG(ops[1].loc))
            } else {
                try IselMovIn(e, w, try IselG(ops[0].loc), ops[1].loc)
            }
        }
        .Mov32I {
            try IselArity(ops, 1)
            e.MovRI(masm_x64.Width.W32, try IselG(ops[0].loc), Trunc[i32](imm))
        }
        .Mov64I {
            try IselArity(ops, 1)
            e.MovImm64(try IselG(ops[0].loc), Trunc[i64](imm))
        }
        .Movzx8 | .Movzx16 | .Movsx8 | .Movsx16 | .Movsxd {
            try IselEncExtend(e, op, ops)
        }
        .Load8Zx | .Load8Sx | .Load16Zx | .Load16Sx | .Load32 | .Load32Sx | .Load64 | .Lea32 | .Lea64 {
            m := try IselAddr(ops, 1, imm)
            try IselEncLoad(e, op, ops, m)
        }
        .Store8 | .Store16 | .Store32 | .Store64 {
            w := match op {
                .Store8 { masm_x64.Width.W8 }
                .Store16 { masm_x64.Width.W16 }
                .Store32 { masm_x64.Width.W32 }
                _ { masm_x64.Width.W64 }
            }
            m := try IselAddr(ops, 1, imm)
            e.MovMR(w, m, try IselG(ops[0].loc))
        }
        .LoadCage32 | .LoadCage64 {
            try IselArity(ops, 2)
            e.MovRM(IselW(op == MopX64.LoadCage64), try IselG(ops[0].loc), try IselCageMem(ops[1].loc, imm))
        }
        .StoreCage32 | .StoreCage64 {
            try IselArity(ops, 2)
            e.MovMR(IselW(op == MopX64.StoreCage64), try IselCageMem(ops[1].loc, imm), try IselG(ops[0].loc))
        }
        .DecodeCage {
            try IselArity(ops, 2)
            idx := try IselG(ops[1].loc)
            e.Lea(masm_x64.Width.W64, try IselG(ops[0].loc), masm_x64.Mem.Indexed(masm_x64.Gpr.R14, idx, masm_x64.Scale.S8, IselNoDisp))
        }
        .LoadCx64 | .LoadCx32 {
            try IselArity(ops, 1)
            e.MovRM(IselW(op == MopX64.LoadCx64), try IselG(ops[0].loc), masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](imm)))
        }
        .StoreCx64 {
            try IselArity(ops, 1)
            e.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](imm)), try IselG(ops[0].loc))
        }
        _ {
            try IselEncArith(e, op, ops, imm)
        }
    }
}

// The extension rows (`movzx`, `movsx`, `movsxd`) from a register or a slot.
IselEncExtend(e: mut masm_x64.Enc, op: MopX64, ops: []helios_ir.MachOperand): layout.CompileError!void {
    try IselArity(ops, 2)
    dst := try IselG(ops[0].loc)
    src := ops[1].loc
    if op == MopX64.Movsxd {
        if src.kind == helios_ir.LocKind.Slot {
            e.MovsxdRM(dst, IselSlotMem(src))
        } else {
            e.MovsxdRR(dst, try IselG(src))
        }
        return
    }
    sw := if op == MopX64.Movzx8 || op == MopX64.Movsx8 { masm_x64.Width.W8 } else { masm_x64.Width.W16 }
    zero := op == MopX64.Movzx8 || op == MopX64.Movzx16
    if src.kind == helios_ir.LocKind.Slot {
        if zero {
            e.MovzxRM(masm_x64.Width.W32, dst, sw, IselSlotMem(src))
        } else {
            e.MovsxRM(masm_x64.Width.W32, dst, sw, IselSlotMem(src))
        }
    } else if zero {
        e.MovzxRR(masm_x64.Width.W32, dst, sw, try IselG(src))
    } else {
        e.MovsxRR(masm_x64.Width.W32, dst, sw, try IselG(src))
    }
}

// The load and `lea` rows: the def, then the address.
IselEncLoad(e: mut masm_x64.Enc, op: MopX64, ops: []helios_ir.MachOperand, m: masm_x64.Mem): layout.CompileError!void {
    dst := try IselG(ops[0].loc)
    match op {
        .Load8Zx { e.MovzxRM(masm_x64.Width.W32, dst, masm_x64.Width.W8, m) }
        .Load8Sx { e.MovsxRM(masm_x64.Width.W32, dst, masm_x64.Width.W8, m) }
        .Load16Zx { e.MovzxRM(masm_x64.Width.W32, dst, masm_x64.Width.W16, m) }
        .Load16Sx { e.MovsxRM(masm_x64.Width.W32, dst, masm_x64.Width.W16, m) }
        .Load32 { e.MovRM(masm_x64.Width.W32, dst, m) }
        .Load32Sx { e.MovsxdRM(dst, m) }
        .Load64 { e.MovRM(masm_x64.Width.W64, dst, m) }
        .Lea32 { e.Lea(masm_x64.Width.W32, dst, m) }
        _ { e.Lea(masm_x64.Width.W64, dst, m) }
    }
}

// The arithmetic, shift, bit and compare rows.
IselEncArith(e: mut masm_x64.Enc, op: MopX64, ops: []helios_ir.MachOperand, imm: u64): layout.CompileError!void {
    match op {
        .Add32 | .Add64 { try IselTwoAddr(e, IselBin.Add, IselW(op == MopX64.Add64), ops) }
        .Sub32 | .Sub64 { try IselTwoAddr(e, IselBin.Sub, IselW(op == MopX64.Sub64), ops) }
        .And32 | .And64 { try IselTwoAddr(e, IselBin.And, IselW(op == MopX64.And64), ops) }
        .Or32 | .Or64 { try IselTwoAddr(e, IselBin.Or, IselW(op == MopX64.Or64), ops) }
        .Xor32 | .Xor64 { try IselTwoAddr(e, IselBin.Xor, IselW(op == MopX64.Xor64), ops) }
        .Imul32 | .Imul64 { try IselTwoAddr(e, IselBin.Imul, IselW(op == MopX64.Imul64), ops) }
        .Add32I | .Add64I | .Sub32I | .Sub64I | .And32I | .And64I | .Or32I | .Or64I | .Xor32I | .Xor64I {
            try IselEncAluImm(e, op, ops, imm)
        }
        .Imul32I | .Imul64I {
            try IselArity(ops, 2)
            w := IselW(op == MopX64.Imul64I)
            dst := try IselG(ops[0].loc)
            if ops[1].loc.kind == helios_ir.LocKind.Slot {
                e.ImulRMI(w, dst, IselSlotMem(ops[1].loc), Trunc[i32](imm))
            } else {
                e.ImulRRI(w, dst, try IselG(ops[1].loc), Trunc[i32](imm))
            }
        }
        .Neg32 | .Neg64 | .Not32 | .Not64 {
            wide := op == MopX64.Neg64 || op == MopX64.Not64
            dst := try IselOneAddr(e, IselW(wide), ops)
            un := if op == MopX64.Neg32 || op == MopX64.Neg64 { masm_x64.UnOp.Neg } else { masm_x64.UnOp.Not }
            e.UnaryR(un, IselW(wide), dst)
        }
        .Bswap32 | .Bswap64 {
            dst := try IselOneAddr(e, IselW(op == MopX64.Bswap64), ops)
            e.Bswap(IselW(op == MopX64.Bswap64), dst)
        }
        _ {
            try IselEncShiftOrWide(e, op, ops, imm)
        }
    }
}

// An ALU row with an immediate: `def = use op imm` (sign-extended imm32).
IselEncAluImm(e: mut masm_x64.Enc, op: MopX64, ops: []helios_ir.MachOperand, imm: u64): layout.CompileError!void {
    wide := op == MopX64.Add64I || op == MopX64.Sub64I || op == MopX64.And64I || op == MopX64.Or64I || op == MopX64.Xor64I
    alu := match op {
        .Add32I | .Add64I { masm_x64.AluOp.Add }
        .Sub32I | .Sub64I { masm_x64.AluOp.Sub }
        .And32I | .And64I { masm_x64.AluOp.And }
        .Or32I | .Or64I { masm_x64.AluOp.Or }
        _ { masm_x64.AluOp.Xor }
    }
    dst := try IselOneAddr(e, IselW(wide), ops)
    e.AluRI(alu, IselW(wide), dst, Trunc[i32](imm))
}

// The shift and rotate rows, by `cl` or by an immediate.
IselEncShift(e: mut masm_x64.Enc, op: MopX64, ops: []helios_ir.MachOperand, imm: u64): layout.CompileError!void {
    sh := match op {
        .Shl32 | .Shl32I | .Shl64 | .Shl64I { masm_x64.ShiftOp.Shl }
        .Shr32 | .Shr32I | .Shr64 | .Shr64I { masm_x64.ShiftOp.Shr }
        .Sar32 | .Sar32I | .Sar64 | .Sar64I { masm_x64.ShiftOp.Sar }
        .Rol32 | .Rol32I | .Rol64 | .Rol64I { masm_x64.ShiftOp.Rol }
        _ { masm_x64.ShiftOp.Ror }
    }
    wide := match op {
        .Shl64 | .Shl64I | .Shr64 | .Shr64I | .Sar64 | .Sar64I | .Rol64 | .Rol64I | .Ror64 | .Ror64I { true }
        _ { false }
    }
    w := IselW(wide)
    by_imm := MopInfoOf(op).shape == MopShape.DU
    if by_imm {
        dst := try IselOneAddr(e, w, ops)
        e.ShiftRI(sh, w, dst, Trunc[u8](imm) & (if wide { u8(63) } else { 31 }))
        return
    }
    // def, value, count (in rcx): a def in rcx is computed in scratch, since `mov rcx, value` would
    // overwrite the count.
    try IselArity(ops, 3)
    if try IselG(ops[2].loc) != masm_x64.Gpr.Rcx {
        fail IselBad()
    }
    dst := try IselG(ops[0].loc)
    work := if dst == masm_x64.Gpr.Rcx { IselScratch } else { dst }
    if !(ops[1].loc.Same(ops[0].loc) && work == dst) {
        try IselMovIn(e, w, work, ops[1].loc)
    }
    e.ShiftRCl(sh, w, work)
    if work != dst {
        e.MovRR(w, dst, work)
    }
}

// The shifts, the BMI rows, the bit rows, the compares and the wide multiply and divide rows.
IselEncShiftOrWide(e: mut masm_x64.Enc, op: MopX64, ops: []helios_ir.MachOperand, imm: u64): layout.CompileError!void {
    match op {
        .Shl32 | .Shl32I | .Shl64 | .Shl64I | .Shr32 | .Shr32I | .Shr64 | .Shr64I | .Sar32 | .Sar32I | .Sar64 | .Sar64I |
            .Rol32 | .Rol32I | .Rol64 | .Rol64I | .Ror32 | .Ror32I | .Ror64 | .Ror64I {
            try IselEncShift(e, op, ops, imm)
        }
        .Shlx32 | .Shlx64 | .Shrx32 | .Shrx64 | .Sarx32 | .Sarx64 {
            try IselArity(ops, 3)
            sx := match op {
                .Shlx32 | .Shlx64 { masm_x64.ShiftX.Shlx }
                .Shrx32 | .Shrx64 { masm_x64.ShiftX.Shrx }
                _ { masm_x64.ShiftX.Sarx }
            }
            w := IselW(op == MopX64.Shlx64 || op == MopX64.Shrx64 || op == MopX64.Sarx64)
            dst := try IselG(ops[0].loc)
            count := try IselG(ops[2].loc)
            if ops[1].loc.kind == helios_ir.LocKind.Slot {
                e.ShiftXRMR(sx, w, dst, IselSlotMem(ops[1].loc), count)
            } else {
                e.ShiftXRRR(sx, w, dst, try IselG(ops[1].loc), count)
            }
        }
        .Andn32 | .Andn64 {
            try IselArity(ops, 3)
            w := IselW(op == MopX64.Andn64)
            dst := try IselG(ops[0].loc)
            a := try IselG(ops[1].loc)
            if ops[2].loc.kind == helios_ir.LocKind.Slot {
                e.AndnRRM(w, dst, a, IselSlotMem(ops[2].loc))
            } else {
                e.AndnRRR(w, dst, a, try IselG(ops[2].loc))
            }
        }
        .Tzcnt32 | .Tzcnt64 | .Lzcnt32 | .Lzcnt64 | .Popcnt32 | .Popcnt64 | .Bsf32 | .Bsf64 | .Bsr32 | .Bsr64 {
            try IselEncCount(e, op, ops)
        }
        _ {
            try IselEncCompare(e, op, ops, imm)
        }
    }
}

// The bit-count and bit-scan rows: `def = op use`, the use from a register or a slot.
IselEncCount(e: mut masm_x64.Enc, op: MopX64, ops: []helios_ir.MachOperand): layout.CompileError!void {
    try IselArity(ops, 2)
    wide := match op {
        .Tzcnt64 | .Lzcnt64 | .Popcnt64 | .Bsf64 | .Bsr64 { true }
        _ { false }
    }
    w := IselW(wide)
    dst := try IselG(ops[0].loc)
    src := ops[1].loc
    if op == MopX64.Bsf32 || op == MopX64.Bsf64 || op == MopX64.Bsr32 || op == MopX64.Bsr64 {
        scan := if op == MopX64.Bsf32 || op == MopX64.Bsf64 { masm_x64.ScanOp.Bsf } else { masm_x64.ScanOp.Bsr }
        if src.kind == helios_ir.LocKind.Slot {
            e.ScanRM(scan, w, dst, IselSlotMem(src))
        } else {
            e.ScanRR(scan, w, dst, try IselG(src))
        }
        return
    }
    bc := match op {
        .Tzcnt32 | .Tzcnt64 { masm_x64.BitCount.Tzcnt }
        .Lzcnt32 | .Lzcnt64 { masm_x64.BitCount.Lzcnt }
        _ { masm_x64.BitCount.Popcnt }
    }
    if src.kind == helios_ir.LocKind.Slot {
        e.BitCountRM(bc, w, dst, IselSlotMem(src))
    } else {
        e.BitCountRR(bc, w, dst, try IselG(src))
    }
}

// `cmp`/`test`/`bt` of a (register or slot) against b (register, slot or immediate): one memory operand at most.
IselEncFlags(e: mut masm_x64.Enc, is_test: bool, w: masm_x64.Width, a: helios_ir.Location, b: helios_ir.Location): layout.CompileError!void {
    if a.kind == helios_ir.LocKind.Slot {
        r := try IselG(b)
        if is_test {
            e.TestMR(w, IselSlotMem(a), r)
        } else {
            e.AluMR(masm_x64.AluOp.Cmp, w, IselSlotMem(a), r)
        }
        return
    }
    ra := try IselG(a)
    if b.kind == helios_ir.LocKind.Slot {
        if is_test {
            e.TestMR(w, IselSlotMem(b), ra)
        } else {
            e.AluRM(masm_x64.AluOp.Cmp, w, ra, IselSlotMem(b))
        }
        return
    }
    rb := try IselG(b)
    if is_test {
        e.TestRR(w, ra, rb)
    } else {
        e.AluRR(masm_x64.AluOp.Cmp, w, ra, rb)
    }
}

// The compare, test, `bt`, `cmov`, `setcc` and memory-compare rows, then the wide multiply and divide rows.
IselEncCompare(e: mut masm_x64.Enc, op: MopX64, ops: []helios_ir.MachOperand, imm: u64): layout.CompileError!void {
    match op {
        .Cmp32 | .Cmp64 | .Test32 | .Test64 {
            try IselArity(ops, 2)
            try IselEncFlags(e, op == MopX64.Test32 || op == MopX64.Test64, IselW(op == MopX64.Cmp64 || op == MopX64.Test64), ops[0].loc, ops[1].loc)
        }
        .Cmp32I | .Cmp64I | .Test32I | .Test64I {
            try IselArity(ops, 1)
            w := IselW(op == MopX64.Cmp64I || op == MopX64.Test64I)
            is_test := op == MopX64.Test32I || op == MopX64.Test64I
            a := ops[0].loc
            if a.kind == helios_ir.LocKind.Slot {
                if is_test {
                    e.TestMI(w, IselSlotMem(a), Trunc[i32](imm))
                } else {
                    e.AluMI(masm_x64.AluOp.Cmp, w, IselSlotMem(a), Trunc[i32](imm))
                }
            } else if is_test {
                e.TestRI(w, try IselG(a), Trunc[i32](imm))
            } else {
                e.AluRI(masm_x64.AluOp.Cmp, w, try IselG(a), Trunc[i32](imm))
            }
        }
        .Bt32 | .Bt64 {
            try IselArity(ops, 2)
            e.BtRR(IselW(op == MopX64.Bt64), try IselG(ops[0].loc), try IselG(ops[1].loc))
        }
        .Cmp32M | .Cmp64M {
            m := try IselAddr(ops, 1, imm)
            e.AluRM(masm_x64.AluOp.Cmp, IselW(op == MopX64.Cmp64M), try IselG(ops[0].loc), m)
        }
        .Cmov32 | .Cmov64 {
            try IselEncCmov(e, IselW(op == MopX64.Cmov64), ops, Cast[masm_x64.Cond](Trunc[u8](imm) & 15))
        }
        .Setcc {
            // `setcc r8; movzx r32, r8` (the row): the movzx writes the whole register, so no partial value is read.
            try IselArity(ops, 1)
            dst := try IselG(ops[0].loc)
            e.SetccR(Cast[masm_x64.Cond](Trunc[u8](imm) & 15), dst)
            e.MovzxRR(masm_x64.Width.W32, dst, masm_x64.Width.W8, dst)
        }
        _ {
            try IselEncWide(e, op, ops, imm)
        }
    }
}

// `def = cond ? b : a`: in a's register `cmovcc def, b`; in b's, `cmov(not cc) def, a`; else `mov def, a` first.
IselEncCmov(e: mut masm_x64.Enc, w: masm_x64.Width, ops: []helios_ir.MachOperand, cc: masm_x64.Cond): layout.CompileError!void {
    try IselArity(ops, 3)
    d := ops[0].loc
    dst := try IselG(d)
    var cond := cc
    var src := ops[2].loc
    if ops[2].loc.Same(d) {
        // The x86 condition codes come in pairs that differ in bit 0 (Intel SDM vol. 2 B.1.4.7).
        cond = Cast[masm_x64.Cond](u8(cc) ^ 1)
        src = ops[1].loc
    } else if !ops[1].loc.Same(d) {
        try IselMovIn(e, w, dst, ops[1].loc)
    }
    if src.kind == helios_ir.LocKind.Slot {
        e.CmovRM(cond, w, dst, IselSlotMem(src))
    } else {
        e.CmovRR(cond, w, dst, try IselG(src))
    }
}

// The wide multiply and divide rows, the atomic rows and the fixed rows.
IselEncWide(e: mut masm_x64.Enc, op: MopX64, ops: []helios_ir.MachOperand, imm: u64): layout.CompileError!void {
    match op {
        .Mul64Wide | .Imul64Wide {
            // use rax, use src, def rdx, def rax.
            try IselArity(ops, 4)
            un := if op == MopX64.Mul64Wide { masm_x64.UnOp.Mul } else { masm_x64.UnOp.Imul }
            try IselUnarySrc(e, un, masm_x64.Width.W64, ops[1].loc)
        }
        .Cdq { e.Cdq() }
        .Cqo { e.Cqo() }
        .Idiv32 | .Div32 | .Idiv64 | .Div64 {
            // use rax, use rdx, use divisor, def rax, def rdx.
            try IselArity(ops, 5)
            un := if op == MopX64.Idiv32 || op == MopX64.Idiv64 { masm_x64.UnOp.Idiv } else { masm_x64.UnOp.Div }
            try IselUnarySrc(e, un, IselW(op == MopX64.Idiv64 || op == MopX64.Div64), ops[2].loc)
        }
        .Xchg32 | .Xchg64 | .LockXadd32 | .LockXadd64 {
            // def (the old value, in the value's register), use value, base[, index].
            wide := op == MopX64.Xchg64 || op == MopX64.LockXadd64
            m := try IselAddr(ops, 2, imm)
            dst := try IselG(ops[0].loc)
            if !ops[1].loc.Same(ops[0].loc) {
                // The prep copy must not overwrite the address before the atomic instruction reads it.
                if ops[2].loc.Same(ops[0].loc) || (ops.Len() == 4 && ops[3].loc.Same(ops[0].loc)) {
                    fail IselBad()
                }
                try IselMovIn(e, IselW(wide), dst, ops[1].loc)
            }
            if op == MopX64.Xchg32 || op == MopX64.Xchg64 {
                e.XchgMR(IselW(wide), m, dst)
            } else {
                e.Lock()
                e.XaddMR(IselW(wide), m, dst)
            }
        }
        .LockCmpxchg32 | .LockCmpxchg64 {
            // def rax, use rax, use new value, base[, index].
            m := try IselAddr(ops, 3, imm)
            if (try IselG(ops[0].loc)) != masm_x64.Gpr.Rax || (try IselG(ops[1].loc)) != masm_x64.Gpr.Rax {
                fail IselBad()
            }
            e.Lock()
            e.CmpxchgMR(IselW(op == MopX64.LockCmpxchg64), m, try IselG(ops[2].loc))
        }
        .Mfence { e.Mfence() }
        .Lfence { e.Lfence() }
        .Pause { e.Pause() }
        .Int3 { e.Int3() }
        .Nop {}
        _ { fail IselBad() }
    }
}

// A one-operand group row (`mul`, `imul`, `div`, `idiv`) on a register or a slot.
IselUnarySrc(e: mut masm_x64.Enc, un: masm_x64.UnOp, w: masm_x64.Width, src: helios_ir.Location): layout.CompileError!void {
    if src.kind == helios_ir.LocKind.Slot {
        e.UnaryM(un, w, IselSlotMem(src))
    } else {
        e.UnaryR(un, w, try IselG(src))
    }
}

// ---- Moves ----

/// Encodes one move of an allocation result (`helios_ir.MachMove`, already sequenced) into `e`: between registers
/// and slots of either file, or a constant of `f`'s table into a register or a slot. A slot-to-slot or a constant
/// that needs a register on the way goes through the scratch `r11` (`xmm15` for an XMM value), which the sequenced
/// runs leave free at a constant or slot-to-slot move. A constant load never writes the flags
/// (`mov`, not `xor`), so a move between a compare and its branch keeps them. A `Vec` move is refused (O2's).
export IselEncMove(e: mut masm_x64.Enc, f: &helios_ir.MachFunc, m: helios_ir.MachMove): layout.CompileError!void {
    if IselBadLocation(m.src) || IselBadLocation(m.dst) {
        fail IselBad()
    }
    // An XMM value, or a general one crossing between two slots through `xmm15` (the resolver's route while `r11`
    // holds a cycle's saved value, `helios.PmoveEmit`).
    if m.rep.Class() == helios_ir.RegClass.Xmm || m.src.kind == helios_ir.LocKind.Xmm || m.dst.kind == helios_ir.LocKind.Xmm {
        try IselEncMoveXmm(e, f, m)
        return
    }
    w := if m.rep == helios_ir.Rep.Int32 || m.rep == helios_ir.Rep.Uint32 || m.rep == helios_ir.Rep.Bit || m.rep == helios_ir.Rep.Index32 { masm_x64.Width.W32 } else { masm_x64.Width.W64 }
    match m.src.kind {
        .Const {
            if int(m.src.at) < 0 || int(m.src.at) >= f.ConstCount() {
                fail IselBad()
            }
            bits := f.ConstAt(Trunc[u32](i64(m.src.at))).bits
            if m.dst.kind == helios_ir.LocKind.Slot {
                v := Trunc[i64](bits)
                if w == masm_x64.Width.W32 || (v >= -0x8000_0000 && v <= 0x7FFF_FFFF) {
                    e.MovMI(w, IselSlotMem(m.dst), Trunc[i32](bits))
                } else {
                    e.MovImm64(IselScratch, v)
                    e.MovMR(w, IselSlotMem(m.dst), IselScratch)
                }
            } else if w == masm_x64.Width.W32 {
                e.MovRI(w, try IselG(m.dst), Trunc[i32](bits))
            } else {
                e.MovImm64(try IselG(m.dst), Trunc[i64](bits))
            }
        }
        .Slot {
            if m.dst.kind == helios_ir.LocKind.Slot {
                e.MovRM(w, IselScratch, IselSlotMem(m.src))
                e.MovMR(w, IselSlotMem(m.dst), IselScratch)
            } else {
                e.MovRM(w, try IselG(m.dst), IselSlotMem(m.src))
            }
        }
        .Gpr {
            if m.dst.kind == helios_ir.LocKind.Slot {
                e.MovMR(w, IselSlotMem(m.dst), try IselG(m.src))
            } else {
                try IselMovIn(e, w, try IselG(m.dst), m.src)
            }
        }
        _ { fail IselBad() }
    }
}

// True for the XMM rows: every row from `Movsd` through `Vzeroupper` in the table's order, and the general-register
// transfers among them.
IselIsXmmRow(op: MopX64): bool {
    return u16(op) >= u16(MopX64.Movsd) && u16(op) <= u16(MopX64.Vzeroupper)
}

// The scratch XMM register.
const IselScratchX: masm_x64.Xmm = masm_x64.Xmm.X15

// The encoder's feature test: a `v3` set takes the VEX forms.
IselVex(set: cpu.FeatureSet): bool {
    return set.Has(cpu.Feature.Avx)
}
