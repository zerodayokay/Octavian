// Why: deoptimization exit recipes must reference only valid slots, non-scalar-vector registers, and tables.
//
// What: J27Row, J27Finding, ExitJ27OperandFits, ExitRawConstant, ExitArgcFits, ExitJ27VecRegs,
// CheckJ27, and VerifyJ27.
//
// How: checks every exit recipe and Remat field against frame spill slots, non-pinned registers,
// non-vector XMM registers, and constant/Remat table bounds in a single pass.

import helios_ir
import layout

/// What a J27 finding is about.
export enum J27Row: u8 {
    /// A `Slot*` recipe names neither the closure's slot nor a spill slot of the frame.
    Slot
    /// A `Reg*` recipe names a pinned, scratch or out-of-range register.
    Gpr
    /// An `Xmm` recipe names the scratch register or an out-of-range register.
    Xmm
    /// An `Xmm` recipe reads a register that holds a `Vec` value at the exit.
    Vector
    /// A `Const` recipe names no entry of the constant table.
    Const
    /// A `Remat` recipe names no object of the `Remat` table.
    Remat
}

/// One J27 finding: the row, the exiting instruction (`helios_ir.NoMachIndex` for a `Remat` field) and the recipe's
/// index in the allocation result's list of that exit (or of that object's fields).
export struct J27Finding {
    export row: J27Row
    export inst: u32
    export recipe: u32
}

// The row a recipe fails on its own, or none.
ExitJ27Recipe(f: &helios_ir.MachFunc, alloc: &helios_ir.MachAlloc, r: helios_ir.Recipe): ?J27Row {
    return match r.tag {
        .Slot | .SlotI32 | .SlotU32 | .SlotF64 | .SlotBit | .SlotIdx { if ExitJ27InFrame(alloc, r.at) { none } else { some(J27Row.Slot) } }
        .Reg | .RegI32 | .RegU32 | .RegBit | .RegIdx { ExitJ27Gpr(r.reg) }
        .Xmm { if r.reg < helios_ir.XmmScratch { none } else { some(J27Row.Xmm) } }
        .Const { if r.at >= 0 && int(r.at) < f.ConstCount() { none } else { some(J27Row.Const) } }
        .Remat { if r.at >= 0 && int(r.at) < alloc.RematCount() { none } else { some(J27Row.Remat) } }
        _ { none }
    }
}

// True when slot `at` (8-byte units from `rbp`) is the closure's slot or one of the frame's spill slots.
ExitJ27InFrame(alloc: &helios_ir.MachAlloc, at: i32): bool {
    return at == helios_ir.SlotClosure || AllocIsSpill(alloc, at)
}

// The physical r11 save word includes the snippet's descriptor index.
ExitJ27Gpr(reg: u8): ?J27Row {
    if reg >= 16 || reg == u8(helios_ir.Gpr.R11) || helios_ir.PinnedRegs().HasGpr(Cast[helios_ir.Gpr](reg)) {
        return some(J27Row.Gpr)
    }
    return none
}

/// True when a recipe names a permissible operand of this finished allocation (J27).
export ExitJ27OperandFits(f: &helios_ir.MachFunc, alloc: &helios_ir.MachAlloc, r: helios_ir.Recipe): bool {
    return ExitJ27Recipe(f, alloc, r).IsNone()
}

/// Whether a constant recipe names a raw machine word in the compile's table.
export ExitRawConstant(f: &helios_ir.MachFunc, r: helios_ir.Recipe): bool {
    return r.tag == helios_ir.RecipeTag.Const && r.at >= 0 && int(r.at) < f.ConstCount() && f.ConstAt(Trunc[u32](r.at)).rep == helios_ir.Rep.Word64
}

/// The raw argc header may keep the default entry's caller-written count or use an exact constant.
export ExitArgcFits(g: &helios_ir.Graph, f: &helios_ir.MachFunc, fs: helios_ir.FrameStateId, r: helios_ir.Recipe): bool {
    n := g.FrameStateValue(fs, helios_ir.FsArgc)
    if n == helios_ir.NoNode || g.RepOf(n) != helios_ir.Rep.Word64 {
        return false
    }
    op := g.Op(n)
    bits := g.NodeAt(n).imm
    if r.tag == helios_ir.RecipeTag.Keep {
        return g.FrameStateAt(fs).parent == helios_ir.NoFrameState && op == helios_ir.Op.Param && bits == helios_ir.ParamArgc
    }
    // Match the argument-count bound of oct_exec.runtime.MaxArgs (invoke.mk).
    return op == helios_ir.Op.ConstWord64 && bits <= 0x0FFF_FFFF && ExitRawConstant(f, r) && f.ConstAt(Trunc[u32](r.at)).bits == bits
}

/// The XMM registers (bit x for `xmm<x>`) that hold a `Vec` operand of exit instruction `i`. O(operands).
export ExitJ27VecRegs(f: &helios_ir.MachFunc, alloc: &helios_ir.MachAlloc, i: u32): u32 {
    var regs: u32 = 0
    for k, o in f.Operands(i) {
        loc := alloc.OperandLoc(f, i, k)
        if loc.kind == helios_ir.LocKind.Xmm && f.VregAt(o.vreg).rep == helios_ir.Rep.Vec {
            regs |= u32(1) << u32(loc.reg & 15)
        }
    }
    return regs
}

/// J27's first finding over `alloc` (an allocation of `f`), or none.
export CheckJ27(f: &helios_ir.MachFunc, alloc: &helios_ir.MachAlloc): ?J27Finding {
    for xi in 0..alloc.ExitCount() {
        x := alloc.ExitAt(xi)
        vec := ExitJ27VecRegs(f, alloc, x.inst)
        for k, r in alloc.ExitRecipes(x) {
            if row := ExitJ27Recipe(f, alloc, r) {
                return some(J27Finding(row: row, inst: x.inst, recipe: Trunc[u32](k)))
            }
            if r.tag == helios_ir.RecipeTag.Xmm && (vec & (u32(1) << u32(r.reg))) != 0 {
                return some(J27Finding(row: J27Row.Vector, inst: x.inst, recipe: Trunc[u32](k)))
            }
        }
    }
    for id in 0..alloc.RematCount() {
        for k, r in alloc.RematFields(alloc.RematAt(Trunc[u32](id))) {
            if row := ExitJ27Recipe(f, alloc, r) {
                return some(J27Finding(row: row, inst: helios_ir.NoMachIndex, recipe: Trunc[u32](k)))
            }
        }
    }
    return none
}

/// Runs J27's row and fails with `CompileError.Verify` at a finding (the release subset runs it once per compile,
/// with `VerifyAlloc`).
export VerifyJ27(f: &helios_ir.MachFunc, alloc: &helios_ir.MachAlloc): layout.CompileError!void {
    if CheckJ27(f, alloc).IsSome() {
        fail layout.CompileError.Verify()
    }
}
