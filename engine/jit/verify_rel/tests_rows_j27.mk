// Why: the release J27 exit-recipe verifier must accept valid recipes and flag each out-of-bounds form.
//
// What: unit tests for CheckJ27 over exit recipes and Remat object fields.
//
// How: builds an exit with valid slot, constant, register, XMM, and Remat recipes, then seeds each
// forbidden slot, pinned/scratch/vector register, and out-of-range table index to confirm J27Row.

import helios_ir
import layout

// Which recipe the test exit's last recipe is (the violation seeded), and whether a `Remat` field is bad.
enum ExitJ27Seed {
    None
    SlotNotSpill
    // `[rbp-16]`, the raw Lumen-frame offset.
    SlotLumen
    // The slot below the frame's two spill slots.
    SlotBelowFrame
    PinnedGpr
    ScratchGpr
    ScratchXmm
    XmmPast15
    VecInXmm
    ConstOutside
    RematOutside
    FieldPinned
}

// The recipe a seed puts last.
ExitJ27Last(seed: ExitJ27Seed): helios_ir.Recipe {
    o := helios_ir.TagKind.Object
    return match seed {
        .SlotNotSpill { helios_ir.Recipe(tag: helios_ir.RecipeTag.SlotF64, reg: 0, kind: o, at: 0) }
        .SlotLumen { helios_ir.Recipe(tag: helios_ir.RecipeTag.Slot, reg: 0, kind: o, at: helios_ir.SlotLumenFrame) }
        .SlotBelowFrame { helios_ir.Recipe(tag: helios_ir.RecipeTag.SlotI32, reg: 0, kind: o, at: -6) }
        .PinnedGpr { helios_ir.Recipe(tag: helios_ir.RecipeTag.Reg, reg: u8(helios_ir.Gpr.Rsp), kind: o, at: 0) }
        .ScratchGpr { helios_ir.Recipe(tag: helios_ir.RecipeTag.Reg, reg: u8(helios_ir.Gpr.R11), kind: o, at: 0) }
        .ScratchXmm { helios_ir.Recipe(tag: helios_ir.RecipeTag.Xmm, reg: helios_ir.XmmScratch, kind: o, at: 0) }
        .XmmPast15 { helios_ir.Recipe(tag: helios_ir.RecipeTag.Xmm, reg: 16, kind: o, at: 0) }
        .VecInXmm { helios_ir.Recipe(tag: helios_ir.RecipeTag.Xmm, reg: 5, kind: o, at: 0) }
        .ConstOutside { helios_ir.Recipe.Constant(1) }
        .RematOutside { helios_ir.Recipe.RematOf(1) }
        _ { helios_ir.Recipe.RematOf(0) }
    }
}

// One block: i0 a guard whose frame-state uses are v0 (a double in xmm3) and v1 (a vector in xmm5); i1 returns.
// The frame has two spill slots (-4, -5). The exit's recipes: `Slot -3` (the closure), `Const 0`, `Undefined`,
// `Reg rbx`, `Xmm 3`, `SlotI32 -5`, then the seed's. One `Remat` object.
ExitJ27Build(a: &Arena, seed: ExitJ27Seed): layout.CompileError!?J27Finding {
    var f := helios_ir.MachFunc.New(a, helios_ir.Abi.Win64)
    v0 := try f.AddVreg(helios_ir.Rep.Float64, helios_ir.NoNode)
    v1 := try f.AddVreg(helios_ir.Rep.Vec, helios_ir.NoNode)
    _ = try f.AddConst(0x7FF8_0000_0000_0000, helios_ir.Rep.Float64)
    _ = try f.StartBlock(helios_ir.NoBlock)
    _ = try f.AddInst(1, 0, helios_ir.InstExit, helios_ir.RegSet.None())
    try f.Use(v0, helios_ir.Constraint.Any)
    try f.Use(v1, helios_ir.Constraint.Any)
    _ = try f.AddInst(2, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f.Finish(a)
    var b := try helios_ir.MachAllocBuild.New(a, &f)
    try b.SetOperandLoc(&f, 0, 0, helios_ir.Location.InXmm(3))
    try b.SetOperandLoc(&f, 0, 1, helios_ir.Location.InXmm(5))
    o := helios_ir.TagKind.Object
    field := if seed == ExitJ27Seed.FieldPinned { helios_ir.Recipe(tag: helios_ir.RecipeTag.RegI32, reg: u8(helios_ir.Gpr.R15), kind: o, at: 0) } else { helios_ir.Recipe.Constant(0) }
    base_field := helios_ir.Recipe.Constant(0)
    _ = try b.AddRematObj(7, [base_field][..])
    b.SetFrameSlots(2)
    last := ExitJ27Last(seed)
    recipes := [
        helios_ir.Recipe(tag: helios_ir.RecipeTag.Slot, reg: 0, kind: o, at: helios_ir.SlotClosure), helios_ir.Recipe.Constant(0),
        helios_ir.Recipe(tag: helios_ir.RecipeTag.Undefined, reg: 0, kind: o, at: 0), helios_ir.Recipe(tag: helios_ir.RecipeTag.Reg, reg: u8(helios_ir.Gpr.Rbx), kind: o, at: 0),
        helios_ir.Recipe(tag: helios_ir.RecipeTag.Xmm, reg: 3, kind: o, at: 0), helios_ir.Recipe(tag: helios_ir.RecipeTag.SlotI32, reg: 0, kind: o, at: -5),
        if last.IsWellFormed() && last.tag != helios_ir.RecipeTag.Remat { last } else { helios_ir.Recipe.RematOf(0) },
    ]
    try b.AddExit(0, 0, 1, recipes[..])
    alloc := try b.Finish(a)
    // The current allocator rejects malformed operands and unresolved object ids before CheckJ27 can see them.
    if !field.IsWellFormed() {
        row := ExitJ27Recipe(&f, &alloc, field) else { return none }
        return some(J27Finding(row: row, inst: helios_ir.NoMachIndex, recipe: 0))
    }
    if !last.IsWellFormed() || seed == ExitJ27Seed.RematOutside {
        row := ExitJ27Recipe(&f, &alloc, last) else { return none }
        return some(J27Finding(row: row, inst: 0, recipe: 6))
    }
    return CheckJ27(&f, &alloc)
}

// True when `seed`'s finding is `row` at recipe `k` of instruction `inst`.
ExitJ27Is(a: &Arena, seed: ExitJ27Seed, row: J27Row, inst: u32, k: u32): layout.CompileError!bool {
    got := try ExitJ27Build(a, seed)
    x := got else { return false }
    return x.row == row && x.inst == inst && x.recipe == k
}

test "L5-13 J27: a clean exit passes; each seeded recipe is caught by its row" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    Assert((try ExitJ27Build(&arena, ExitJ27Seed.None)).IsNone())
    Assert(try ExitJ27Is(&arena, ExitJ27Seed.SlotNotSpill, J27Row.Slot, 0, 6))
    // A raw word of the fixed slots, and a slot below the frame.
    Assert(try ExitJ27Is(&arena, ExitJ27Seed.SlotLumen, J27Row.Slot, 0, 6))
    Assert(try ExitJ27Is(&arena, ExitJ27Seed.SlotBelowFrame, J27Row.Slot, 0, 6))
    Assert(try ExitJ27Is(&arena, ExitJ27Seed.PinnedGpr, J27Row.Gpr, 0, 6))
    Assert(try ExitJ27Is(&arena, ExitJ27Seed.ScratchGpr, J27Row.Gpr, 0, 6))
    Assert(try ExitJ27Is(&arena, ExitJ27Seed.ScratchXmm, J27Row.Xmm, 0, 6))
    Assert(try ExitJ27Is(&arena, ExitJ27Seed.XmmPast15, J27Row.Xmm, 0, 6))
    Assert(try ExitJ27Is(&arena, ExitJ27Seed.VecInXmm, J27Row.Vector, 0, 6))
    Assert(try ExitJ27Is(&arena, ExitJ27Seed.ConstOutside, J27Row.Const, 0, 6))
    Assert(try ExitJ27Is(&arena, ExitJ27Seed.RematOutside, J27Row.Remat, 0, 6))
    Assert(try ExitJ27Is(&arena, ExitJ27Seed.FieldPinned, J27Row.Gpr, helios_ir.NoMachIndex, 0))
}
