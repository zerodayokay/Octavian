// Why: verifies negative and edge-case contracts on machine recipes, two-address
// reuse constraints, and O1 fixed-register constraints produced by MachLift.
// What: 4 unit tests covering Recipe.IsWellFormed, Reuse operand validation, divisor/
// shift/allocation liveness constraints, and shim word-representation checks.
// How: tests both rejection of malformed inputs and acceptance of valid constrained forms.

import layout

// Slots no exit reads (the Lumen frame offset, the descriptor, the saved rbp, the return address) and slots one does.
const MachReviewBadSlots: [4]i32 = [-2, -1, 0, 1]
const MachReviewGoodSlots: [3]i32 = [SlotClosure, SlotFirstSpill, 2]

test "review J27: a recipe naming what no exit reads is ill-formed, and no allocation holds one" (sys: &System) {
    // The exit stub saves no pinned register and r11, xmm15 hold no value between instructions.
    for r in [Gpr.Rsp, Gpr.Rbp, Gpr.R11, Gpr.R14, Gpr.R15] {
        Assert(Recipe.FromLocation(Location.InGpr(r), Rep.Tagged, TagKind.Object).IsNone())
    }
    Assert(Recipe.FromLocation(Location.InGpr(Gpr.Rbx), Rep.Tagged, TagKind.Object).IsSome())
    // The saved rbp, return address, descriptor, and Lumen frame offset hold no value; the closure slot,
    // the spill slots and incoming arguments do.
    for at in MachReviewBadSlots {
        Assert(Recipe.FromLocation(Location.InSlot(at), Rep.Tagged, TagKind.Object).IsNone())
    }
    for at in MachReviewGoodSlots {
        Assert(Recipe.FromLocation(Location.InSlot(at), Rep.Tagged, TagKind.Object).IsSome())
    }
    // Shapes a struct literal can make and no constructor does.
    bad := [
        Recipe(tag: RecipeTag.Xmm, reg: 31, kind: TagKind.Object, at: 0),
        Recipe(tag: RecipeTag.Xmm, reg: 15, kind: TagKind.Object, at: 0),
        Recipe(tag: RecipeTag.Reg, reg: 4, kind: TagKind.Object, at: 0),
        Recipe(tag: RecipeTag.RegI32, reg: 16, kind: TagKind.Object, at: 0),
        Recipe(tag: RecipeTag.SlotIdx, reg: 0, kind: TagKind.Int32, at: -5),
        Recipe(tag: RecipeTag.Slot, reg: 3, kind: TagKind.Object, at: -5),
        Recipe(tag: RecipeTag.Undefined, reg: 0, kind: TagKind.Object, at: 7),
        Recipe(tag: RecipeTag.Const, reg: 0, kind: TagKind.Object, at: -1),
    ]
    for r in bad {
        Assert(!r.IsWellFormed())
    }
    keep := Recipe.Plain(RecipeTag.Keep) else { Recipe.Constant(0) }
    sidx := Recipe.FromLocation(Location.InSlot(-6), Rep.Index32, TagKind.String) else { Recipe.Constant(0) }
    for r in [keep, Recipe.Constant(3), Recipe.RematOf(0), sidx] {
        Assert(r.IsWellFormed())
    }
    Assert(keep.tag == RecipeTag.Keep && sidx.tag == RecipeTag.SlotIdx)
    // An allocation refuses an ill-formed exit or object field, and a Remat naming no object.
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var f := MachFunc.New(&arena, Abi.Win64)
    _ = try f.StartBlock(NoBlock)
    _ = try f.AddInst(1, 0, InstTerminator | InstExit, RegSet.None())
    try f.Finish(&arena)
    var b := try MachAllocBuild.New(&arena, &f)
    var refused_exit := false
    b.AddExit(0, NoFrameState, 1, bad[0..1]) else { refused_exit = true }
    var refused_obj := false
    _ = b.AddRematObj(1, bad[2..3]) else { refused_obj = true }
    Assert(refused_exit && refused_obj)
    try b.AddExit(0, NoFrameState, 1, [Recipe.RematOf(4)][..])
    Assert(MachTestFinishFails(&b, &arena))
}

// True when `r` failed.
MachReviewRefused(r: layout.CompileError!void): bool {
    r else { return true }
    return false
}

test "review M2: a def-first two-address form names its use by operand index; a Reuse must name a use of its class" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    // add dst, src: the table's DUU layout, the def first and reusing operand 1 (use 0).
    var f := MachFunc.New(&arena, Abi.SysV)
    a := try f.AddVreg(Rep.Int32, NoNode)
    c := try f.AddVreg(Rep.Int32, NoNode)
    d := try f.AddVreg(Rep.Int32, NoNode)
    x := try f.AddVreg(Rep.Float64, NoNode)
    _ = try f.StartBlock(NoBlock)
    _ = try f.AddInst(1, 0, 0, RegSet.None())
    try f.Def(a, Constraint.Reg)
    try f.Def(c, Constraint.Reg)
    try f.Def(x, Constraint.Reg)
    _ = try f.AddInst(2, 0, 0, RegSet.None())
    try f.DefReuse(d, 1)
    try f.Use(a, Constraint.Reg)
    try f.Use(c, Constraint.Any)
    _ = try f.AddInst(3, 0, InstTerminator, RegSet.None())
    try f.Use(d, Constraint.Reg)
    try f.Finish(&arena)
    Assert(f.Operands(1)[0].aux == 1)
    // No operand once finished.
    var late_op := false
    f.Use(a, Constraint.Any) else { late_op = true }
    Assert(late_op)
    // A Reuse naming a def, an operand past the last, or a use of the other class does not finish.
    for which in 0..3 {
        var g := MachFunc.New(&arena, Abi.SysV)
        p := try g.AddVreg(Rep.Int32, NoNode)
        q := try g.AddVreg(Rep.Int32, NoNode)
        y := try g.AddVreg(Rep.Float64, NoNode)
        _ = try g.StartBlock(NoBlock)
        _ = try g.AddInst(1, 0, 0, RegSet.None())
        try g.Def(p, Constraint.Reg)
        try g.Def(y, Constraint.Reg)
        _ = try g.AddInst(2, 0, InstTerminator, RegSet.None())
        if which == 0 {
            try g.Def(y, Constraint.Reg)
            try g.DefReuse(q, 0)
        } else if which == 1 {
            try g.DefReuse(q, 3)
            try g.Use(p, Constraint.Reg)
        } else {
            try g.DefReuse(q, 1)
            try g.Use(y, Constraint.Reg)
        }
        var refused := false
        g.Finish(&arena) else { refused = true }
        Assert(refused)
    }
}

// The lifted operands of node `n` of `g` lifted in block order.
MachReviewLiftOps(g: &Graph, n: NodeId, a: &Arena): layout.CompileError![]MachOperand from a {
    var order := List[BlockId].New(a)
    for b in 0..g.BlockCount() {
        order.Push(Trunc[u32](b)) else { fail MachOom() }
    }
    f := try MachLift(g, order.Items(), Abi.SysV, a)
    for i in 0..f.InstCount() {
        if f.InstAt(Trunc[u32](i)).node == n {
            ops := f.Operands(Trunc[u32](i))
            var out := a.Slice[MachOperand](ops.Len()) else { fail MachOom() }
            for k, o in ops {
                out[k] = o
            }
            return out[..]
        }
    }
    fail MachBad()
}

test "review L1-L3: the lift keeps a divisor out of rax and rdx, a shift's def out of rcx, an allocation's inputs through its slow path" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := Graph.New(&arena)
    b0 := try g.AddBlock()
    p := try g.AddImm(b0, Op.Param, Rep.Tagged, ParamArg0, NoInputs)
    x := try g.Add(b0, Op.UnboxInt32, Rep.Int32, [p][..])
    y := try g.Add(b0, Op.UnboxInt32, Rep.Int32, [p][..])
    q := try g.Add(b0, Op.Int32Mod, Rep.Int32, [x, y][..])
    s := try g.Add(b0, Op.Int32Sar, Rep.Int32, [q, y][..])
    cell := try g.Add(b0, Op.AllocCell, Rep.Index32, [p][..])
    _ = try g.SetReturn(b0, p)
    // The divisor: late, in a register; the dividend fixed in rax, the remainder's def in rdx.
    mod := try MachReviewLiftOps(&g, q, &arena)
    Assert(mod[0].constraint == Constraint.Fixed && mod[0].loc.Same(Location.InGpr(Gpr.Rax)) && mod[0].pos == OperandPos.Early)
    Assert(mod[1].constraint == Constraint.Reg && mod[1].pos == OperandPos.Late)
    Assert(mod[2].kind == OperandKind.Def && mod[2].loc.Same(Location.InGpr(Gpr.Rdx)))
    // The count fixed in rcx through the instruction, so the late def cannot take rcx.
    sar := try MachReviewLiftOps(&g, s, &arena)
    Assert(sar[0].constraint == Constraint.Any && sar[1].constraint == Constraint.Fixed && sar[1].loc.Same(Location.InGpr(Gpr.Rcx)) && sar[1].pos == OperandPos.Late)
    // The cell's value is stored after the collecting slow path: a late use.
    alloc := try MachReviewLiftOps(&g, cell, &arena)
    Assert(alloc[0].pos == OperandPos.Late && alloc[1].kind == OperandKind.Def)
}

test "review L4: a shim argument that is no general-class word is refused (J13)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := Graph.New(&arena)
    b0 := try g.AddBlock()
    d := try g.AddImm(b0, Op.ConstFloat64, Rep.Float64, 0, NoInputs)
    call := try g.AddImm(b0, Op.CallRuntime, Rep.Tagged, 3, [d][..])
    _ = try g.SetReturn(b0, call)
    var refused := false
    _ = MachLift(&g, [b0][..], Abi.Win64, &arena) else { refused = true }
    Assert(refused)
}
