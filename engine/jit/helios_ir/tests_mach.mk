// Tests of the machine form's seam types (L7-02, R6; engine docs 5.9, 5.12, 5.13): the register file's sets,
// locations, recipes, the machine-function builder and O1's lift.

test "R6 register file: allocatable, scratch, pinned and callee-saved sets follow 5.12, L-181 and CT2" {
    al := AllocatableRegs()
    Assert(al.Gprs().Count() == 11 && al.Xmms().Count() == 15)
    for r in [Gpr.Rsp, Gpr.Rbp, Gpr.R11, Gpr.R14, Gpr.R15] {
        Assert(!al.HasGpr(r))
    }
    for r in [Gpr.Rax, Gpr.Rcx, Gpr.Rdx, Gpr.Rbx, Gpr.Rsi, Gpr.Rdi, Gpr.R8, Gpr.R9, Gpr.R10, Gpr.R12, Gpr.R13] {
        Assert(al.HasGpr(r))
    }
    Assert(!al.HasXmm(XmmScratch) && al.HasXmm(14) && al.HasXmm(0))
    Assert(al.Intersect(ScratchRegs()).IsEmpty() && al.Intersect(PinnedRegs()).IsEmpty())
    Assert(ScratchRegs().HasGpr(Gpr.R11) && ScratchRegs().HasXmm(15) && ScratchRegs().Count() == 2)
    // Win64 keeps rbx rsi rdi r12 r13 and xmm6..xmm14 of the allocatable set; SysV only rbx r12 r13.
    w := CalleeSavedRegs(Abi.Win64)
    s := CalleeSavedRegs(Abi.SysV)
    Assert(w.Gprs().Count() == 5 && w.Xmms().Count() == 9 && w.HasGpr(Gpr.Rsi) && !w.HasXmm(5) && w.HasXmm(6))
    Assert(s.Gprs().Count() == 3 && s.Xmms().IsEmpty() && !s.HasGpr(Gpr.Rsi) && s.HasGpr(Gpr.R13))
    Assert(al.Covers(w) && al.Covers(s) && w.Covers(s))
    // A JS call clobbers everything allocatable (J18); a shim call what the ABI does not keep.
    Assert(JsCallClobbers().Covers(al))
    Assert(ShimCallClobbers(Abi.Win64).Intersect(w).IsEmpty() && ShimCallClobbers(Abi.Win64).HasGpr(Gpr.Rax))
    Assert(ShimCallClobbers(Abi.SysV).HasGpr(Gpr.Rsi) && ShimCallClobbers(Abi.SysV).HasXmm(6))
    // Argument registers (3.8, 5.6).
    Assert((ShimArgGpr(Abi.Win64, 0) else { Gpr.Rsp }) == Gpr.Rcx && ShimArgGpr(Abi.Win64, 4).IsNone())
    Assert((ShimArgGpr(Abi.SysV, 0) else { Gpr.Rsp }) == Gpr.Rdi && (ShimArgGpr(Abi.SysV, 5) else { Gpr.Rsp }) == Gpr.R9)
    Assert((FastArgGpr(0) else { Gpr.Rsp }) == Gpr.R10 && (FastArgGpr(1) else { Gpr.Rsp }) == Gpr.Rdi && FastArgGpr(7).IsNone())
    Assert(Gpr.R13.Name() == "r13" && u8(Gpr.R15) == 15)
}

test "R6 locations and recipes: forms per representation, J27 by type, no recipe for Addr or Word64" {
    rax := Location.InGpr(Gpr.Rax)
    s := Location.InSlot(-5)
    x := Location.InXmm(3)
    Assert(rax.Same(Location.InGpr(Gpr.Rax)) && !rax.Same(Location.InGpr(Gpr.Rcx)) && !s.Same(Location.InSlot(-6)))
    Assert(rax.IsReg() && x.IsReg() && !s.IsReg() && Location.None().IsNone())
    Assert(rax.Regs().HasGpr(Gpr.Rax) && x.Regs().HasXmm(3) && s.Regs().IsEmpty())
    Assert(SlotClosure == -3 && SlotFirstSpill < SlotClosure)
    // The recipe of each representation where it lives (5.9's table).
    tagged := Recipe.FromLocation(s, Rep.Tagged, TagKind.Object) else { Recipe.Constant(0) }
    Assert(tagged.tag == RecipeTag.Slot && tagged.at == -5)
    ri := Recipe.FromLocation(rax, Rep.Int32, TagKind.Object) else { Recipe.Constant(0) }
    Assert(ri.tag == RecipeTag.RegI32 && ri.reg == 0)
    rf := Recipe.FromLocation(x, Rep.Float64, TagKind.Object) else { Recipe.Constant(0) }
    Assert(rf.tag == RecipeTag.Xmm && rf.reg == 3 && rf.Location().Same(x))
    idx := Recipe.FromLocation(s, Rep.Index32, TagKind.String) else { Recipe.Constant(0) }
    Assert(idx.tag == RecipeTag.SlotIdx && idx.kind == TagKind.String && idx.ReadsLocation())
    k := Recipe.FromLocation(Location.OfConst(7), Rep.Tagged, TagKind.Object) else { Recipe.Constant(0) }
    Assert(k.tag == RecipeTag.Const && k.at == 7 && !k.ReadsLocation())
    // No form: a double in a general register, an int in an XMM register, Addr, Word64, Vec, a bad index kind.
    Assert(Recipe.FromLocation(rax, Rep.Float64, TagKind.Object).IsNone())
    Assert(Recipe.FromLocation(x, Rep.Int32, TagKind.Object).IsNone())
    Assert(Recipe.FromLocation(s, Rep.Addr, TagKind.Object).IsNone() && Recipe.FromLocation(s, Rep.Word64, TagKind.Object).IsNone())
    Assert(Recipe.FromLocation(x, Rep.Vec, TagKind.Object).IsNone())
    Assert(Recipe.FromLocation(s, Rep.Index32, TagKind.Int32).IsNone())
    // J27: an Xmm recipe names xmm0..xmm14 (the low 64 bits) and nothing wider; xmm15, the scratch, holds no value.
    for r in 0..32 {
        xr := Recipe.FromLocation(Location.InXmm(Trunc[u8](r)), Rep.Float64, TagKind.Object) else { Recipe.Constant(0) }
        Assert(if (r & 15) == 15 { xr.tag == RecipeTag.Const } else { xr.tag == RecipeTag.Xmm && xr.reg < 15 })
    }
    Assert(Recipe.Plain(RecipeTag.Keep).IsSome() && Recipe.Plain(RecipeTag.Slot).IsNone())
    Assert(Recipe.RematOf(2).tag == RecipeTag.Remat && Recipe.RematOf(2).at == 2)
}

test "R6 machine form builder: blocks, parameters, edges, predecessors; misuse fails, never panics" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var f := MachFunc.New(&arena, Abi.SysV)
    v0 := try f.AddVreg(Rep.Int32, NoNode)
    v1 := try f.AddVreg(Rep.Int32, NoNode)
    k := try f.AddConst(5, Rep.Int32)
    try f.SetVregConst(v0, k)
    Assert(f.VregAt(v0).konst == k && f.VregAt(v1).konst == NoConst && f.ConstAt(k).bits == 5)
    b0 := try f.StartBlock(NoBlock)
    _ = try f.AddInst(1, 0, 0, RegSet.None())
    try f.Def(v0, Constraint.Reg)
    _ = try f.AddInst(2, 0, InstTerminator, RegSet.None())
    _ = try f.AddSucc(1, [v0][..])
    _ = try f.AddSucc(1, [v0][..])
    b1 := try f.StartBlock(NoBlock)
    try f.AddParam(v1)
    _ = try f.AddInst(3, 0, InstTerminator, RegSet.None())
    try f.UseFixed(v1, Location.InGpr(Gpr.Rax))
    // A parameter after an instruction, a def reusing itself, an operand of an unknown vreg.
    var failed1 := false
    f.AddParam(v0) else { failed1 = true }
    Assert(failed1)
    var failed2 := false
    f.DefReuse(v1, 1) else { failed2 = true }
    Assert(failed2)
    var failed3 := false
    f.Use(99, Constraint.Any) else { failed3 = true }
    Assert(failed3)
    try f.Finish(&arena)
    Assert(f.IsFinished() && b0 == 0 && b1 == 1)
    Assert(f.Preds(1).Len() == 2 && f.Preds(0).Len() == 0 && f.EdgeAt(f.Preds(1)[1]).from == 0)
    Assert(f.Params(1).Len() == 1 && f.EdgeArgs(0).Len() == 1 && f.BlockOf(2) == 1 && f.BlockOf(1) == 0)
    Assert(f.Operands(2)[0].constraint == Constraint.Fixed && f.Operands(2)[0].loc.Same(Location.InGpr(Gpr.Rax)))
    Assert(PointBefore(3) == 6 && PointAfter(3) == 7 && PointInst(7) == 3 && PointIsAfter(7) && !PointIsAfter(6))
    // Finish refuses a block with no terminator and an edge whose arguments do not match the parameters.
    var g := MachFunc.New(&arena, Abi.SysV)
    _ = try g.StartBlock(NoBlock)
    _ = try g.AddInst(1, 0, 0, RegSet.None())
    var failed4 := false
    g.Finish(&arena) else { failed4 = true }
    Assert(failed4)
    var h := MachFunc.New(&arena, Abi.SysV)
    w := try h.AddVreg(Rep.Tagged, NoNode)
    _ = try h.StartBlock(NoBlock)
    _ = try h.AddInst(1, 0, InstTerminator, RegSet.None())
    _ = try h.AddSucc(1, NoInputs)
    _ = try h.StartBlock(NoBlock)
    try h.AddParam(w)
    _ = try h.AddInst(1, 0, InstTerminator, RegSet.None())
    var failed5 := false
    h.Finish(&arena) else { failed5 = true }
    Assert(failed5)
    // An allocation of an unfinished function is refused.
    var u := MachFunc.New(&arena, Abi.SysV)
    _ = try u.AddVreg(Rep.Tagged, NoNode)
    Assert(MachTestNewFails(&arena, &u))
}

// True when an allocation of `f` cannot be started.
MachTestNewFails(a: &Arena, f: &MachFunc): bool {
    _ = MachAllocBuild.New(a, f) else { return true }
    return false
}

// True when `b` does not finish.
MachTestFinishFails(b: &MachAllocBuild, a: &Arena): bool {
    _ = b.Finish(a) else { return true }
    return false
}

test "R6 allocation result: overlapping ranges and a second stack map are refused" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var f := MachFunc.New(&arena, Abi.Win64)
    v := try f.AddVreg(Rep.Tagged, NoNode)
    _ = try f.StartBlock(NoBlock)
    _ = try f.AddInst(1, 0, 0, RegSet.None())
    try f.Def(v, Constraint.Reg)
    _ = try f.AddInst(2, 0, InstTerminator, RegSet.None())
    try f.Finish(&arena)
    var b := try MachAllocBuild.New(&arena, &f)
    try b.AddRange(v, 1, 3, Location.InGpr(Gpr.Rax))
    try b.AddRange(v, 2, 4, Location.InSlot(-4))
    Assert(MachTestFinishFails(&b, &arena))
    var c := try MachAllocBuild.New(&arena, &f)
    try c.AddStackMap(0, MachTestNoSlots)
    try c.AddStackMap(0, MachTestNoSlots)
    Assert(MachTestFinishFails(&c, &arena))
    var d := try MachAllocBuild.New(&arena, &f)
    try d.AddRange(v, 1, 3, Location.InGpr(Gpr.Rax))
    Assert(!MachTestFinishFails(&d, &arena))
}

const MachTestNoSlots: []MachMapSlot = []

test "R6 O1 lift: one instruction per placed node, phis as parameters, 5.12's fixed constraints, call flags and frame-state uses" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := Graph.New(&arena)
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    b3 := try g.AddBlock()
    p := try g.AddImm(b0, Op.Param, Rep.Tagged, ParamArg0, NoInputs)
    x := try g.Add(b0, Op.UnboxInt32, Rep.Int32, [p][..])
    c3 := try g.AddImm(b0, Op.ConstInt32, Rep.Int32, 3, NoInputs)
    _ = try g.SetJump(b0, b1)
    i := try g.AddPhi(b1, Rep.Int32)
    d := try g.Add(b1, Op.Int32Div, Rep.Int32, [i, c3][..])
    s := try g.Add(b1, Op.Int32Shl, Rep.Int32, [d, x][..])
    call := try g.AddImm(b1, Op.CallRuntime, Rep.Tagged, 9, [p, x, c3][..])
    try g.SetFlags(call, CallMayCollect | CallMayThrow)
    fs := try g.InternFrameState(0, 4, NoFrameState, NoReg, [p, p, p, p, x][..])
    try g.SetFrameState(call, fs)
    lt := try g.Add(b1, Op.Int32Lt, Rep.Bit, [s, x][..])
    _ = try g.SetBranch(b1, lt, b2, b3)
    i2 := try g.Add(b2, Op.Int32Add, Rep.Int32, [i, c3][..])
    _ = try g.SetJump(b2, b1)
    r := try g.Add(b3, Op.BoxInt32, Rep.Tagged, [s][..])
    _ = try g.SetReturn(b3, r)
    try g.SetInput(i, 0, x)
    try g.SetInput(i, 1, i2)
    f := try MachLift(&g, [b0, b1, b2, b3][..], Abi.Win64, &arena)
    Assert(f.VregCount() == g.NodeCount() && f.BlockCount() == 4)
    Assert(f.Params(1).Len() == 1 && f.Params(1)[0] == i)
    Assert(f.VregAt(c3).konst != NoConst && f.ConstAt(f.VregAt(c3).konst).bits == 3 && f.VregAt(x).konst == NoConst)
    // b1's instructions: d, s, call, lt, branch.
    at := f.BlockAt(1).insts_at
    Assert(f.BlockAt(1).ninsts == 5 && f.InstAt(at).node == d && f.InstAt(at).op == u16(Op.Int32Div))
    div := f.Operands(at)
    Assert(div.Len() == 3 && div[0].loc.Same(Location.InGpr(Gpr.Rax)) && div[1].constraint == Constraint.Reg && div[1].pos == OperandPos.Late)
    Assert(div[2].kind == OperandKind.Def && div[2].loc.Same(Location.InGpr(Gpr.Rax)))
    Assert(f.InstAt(at).clobbers.HasGpr(Gpr.Rdx) && !f.InstAt(at).clobbers.HasGpr(Gpr.Rax))
    shl := f.Operands(at + 1)
    Assert(shl[1].constraint == Constraint.Fixed && shl[1].loc.Same(Location.InGpr(Gpr.Rcx)) && shl[1].pos == OperandPos.Late)
    ci := f.InstAt(at + 2)
    Assert((ci.flags & InstCallShim) != 0 && (ci.flags & InstSafepoint) != 0 && (ci.flags & InstLazyExit) != 0)
    Assert(ci.state == fs && ci.imm == 9 && !ci.clobbers.HasGpr(Gpr.Rax) && ci.clobbers.HasGpr(Gpr.R8))
    co := f.Operands(at + 2)
    // cx takes rcx; the three IR arguments start at Win64's second C argument register.
    Assert(co.Len() == 9 && ci.clobbers.HasGpr(Gpr.Rcx))
    for k, reg in [Gpr.Rdx, Gpr.R8, Gpr.R9] {
        Assert(co[k].loc.Same(Location.InGpr(reg)) && co[k].pos == OperandPos.Early && ci.clobbers.HasGpr(reg))
    }
    Assert(co[0].vreg == p && co[1].vreg == x && co[2].vreg == c3)
    Assert(co[3].kind == OperandKind.Def && co[3].loc.Same(Location.InGpr(Gpr.Rax)))
    // The frame-state values follow as late uses.
    for k in 4..9 {
        Assert(co[k].kind == OperandKind.Use && co[k].pos == OperandPos.Late && co[k].constraint == Constraint.Any)
    }
    Assert((f.InstAt(at + 4).flags & InstTerminator) != 0 && f.BlockAt(1).nsuccs == 2)
    // Edges pass the phi's operands: x from b0, i2 from b2.
    Assert(f.EdgeArgs(f.BlockAt(0).succs_at)[0] == x && f.EdgeArgs(f.BlockAt(2).succs_at)[0] == i2)
    // The return's value is fixed in rax.
    ret := f.Operands(f.BlockAt(3).insts_at + 1)
    Assert(ret.Len() == 1 && ret[0].loc.Same(Location.InGpr(Gpr.Rax)))
}

test "R6 machine form text: blocks, operands, flags, edges and allocated locations" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var f := MachFunc.New(&arena, Abi.Win64)
    v0 := try f.AddVreg(Rep.Tagged, NoNode)
    v1 := try f.AddVreg(Rep.Tagged, NoNode)
    _ = try f.StartBlock(NoBlock)
    _ = try f.AddInst(3, 0, InstSafepoint | InstCallShim, RegSet.None())
    try f.Def(v0, Constraint.Reg)
    _ = try f.AddInst(4, 0, InstTerminator, RegSet.None())
    _ = try f.AddSucc(1, [v0][..])
    _ = try f.StartBlock(NoBlock)
    try f.AddParam(v1)
    _ = try f.AddInst(5, 0, InstTerminator, RegSet.None())
    try f.UseFixed(v1, Location.InGpr(Gpr.Rax))
    try f.Finish(&arena)
    plain := try MachText(&f, none, &arena)
    Assert(plain == "b0():\n  i0 op3 safepoint|shim v0=def!late:reg\n  i1 op4 term\n  -> b1(v0)\nb1(v1):\n  i2 op5 term v1=use:fixed(rax)\n")
    var b := try MachAllocBuild.New(&arena, &f)
    try b.SetOperandLoc(&f, 0, 0, Location.InSlot(-4))
    try b.SetOperandLoc(&f, 2, 0, Location.InGpr(Gpr.Rax))
    alloc := try b.Finish(&arena)
    text := try MachText(&f, some(&alloc), &arena)
    Assert(text == "b0():\n  i0 op3 safepoint|shim v0=def!late:reg@[-4]\n  i1 op4 term\n  -> b1(v0)\nb1(v1):\n  i2 op5 term v1=use:fixed(rax)@rax\n")
}

test "HI1 machine form: the C argument after the Win64 register arguments is a late stack use" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := Graph.New(&arena)
    b := try g.AddBlock()
    p := try g.AddImm(b, Op.Param, Rep.Tagged, ParamArg0, NoInputs)
    call := try g.AddImm(b, Op.CallRuntime, Rep.Tagged, 9, [p, p, p, p][..])
    _ = try g.SetReturn(b, call)
    f := try MachLift(&g, [b][..], Abi.Win64, &arena)
    ops := f.Operands(1)
    Assert(ops.Len() == 5 && ops[3].vreg == p && ops[3].kind == OperandKind.Use)
    Assert(ops[3].constraint == Constraint.Stack && ops[3].pos == OperandPos.Late)
}

test "W4A MachLift: remat_seen handles >32 (up to 64) virtual RematObject nodes in one FrameState" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var g := Graph.New(a)
    b := try g.AddBlock()
    p := try g.AddImm(b, Op.Param, Rep.Tagged, ParamArg0, NoInputs)
    p_argc := try g.AddImm(b, Op.Param, Rep.Word64, ParamArgc, NoInputs)
    k := try g.AddImm(b, Op.ConstInt32, Rep.Int32, 7, NoInputs)
    // Build 40 distinct virtual RematObjects each carrying field `k` plus a shared leaf `p` on object #39.
    var fs_vals := List[NodeId].New(a)
    fs_vals.Push(p) else { fail MachOom() }
    fs_vals.Push(p_argc) else { fail MachOom() }
    fs_vals.Push(p) else { fail MachOom() }
    fs_vals.Push(p) else { fail MachOom() }
    var last_remat := NoNode
    for idx in 0..40 {
        f_val := if idx == 39 { p } else { k }
        ro := try g.AddImm(NoBlock, Op.RematObject, Rep.Tagged, Trunc[u64](100 + idx), [f_val][..])
        fs_vals.Push(ro) else { fail MachOom() }
        last_remat = ro
    }
    fs := try g.InternFrameState(0, 12, NoFrameState, NoReg, fs_vals.Items())
    tt := try g.AddImm(b, Op.TagTest, Rep.Bit, u64(u8(TagKind.Int32)), [p][..])
    grd := try g.Add(b, Op.Guard, Rep.None, [tt][..])
    try g.SetFrameState(grd, fs)
    _ = try g.SetReturn(b, p)
    f := try MachLift(&g, [b][..], Abi.Win64, a)
    // Find lifted Guard instruction: it must include all 40 RematObject field leaves (including object #39's `p`!)
    // BEFORE the 44 FrameState operands (`1 input + 40 remat leaves + 44 fs values = 85 operands`).
    var guard_ops := -1
    var saw_last := false
    for ii in 0..f.InstCount() {
        i := Trunc[u32](ii)
        if f.InstAt(i).node == grd {
            ops := f.Operands(i)
            guard_ops = ops.Len()
            // Operand 40 (1 + 39) is the leaf field of virtual object #39 (`p`), proving `remat_seen` did not truncate at 32.
            if ops.Len() > 40 && ops[40].vreg == p && ops[ops.Len() - 1].vreg == last_remat {
                saw_last = true
            }
        }
    }
    Assert(guard_ops == 85 && saw_last)
}
