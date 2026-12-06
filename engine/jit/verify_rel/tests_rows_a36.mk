// Why: the release A36 post-allocation verifier must catch rematerialized, duplicated, and invalid-slot loads.
//
// What: unit tests for CheckA36 and VerifyA36 covering LoadTypedArray and LoadSharedMem loads.
//
// How: builds minimal MachFunc/MachAlloc pairs and asserts clean register/spill-slot loads pass while
// seeded vreg constants, Const reload moves, duplicate defs, and out-of-frame slots report A36Row.

import helios_ir
import layout

// Builds a minimal valid graph with a single shared-memory load (`LoadTypedArray` when `typed_array`, else
// `LoadField` flagged `LoadSharedMem`) and returns the load node.
A36BuildGraph(a: &Arena, typed_array: bool, g: mut helios_ir.Graph): layout.CompileError!helios_ir.NodeId {
    b0 := try g.AddBlock()
    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    ld := if typed_array {
        base := try g.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 0, helios_ir.NoInputs)
        idx := try g.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 0, helios_ir.NoInputs)
        n := try g.AddImm(b0, helios_ir.Op.LoadTypedArray, helios_ir.Rep.Int32, 0x0C, [base, idx][..])
        try g.SetLocs(n, helios_ir.LocSet.TypedArrays())
        n
    } else {
        obj := try g.Add(b0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [p0][..])
        n := try g.AddImm(b0, helios_ir.Op.LoadField, helios_ir.Rep.Tagged, 32, [obj][..])
        try g.SetLocs(n, helios_ir.LocSet.Field(0, 32).Union(helios_ir.LocSet.TypedArrays()))
        try g.SetFlags(n, helios_ir.LoadSharedMem)
        n
    }
    ret_v := if typed_array {
        try g.Add(b0, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [ld][..])
    } else {
        ld
    }
    _ = try g.SetReturn(b0, ret_v)
    _ = a
    return ld
}

A36ExpectRow(a: &Arena, g: &helios_ir.Graph, f: &helios_ir.MachFunc, alloc: &helios_ir.MachAlloc, want: A36Row): layout.CompileError!A36Finding {
    found := try CheckA36(g, f, alloc, a)
    if x := found {
        if x.row == want {
            return x
        }
    }
    fail layout.CompileError.Verify()
}

test "O12A verify_rel A36: clean LoadTypedArray and LoadSharedMem with register and stack-slot spill pass" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    for typed in [true, false] {
        var g := helios_ir.Graph.New(a)
        ld := try A36BuildGraph(a, typed, mut g)
        rep := g.RepOf(ld)

        var f := helios_ir.MachFunc.New(a, helios_ir.Abi.Win64)
        v_ld := try f.AddVreg(rep, ld)
        _ = try f.StartBlock(0)
        // i0: single defining load into v_ld
        i0 := try f.AddInst(u16(g.Op(ld)), 0, 0, helios_ir.RegSet.None())
        try f.AddOperand(helios_ir.MachOperand(vreg: v_ld, kind: helios_ir.OperandKind.Def, pos: helios_ir.OperandPos.Late, constraint: helios_ir.Constraint.Reg, aux: 0, loc: helios_ir.Location.None()))
        // i1: use after spill-and-reload from valid frame spill slot
        i1 := try f.AddInst(u16(helios_ir.Op.Return), 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
        try f.AddOperand(helios_ir.MachOperand(vreg: v_ld, kind: helios_ir.OperandKind.Use, pos: helios_ir.OperandPos.Early, constraint: helios_ir.Constraint.Reg, aux: 0, loc: helios_ir.Location.None()))
        try f.Finish(a)

        var b := try helios_ir.MachAllocBuild.New(a, &f)
        b.SetFrameSlots(2)
        rax := helios_ir.Location.InGpr(helios_ir.Gpr.Rax)
        slot0 := helios_ir.Location.InSlot(helios_ir.SlotFirstSpill)
        try b.SetOperandLoc(&f, i0, 0, rax)
        try b.SetOperandLoc(&f, i1, 0, rax)
        try b.AddRange(v_ld, 1, 2, slot0)
        try b.AddRange(v_ld, 2, 4, rax)
        try b.AddMove(2, helios_ir.MachMove(src: slot0, dst: rax, rep: rep))
        alloc := try b.Finish(a)

        Assert((try CheckA36(&g, &f, &alloc, a)).IsNone())
        try VerifyA36(&g, &f, &alloc, a)
    }
}

test "O12A verify_rel A36: catches rematerialized vreg.konst and Const reload move" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    var g := helios_ir.Graph.New(a)
    ld := try A36BuildGraph(a, true, mut g)
    rax := helios_ir.Location.InGpr(helios_ir.Gpr.Rax)

    // 1. Rematerializable vreg (`vreg.konst != NoConst`) -> RematSharedLoad
    var f1 := helios_ir.MachFunc.New(a, helios_ir.Abi.Win64)
    v1 := try f1.AddVreg(helios_ir.Rep.Int32, ld)
    k1 := try f1.AddConst(42, helios_ir.Rep.Int32)
    try f1.SetVregConst(v1, k1)
    _ = try f1.StartBlock(0)
    i10 := try f1.AddInst(u16(helios_ir.Op.LoadTypedArray), 0, 0, helios_ir.RegSet.None())
    try f1.AddOperand(helios_ir.MachOperand(vreg: v1, kind: helios_ir.OperandKind.Def, pos: helios_ir.OperandPos.Late, constraint: helios_ir.Constraint.Reg, aux: 0, loc: helios_ir.Location.None()))
    _ = try f1.AddInst(u16(helios_ir.Op.Return), 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f1.Finish(a)
    var b1 := try helios_ir.MachAllocBuild.New(a, &f1)
    try b1.SetOperandLoc(&f1, i10, 0, rax)
    alloc1 := try b1.Finish(a)
    r1 := try A36ExpectRow(a, &g, &f1, &alloc1, A36Row.RematSharedLoad)
    Assert(r1.vreg == v1 && r1.node == ld)

    // 2. Reload move copying from Const -> RematSharedLoad
    var f2 := helios_ir.MachFunc.New(a, helios_ir.Abi.Win64)
    v2 := try f2.AddVreg(helios_ir.Rep.Int32, ld)
    k2 := try f2.AddConst(0, helios_ir.Rep.Int32)
    _ = try f2.StartBlock(0)
    i20 := try f2.AddInst(u16(helios_ir.Op.LoadTypedArray), 0, 0, helios_ir.RegSet.None())
    try f2.AddOperand(helios_ir.MachOperand(vreg: v2, kind: helios_ir.OperandKind.Def, pos: helios_ir.OperandPos.Late, constraint: helios_ir.Constraint.Reg, aux: 0, loc: helios_ir.Location.None()))
    i21 := try f2.AddInst(u16(helios_ir.Op.Return), 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f2.AddOperand(helios_ir.MachOperand(vreg: v2, kind: helios_ir.OperandKind.Use, pos: helios_ir.OperandPos.Early, constraint: helios_ir.Constraint.Reg, aux: 0, loc: helios_ir.Location.None()))
    try f2.Finish(a)
    var b2 := try helios_ir.MachAllocBuild.New(a, &f2)
    b2.SetFrameSlots(1)
    try b2.SetOperandLoc(&f2, i20, 0, rax)
    try b2.SetOperandLoc(&f2, i21, 0, rax)
    try b2.AddRange(v2, 2, 4, rax)
    try b2.AddMove(2, helios_ir.MachMove(src: helios_ir.Location.OfConst(k2), dst: rax, rep: helios_ir.Rep.Int32))
    alloc2 := try b2.Finish(a)
    r2 := try A36ExpectRow(a, &g, &f2, &alloc2, A36Row.RematSharedLoad)
    Assert(r2.vreg == v2)
}

test "O12A verify_rel A36: catches duplicated shared-load instruction and out-of-frame spill slot" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    var g := helios_ir.Graph.New(a)
    ld := try A36BuildGraph(a, true, mut g)
    rax := helios_ir.Location.InGpr(helios_ir.Gpr.Rax)
    bad_slot := helios_ir.Location.InSlot(-99)

    // 1. Duplicated load instruction defining the same shared-load IR node -> DuplicateSharedLoad
    var f1 := helios_ir.MachFunc.New(a, helios_ir.Abi.Win64)
    va := try f1.AddVreg(helios_ir.Rep.Int32, ld)
    vb := try f1.AddVreg(helios_ir.Rep.Int32, ld)
    _ = try f1.StartBlock(0)
    ia := try f1.AddInst(u16(helios_ir.Op.LoadTypedArray), 0, 0, helios_ir.RegSet.None())
    try f1.AddOperand(helios_ir.MachOperand(vreg: va, kind: helios_ir.OperandKind.Def, pos: helios_ir.OperandPos.Late, constraint: helios_ir.Constraint.Reg, aux: 0, loc: helios_ir.Location.None()))
    ib := try f1.AddInst(u16(helios_ir.Op.LoadTypedArray), 0, 0, helios_ir.RegSet.None())
    try f1.AddOperand(helios_ir.MachOperand(vreg: vb, kind: helios_ir.OperandKind.Def, pos: helios_ir.OperandPos.Late, constraint: helios_ir.Constraint.Reg, aux: 0, loc: helios_ir.Location.None()))
    _ = try f1.AddInst(u16(helios_ir.Op.Return), 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f1.Finish(a)
    var b1 := try helios_ir.MachAllocBuild.New(a, &f1)
    try b1.SetOperandLoc(&f1, ia, 0, rax)
    try b1.SetOperandLoc(&f1, ib, 0, rax)
    alloc1 := try b1.Finish(a)
    r1 := try A36ExpectRow(a, &g, &f1, &alloc1, A36Row.DuplicateSharedLoad)
    Assert(r1.inst == ib && r1.node == ld)

    // 2. Out-of-frame spill slot -> NonSlotReload
    var f2 := helios_ir.MachFunc.New(a, helios_ir.Abi.Win64)
    vc := try f2.AddVreg(helios_ir.Rep.Int32, ld)
    _ = try f2.StartBlock(0)
    ic := try f2.AddInst(u16(helios_ir.Op.LoadTypedArray), 0, 0, helios_ir.RegSet.None())
    try f2.AddOperand(helios_ir.MachOperand(vreg: vc, kind: helios_ir.OperandKind.Def, pos: helios_ir.OperandPos.Late, constraint: helios_ir.Constraint.Reg, aux: 0, loc: helios_ir.Location.None()))
    _ = try f2.AddInst(u16(helios_ir.Op.Return), 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f2.Finish(a)
    var b2 := try helios_ir.MachAllocBuild.New(a, &f2)
    b2.SetFrameSlots(1)
    try b2.SetOperandLoc(&f2, ic, 0, rax)
    try b2.AddRange(vc, 1, 2, bad_slot)
    alloc2 := try b2.Finish(a)
    r2 := try A36ExpectRow(a, &g, &f2, &alloc2, A36Row.NonSlotReload)
    Assert(r2.vreg == vc)
}
