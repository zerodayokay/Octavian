// Why: post-allocation J26/J29 rows and the value-flow allocation checker must catch every seeded bug.
//
// What: unit tests for AllocFirstFinding, VerifyAlloc, CheckJ29, and AllocCheck across single-value
// and multi-block machine allocations.
//
// How: constructs a clean baseline allocation and mutates stack maps, reloads, edge moves, fixed
// operands, clobbers, and call flags to verify each row and checker finding fires accurately.

import helios_ir
import layout

// Which violation `AllocTestBuild` seeds.
enum AllocSeed {
    None
    // The reload after the shim call is dropped: the use after it reads a clobbered register.
    NoReload
    // The edge moves the argument to the wrong register.
    WrongEdgeMove
    // The return value's operand is not in its fixed register.
    BadFixed
    // The stack map omits the spilled reference.
    MapMissing
    // The stack map names a slot nothing lives in.
    MapExtra
    // An `Addr` value is live across the safepoint.
    AddrAcross
    // The reference is not spilled: it stays in a register across the call.
    RefInReg
    // The int32 crossing the shim call is in a caller-saved register.
    IntInCallerSaved
    // The call is a JS call: even the callee-saved register does not survive it.
    JsCall
    // The int32 crossing the call is in a register the call's clobber set names.
    Clobbered
    // An instruction that is no call clobbers the register the edge argument lives in.
    ClobberedNoCall
}

// The test function and its allocation.
view struct AllocTest {
    f: helios_ir.MachFunc
    alloc: helios_ir.MachAlloc
}

// b0: i0 def v0 (Tagged) in rax; i1 def v1 (Int32) in rbx; i2 a collecting shim call (a safepoint) with v0 spilled
// to slot -4 before it and reloaded into rax after it, v1 kept in callee-saved rbx; i3 uses v0 and v1, defines v2;
// i4 jumps to b1 passing v0, moved to rdx on the edge. b1(v3): i5 a nop; i6 returns v3, fixed in rax, moved there
// before i6. `seed` plants one violation.
AllocTestBuild(a: &Arena, seed: AllocSeed): layout.CompileError!AllocTest from a {
    rax := helios_ir.Location.InGpr(helios_ir.Gpr.Rax)
    rbx := helios_ir.Location.InGpr(helios_ir.Gpr.Rbx)
    rcx := helios_ir.Location.InGpr(helios_ir.Gpr.Rcx)
    rdx := helios_ir.Location.InGpr(helios_ir.Gpr.Rdx)
    rsi := helios_ir.Location.InGpr(helios_ir.Gpr.Rsi)
    s4 := helios_ir.Location.InSlot(-4)
    var f := helios_ir.MachFunc.New(a, helios_ir.Abi.Win64)
    v0 := try f.AddVreg(helios_ir.Rep.Tagged, helios_ir.NoNode)
    v1 := try f.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    v2 := try f.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    v3 := try f.AddVreg(helios_ir.Rep.Tagged, helios_ir.NoNode)
    v4 := try f.AddVreg(helios_ir.Rep.Addr, helios_ir.NoNode)
    _ = try f.StartBlock(helios_ir.NoBlock)
    _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f.Def(v0, helios_ir.Constraint.Reg)
    try f.Def(v4, helios_ir.Constraint.Reg)
    _ = try f.AddInst(2, 0, 0, helios_ir.RegSet.None())
    try f.Def(v1, helios_ir.Constraint.Reg)
    var flags := helios_ir.InstSafepoint | helios_ir.InstCallShim
    var clob := helios_ir.RegSet.None()
    if seed == AllocSeed.JsCall {
        flags = helios_ir.InstSafepoint | helios_ir.InstCallJs
    }
    if seed == AllocSeed.Clobbered {
        clob = helios_ir.RegSet.OfGpr(helios_ir.Gpr.Rbx)
    }
    _ = try f.AddInst(3, 0, flags, clob)
    if seed == AllocSeed.AddrAcross {
        try f.UseLate(v4)
    }
    _ = try f.AddInst(4, 0, 0, if seed == AllocSeed.ClobberedNoCall { helios_ir.RegSet.OfGpr(helios_ir.Gpr.Rax) } else { helios_ir.RegSet.None() })
    try f.Use(v0, helios_ir.Constraint.Reg)
    try f.Use(v1, helios_ir.Constraint.Reg)
    try f.Def(v2, helios_ir.Constraint.Reg)
    _ = try f.AddInst(5, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    _ = try f.AddSucc(1, [v0][..])
    _ = try f.StartBlock(helios_ir.NoBlock)
    try f.AddParam(v3)
    _ = try f.AddInst(6, 0, 0, helios_ir.RegSet.None())
    _ = try f.AddInst(7, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f.UseFixed(v3, rax)
    try f.Finish(a)
    var b := try helios_ir.MachAllocBuild.New(a, &f)
    // v1's register: rbx (callee-saved) unless a seed moves it.
    v1loc := if seed == AllocSeed.IntInCallerSaved { rcx } else { rbx }
    try b.SetOperandLoc(&f, 0, 0, rax)
    try b.SetOperandLoc(&f, 0, 1, rsi)
    try b.SetOperandLoc(&f, 1, 0, v1loc)
    if seed == AllocSeed.AddrAcross {
        try b.SetOperandLoc(&f, 2, 0, rsi)
    }
    try b.SetOperandLoc(&f, 3, 0, rax)
    try b.SetOperandLoc(&f, 3, 1, v1loc)
    try b.SetOperandLoc(&f, 3, 2, rsi)
    try b.SetOperandLoc(&f, 6, 0, if seed == AllocSeed.BadFixed { rcx } else { rax })
    // v0: rax until the spill before i2 (point 4), slot -4 across it, rax again from the reload after it (point 6).
    if seed == AllocSeed.RefInReg {
        try b.AddRange(v0, 1, 10, rax)
    } else {
        try b.AddRange(v0, 1, 4, rax)
        try b.AddRange(v0, 4, 6, s4)
        try b.AddRange(v0, 6, 10, rax)
        try b.AddMove(4, helios_ir.MachMove(src: rax, dst: s4, rep: helios_ir.Rep.Tagged))
        if seed != AllocSeed.NoReload {
            try b.AddMove(5, helios_ir.MachMove(src: s4, dst: rax, rep: helios_ir.Rep.Tagged))
        }
    }
    try b.AddRange(v1, 3, 7, v1loc)
    try b.AddRange(v2, 7, 8, rsi)
    try b.AddRange(v4, 1, if seed == AllocSeed.AddrAcross { 6 } else { 2 }, rsi)
    // v3: rdx on entry to b1 (point 10), rax from the move before i6 (point 12).
    try b.AddEdgeMove(0, helios_ir.MachMove(src: rax, dst: if seed == AllocSeed.WrongEdgeMove { rcx } else { rdx }, rep: helios_ir.Rep.Tagged))
    try b.AddRange(v3, 10, 12, rdx)
    try b.AddRange(v3, 12, 13, rax)
    try b.AddMove(12, helios_ir.MachMove(src: rdx, dst: rax, rep: helios_ir.Rep.Tagged))
    // The safepoint's stack map.
    if seed == AllocSeed.MapExtra {
        try b.AddStackMap(2, [helios_ir.MachMapSlot(slot: -4, index: false), helios_ir.MachMapSlot(slot: -5, index: false)][..])
    } else if seed != AllocSeed.MapMissing && seed != AllocSeed.RefInReg {
        try b.AddStackMap(2, [helios_ir.MachMapSlot(slot: -4, index: false)][..])
    }
    b.SetFrameSlots(1)
    alloc := try b.Finish(a)
    return AllocTest(f: f, alloc: alloc)
}

// The rows' first finding for `seed`'s allocation.
AllocTestRows(a: &Arena, seed: AllocSeed): layout.CompileError!?AllocFinding {
    t := try AllocTestBuild(a, seed)
    return try AllocFirstFinding(&t.f, &t.alloc, a)
}

// The checker's first finding for `seed`'s allocation.
AllocTestCheck(a: &Arena, seed: AllocSeed): layout.CompileError!?AllocCheckFinding {
    t := try AllocTestBuild(a, seed)
    return try AllocCheck(&t.f, &t.alloc, a)
}

// True when the rows' first finding is `row` at instruction `i`.
AllocTestRowIs(x: ?AllocFinding, row: AllocRow, i: u32): bool {
    f := x else { return false }
    return f.row == row && f.inst == i
}

// True when the checker's first finding is `kind`.
AllocTestCheckIs(x: ?AllocCheckFinding, kind: AllocCheckKind): bool {
    f := x else { return false }
    return f.kind == kind
}

test "L5-11 post-allocation rows and the allocation checker accept a correct allocation" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    t := try AllocTestBuild(&arena, AllocSeed.None)
    // The frame's one spill slot is -4 (keep the bound's sign explicitly).
    Assert(AllocSpillLow(&t.alloc) == -4 && AllocIsSpill(&t.alloc, -4) && !AllocIsSpill(&t.alloc, -5))
    Assert((try AllocFirstFinding(&t.f, &t.alloc, &arena)).IsNone())
    Assert((try AllocCheck(&t.f, &t.alloc, &arena)).IsNone())
    try VerifyAlloc(&t.f, &t.alloc, &arena)
    // The result's queries: ranges, moves, maps.
    Assert(t.alloc.LocationAt(0, 5).Same(helios_ir.Location.InSlot(-4)))
    Assert(t.alloc.LocationAt(0, 6).Same(helios_ir.Location.InGpr(helios_ir.Gpr.Rax)))
    Assert(t.alloc.LocationAt(2, 9).IsNone())
    Assert(t.alloc.MovesAt(4).Len() == 1 && t.alloc.MovesAt(5).Len() == 1 && t.alloc.MovesAt(6).Len() == 0)
    Assert(t.alloc.EdgeMoves(0).Len() == 1 && t.alloc.HasStackMap(2) && !t.alloc.HasStackMap(3))
    Assert(t.alloc.StackMap(2).Len() == 1 && t.alloc.FrameSlots() == 1)
}

test "L5-11 J26 post-allocation row: a missing or extra stack-map slot and an Addr across a safepoint are refused" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    Assert(AllocTestRowIs(try AllocTestRows(&arena, AllocSeed.MapMissing), AllocRow.J26Map, 2))
    Assert(AllocTestRowIs(try AllocTestRows(&arena, AllocSeed.MapExtra), AllocRow.J26MapExtra, 2))
    Assert(AllocTestRowIs(try AllocTestRows(&arena, AllocSeed.AddrAcross), AllocRow.J26Addr, 2))
    Assert(AllocTestRowIs(try AllocTestRows(&arena, AllocSeed.RefInReg), AllocRow.J26Map, 2))
    t := try AllocTestBuild(&arena, AllocSeed.MapMissing)
    var refused := false
    VerifyAlloc(&t.f, &t.alloc, &arena) else { refused = true }
    Assert(refused)
}

test "L5-11 J29 row: a reference in a register across a may-collect call, values in clobbered or caller-saved registers across calls" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    t := try AllocTestBuild(&arena, AllocSeed.RefInReg)
    Assert(AllocTestRowIs(try CheckJ29(&t.f, &t.alloc, &arena), AllocRow.J29Ref, 2))
    Assert(AllocTestRowIs(try AllocTestRows(&arena, AllocSeed.IntInCallerSaved), AllocRow.J29Call, 2))
    Assert(AllocTestRowIs(try AllocTestRows(&arena, AllocSeed.JsCall), AllocRow.J29Call, 2))
    Assert(AllocTestRowIs(try AllocTestRows(&arena, AllocSeed.Clobbered), AllocRow.J29Clobber, 2))
    Assert(AllocTestRowIs(try AllocTestRows(&arena, AllocSeed.ClobberedNoCall), AllocRow.J29Clobber, 3))
    Assert(AllocTestCheckIs(try AllocTestCheck(&arena, AllocSeed.ClobberedNoCall), AllocCheckKind.Param))
}

test "L7-16 allocation checker: a dropped reload, a wrong edge move, a broken fixed constraint, a lost reference" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    Assert(AllocTestCheckIs(try AllocTestCheck(&arena, AllocSeed.NoReload), AllocCheckKind.WrongValue))
    Assert(AllocTestCheckIs(try AllocTestCheck(&arena, AllocSeed.WrongEdgeMove), AllocCheckKind.Param))
    Assert(AllocTestCheckIs(try AllocTestCheck(&arena, AllocSeed.BadFixed), AllocCheckKind.Constraint))
    // A collection moves the reference the map does not name: the reload reads a stale slot.
    Assert(AllocTestCheckIs(try AllocTestCheck(&arena, AllocSeed.MapMissing), AllocCheckKind.WrongValue))
    // The int32 left in caller-saved rcx is gone after the shim call; in rbx it survives a shim but not a JS call.
    Assert(AllocTestCheckIs(try AllocTestCheck(&arena, AllocSeed.IntInCallerSaved), AllocCheckKind.WrongValue))
    Assert(AllocTestCheckIs(try AllocTestCheck(&arena, AllocSeed.JsCall), AllocCheckKind.WrongValue))
    Assert(AllocTestCheckIs(try AllocTestCheck(&arena, AllocSeed.Clobbered), AllocCheckKind.WrongValue))
}

test "L5-11 J26 and the checker accept a reference constant rematerialized after a safepoint instead of spilled" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var f := helios_ir.MachFunc.New(&arena, helios_ir.Abi.SysV)
    k := try f.AddVreg(helios_ir.Rep.Tagged, helios_ir.NoNode)
    c := try f.AddConst(0x7FF8_0000_0000_0001, helios_ir.Rep.Tagged)
    try f.SetVregConst(k, c)
    _ = try f.StartBlock(helios_ir.NoBlock)
    _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f.Def(k, helios_ir.Constraint.Reg)
    _ = try f.AddInst(2, 0, helios_ir.InstSafepoint | helios_ir.InstCallShim, helios_ir.RegSet.None())
    _ = try f.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f.Use(k, helios_ir.Constraint.Any)
    try f.Finish(&arena)
    var b := try helios_ir.MachAllocBuild.New(&arena, &f)
    try b.SetOperandLoc(&f, 0, 0, helios_ir.Location.InGpr(helios_ir.Gpr.Rax))
    try b.SetOperandLoc(&f, 2, 0, helios_ir.Location.OfConst(c))
    try b.AddRange(k, 1, 2, helios_ir.Location.InGpr(helios_ir.Gpr.Rax))
    alloc := try b.Finish(&arena)
    Assert((try AllocFirstFinding(&f, &alloc, &arena)).IsNone())
    Assert((try AllocCheck(&f, &alloc, &arena)).IsNone())
}

// ---- One value across one instruction ----

// i0 defines v (`rep`) at `def_at`; i1 has `flags` and `clobbers` and, when `late`, reads v late; i2, the
// terminator, reads v at `use_at` when `use`. v is at `def_at` over [1, 2), `across` over [2, 4) (none when `gap`)
// and `use_at` from 4, moved at point 2 and point 3 by moves of `move_rep` where the locations differ; i1 has stack
// map `map` when it is not empty; the frame has `frame_slots` spill slots.
view struct AllocCase {
    abi: helios_ir.Abi
    rep: helios_ir.Rep
    flags: u16
    clobbers: helios_ir.RegSet
    late: bool
    late_twice: bool
    use: bool
    def_at: helios_ir.Location
    across: helios_ir.Location
    use_at: helios_ir.Location
    move_rep: helios_ir.Rep
    gap: bool
    map: []helios_ir.MachMapSlot
    frame_slots: u32
}

// The shim-call case every test varies: a tagged value spilled to -4 across a collecting Win64 shim call, named by
// the map, reloaded into rax.
AllocCaseBase(): AllocCase {
    return AllocCase(
        abi: helios_ir.Abi.Win64,
        rep: helios_ir.Rep.Tagged,
        flags: helios_ir.InstSafepoint | helios_ir.InstCallShim,
        clobbers: helios_ir.RegSet.None(),
        late: false,
        late_twice: false,
        use: true,
        def_at: helios_ir.Location.InGpr(helios_ir.Gpr.Rax),
        across: helios_ir.Location.InSlot(-4),
        use_at: helios_ir.Location.InGpr(helios_ir.Gpr.Rax),
        move_rep: helios_ir.Rep.Tagged,
        gap: false,
        map: AllocMapS4,
        frame_slots: 1,
    )
}

const AllocMapS4: []helios_ir.MachMapSlot = [helios_ir.MachMapSlot(slot: -4, index: false)]
const AllocMapNone: []helios_ir.MachMapSlot = []
const AllocMapClosure: []helios_ir.MachMapSlot = [helios_ir.MachMapSlot(slot: helios_ir.SlotClosure, index: false)]
const AllocMapLumen: []helios_ir.MachMapSlot = [helios_ir.MachMapSlot(slot: helios_ir.SlotLumenFrame, index: false)]

// Builds case `c` (see `AllocCase`).
AllocCaseBuild(a: &Arena, c: &AllocCase): layout.CompileError!AllocTest from a {
    var f := helios_ir.MachFunc.New(a, c.abi)
    v := try f.AddVreg(c.rep, helios_ir.NoNode)
    _ = try f.StartBlock(helios_ir.NoBlock)
    _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f.Def(v, helios_ir.Constraint.Any)
    _ = try f.AddInst(2, 0, c.flags, c.clobbers)
    if c.late {
        op := helios_ir.MachOperand(vreg: v, kind: helios_ir.OperandKind.Use, pos: helios_ir.OperandPos.Late, constraint: helios_ir.Constraint.Any, aux: 0, loc: helios_ir.Location.None())
        try f.AddOperand(op)
        if c.late_twice {
            try f.AddOperand(op)
        }
    }
    _ = try f.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    if c.use {
        try f.Use(v, helios_ir.Constraint.Any)
    }
    try f.Finish(a)
    var b := try helios_ir.MachAllocBuild.New(a, &f)
    try b.SetOperandLoc(&f, 0, 0, c.def_at)
    if c.late {
        try b.SetOperandLoc(&f, 1, 0, c.across)
        if c.late_twice {
            try b.SetOperandLoc(&f, 1, 1, c.across)
        }
    }
    if c.use {
        try b.SetOperandLoc(&f, 2, 0, c.use_at)
    }
    try b.AddRange(v, 1, 2, c.def_at)
    if !c.gap {
        try b.AddRange(v, 2, 4, c.across)
    }
    try b.AddRange(v, 4, 5, c.use_at)
    if !c.across.Same(c.def_at) {
        try b.AddMove(2, helios_ir.MachMove(src: c.def_at, dst: c.across, rep: c.move_rep))
    }
    if !c.use_at.Same(c.across) {
        try b.AddMove(3, helios_ir.MachMove(src: c.across, dst: c.use_at, rep: c.move_rep))
    }
    if c.map.Len() > 0 {
        try b.AddStackMap(1, c.map)
    }
    b.SetFrameSlots(c.frame_slots)
    alloc := try b.Finish(a)
    return AllocTest(f: f, alloc: alloc)
}

// The rows' and the checker's first findings for case `c`.
struct AllocCaseResult {
    rows: ?AllocFinding
    check: ?AllocCheckFinding
}

AllocCaseRun(a: &Arena, c: &AllocCase): layout.CompileError!AllocCaseResult {
    t := try AllocCaseBuild(a, c)
    return AllocCaseResult(rows: try AllocFirstFinding(&t.f, &t.alloc, a), check: try AllocCheck(&t.f, &t.alloc, a))
}

test "review: the one-value case is accepted as built; the closure slot may be named with nothing there" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    base := AllocCaseBase()
    r := try AllocCaseRun(&arena, &base)
    Assert(r.rows.IsNone() && r.check.IsNone())
    // An int32 kept in callee-saved rbx across the shim, under a map naming only the closure slot.
    var c := AllocCaseBase()
    c.rep = helios_ir.Rep.Int32
    rbx := helios_ir.Location.InGpr(helios_ir.Gpr.Rbx)
    c.def_at = rbx
    c.across = rbx
    c.use_at = rbx
    c.move_rep = helios_ir.Rep.Int32
    c.map = AllocMapClosure
    r2 := try AllocCaseRun(&arena, &c)
    Assert(r2.rows.IsNone() && r2.check.IsNone())
}

test "review: a lazy exit's late use in a register the call clobbers fails the checker as well as J29" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var c := AllocCaseBase()
    c.rep = helios_ir.Rep.Int32
    c.flags = helios_ir.InstCallShim | helios_ir.InstLazyExit
    rcx := helios_ir.Location.InGpr(helios_ir.Gpr.Rcx)
    c.def_at = rcx
    c.across = rcx
    c.use_at = rcx
    c.late = true
    c.use = false
    c.move_rep = helios_ir.Rep.Int32
    c.map = AllocMapNone
    r := try AllocCaseRun(&arena, &c)
    Assert(AllocTestRowIs(r.rows, AllocRow.J29Call, 1))
    Assert(AllocTestCheckIs(r.check, AllocCheckKind.WrongValue))
}

test "review: a JS call is a safepoint even without the flag: J26 and the collection see it" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var c := AllocCaseBase()
    c.flags = helios_ir.InstCallJs
    c.map = AllocMapNone
    r := try AllocCaseRun(&arena, &c)
    Assert(AllocTestRowIs(r.rows, AllocRow.J26Map, 1))
    Assert(AllocTestCheckIs(r.check, AllocCheckKind.WrongValue))
}

test "review: a decoded address does not survive a modelled collection, even in a slot" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var c := AllocCaseBase()
    c.rep = helios_ir.Rep.Addr
    c.move_rep = helios_ir.Rep.Addr
    c.map = AllocMapNone
    r := try AllocCaseRun(&arena, &c)
    Assert(AllocTestRowIs(r.rows, AllocRow.J26Addr, 1))
    Assert(AllocTestCheckIs(r.check, AllocCheckKind.WrongValue))
}

test "review: a slot outside the frame's spill area is refused in a map and as a location" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    // The reference spilled to [rbp-16], the Lumen frame slot, under a map naming it.
    var c := AllocCaseBase()
    c.across = helios_ir.Location.InSlot(helios_ir.SlotLumenFrame)
    c.map = AllocMapLumen
    r := try AllocCaseRun(&arena, &c)
    Assert(AllocTestRowIs(r.rows, AllocRow.J26MapExtra, 1))
    Assert(AllocTestCheckIs(r.check, AllocCheckKind.Range))
    // A spill into the return address slot [rbp+8], and one below the frame's last spill slot.
    var d := AllocCaseBase()
    d.rep = helios_ir.Rep.Int32
    d.flags = 0
    d.map = AllocMapNone
    d.move_rep = helios_ir.Rep.Int32
    d.across = helios_ir.Location.InSlot(1)
    Assert(AllocTestCheckIs((try AllocCaseRun(&arena, &d)).check, AllocCheckKind.Range))
    d.across = helios_ir.Location.InSlot(-5)
    Assert(AllocTestCheckIs((try AllocCaseRun(&arena, &d)).check, AllocCheckKind.Range))
}

test "review: pinned registers are never locations; r11 and xmm15 only inside a move run" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var c := AllocCaseBase()
    c.rep = helios_ir.Rep.Int32
    c.flags = 0
    c.map = AllocMapNone
    c.move_rep = helios_ir.Rep.Int32
    // The value written into r14, the cage base (its range there is refused first).
    r14 := helios_ir.Location.InGpr(helios_ir.Gpr.R14)
    c.def_at = r14
    c.across = r14
    c.use_at = r14
    Assert(AllocTestCheckIs((try AllocCaseRun(&arena, &c)).check, AllocCheckKind.Range))
    // A value kept in r11 over an instruction, and one moved into r15.
    rax := helios_ir.Location.InGpr(helios_ir.Gpr.Rax)
    c.def_at = rax
    c.use_at = rax
    c.across = helios_ir.Location.InGpr(helios_ir.Gpr.R11)
    Assert(AllocTestCheckIs((try AllocCaseRun(&arena, &c)).check, AllocCheckKind.Range))
    c.across = helios_ir.Location.InGpr(helios_ir.Gpr.R15)
    Assert(AllocTestCheckIs((try AllocCaseRun(&arena, &c)).check, AllocCheckKind.Range))
}

test "review: a move of another representation does not carry the value (a 32-bit move truncates a tagged word)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var c := AllocCaseBase()
    c.flags = 0
    c.map = AllocMapNone
    c.across = helios_ir.Location.InGpr(helios_ir.Gpr.Rbx)
    c.use_at = helios_ir.Location.InGpr(helios_ir.Gpr.Rbx)
    c.move_rep = helios_ir.Rep.Int32
    Assert(AllocTestCheckIs((try AllocCaseRun(&arena, &c)).check, AllocCheckKind.WrongValue))
    c.move_rep = helios_ir.Rep.Tagged
    Assert((try AllocCaseRun(&arena, &c)).check.IsNone())
}

test "review: a vector in a callee-saved XMM register across a Win64 shim call is refused (vzeroupper, 128-bit saves)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var c := AllocCaseBase()
    c.rep = helios_ir.Rep.Vec
    c.flags = helios_ir.InstCallShim
    x6 := helios_ir.Location.InXmm(6)
    c.def_at = x6
    c.across = x6
    c.use_at = x6
    c.move_rep = helios_ir.Rep.Vec
    c.map = AllocMapNone
    r := try AllocCaseRun(&arena, &c)
    Assert(AllocTestRowIs(r.rows, AllocRow.J29Call, 1))
    Assert(AllocTestCheckIs(r.check, AllocCheckKind.WrongValue))
    // A double there survives.
    c.rep = helios_ir.Rep.Float64
    c.move_rep = helios_ir.Rep.Float64
    r2 := try AllocCaseRun(&arena, &c)
    Assert(r2.rows.IsNone() && r2.check.IsNone())
}

test "review: J29 refuses a value live across a call with no location there" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var c := AllocCaseBase()
    c.rep = helios_ir.Rep.Int32
    c.flags = helios_ir.InstCallShim
    rbx := helios_ir.Location.InGpr(helios_ir.Gpr.Rbx)
    c.def_at = rbx
    c.across = rbx
    c.use_at = rbx
    c.move_rep = helios_ir.Rep.Int32
    c.map = AllocMapNone
    c.gap = true
    Assert(AllocTestRowIs((try AllocCaseRun(&arena, &c)).rows, AllocRow.J29Lost, 1))
    c.gap = false
    Assert((try AllocCaseRun(&arena, &c)).rows.IsNone())
}

// ---- Shapes the one-value case cannot express ----

test "review: an early def at a safepoint is live across it (J26), and may share no register with a use" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    rax := helios_ir.Location.InGpr(helios_ir.Gpr.Rax)
    // i0, a collecting shim call, defines reference v early in rax; i1 returns it.
    var f := helios_ir.MachFunc.New(&arena, helios_ir.Abi.SysV)
    v := try f.AddVreg(helios_ir.Rep.Tagged, helios_ir.NoNode)
    _ = try f.StartBlock(helios_ir.NoBlock)
    _ = try f.AddInst(1, 0, helios_ir.InstSafepoint | helios_ir.InstCallShim, helios_ir.RegSet.None())
    try f.DefEarly(v)
    _ = try f.AddInst(2, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f.Use(v, helios_ir.Constraint.Any)
    try f.Finish(&arena)
    var b := try helios_ir.MachAllocBuild.New(&arena, &f)
    try b.SetOperandLoc(&f, 0, 0, rax)
    try b.SetOperandLoc(&f, 1, 0, rax)
    try b.AddRange(v, 0, 3, rax)
    alloc := try b.Finish(&arena)
    Assert(AllocTestRowIs(try AllocFirstFinding(&f, &alloc, &arena), AllocRow.J26Map, 0))
    // i1 reads u in rax and writes early def w in rax too.
    var g := helios_ir.MachFunc.New(&arena, helios_ir.Abi.SysV)
    u := try g.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    w := try g.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    _ = try g.StartBlock(helios_ir.NoBlock)
    _ = try g.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try g.Def(u, helios_ir.Constraint.Reg)
    _ = try g.AddInst(2, 0, 0, helios_ir.RegSet.None())
    try g.Use(u, helios_ir.Constraint.Reg)
    try g.DefEarly(w)
    _ = try g.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try g.Use(w, helios_ir.Constraint.Reg)
    try g.Finish(&arena)
    var c := try helios_ir.MachAllocBuild.New(&arena, &g)
    try c.SetOperandLoc(&g, 0, 0, rax)
    try c.SetOperandLoc(&g, 1, 0, rax)
    try c.SetOperandLoc(&g, 1, 1, rax)
    try c.SetOperandLoc(&g, 2, 0, rax)
    try c.AddRange(u, 1, 3, rax)
    try c.AddRange(w, 2, 5, rax)
    galloc := try c.Finish(&arena)
    Assert(AllocTestCheckIs(try AllocCheck(&g, &galloc, &arena), AllocCheckKind.Constraint))
}

test "review: a late use may share no register with a late def of the same instruction" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    rax := helios_ir.Location.InGpr(helios_ir.Gpr.Rax)
    var f := helios_ir.MachFunc.New(&arena, helios_ir.Abi.SysV)
    u := try f.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    w := try f.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    _ = try f.StartBlock(helios_ir.NoBlock)
    _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f.Def(u, helios_ir.Constraint.Reg)
    _ = try f.AddInst(2, 0, 0, helios_ir.RegSet.None())
    try f.UseLate(u)
    try f.Def(w, helios_ir.Constraint.Reg)
    _ = try f.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f.Use(w, helios_ir.Constraint.Reg)
    try f.Finish(&arena)
    var b := try helios_ir.MachAllocBuild.New(&arena, &f)
    try b.SetOperandLoc(&f, 0, 0, rax)
    try b.SetOperandLoc(&f, 1, 0, rax)
    try b.SetOperandLoc(&f, 1, 1, rax)
    try b.SetOperandLoc(&f, 2, 0, rax)
    try b.AddRange(u, 1, 4, rax)
    try b.AddRange(w, 3, 5, rax)
    alloc := try b.Finish(&arena)
    Assert(AllocTestCheckIs(try AllocCheck(&f, &alloc, &arena), AllocCheckKind.WrongValue))
}

test "review: moves on a critical edge are refused; the entry block's parameters hold on entry" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    rax := helios_ir.Location.InGpr(helios_ir.Gpr.Rax)
    rcx := helios_ir.Location.InGpr(helios_ir.Gpr.Rcx)
    rdi := helios_ir.Location.InGpr(helios_ir.Gpr.Rdi)
    // b0(e in rdi): i0 defines v in rax; i1 branches to b1 (v) and b2. b2: i2 jumps to b1 (v). b1(p in rcx): i3 uses
    // p and e. The edge b0 -> b1 is critical (b0 has two successors, b1 two predecessors).
    var f := helios_ir.MachFunc.New(&arena, helios_ir.Abi.SysV)
    e := try f.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    v := try f.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    p := try f.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    _ = try f.StartBlock(helios_ir.NoBlock)
    try f.AddParam(e)
    _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f.Def(v, helios_ir.Constraint.Reg)
    _ = try f.AddInst(2, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    e01 := try f.AddSucc(2, [v][..])
    _ = try f.AddSucc(1, helios_ir.NoInputs)
    _ = try f.StartBlock(helios_ir.NoBlock)
    _ = try f.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    e21 := try f.AddSucc(2, [v][..])
    _ = try f.StartBlock(helios_ir.NoBlock)
    try f.AddParam(p)
    _ = try f.AddInst(4, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f.Use(p, helios_ir.Constraint.Reg)
    try f.Use(e, helios_ir.Constraint.Reg)
    try f.Finish(&arena)
    // With the moves on the critical edge, and with the target's parameter where the source has it (no moves).
    for critical in [true, false] {
        var b := try helios_ir.MachAllocBuild.New(&arena, &f)
        ploc := if critical { rcx } else { rax }
        try b.SetOperandLoc(&f, 0, 0, rax)
        try b.SetOperandLoc(&f, 3, 0, ploc)
        try b.SetOperandLoc(&f, 3, 1, rdi)
        try b.AddRange(e, 0, 8, rdi)
        try b.AddRange(v, 1, 6, rax)
        try b.AddRange(p, 6, 8, ploc)
        if critical {
            try b.AddEdgeMove(e01, helios_ir.MachMove(src: rax, dst: rcx, rep: helios_ir.Rep.Int32))
            try b.AddEdgeMove(e21, helios_ir.MachMove(src: rax, dst: rcx, rep: helios_ir.Rep.Int32))
        }
        alloc := try b.Finish(&arena)
        x := try AllocCheck(&f, &alloc, &arena)
        Assert(if critical { AllocTestCheckIs(x, AllocCheckKind.Constraint) } else { x.IsNone() })
    }
}

test "review: x / x and x % x under the lift's constraints: copy into rax before, the late divisor stays put" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    rax := helios_ir.Location.InGpr(helios_ir.Gpr.Rax)
    rbx := helios_ir.Location.InGpr(helios_ir.Gpr.Rbx)
    rdx := helios_ir.Location.InGpr(helios_ir.Gpr.Rdx)
    // i0 defines x in rbx; i1 divides x by x (dividend fixed in rax early, divisor late in a register, def fixed in rax
    // for a quotient, rdx for a remainder, the other one clobbered); i2 returns the result and uses x again.
    for remainder in [false, true] {
        var f := helios_ir.MachFunc.New(&arena, helios_ir.Abi.SysV)
        x := try f.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
        d := try f.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
        _ = try f.StartBlock(helios_ir.NoBlock)
        _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
        try f.Def(x, helios_ir.Constraint.Reg)
        out := if remainder { rdx } else { rax }
        clob := if remainder { helios_ir.RegSet.OfGpr(helios_ir.Gpr.Rax) } else { helios_ir.RegSet.OfGpr(helios_ir.Gpr.Rdx) }
        _ = try f.AddInst(2, 0, 0, clob)
        try f.UseFixed(x, rax)
        try f.UseLate(x)
        try f.DefFixed(d, out)
        _ = try f.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
        try f.Use(d, helios_ir.Constraint.Reg)
        try f.Use(x, helios_ir.Constraint.Reg)
        try f.Finish(&arena)
        var b := try helios_ir.MachAllocBuild.New(&arena, &f)
        try b.SetOperandLoc(&f, 0, 0, rbx)
        try b.SetOperandLoc(&f, 1, 0, rax)
        try b.SetOperandLoc(&f, 1, 1, rbx)
        try b.SetOperandLoc(&f, 1, 2, out)
        try b.SetOperandLoc(&f, 2, 0, out)
        try b.SetOperandLoc(&f, 2, 1, rbx)
        // The required shape: a copy into rax at point 2 that leaves rbx holding x; x's range is rax at the early
        // point only and rbx again from the late point on, with no move back.
        try b.AddMove(2, helios_ir.MachMove(src: rbx, dst: rax, rep: helios_ir.Rep.Int32))
        try b.AddRange(x, 1, 2, rbx)
        try b.AddRange(x, 2, 3, rax)
        try b.AddRange(x, 3, 5, rbx)
        try b.AddRange(d, 3, 5, out)
        alloc := try b.Finish(&arena)
        Assert((try AllocFirstFinding(&f, &alloc, &arena)).IsNone())
        Assert((try AllocCheck(&f, &alloc, &arena)).IsNone())
    }
}

// i0 defines tagged v in rax, i1 returns it; one extra move at point 2 writes `dst`.
AllocStrayMove(a: &Arena, dst: helios_ir.Location): layout.CompileError!?AllocCheckFinding {
    rax := helios_ir.Location.InGpr(helios_ir.Gpr.Rax)
    var f := helios_ir.MachFunc.New(a, helios_ir.Abi.SysV)
    v := try f.AddVreg(helios_ir.Rep.Tagged, helios_ir.NoNode)
    _ = try f.StartBlock(helios_ir.NoBlock)
    _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f.Def(v, helios_ir.Constraint.Reg)
    _ = try f.AddInst(2, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f.Use(v, helios_ir.Constraint.Reg)
    try f.Finish(a)
    var b := try helios_ir.MachAllocBuild.New(a, &f)
    try b.SetOperandLoc(&f, 0, 0, rax)
    try b.SetOperandLoc(&f, 1, 0, rax)
    try b.AddRange(v, 1, 3, rax)
    try b.AddMove(2, helios_ir.MachMove(src: rax, dst: dst, rep: helios_ir.Rep.Tagged))
    b.SetFrameSlots(1)
    alloc := try b.Finish(a)
    return try AllocCheck(&f, &alloc, a)
}

test "review: a move into a pinned register or outside the frame is refused where no range names it; a def into the closure slot too" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    Assert(AllocTestCheckIs(try AllocStrayMove(&arena, helios_ir.Location.InGpr(helios_ir.Gpr.R15)), AllocCheckKind.Constraint))
    Assert(AllocTestCheckIs(try AllocStrayMove(&arena, helios_ir.Location.InSlot(1)), AllocCheckKind.Constraint))
    Assert(AllocTestCheckIs(try AllocStrayMove(&arena, helios_ir.Location.InSlot(helios_ir.SlotClosure)), AllocCheckKind.Constraint))
    Assert((try AllocStrayMove(&arena, helios_ir.Location.InSlot(-4))).IsNone())
    // The closure slot may be read, never written: a def there.
    var c := AllocCaseBase()
    c.flags = 0
    c.map = AllocMapNone
    closure := helios_ir.Location.InSlot(helios_ir.SlotClosure)
    c.def_at = closure
    c.across = closure
    c.use_at = closure
    Assert(AllocTestCheckIs((try AllocCaseRun(&arena, &c)).check, AllocCheckKind.Constraint))
}

// Two distinct values swap places. The scratch is valid in the swap's one move run, not in a later run.
AllocSwap(a: &Arena, split: bool, skip_save: bool): layout.CompileError!?AllocCheckFinding {
    rep := helios_ir.Rep.Int32
    rax := helios_ir.Location.InGpr(helios_ir.Gpr.Rax)
    rbx := helios_ir.Location.InGpr(helios_ir.Gpr.Rbx)
    r11 := helios_ir.Location.InGpr(helios_ir.Gpr.R11)
    var f := helios_ir.MachFunc.New(a, helios_ir.Abi.Win64)
    x := try f.AddVreg(rep, helios_ir.NoNode)
    y := try f.AddVreg(rep, helios_ir.NoNode)
    _ = try f.StartBlock(helios_ir.NoBlock)
    _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f.Def(x, helios_ir.Constraint.Reg)
    try f.Def(y, helios_ir.Constraint.Reg)
    _ = try f.AddInst(2, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f.Use(x, helios_ir.Constraint.Reg)
    try f.Use(y, helios_ir.Constraint.Reg)
    try f.Finish(a)
    var b := try helios_ir.MachAllocBuild.New(a, &f)
    try b.SetOperandLoc(&f, 0, 0, rax)
    try b.SetOperandLoc(&f, 0, 1, rbx)
    try b.SetOperandLoc(&f, 1, 0, rbx)
    try b.SetOperandLoc(&f, 1, 1, rax)
    try b.AddRange(x, 1, 2, rax)
    try b.AddRange(y, 1, 2, rbx)
    try b.AddRange(x, 2, 3, rbx)
    try b.AddRange(y, 2, 3, rax)
    if !skip_save {
        point: u32 = if split { 1 } else { 2 }
        try b.AddMove(point, helios_ir.MachMove(src: rax, dst: r11, rep: rep))
        try b.AddMove(2, helios_ir.MachMove(src: rbx, dst: rax, rep: rep))
        try b.AddMove(2, helios_ir.MachMove(src: r11, dst: rbx, rep: rep))
    } else {
        try b.AddMove(2, helios_ir.MachMove(src: rbx, dst: rax, rep: rep))
        try b.AddMove(2, helios_ir.MachMove(src: rax, dst: rbx, rep: rep))
    }
    alloc := try b.Finish(a)
    return try AllocCheck(&f, &alloc, a)
}

test "HI1 allocation checker: a parallel swap needs its save, and r11 cannot keep it across move runs" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    Assert((try AllocSwap(&arena, false, false)).IsNone())
    Assert(AllocTestCheckIs(try AllocSwap(&arena, false, true), AllocCheckKind.WrongValue))
    Assert(AllocTestCheckIs(try AllocSwap(&arena, true, false), AllocCheckKind.WrongValue))
}

test "HI1 allocation J26: two recipes naming one late vreg cannot justify an extra stack-map slot" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var c := AllocCaseBase()
    c.late = true
    c.late_twice = true
    c.use = false
    c.frame_slots = 2
    c.use_at = c.across
    t := try AllocCaseRun(&arena, &c)
    Assert(t.rows.IsNone() && t.check.IsNone())
    extra := [helios_ir.MachMapSlot(slot: -4, index: false), helios_ir.MachMapSlot(slot: -5, index: false)]
    c.map = extra[..]
    Assert(AllocTestRowIs((try AllocCaseRun(&arena, &c)).rows, AllocRow.J26MapExtra, 1))
}

test "HI1 allocation checker refuses a frame slot beyond encodable byte offsets" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    // This signed slot number cannot be multiplied by 8 into an x64 displacement.
    _ = AllocStrayMove(&arena, helios_ir.Location.InSlot(-2147483648)) else e {
        Assert(e.kind == layout.CompileErrorKind.Internal)
        return
    }
    Assert(false)
}

// A vector survives a scalar store only when its spill's other eight-byte slot is also untouched.
AllocVecAlias(a: &Arena, vec_slot: i32, scalar_slot: i32): layout.CompileError!?AllocCheckFinding {
    var f := helios_ir.MachFunc.New(a, helios_ir.Abi.Win64)
    v := try f.AddVreg(helios_ir.Rep.Vec, helios_ir.NoNode)
    w := try f.AddVreg(helios_ir.Rep.Word64, helios_ir.NoNode)
    _ = try f.StartBlock(helios_ir.NoBlock)
    _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f.Def(v, helios_ir.Constraint.Any)
    _ = try f.AddInst(2, 0, 0, helios_ir.RegSet.None())
    try f.Def(w, helios_ir.Constraint.Any)
    _ = try f.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f.Use(v, helios_ir.Constraint.Any)
    try f.Finish(a)
    var b := try helios_ir.MachAllocBuild.New(a, &f)
    vec := helios_ir.Location.InSlot(vec_slot)
    scalar := helios_ir.Location.InSlot(scalar_slot)
    try b.SetOperandLoc(&f, 0, 0, vec)
    try b.SetOperandLoc(&f, 1, 0, scalar)
    try b.SetOperandLoc(&f, 2, 0, vec)
    try b.AddRange(v, 1, 5, vec)
    try b.AddRange(w, 3, 4, scalar)
    b.SetFrameSlots(4)
    alloc := try b.Finish(a)
    return try AllocCheck(&f, &alloc, a)
}

test "HI1 allocation checker: a vector spill occupies both aligned slots" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    Assert((try AllocVecAlias(&arena, -6, -4)).IsNone())
    Assert(AllocTestCheckIs(try AllocVecAlias(&arena, -6, -5), AllocCheckKind.WrongValue))
    Assert(AllocTestCheckIs(try AllocVecAlias(&arena, -7, -4), AllocCheckKind.Range))
    Assert(AllocTestCheckIs(try AllocVecAlias(&arena, -4, -6), AllocCheckKind.Range))
}

test "HI1 allocation checker and J29: an explicit Win64 r13 clobber defeats callee-saved status" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var c := AllocCaseBase()
    c.rep = helios_ir.Rep.Word64
    c.move_rep = c.rep
    c.flags = helios_ir.InstCallShim
    c.map = AllocMapNone
    c.def_at = helios_ir.Location.InGpr(helios_ir.Gpr.R13)
    c.across = c.def_at
    c.use_at = helios_ir.Location.InGpr(helios_ir.Gpr.Rbx)
    t := try AllocCaseRun(&arena, &c)
    Assert(t.rows.IsNone() && t.check.IsNone())
    c.clobbers = helios_ir.RegSet.OfGpr(helios_ir.Gpr.R13)
    broken := try AllocCaseRun(&arena, &c)
    Assert(AllocTestRowIs(broken.rows, AllocRow.J29Clobber, 1))
    Assert(AllocTestCheckIs(broken.check, AllocCheckKind.WrongValue))
}
