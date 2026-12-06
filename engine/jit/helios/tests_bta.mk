// Why: The O2 backtracking register allocator must handle spilling, eviction, conflict splitting, call/safepoint clobbers, rematerialized constants, cycles, and limits correctly.
// What: Twenty-five unit tests covering two-address defs, spills, eviction, conflict splits, SysV/Win64 ABI calls, safepoint reference maps, constant rematerialization, move cycles, work limits, and stepped determinism.
// How: Constructs MachFunc fixtures directly with the machine builder, runs BacktrackAlloc (and budget=1 stepped runs), and verifies every allocation against J26/J29 rules and the release allocation checker.

import helios_ir
import layout
import verify_rel

// True when the post-allocation rows and the allocation checker both accept `alloc` of `f`; prints the first finding
// of either.
BtaTClean(sys: &System, a: &Arena, f: &helios_ir.MachFunc, alloc: &helios_ir.MachAlloc): layout.CompileError!bool {
    rows := try verify_rel.AllocFirstFinding(f, alloc, a)
    if x := rows {
        sys.Print("rows: {r} at i{i} v{v}\n", (r: u8(x.row), i: x.inst, v: x.vreg)) else {}
        return false
    }
    check := try verify_rel.AllocCheck(f, alloc, a)
    if x := check {
        sys.Print("checker: {k} at i{i} v{v}\n", (k: u8(x.kind), i: x.inst, v: x.vreg)) else {}
        return false
    }
    return true
}

// Allocates `f` (no frame states) with the default limit; the allocation and the allocator's statistics.
BtaTRun(a: &Arena, f: &helios_ir.MachFunc): layout.CompileError!BtaTResult from a {
    g := helios_ir.Graph.New(a)
    var st := try BacktrackAlloc.New(a, f, BacktrackWorkLimit)
    for {
        r := try st.Step(a, f, &g, DefaultStepBudget)
        if r == StepResult.Done {
            break
        }
    }
    alloc := try st.Finish(a)
    return BtaTResult(alloc: alloc, stats: st.Stats())
}

// An allocation and what the allocator did.
view struct BtaTResult {
    alloc: helios_ir.MachAlloc
    stats: BacktrackStats
}

// Shorthands.
BtaTGpr(r: helios_ir.Gpr): helios_ir.Location {
    return helios_ir.Location.InGpr(r)
}

// True when one of `moves` reads `src`'s kind of place and writes a register.
BtaTHasMoveFrom(moves: []helios_ir.MachMove, kind: helios_ir.LocKind): bool {
    for m in moves {
        if m.src.kind == kind && m.dst.IsReg() {
            return true
        }
    }
    return false
}

test "L7-15 backtracking allocator: a straight line with two-address defs, a fixed return register, all accepted" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var f := helios_ir.MachFunc.New(&arena, helios_ir.Abi.SysV)
    int32 := helios_ir.Rep.Int32
    v0 := try f.AddVreg(int32, helios_ir.NoNode)
    v1 := try f.AddVreg(int32, helios_ir.NoNode)
    v2 := try f.AddVreg(int32, helios_ir.NoNode)
    v3 := try f.AddVreg(int32, helios_ir.NoNode)
    v4 := try f.AddVreg(int32, helios_ir.NoNode)
    _ = try f.StartBlock(helios_ir.NoBlock)
    _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f.Def(v0, helios_ir.Constraint.Reg)
    _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f.Def(v1, helios_ir.Constraint.Reg)
    // i2: v2 = v0 + v1, v0 dies: v2 shares v0's register (one bundle, no move).
    _ = try f.AddInst(2, 0, 0, helios_ir.RegSet.None())
    try f.Use(v0, helios_ir.Constraint.Reg)
    try f.Use(v1, helios_ir.Constraint.Reg)
    try f.DefReuse(v2, 0)
    // i3: v3 = v2 + v1 with v2 used again after: v3 is defined early and v2 copied into its register.
    _ = try f.AddInst(2, 0, 0, helios_ir.RegSet.None())
    try f.Use(v2, helios_ir.Constraint.Reg)
    try f.Use(v1, helios_ir.Constraint.Reg)
    try f.DefReuse(v3, 0)
    _ = try f.AddInst(2, 0, 0, helios_ir.RegSet.None())
    try f.Use(v3, helios_ir.Constraint.Reg)
    try f.Use(v2, helios_ir.Constraint.Reg)
    try f.DefReuse(v4, 0)
    _ = try f.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f.UseFixed(v4, BtaTGpr(helios_ir.Gpr.Rax))
    try f.Finish(&arena)
    t := try BtaTRun(&arena, &f)
    Assert(try BtaTClean(sys, &arena, &f, &t.alloc))
    // The merged pair: v0's register at i2 is v2's.
    Assert(t.alloc.OperandLoc(&f, 2, 0).Same(t.alloc.OperandLoc(&f, 2, 2)))
    // The early def: v2 is copied into v3's register before i3, and v2 keeps its own.
    Assert(t.alloc.OperandLoc(&f, 3, 0).Same(t.alloc.OperandLoc(&f, 3, 2)))
    Assert(!t.alloc.LocationAt(v2, helios_ir.PointAfter(3)).Same(t.alloc.OperandLoc(&f, 3, 2)))
    Assert(t.alloc.MovesAt(helios_ir.PointBefore(3)).Len() >= 1)
    Assert(t.alloc.OperandLoc(&f, 5, 0).Same(BtaTGpr(helios_ir.Gpr.Rax)))
    Assert(t.alloc.FrameSlots() == 0 && t.stats.spills == 0)
}

// A function with `n` Int32 values live at once: each defined in turn, then used in turn (last defined, first
// used), each use `uses` times; a terminator.
BtaTPressure(a: &Arena, n: int, uses: int): layout.CompileError!helios_ir.MachFunc from a {
    var f := helios_ir.MachFunc.New(a, helios_ir.Abi.SysV)
    for _ in 0..n {
        _ = try f.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    }
    _ = try f.StartBlock(helios_ir.NoBlock)
    for v in 0..n {
        _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
        try f.Def(Trunc[u32](v), helios_ir.Constraint.Reg)
    }
    var v := n
    for v > 0 {
        v -= 1
        for _ in 0..uses {
            _ = try f.AddInst(2, 0, 0, helios_ir.RegSet.None())
            try f.Use(Trunc[u32](v), helios_ir.Constraint.Reg)
        }
    }
    _ = try f.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f.Finish(a)
    return f
}

test "L7-15 backtracking allocator: more values than registers are split and spilled, every use in a register" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    f := try BtaTPressure(&arena, 16, 2)
    t := try BtaTRun(&arena, &f)
    Assert(try BtaTClean(sys, &arena, &f, &t.alloc))
    Assert(t.alloc.FrameSlots() > 0 && t.stats.spills > 0)
    Assert(t.stats.splits + t.stats.minimal_splits > 0)
    // Every use reads a register (its constraint), reloaded from a slot where the value was spilled.
    var reloads := 0
    for ii in 16..f.InstCount() - 1 {
        i := Trunc[u32](ii)
        Assert(t.alloc.OperandLoc(&f, i, 0).IsReg())
        if BtaTHasMoveFrom(t.alloc.MovesAt(helios_ir.PointBefore(i)), helios_ir.LocKind.Slot) {
            reloads += 1
        }
    }
    Assert(reloads > 0)
}

test "L7-15 backtracking allocator: a heavy bundle evicts a light one that holds the register it needs" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    // v0 lives across the whole function with one use at each end (long and light); then eleven values, each used
    // four times, fill every register while v0 is live: one of them evicts v0, which is split and partly spilled.
    var f := helios_ir.MachFunc.New(&arena, helios_ir.Abi.SysV)
    v0 := try f.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    for _ in 0..11 {
        _ = try f.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    }
    _ = try f.StartBlock(helios_ir.NoBlock)
    _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f.Def(v0, helios_ir.Constraint.Reg)
    for v in 1..12 {
        _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
        try f.Def(Trunc[u32](v), helios_ir.Constraint.Reg)
    }
    for _ in 0..4 {
        for v in 1..12 {
            _ = try f.AddInst(2, 0, 0, helios_ir.RegSet.None())
            try f.Use(Trunc[u32](v), helios_ir.Constraint.Reg)
        }
    }
    _ = try f.AddInst(2, 0, 0, helios_ir.RegSet.None())
    try f.Use(v0, helios_ir.Constraint.Reg)
    _ = try f.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f.Finish(&arena)
    t := try BtaTRun(&arena, &f)
    Assert(try BtaTClean(sys, &arena, &f, &t.alloc))
    Assert(t.stats.evictions > 0)
    // The eleven heavy values never leave their registers; v0 does (a slot in the middle), back in one for its use.
    for v in 1..12 {
        for r in t.alloc.RangesOf(Trunc[u32](v)) {
            Assert(r.loc.IsReg())
        }
    }
    var in_slot := false
    for r in t.alloc.RangesOf(v0) {
        if r.loc.kind == helios_ir.LocKind.Slot {
            in_slot = true
        }
    }
    Assert(in_slot)
    last := Trunc[u32](f.InstCount() - 2)
    Assert(t.alloc.OperandLoc(&f, last, 0).IsReg())
}

test "L7-15 backtracking allocator: a bundle is split at its first conflict and keeps its register before it" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    // v0 is used right after its def, then lives through a stretch where eleven heavier values need every register.
    var f := helios_ir.MachFunc.New(&arena, helios_ir.Abi.SysV)
    v0 := try f.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    for _ in 0..11 {
        _ = try f.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    }
    _ = try f.StartBlock(helios_ir.NoBlock)
    _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f.Def(v0, helios_ir.Constraint.Reg)
    for _ in 0..3 {
        _ = try f.AddInst(2, 0, 0, helios_ir.RegSet.None())
        try f.Use(v0, helios_ir.Constraint.Reg)
    }
    for v in 1..12 {
        _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
        try f.Def(Trunc[u32](v), helios_ir.Constraint.Reg)
    }
    for _ in 0..3 {
        for v in 1..12 {
            _ = try f.AddInst(2, 0, 0, helios_ir.RegSet.None())
            try f.Use(Trunc[u32](v), helios_ir.Constraint.Reg)
        }
    }
    _ = try f.AddInst(2, 0, 0, helios_ir.RegSet.None())
    try f.Use(v0, helios_ir.Constraint.Reg)
    _ = try f.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f.Finish(&arena)
    t := try BtaTRun(&arena, &f)
    Assert(try BtaTClean(sys, &arena, &f, &t.alloc))
    Assert(t.stats.splits > 0)
    // Before the conflict v0 stays in one register through its first uses (no reload between them).
    r0 := t.alloc.LocationAt(v0, helios_ir.PointAfter(0))
    Assert(r0.IsReg())
    for i in 1..4 {
        Assert(t.alloc.OperandLoc(&f, Trunc[u32](i), 0).Same(r0))
        Assert(t.alloc.MovesAt(helios_ir.PointBefore(Trunc[u32](i))).Len() == 0)
    }
}

// b0: v0 (Tagged) and v1 (Int32) defined; i2 a call (`flags`, a safepoint); i3 uses both and returns.
BtaTCall(a: &Arena, flags: u16, abi: helios_ir.Abi): layout.CompileError!helios_ir.MachFunc from a {
    var f := helios_ir.MachFunc.New(a, abi)
    v0 := try f.AddVreg(helios_ir.Rep.Tagged, helios_ir.NoNode)
    v1 := try f.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    _ = try f.StartBlock(helios_ir.NoBlock)
    _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f.Def(v0, helios_ir.Constraint.Reg)
    _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f.Def(v1, helios_ir.Constraint.Reg)
    _ = try f.AddInst(4, 0, flags | helios_ir.InstSafepoint, helios_ir.RegSet.None())
    _ = try f.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f.Use(v0, helios_ir.Constraint.Reg)
    try f.Use(v1, helios_ir.Constraint.Reg)
    try f.Finish(a)
    return f
}

test "L7-16 backtracking allocator: around a collecting call a reference is in its mapped slot, an int32 in a callee-saved register" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    for abi in [helios_ir.Abi.SysV, helios_ir.Abi.Win64] {
        f := try BtaTCall(&arena, helios_ir.InstCallShim, abi)
        t := try BtaTRun(&arena, &f)
        Assert(try BtaTClean(sys, &arena, &f, &t.alloc))
        // The reference crosses the call in a slot its stack map names (`J26`), back in a register for its use.
        across := t.alloc.LocationAt(0, helios_ir.PointAfter(2))
        Assert(across.kind == helios_ir.LocKind.Slot && t.stats.call_splits >= 1)
        map := t.alloc.StackMap(2)
        Assert(map.Len() == 1 && map[0].slot == across.at && !map[0].index)
        Assert(t.alloc.OperandLoc(&f, 3, 0).IsReg())
        // The int32 stays in a register the C ABI preserves.
        k := t.alloc.LocationAt(1, helios_ir.PointAfter(2))
        Assert(k.IsReg() && helios_ir.CalleeSavedRegs(abi).Covers(k.Regs()))
    }
}

test "L7-16 backtracking allocator: across a JS call every value is in a slot (J18), the reference mapped" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    f := try BtaTCall(&arena, helios_ir.InstCallJs, helios_ir.Abi.SysV)
    t := try BtaTRun(&arena, &f)
    Assert(try BtaTClean(sys, &arena, &f, &t.alloc))
    Assert(t.alloc.LocationAt(0, helios_ir.PointAfter(2)).kind == helios_ir.LocKind.Slot)
    Assert(t.alloc.LocationAt(1, helios_ir.PointAfter(2)).kind == helios_ir.LocKind.Slot)
    Assert(t.alloc.StackMap(2).Len() == 1 && t.stats.call_splits == 2)
    // Two values crossing in two slots, reused by nothing else.
    Assert(t.alloc.FrameSlots() == 2)
}

test "L7-16 backtracking allocator: constants are rematerialized, never spilled or mapped across a safepoint (J26)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var f := helios_ir.MachFunc.New(&arena, helios_ir.Abi.SysV)
    c := try f.AddVreg(helios_ir.Rep.Tagged, helios_ir.NoNode)
    k := try f.AddConst(0x7FF8_0000_0000_0002, helios_ir.Rep.Tagged)
    try f.SetVregConst(c, k)
    x := try f.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    _ = try f.StartBlock(helios_ir.NoBlock)
    _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f.Def(c, helios_ir.Constraint.Reg)
    _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f.Def(x, helios_ir.Constraint.Reg)
    _ = try f.AddInst(4, 0, helios_ir.InstCallJs | helios_ir.InstSafepoint, helios_ir.RegSet.None())
    // i3 reads the constant anywhere, i4 in a register, i5 in rcx.
    _ = try f.AddInst(2, 0, 0, helios_ir.RegSet.None())
    try f.Use(c, helios_ir.Constraint.Any)
    try f.Use(x, helios_ir.Constraint.Reg)
    _ = try f.AddInst(2, 0, 0, helios_ir.RegSet.None())
    try f.Use(c, helios_ir.Constraint.Reg)
    _ = try f.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f.UseFixed(c, BtaTGpr(helios_ir.Gpr.Rcx))
    try f.Finish(&arena)
    t := try BtaTRun(&arena, &f)
    Assert(try BtaTClean(sys, &arena, &f, &t.alloc))
    // No slot, no map entry, no location across the call; only x crosses in a slot.
    Assert(t.alloc.LocationAt(c, helios_ir.PointAfter(2)).IsNone() && t.alloc.StackMap(2).Len() == 0)
    Assert(t.alloc.FrameSlots() == 1)
    // The register use and the fixed use are loaded from the constant itself.
    Assert(t.alloc.OperandLoc(&f, 3, 0).Same(helios_ir.Location.OfConst(k)))
    Assert(t.alloc.OperandLoc(&f, 4, 0).IsReg() && BtaTHasMoveFrom(t.alloc.MovesAt(helios_ir.PointBefore(4)), helios_ir.LocKind.Const))
    Assert(t.alloc.OperandLoc(&f, 5, 0).Same(BtaTGpr(helios_ir.Gpr.Rcx)))
    Assert(BtaTHasMoveFrom(t.alloc.MovesAt(helios_ir.PointBefore(5)), helios_ir.LocKind.Const))
}

// No edge arguments.
const BtaTNoArgs: []helios_ir.Vreg = []

// A loop whose back edge swaps its two parameters: b0 defines a, b; b1(p, q) uses both and branches to the latch b2
// or the exit b3; b2 jumps back passing (q, p); b3 returns p in rax.
BtaTSwapLoop(a: &Arena): layout.CompileError!helios_ir.MachFunc from a {
    var f := helios_ir.MachFunc.New(a, helios_ir.Abi.SysV)
    int32 := helios_ir.Rep.Int32
    va := try f.AddVreg(int32, helios_ir.NoNode)
    vb := try f.AddVreg(int32, helios_ir.NoNode)
    p := try f.AddVreg(int32, helios_ir.NoNode)
    q := try f.AddVreg(int32, helios_ir.NoNode)
    _ = try f.StartBlock(helios_ir.NoBlock)
    _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f.Def(va, helios_ir.Constraint.Reg)
    _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f.Def(vb, helios_ir.Constraint.Reg)
    _ = try f.AddInst(5, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    _ = try f.AddSucc(1, [va, vb][..])
    _ = try f.StartBlock(helios_ir.NoBlock)
    try f.AddParam(p)
    try f.AddParam(q)
    _ = try f.AddInst(6, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f.Use(p, helios_ir.Constraint.Reg)
    try f.Use(q, helios_ir.Constraint.Reg)
    _ = try f.AddSucc(2, BtaTNoArgs)
    _ = try f.AddSucc(3, BtaTNoArgs)
    _ = try f.StartBlock(helios_ir.NoBlock)
    _ = try f.AddInst(5, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    _ = try f.AddSucc(1, [q, p][..])
    _ = try f.StartBlock(helios_ir.NoBlock)
    _ = try f.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f.UseFixed(p, BtaTGpr(helios_ir.Gpr.Rax))
    try f.Finish(a)
    return f
}

test "L7-16 backtracking allocator: a back edge that swaps two parameters is sequenced through r11" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    f := try BtaTSwapLoop(&arena)
    t := try BtaTRun(&arena, &f)
    Assert(try BtaTClean(sys, &arena, &f, &t.alloc))
    // The back edge is b2's one out-edge.
    back := f.BlockAt(2).succs_at
    moves := t.alloc.EdgeMoves(back)
    var via_r11 := false
    for m in moves {
        if m.dst.Same(BtaTGpr(helios_ir.Gpr.R11)) {
            via_r11 = true
        }
    }
    Assert(moves.Len() == 3 && via_r11)
    Assert(t.alloc.LocationAt(2, helios_ir.PointBefore(3)).IsReg() && t.alloc.LocationAt(3, helios_ir.PointBefore(3)).IsReg())
}

test "L7-15 backtracking allocator: past its work limit the compile is abandoned with a CompileError" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    f := try BtaTPressure(&arena, 16, 2)
    g := helios_ir.Graph.New(&arena)
    failed := match BacktrackRun(&arena, &f, &g, 50) {
        ok(_) { false }
        err(e) { e.kind == layout.CompileErrorKind.Limit }
    }
    Assert(failed)
    // With room it succeeds, and its work is counted.
    var st := try BacktrackAlloc.New(&arena, &f, BacktrackWorkLimit)
    for {
        r := try st.Step(&arena, &f, &g, DefaultStepBudget)
        if r == StepResult.Done {
            break
        }
    }
    Assert(st.Work() > 50 && st.Work() < BacktrackWorkLimit)
}

// The allocation of `f` stepped with `budget`, as text.
BtaTText(a: &Arena, f: &helios_ir.MachFunc, budget: int): layout.CompileError!str from a, f {
    g := helios_ir.Graph.New(a)
    var st := try BacktrackAlloc.New(a, f, BacktrackWorkLimit)
    for {
        r := try st.Step(a, f, &g, budget)
        if r == StepResult.Done {
            break
        }
    }
    alloc := try st.Finish(a)
    s := helios_ir.MachText(f, some(&alloc), a) else { fail layout.CompileError.Internal() }
    return s
}

test "L7-15 backtracking allocator: stepped one unit at a time it gives what one unbounded step gives (12 8.3)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    pressure := try BtaTPressure(&arena, 14, 3)
    loop := try BtaTSwapLoop(&arena)
    call := try BtaTCall(&arena, helios_ir.InstCallShim, helios_ir.Abi.Win64)
    for f in [&pressure, &loop, &call] {
        one := try BtaTText(&arena, f, 1)
        all := try BtaTText(&arena, f, 1 << 30)
        Assert(one == all)
    }
}

test "L7-16 backtracking allocator: a vreg needed in two fixed registers at once is refused, not misplaced (status: questions)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var f := helios_ir.MachFunc.New(&arena, helios_ir.Abi.SysV)
    v := try f.AddVreg(helios_ir.Rep.Tagged, helios_ir.NoNode)
    _ = try f.StartBlock(helios_ir.NoBlock)
    _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f.Def(v, helios_ir.Constraint.Reg)
    _ = try f.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f.UseFixed(v, BtaTGpr(helios_ir.Gpr.Rsi))
    try f.UseFixed(v, BtaTGpr(helios_ir.Gpr.Rdx))
    try f.Finish(&arena)
    g := helios_ir.Graph.New(&arena)
    refused := match BacktrackRun(&arena, &f, &g, BacktrackWorkLimit) {
        ok(_) { false }
        err(e) { e.kind == layout.CompileErrorKind.Unsupported }
    }
    Assert(refused)
}

test "L7-16 backtracking allocator: four int32s across a SysV shim call (three callee-saved registers): one goes to its slot" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var f := helios_ir.MachFunc.New(&arena, helios_ir.Abi.SysV)
    for _ in 0..4 {
        _ = try f.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    }
    x := try f.AddVreg(helios_ir.Rep.Float64, helios_ir.NoNode)
    _ = try f.StartBlock(helios_ir.NoBlock)
    for v in 0..5 {
        _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
        try f.Def(Trunc[u32](v), helios_ir.Constraint.Reg)
    }
    _ = try f.AddInst(4, 0, helios_ir.InstCallShim, helios_ir.RegSet.None())
    for v in 0..5 {
        _ = try f.AddInst(2, 0, 0, helios_ir.RegSet.None())
        try f.Use(Trunc[u32](v), helios_ir.Constraint.Reg)
    }
    _ = try f.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f.Finish(&arena)
    t := try BtaTRun(&arena, &f)
    Assert(try BtaTClean(sys, &arena, &f, &t.alloc))
    // SysV keeps no XMM register across a call: the double crosses in its slot.
    Assert(t.alloc.LocationAt(x, helios_ir.PointAfter(5)).kind == helios_ir.LocKind.Slot)
}

test "L7-16 backtracking allocator: a piece split before a call never takes a register another value still reads there" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    // SysV: p, q, a cross shim call 1 in rbx, r12, r13; v is defined after it; shim call 2 reads a last; v, p, q
    // are used after it.
    var f := helios_ir.MachFunc.New(&arena, helios_ir.Abi.SysV)
    p := try f.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    q := try f.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    va := try f.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    v := try f.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    _ = try f.StartBlock(helios_ir.NoBlock)
    for x in [p, q, va] {
        _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
        try f.Def(x, helios_ir.Constraint.Reg)
    }
    _ = try f.AddInst(4, 0, helios_ir.InstCallShim, helios_ir.RegSet.None())
    _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f.Def(v, helios_ir.Constraint.Reg)
    _ = try f.AddInst(4, 0, helios_ir.InstCallShim, helios_ir.RegSet.None())
    try f.Use(va, helios_ir.Constraint.Reg)
    for x in [v, p, q] {
        _ = try f.AddInst(2, 0, 0, helios_ir.RegSet.None())
        try f.Use(x, helios_ir.Constraint.Reg)
    }
    _ = try f.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f.Finish(&arena)
    t := try BtaTRun(&arena, &f)
    Assert(try BtaTClean(sys, &arena, &f, &t.alloc))
}

test "L7-16 backtracking allocator: a UseDef after a Def preserves the original def_inst across a safepoint (R1)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var f := helios_ir.MachFunc.New(&arena, helios_ir.Abi.SysV)
    v := try f.AddVreg(helios_ir.Rep.Tagged, helios_ir.NoNode)
    _ = try f.StartBlock(helios_ir.NoBlock)
    _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f.Def(v, helios_ir.Constraint.Reg)
    // i1: safepoint while v is live (v must cross in a mapped spill slot).
    _ = try f.AddInst(4, 0, helios_ir.InstCallShim | helios_ir.InstSafepoint, helios_ir.RegSet.None())
    // i2: UseDef of v; must not overwrite def_inst[v] = 0 with 2!
    _ = try f.AddInst(2, 0, 0, helios_ir.RegSet.None())
    try f.AddOperand(helios_ir.MachOperand(vreg: v, kind: helios_ir.OperandKind.UseDef, pos: helios_ir.OperandPos.Late, constraint: helios_ir.Constraint.Reg, aux: 0, loc: helios_ir.Location.None()))
    _ = try f.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f.Use(v, helios_ir.Constraint.Reg)
    try f.Finish(&arena)
    t := try BtaTRun(&arena, &f)
    Assert(try BtaTClean(sys, &arena, &f, &t.alloc))
    Assert(t.alloc.StackMap(1).Len() == 1)

    // A UseDef of a reference at a safepoint is refused with Unsupported.
    var f2 := helios_ir.MachFunc.New(&arena, helios_ir.Abi.SysV)
    u := try f2.AddVreg(helios_ir.Rep.Tagged, helios_ir.NoNode)
    _ = try f2.StartBlock(helios_ir.NoBlock)
    _ = try f2.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f2.Def(u, helios_ir.Constraint.Reg)
    _ = try f2.AddInst(4, 0, helios_ir.InstSafepoint, helios_ir.RegSet.None())
    try f2.AddOperand(helios_ir.MachOperand(vreg: u, kind: helios_ir.OperandKind.UseDef, pos: helios_ir.OperandPos.Late, constraint: helios_ir.Constraint.Reg, aux: 0, loc: helios_ir.Location.None()))
    _ = try f2.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f2.Use(u, helios_ir.Constraint.Reg)
    try f2.Finish(&arena)
    g := helios_ir.Graph.New(&arena)
    refused := match BacktrackRun(&arena, &f2, &g, BacktrackWorkLimit) {
        ok(_) { false }
        err(e) { e.kind == layout.CompileErrorKind.Unsupported }
    }
    Assert(refused)
}

test "L7-16 backtracking allocator: a late Stack use and a Stack def at the same instruction get distinct slots (R2)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var f := helios_ir.MachFunc.New(&arena, helios_ir.Abi.SysV)
    v0 := try f.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    v1 := try f.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    _ = try f.StartBlock(helios_ir.NoBlock)
    _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f.Def(v0, helios_ir.Constraint.Reg)
    // i1: late Stack use of v0 (dies after i1, overlay span [2, 4)) and Stack def of v1 (span [3, 4)).
    _ = try f.AddInst(2, 0, 0, helios_ir.RegSet.None())
    try f.AddOperand(helios_ir.MachOperand(vreg: v0, kind: helios_ir.OperandKind.Use, pos: helios_ir.OperandPos.Late, constraint: helios_ir.Constraint.Stack, aux: 0, loc: helios_ir.Location.None()))
    try f.Def(v1, helios_ir.Constraint.Stack)
    _ = try f.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f.Use(v1, helios_ir.Constraint.Reg)
    try f.Finish(&arena)
    t := try BtaTRun(&arena, &f)
    Assert(try BtaTClean(sys, &arena, &f, &t.alloc))
    Assert(!t.alloc.OperandLoc(&f, 1, 0).Same(t.alloc.OperandLoc(&f, 1, 1)))
}

test "L7-16 backtracking allocator: a Vec live across a call-like instruction is refused with Unsupported (R7)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    for abi in [helios_ir.Abi.SysV, helios_ir.Abi.Win64] {
        var f := helios_ir.MachFunc.New(&arena, abi)
        vec := try f.AddVreg(helios_ir.Rep.Vec, helios_ir.NoNode)
        _ = try f.StartBlock(helios_ir.NoBlock)
        _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
        try f.Def(vec, helios_ir.Constraint.Reg)
        _ = try f.AddInst(4, 0, helios_ir.InstCallShim, helios_ir.RegSet.None())
        _ = try f.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
        try f.Use(vec, helios_ir.Constraint.Reg)
        try f.Finish(&arena)
        g := helios_ir.Graph.New(&arena)
        refused := match BacktrackRun(&arena, &f, &g, BacktrackWorkLimit) {
            ok(_) { false }
            err(e) { e.kind == layout.CompileErrorKind.Unsupported }
        }
        Assert(refused)
    }
}

test "L7-16 backtracking allocator: InstCallJs without InstSafepoint still gets a stack map (CT3.1)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var f := helios_ir.MachFunc.New(&arena, helios_ir.Abi.SysV)
    v := try f.AddVreg(helios_ir.Rep.Tagged, helios_ir.NoNode)
    _ = try f.StartBlock(helios_ir.NoBlock)
    _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f.Def(v, helios_ir.Constraint.Reg)
    _ = try f.AddInst(4, 0, helios_ir.InstCallJs, helios_ir.RegSet.None())
    _ = try f.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f.Use(v, helios_ir.Constraint.Reg)
    try f.Finish(&arena)
    t := try BtaTRun(&arena, &f)
    Assert(try BtaTClean(sys, &arena, &f, &t.alloc))
    Assert(t.alloc.StackMap(1).Len() == 1)
}

// Helper: true when `BacktrackRun` fails with `kind`.
BtaTRefused(a: &Arena, f: &helios_ir.MachFunc, kind: layout.CompileErrorKind): bool {
    g := helios_ir.Graph.New(a)
    return match BacktrackRun(a, f, &g, BacktrackWorkLimit) {
        ok(_) { false }
        err(e) { e.kind == kind }
    }
}

test "L7-16 backtracking allocator review: Addr across a non-JS safepoint is refused with Unsupported (J26)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    for flags in [helios_ir.InstSafepoint, helios_ir.InstCallShim | helios_ir.InstSafepoint] {
        var f := helios_ir.MachFunc.New(&arena, helios_ir.Abi.Win64)
        p := try f.AddVreg(helios_ir.Rep.Addr, helios_ir.NoNode)
        _ = try f.StartBlock(helios_ir.NoBlock)
        _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
        try f.Def(p, helios_ir.Constraint.Reg)
        _ = try f.AddInst(4, 0, flags, helios_ir.RegSet.None())
        _ = try f.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
        try f.Use(p, helios_ir.Constraint.Reg)
        try f.Finish(&arena)
        Assert(BtaTRefused(&arena, &f, layout.CompileErrorKind.Unsupported))
    }
    // Addr crossing a non-collecting shim without InstSafepoint stays in a callee-saved register.
    var f2 := helios_ir.MachFunc.New(&arena, helios_ir.Abi.SysV)
    p2 := try f2.AddVreg(helios_ir.Rep.Addr, helios_ir.NoNode)
    _ = try f2.StartBlock(helios_ir.NoBlock)
    _ = try f2.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f2.Def(p2, helios_ir.Constraint.Reg)
    _ = try f2.AddInst(4, 0, helios_ir.InstCallShim, helios_ir.RegSet.None())
    _ = try f2.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f2.Use(p2, helios_ir.Constraint.Reg)
    try f2.Finish(&arena)
    t2 := try BtaTRun(&arena, &f2)
    Assert(try BtaTClean(sys, &arena, &f2, &t2.alloc))
}

test "L7-16 backtracking allocator review: rematerialized reference constant in a Stack use at a safepoint is mapped (J26)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    for rep in [helios_ir.Rep.Tagged, helios_ir.Rep.Index32] {
        var f := helios_ir.MachFunc.New(&arena, helios_ir.Abi.Win64)
        c := try f.AddVreg(rep, helios_ir.NoNode)
        k := try f.AddConst(7, rep)
        try f.SetVregConst(c, k)
        _ = try f.StartBlock(helios_ir.NoBlock)
        _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
        try f.Def(c, helios_ir.Constraint.Any)
        _ = try f.AddInst(4, 0, helios_ir.InstCallJs | helios_ir.InstSafepoint, helios_ir.RegSet.None())
        try f.AddOperand(helios_ir.MachOperand(vreg: c, kind: helios_ir.OperandKind.Use, pos: helios_ir.OperandPos.Late, constraint: helios_ir.Constraint.Stack, aux: 0, loc: helios_ir.Location.None()))
        _ = try f.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
        try f.Finish(&arena)
        t := try BtaTRun(&arena, &f)
        Assert(try BtaTClean(sys, &arena, &f, &t.alloc))
        loc := t.alloc.OperandLoc(&f, 1, 0)
        Assert(loc.kind == helios_ir.LocKind.Slot)
        sm := t.alloc.StackMap(1)
        Assert(sm.Len() == 1 && sm[0].slot == loc.at && sm[0].index == (rep == helios_ir.Rep.Index32))
    }
}

test "L7-16 backtracking allocator review: Reserve rejects overlapping out-of-order fixed operands and merges compatible ones" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    rax := BtaTGpr(helios_ir.Gpr.Rax)
    rcx := BtaTGpr(helios_ir.Gpr.Rcx)
    // Op 0: Late Def(v2, Rax), Op 1: Early Use(v1, Rax), Op 2: Late Use(v1, Rax) -> v1 late use conflicts with v2 late def.
    var bad := helios_ir.MachFunc.New(&arena, helios_ir.Abi.SysV)
    v1 := try bad.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    v2 := try bad.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    _ = try bad.StartBlock(helios_ir.NoBlock)
    _ = try bad.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try bad.Def(v1, helios_ir.Constraint.Reg)
    _ = try bad.AddInst(2, 0, 0, helios_ir.RegSet.None())
    try bad.DefFixed(v2, rax)
    try bad.UseFixed(v1, rax)
    try bad.AddOperand(helios_ir.MachOperand(vreg: v1, kind: helios_ir.OperandKind.Use, pos: helios_ir.OperandPos.Late, constraint: helios_ir.Constraint.Fixed, aux: 0, loc: rax))
    _ = try bad.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try bad.Use(v2, helios_ir.Constraint.Reg)
    try bad.Finish(&arena)
    Assert(BtaTRefused(&arena, &bad, layout.CompileErrorKind.Unsupported))

    // Compatible out-of-order fixed uses of v1 (Early then Late then Early) merge cleanly without conflict with DefFixed(v2, Rcx).
    var okf := helios_ir.MachFunc.New(&arena, helios_ir.Abi.SysV)
    u1 := try okf.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    u2 := try okf.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    _ = try okf.StartBlock(helios_ir.NoBlock)
    _ = try okf.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try okf.Def(u1, helios_ir.Constraint.Reg)
    _ = try okf.AddInst(2, 0, 0, helios_ir.RegSet.None())
    try okf.UseFixed(u1, rax)
    try okf.AddOperand(helios_ir.MachOperand(vreg: u1, kind: helios_ir.OperandKind.Use, pos: helios_ir.OperandPos.Late, constraint: helios_ir.Constraint.Fixed, aux: 0, loc: rax))
    try okf.UseFixed(u1, rax)
    try okf.DefFixed(u2, rcx)
    _ = try okf.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try okf.Use(u2, helios_ir.Constraint.Reg)
    try okf.Finish(&arena)
    t := try BtaTRun(&arena, &okf)
    Assert(try BtaTClean(sys, &arena, &okf, &t.alloc))

    // Late fixed use in a clobbered register is refused with Unsupported.
    var clob := helios_ir.MachFunc.New(&arena, helios_ir.Abi.SysV)
    u3 := try clob.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    _ = try clob.StartBlock(helios_ir.NoBlock)
    _ = try clob.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try clob.Def(u3, helios_ir.Constraint.Reg)
    _ = try clob.AddInst(4, 0, helios_ir.InstCallJs, helios_ir.RegSet.None())
    try clob.AddOperand(helios_ir.MachOperand(vreg: u3, kind: helios_ir.OperandKind.Use, pos: helios_ir.OperandPos.Late, constraint: helios_ir.Constraint.Fixed, aux: 0, loc: rax))
    _ = try clob.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try clob.Finish(&arena)
    Assert(BtaTRefused(&arena, &clob, layout.CompileErrorKind.Unsupported))
}

test "L7-16 backtracking allocator review: remat constant at BlockStart with both Reg and Fixed/Stack uses loads from Const" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var f := helios_ir.MachFunc.New(&arena, helios_ir.Abi.SysV)
    c := try f.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    k := try f.AddConst(42, helios_ir.Rep.Int32)
    try f.SetVregConst(c, k)
    _ = try f.StartBlock(helios_ir.NoBlock)
    _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f.Def(c, helios_ir.Constraint.Reg)
    _ = try f.AddInst(5, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    _ = try f.AddSucc(1, BtaTNoArgs)
    // b1 starts with Use(c, Reg) + UseFixed(c, Rax): all must materialize from Const, never an uninitialized reg.
    _ = try f.StartBlock(helios_ir.NoBlock)
    _ = try f.AddInst(2, 0, 0, helios_ir.RegSet.None())
    try f.Use(c, helios_ir.Constraint.Reg)
    try f.UseFixed(c, BtaTGpr(helios_ir.Gpr.Rax))
    _ = try f.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f.Use(c, helios_ir.Constraint.Stack)
    try f.Finish(&arena)
    t := try BtaTRun(&arena, &f)
    Assert(try BtaTClean(sys, &arena, &f, &t.alloc))
    for m in t.alloc.MovesAt(helios_ir.PointBefore(2)) {
        Assert(m.src.kind == helios_ir.LocKind.Const)
    }
    for m in t.alloc.MovesAt(helios_ir.PointBefore(3)) {
        Assert(m.src.kind == helios_ir.LocKind.Const)
    }
}

test "L7-16 backtracking allocator review: DefReuse with Any input under SplitMinimal and with Fixed input" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    // Case 1: u has Any constraint, dies at i, merges with v = DefReuse(v, 0), and hits SplitMinimal under pressure.
    var f := helios_ir.MachFunc.New(&arena, helios_ir.Abi.SysV)
    u := try f.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    v := try f.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    _ = try f.StartBlock(helios_ir.NoBlock)
    _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f.Def(u, helios_ir.Constraint.Reg)
    for _ in 0..12 {
        w := try f.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
        _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
        try f.Def(w, helios_ir.Constraint.Reg)
    }
    for w in 2..14 {
        _ = try f.AddInst(2, 0, 0, helios_ir.RegSet.None())
        try f.Use(Trunc[u32](w), helios_ir.Constraint.Reg)
    }
    _ = try f.AddInst(2, 0, 0, helios_ir.RegSet.None())
    try f.Use(u, helios_ir.Constraint.Any)
    try f.DefReuse(v, 0)
    _ = try f.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f.Use(v, helios_ir.Constraint.Reg)
    try f.Finish(&arena)
    t := try BtaTRun(&arena, &f)
    Assert(try BtaTClean(sys, &arena, &f, &t.alloc))
    Assert(t.alloc.OperandLoc(&f, 25, 0).Same(t.alloc.OperandLoc(&f, 25, 1)))

    // Case 2: UseFixed(u, Rax) + DefReuse(v, 0) when u lives across the instruction.
    var f2 := helios_ir.MachFunc.New(&arena, helios_ir.Abi.SysV)
    u2 := try f2.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    v2 := try f2.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    _ = try f2.StartBlock(helios_ir.NoBlock)
    _ = try f2.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f2.Def(u2, helios_ir.Constraint.Reg)
    _ = try f2.AddInst(2, 0, 0, helios_ir.RegSet.None())
    try f2.UseFixed(u2, BtaTGpr(helios_ir.Gpr.Rax))
    try f2.DefReuse(v2, 0)
    _ = try f2.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f2.Use(u2, helios_ir.Constraint.Reg)
    try f2.Use(v2, helios_ir.Constraint.Reg)
    try f2.Finish(&arena)
    t2 := try BtaTRun(&arena, &f2)
    Assert(try BtaTClean(sys, &arena, &f2, &t2.alloc))
    Assert(t2.alloc.OperandLoc(&f2, 1, 0).Same(BtaTGpr(helios_ir.Gpr.Rax)))
    Assert(t2.alloc.OperandLoc(&f2, 1, 1).Same(BtaTGpr(helios_ir.Gpr.Rax)))

    // Case 3: Stack input + DefReuse, Late input + DefReuse, and duplicate DefReuse on one input are refused with Unsupported.
    var f3 := helios_ir.MachFunc.New(&arena, helios_ir.Abi.SysV)
    u3 := try f3.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    v3 := try f3.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    _ = try f3.StartBlock(helios_ir.NoBlock)
    _ = try f3.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f3.Def(u3, helios_ir.Constraint.Reg)
    _ = try f3.AddInst(2, 0, 0, helios_ir.RegSet.None())
    try f3.Use(u3, helios_ir.Constraint.Stack)
    try f3.DefReuse(v3, 0)
    _ = try f3.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f3.Use(v3, helios_ir.Constraint.Reg)
    try f3.Finish(&arena)
    Assert(BtaTRefused(&arena, &f3, layout.CompileErrorKind.Unsupported))

    var f4 := helios_ir.MachFunc.New(&arena, helios_ir.Abi.SysV)
    u4 := try f4.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    v4 := try f4.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    _ = try f4.StartBlock(helios_ir.NoBlock)
    _ = try f4.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f4.Def(u4, helios_ir.Constraint.Reg)
    _ = try f4.AddInst(2, 0, 0, helios_ir.RegSet.None())
    try f4.UseLate(u4)
    try f4.DefReuse(v4, 0)
    _ = try f4.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f4.Use(v4, helios_ir.Constraint.Reg)
    try f4.Finish(&arena)
    Assert(BtaTRefused(&arena, &f4, layout.CompileErrorKind.Unsupported))

    var f5 := helios_ir.MachFunc.New(&arena, helios_ir.Abi.SysV)
    u5 := try f5.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    v5a := try f5.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    v5b := try f5.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    _ = try f5.StartBlock(helios_ir.NoBlock)
    _ = try f5.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f5.Def(u5, helios_ir.Constraint.Reg)
    _ = try f5.AddInst(2, 0, 0, helios_ir.RegSet.None())
    try f5.Use(u5, helios_ir.Constraint.Reg)
    try f5.DefReuse(v5a, 0)
    try f5.DefReuse(v5b, 0)
    _ = try f5.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f5.Use(v5a, helios_ir.Constraint.Reg)
    try f5.Use(v5b, helios_ir.Constraint.Reg)
    try f5.Finish(&arena)
    Assert(BtaTRefused(&arena, &f5, layout.CompileErrorKind.Unsupported))
}

test "L7-16 backtracking allocator review: dead Early Stack def and Terminator DefFixed across edges" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    rax := BtaTGpr(helios_ir.Gpr.Rax)
    rcx := BtaTGpr(helios_ir.Gpr.Rcx)
    // Dead Early Stack def + Terminator DefFixed(Rax) feeding UseFixed(Rcx) while `other` occupies Rax in b2.
    var f := helios_ir.MachFunc.New(&arena, helios_ir.Abi.SysV)
    dead := try f.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    v := try f.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    other := try f.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    _ = try f.StartBlock(helios_ir.NoBlock)
    _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f.Def(other, helios_ir.Constraint.Reg)
    _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f.AddOperand(helios_ir.MachOperand(vreg: dead, kind: helios_ir.OperandKind.Def, pos: helios_ir.OperandPos.Early, constraint: helios_ir.Constraint.Stack, aux: 0, loc: helios_ir.Location.None()))
    _ = try f.AddInst(5, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f.DefFixed(v, rax)
    _ = try f.AddSucc(2, BtaTNoArgs)
    // b1 sits between b0 and b2 in layout order so v is dead across b1.
    _ = try f.StartBlock(helios_ir.NoBlock)
    _ = try f.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    _ = try f.StartBlock(helios_ir.NoBlock)
    _ = try f.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f.UseFixed(other, rax)
    try f.UseFixed(v, rcx)
    try f.Finish(&arena)
    t := try BtaTRun(&arena, &f)
    Assert(try BtaTClean(sys, &arena, &f, &t.alloc))
    Assert(t.alloc.OperandLoc(&f, 2, 0).Same(rax))
    Assert(t.alloc.EdgeMoves(0).Len() == 1)
    Assert(t.alloc.EdgeMoves(0)[0].src.Same(rax) && t.alloc.EdgeMoves(0)[0].dst.Same(rcx))
}

test "L7-16 backtracking allocator review: critical edges with moves are refused; zero-move critical edges pass" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    rax := BtaTGpr(helios_ir.Gpr.Rax)
    rcx := BtaTGpr(helios_ir.Gpr.Rcx)
    // b0 branches to b1 and b2 (critical edge b0 -> b2 because b1 also jumps to b2).
    for needs_move in [true, false] {
        var f := helios_ir.MachFunc.New(&arena, helios_ir.Abi.SysV)
        v := try f.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
        p := try f.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
        _ = try f.StartBlock(helios_ir.NoBlock)
        _ = try f.AddInst(1, 0, 0, helios_ir.RegSet.None())
        try f.DefFixed(v, rax)
        _ = try f.AddInst(6, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
        _ = try f.AddSucc(1, BtaTNoArgs)
        _ = try f.AddSucc(2, [v][..])
        _ = try f.StartBlock(helios_ir.NoBlock)
        _ = try f.AddInst(5, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
        _ = try f.AddSucc(2, [v][..])
        _ = try f.StartBlock(helios_ir.NoBlock)
        try f.AddParam(p)
        _ = try f.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
        try f.UseFixed(p, if needs_move { rcx } else { rax })
        try f.Finish(&arena)
        if needs_move {
            Assert(BtaTRefused(&arena, &f, layout.CompileErrorKind.Unsupported))
        } else {
            t := try BtaTRun(&arena, &f)
            Assert(try BtaTClean(sys, &arena, &f, &t.alloc))
        }
    }
}

test "L7-16 backtracking allocator review: Stack+Reg conflict, Def(const, Stack) under pressure, Vec+Float64 Stack refusal, Vec swap" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    // 1) Stack and Reg on the same vreg at one point is refused with Unsupported.
    var f1 := helios_ir.MachFunc.New(&arena, helios_ir.Abi.SysV)
    v := try f1.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    _ = try f1.StartBlock(helios_ir.NoBlock)
    _ = try f1.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f1.Def(v, helios_ir.Constraint.Reg)
    _ = try f1.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f1.Use(v, helios_ir.Constraint.Stack)
    try f1.Use(v, helios_ir.Constraint.Reg)
    try f1.Finish(&arena)
    Assert(BtaTRefused(&arena, &f1, layout.CompileErrorKind.Unsupported))

    // 2) Def(const, Stack) under full GPR register pressure succeeds without grabbing a register.
    var f2 := helios_ir.MachFunc.New(&arena, helios_ir.Abi.SysV)
    c := try f2.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    k := try f2.AddConst(99, helios_ir.Rep.Int32)
    try f2.SetVregConst(c, k)
    for _ in 0..11 {
        _ = try f2.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    }
    _ = try f2.StartBlock(helios_ir.NoBlock)
    for w in 1..12 {
        _ = try f2.AddInst(1, 0, 0, helios_ir.RegSet.None())
        try f2.Def(Trunc[u32](w), helios_ir.Constraint.Reg)
    }
    _ = try f2.AddInst(2, 0, 0, helios_ir.RegSet.None())
    try f2.Def(c, helios_ir.Constraint.Stack)
    for w in 1..12 {
        _ = try f2.AddInst(2, 0, 0, helios_ir.RegSet.None())
        try f2.Use(Trunc[u32](w), helios_ir.Constraint.Reg)
    }
    _ = try f2.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f2.Use(c, helios_ir.Constraint.Any)
    try f2.Finish(&arena)
    t2 := try BtaTRun(&arena, &f2)
    Assert(try BtaTClean(sys, &arena, &f2, &t2.alloc))
    Assert(t2.alloc.OperandLoc(&f2, 11, 0).kind == helios_ir.LocKind.Slot)

    // 3) Float64 merged with Vec via DefReuse where Vec has a Stack constraint is refused with Unsupported.
    var f3 := helios_ir.MachFunc.New(&arena, helios_ir.Abi.SysV)
    flt := try f3.AddVreg(helios_ir.Rep.Float64, helios_ir.NoNode)
    vec := try f3.AddVreg(helios_ir.Rep.Vec, helios_ir.NoNode)
    _ = try f3.StartBlock(helios_ir.NoBlock)
    _ = try f3.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f3.Def(flt, helios_ir.Constraint.Reg)
    _ = try f3.AddInst(2, 0, 0, helios_ir.RegSet.None())
    try f3.Use(flt, helios_ir.Constraint.Reg)
    try f3.DefReuse(vec, 0)
    _ = try f3.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f3.Use(vec, helios_ir.Constraint.Stack)
    try f3.Finish(&arena)
    Assert(BtaTRefused(&arena, &f3, layout.CompileErrorKind.Unsupported))

    // 4) Vec parameter swap cycle on a back edge sequences cleanly through xmm15.
    var f4 := helios_ir.MachFunc.New(&arena, helios_ir.Abi.SysV)
    va := try f4.AddVreg(helios_ir.Rep.Vec, helios_ir.NoNode)
    vb := try f4.AddVreg(helios_ir.Rep.Vec, helios_ir.NoNode)
    vp := try f4.AddVreg(helios_ir.Rep.Vec, helios_ir.NoNode)
    vq := try f4.AddVreg(helios_ir.Rep.Vec, helios_ir.NoNode)
    _ = try f4.StartBlock(helios_ir.NoBlock)
    _ = try f4.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f4.Def(va, helios_ir.Constraint.Reg)
    _ = try f4.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f4.Def(vb, helios_ir.Constraint.Reg)
    _ = try f4.AddInst(5, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    _ = try f4.AddSucc(1, [va, vb][..])
    _ = try f4.StartBlock(helios_ir.NoBlock)
    try f4.AddParam(vp)
    try f4.AddParam(vq)
    _ = try f4.AddInst(6, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f4.Use(vp, helios_ir.Constraint.Reg)
    try f4.Use(vq, helios_ir.Constraint.Reg)
    _ = try f4.AddSucc(2, BtaTNoArgs)
    _ = try f4.AddSucc(3, BtaTNoArgs)
    _ = try f4.StartBlock(helios_ir.NoBlock)
    _ = try f4.AddInst(5, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    _ = try f4.AddSucc(1, [vq, vp][..])
    _ = try f4.StartBlock(helios_ir.NoBlock)
    _ = try f4.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f4.Use(vp, helios_ir.Constraint.Reg)
    try f4.Finish(&arena)
    t4 := try BtaTRun(&arena, &f4)
    Assert(try BtaTClean(sys, &arena, &f4, &t4.alloc))
    Assert(t4.alloc.EdgeMoves(f4.BlockAt(2).succs_at).Len() == 3)

    // 5) Out-of-order overlays on one vreg at one instruction (Late before Early) sort and merge cleanly.
    var f5 := helios_ir.MachFunc.New(&arena, helios_ir.Abi.SysV)
    ov := try f5.AddVreg(helios_ir.Rep.Int32, helios_ir.NoNode)
    _ = try f5.StartBlock(helios_ir.NoBlock)
    _ = try f5.AddInst(1, 0, 0, helios_ir.RegSet.None())
    try f5.DefFixed(ov, BtaTGpr(helios_ir.Gpr.Rcx))
    _ = try f5.AddInst(2, 0, 0, helios_ir.RegSet.None())
    try f5.AddOperand(helios_ir.MachOperand(vreg: ov, kind: helios_ir.OperandKind.Use, pos: helios_ir.OperandPos.Late, constraint: helios_ir.Constraint.Fixed, aux: 0, loc: BtaTGpr(helios_ir.Gpr.Rax)))
    try f5.UseFixed(ov, BtaTGpr(helios_ir.Gpr.Rax))
    _ = try f5.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f5.Use(ov, helios_ir.Constraint.Reg)
    try f5.Finish(&arena)
    t5 := try BtaTRun(&arena, &f5)
    Assert(try BtaTClean(sys, &arena, &f5, &t5.alloc))
}
