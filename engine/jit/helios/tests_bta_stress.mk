// Why: Randomized machine-function stress testing catches edge-case interference, ABI clobber, and edge-move bugs in BacktrackAlloc that hand-written tests miss.
// What: Seeded MachFunc generator (BtaTRng, BtaTGen) and stress tests running 2,000 generated functions across both ABIs plus regression seeds.
// How: Generates random straight, diamond, and loop CFGs with calls, clobbers, constants, and mixed operand constraints, allocates each (and re-runs budget=1 stepped), and validates with the allocation checker.

import helios_ir
import layout

// A xorshift64* generator: deterministic, so a seed names one function.
struct BtaTRng {
    s: u64
}

// The next number.
BtaTRng.Next(mut self): u64 {
    var x := self.s
    x = x ^ (x >> 12)
    x = x ^ (x << 25)
    x = x ^ (x >> 27)
    self.s = x
    return x *% 0x2545_F491_4F6C_DD1D
}

// A number in [0, n), n at least 1.
BtaTRng.Below(mut self, n: int): int {
    return int(Trunc[u32](self.Next() % Cast[u64](n)))
}

// The allocatable general registers, for fixed operands and clobbers.
const BtaTGprs: [11]u8 = [0, 1, 2, 3, 6, 7, 8, 9, 10, 12, 13]

// One function being generated: the values available (defined in a dominating block) at the current point.
view struct BtaTGen {
    rng: BtaTRng
    f: helios_ir.MachFunc
    avail: List[u32]
    picked: List[u32]
    abi: helios_ir.Abi
    // The function's size: 3 to 2 + `defs` leading values, 2 to 1 + `regions` regions.
    defs: int
    regions: int
}

// A generator for seed `seed` under `abi` with size bounds `defs` and `regions`, in `a`.
BtaTGen.New(a: &Arena, seed: u64, abi: helios_ir.Abi, defs: int, regions: int): BtaTGen from a {
    return BtaTGen(
        rng: BtaTRng(s: seed | 1),
        f: helios_ir.MachFunc.New(a, abi),
        avail: List[u32].New(a),
        picked: List[u32].New(a),
        abi: abi,
        defs: defs,
        regions: regions,
    )
}

// A new vreg: mostly int32s and tagged values, some doubles.
BtaTGen.Fresh(mut self): layout.CompileError!u32 {
    k := self.rng.Below(10)
    rep := if k < 4 { helios_ir.Rep.Int32 } else if k < 8 { helios_ir.Rep.Tagged } else { helios_ir.Rep.Float64 }
    return try self.f.AddVreg(rep, helios_ir.NoNode)
}

// True when vreg `v` is in the general class.
BtaTGen.IsGpr(&self, v: u32): bool {
    return self.f.VregAt(v).class == helios_ir.RegClass.General
}

// Picks an available value not picked yet for this instruction (general-class only when `gpr`), or none.
BtaTGen.Pick(mut self, gpr: bool): layout.CompileError!?u32 {
    for _ in 0..8 {
        if self.avail.Len() == 0 {
            return none
        }
        x := self.rng.Below(self.avail.Len())
        v := self.avail[x]
        var taken := gpr && !self.IsGpr(v)
        for p in self.picked.Items() {
            if p == v {
                taken = true
            }
        }
        if !taken {
            self.picked.Push(v) else { fail layout.CompileError.Internal() }
            return some(v)
        }
    }
    return none
}

// A general register not in `used` (a bit per register number), or none.
BtaTGen.FreeGpr(mut self, used: u32): ?helios_ir.Gpr {
    start := self.rng.Below(11)
    for k in 0..11 {
        r := BtaTGprs[(start + k) % 11]
        if (used & (u32(1) << u32(r))) == 0 {
            return some(Cast[helios_ir.Gpr](r))
        }
    }
    return none
}

// Makes `v` available after the current instruction.
BtaTGen.Avail(mut self, v: u32): layout.CompileError!void {
    self.avail.Push(v) else { fail layout.CompileError.Internal() }
}

// An instruction defining a new value (now and then a constant the allocator rematerializes).
BtaTGen.DefInst(mut self): layout.CompileError!void {
    v := try self.Fresh()
    _ = try self.f.AddInst(1, 0, 0, helios_ir.RegSet.None())
    k := self.rng.Below(10)
    if k < 2 {
        rep := self.f.VregAt(v).rep
        c := try self.f.AddConst(self.rng.Next() % 1000, rep)
        try self.f.SetVregConst(v, c)
        try self.f.Def(v, helios_ir.Constraint.Reg)
    } else if k < 8 {
        try self.f.Def(v, helios_ir.Constraint.Reg)
    } else if k < 9 {
        try self.f.Def(v, helios_ir.Constraint.Any)
    } else {
        try self.f.Def(v, helios_ir.Constraint.Stack)
    }
    try self.Avail(v)
}

// An instruction with one to three uses (register, anywhere, a fixed register, a slot, late) and maybe a def (plain,
// anywhere, early, fixed, or two-address on its first use).
BtaTGen.OpInst(mut self): layout.CompileError!void {
    self.picked.Clear()
    _ = try self.f.AddInst(2, 0, 0, helios_ir.RegSet.None())
    var fixed: u32 = 0
    n := 1 + self.rng.Below(3)
    for k in 0..n {
        pick := try self.Pick(false)
        v := pick else { break }
        c := self.rng.Below(12)
        if k == 0 || c < 5 {
            try self.f.Use(v, helios_ir.Constraint.Reg)
        } else if c < 8 {
            try self.f.Use(v, helios_ir.Constraint.Any)
        } else if c < 9 {
            try self.f.UseLate(v)
        } else if c < 11 && self.IsGpr(v) {
            r := self.FreeGpr(fixed) else { break }
            fixed |= u32(1) << u32(u8(r))
            try self.f.UseFixed(v, helios_ir.Location.InGpr(r))
        } else {
            try self.f.Use(v, helios_ir.Constraint.Stack)
        }
    }
    if self.picked.Len() == 0 || self.rng.Below(3) == 0 {
        return
    }
    first := self.picked[0]
    d := try self.f.AddVreg(self.f.VregAt(first).rep, helios_ir.NoNode)
    c := self.rng.Below(10)
    if c < 3 {
        try self.f.DefReuse(d, 0)
    } else if c < 4 && self.IsGpr(d) {
        r := self.FreeGpr(fixed) else { return }
        try self.f.DefFixed(d, helios_ir.Location.InGpr(r))
    } else if c < 5 {
        try self.f.DefEarly(d)
    } else if c < 6 {
        try self.f.Def(d, helios_ir.Constraint.Any)
    } else {
        try self.f.Def(d, helios_ir.Constraint.Reg)
    }
    try self.Avail(d)
}

// A call: a JS call (a safepoint) or a shim call (sometimes a safepoint), up to two general arguments in their fixed
// registers, values read after it (a lazy exit's), and maybe a result in rax.
BtaTGen.CallInst(mut self): layout.CompileError!void {
    self.picked.Clear()
    js := self.rng.Below(2) == 0
    var flags := helios_ir.InstCallShim
    if js {
        flags = helios_ir.InstCallJs | helios_ir.InstSafepoint
    } else if self.rng.Below(2) == 0 {
        flags |= helios_ir.InstSafepoint
    }
    _ = try self.f.AddInst(4, 0, flags, helios_ir.RegSet.None())
    nargs := self.rng.Below(3)
    for k in 0..nargs {
        pick := try self.Pick(true)
        v := pick else { break }
        reg := if js { helios_ir.FastArgGpr(k + 1) } else { helios_ir.ShimArgGpr(self.abi, k) }
        r := reg else { break }
        try self.f.UseFixed(v, helios_ir.Location.InGpr(r))
    }
    nlate := self.rng.Below(3)
    for _ in 0..nlate {
        pick := try self.Pick(false)
        v := pick else { break }
        try self.f.AddOperand(helios_ir.MachOperand(vreg: v, kind: helios_ir.OperandKind.Use, pos: helios_ir.OperandPos.Late, constraint: helios_ir.Constraint.Any, aux: 0, loc: helios_ir.Location.None()))
    }
    if self.rng.Below(3) != 0 {
        rep := if self.rng.Below(2) == 0 { helios_ir.Rep.Tagged } else { helios_ir.Rep.Int32 }
        d := try self.f.AddVreg(rep, helios_ir.NoNode)
        try self.f.DefFixed(d, helios_ir.Location.InGpr(helios_ir.Gpr.Rax))
        try self.Avail(d)
    }
}

// A copy of one value into a new one (an `InstMove` the allocator may coalesce).
BtaTGen.MoveInst(mut self): layout.CompileError!void {
    self.picked.Clear()
    pick := try self.Pick(false)
    v := pick else { return }
    d := try self.f.AddVreg(self.f.VregAt(v).rep, helios_ir.NoNode)
    _ = try self.f.AddInst(5, 0, helios_ir.InstMove, helios_ir.RegSet.None())
    try self.f.Use(v, helios_ir.Constraint.Reg)
    try self.f.Def(d, helios_ir.Constraint.Reg)
    try self.Avail(d)
}

// An instruction that clobbers one or two registers (as `idiv` does `rdx`), reading one value anywhere.
BtaTGen.ClobberInst(mut self): layout.CompileError!void {
    self.picked.Clear()
    var set := helios_ir.RegSet.None()
    n := 1 + self.rng.Below(2)
    for _ in 0..n {
        r := BtaTGprs[self.rng.Below(11)]
        set = set.Union(helios_ir.RegSet.OfGpr(Cast[helios_ir.Gpr](r)))
    }
    _ = try self.f.AddInst(6, 0, 0, set)
    pick := try self.Pick(false)
    if v := pick {
        try self.f.Use(v, helios_ir.Constraint.Any)
    }
}

// One random instruction that is not a terminator.
BtaTGen.Inst(mut self): layout.CompileError!void {
    k := self.rng.Below(12)
    if k < 3 {
        try self.DefInst()
    } else if k < 7 {
        try self.OpInst()
    } else if k < 9 {
        try self.CallInst()
    } else if k < 10 {
        try self.MoveInst()
    } else if k < 11 {
        try self.ClobberInst()
    } else {
        try self.OpInst()
    }
}

// `n` random instructions in the current block.
BtaTGen.Straight(mut self, n: int): layout.CompileError!void {
    for _ in 0..n {
        try self.Inst()
    }
}

// A terminator: a branch on a value read in a register or anywhere, or a jump.
BtaTGen.Terminator(mut self, branch: bool): layout.CompileError!void {
    op: u16 = if branch { 7 } else { 8 }
    _ = try self.f.AddInst(op, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    if branch {
        self.picked.Clear()
        pick := try self.Pick(true)
        if v := pick {
            c := if self.rng.Below(2) == 0 { helios_ir.Constraint.Reg } else { helios_ir.Constraint.Any }
            try self.f.Use(v, c)
        }
    }
}

// An available value of representation `rep` (one exists: the caller took `rep` from one).
BtaTGen.OfRep(mut self, rep: helios_ir.Rep): layout.CompileError!u32 {
    for _ in 0..16 {
        x := self.rng.Below(self.avail.Len())
        v := self.avail[x]
        if self.f.VregAt(v).rep == rep {
            return v
        }
    }
    for v in self.avail.Items() {
        if self.f.VregAt(v).rep == rep {
            return v
        }
    }
    fail layout.CompileError.Internal()
}

// Up to `n` representations of available values, for block parameters, into `reps`.
BtaTGen.ParamReps(mut self, n: int, reps: mut List[helios_ir.Rep]): layout.CompileError!void {
    reps.Clear()
    if self.avail.Len() == 0 {
        return
    }
    for _ in 0..n {
        x := self.rng.Below(self.avail.Len())
        v := self.avail[x]
        reps.Push(self.f.VregAt(v).rep) else { fail layout.CompileError.Internal() }
    }
}

// Arguments of representations `reps` from the available values, into `args`.
BtaTGen.Args(mut self, reps: []helios_ir.Rep, args: mut List[u32]): layout.CompileError!void {
    args.Clear()
    for rep in reps {
        args.Push(try self.OfRep(rep)) else { fail layout.CompileError.Internal() }
    }
}

// Parameters of representations `reps` for the block just started, made available.
BtaTGen.Params(mut self, reps: []helios_ir.Rep): layout.CompileError!void {
    for rep in reps {
        p := try self.f.AddVreg(rep, helios_ir.NoNode)
        try self.f.AddParam(p)
        try self.Avail(p)
    }
}

// A diamond: the current block branches to two arms, each jumping to a join block with parameters.
BtaTGen.Diamond(mut self, a: &Arena): layout.CompileError!void {
    nb := Trunc[u32](self.f.BlockCount())
    var reps := List[helios_ir.Rep].New(a)
    var args := List[u32].New(a)
    njoin := self.rng.Below(3)
    try self.ParamReps(njoin, mut reps)
    try self.Terminator(true)
    _ = try self.f.AddSucc(nb, BtaTNoArgs)
    _ = try self.f.AddSucc(nb + 1, BtaTNoArgs)
    mark := self.avail.Len()
    for _ in 0..2 {
        _ = try self.f.StartBlock(helios_ir.NoBlock)
        n := 1 + self.rng.Below(5)
        try self.Straight(n)
        try self.Args(reps.Items(), mut args)
        try self.Terminator(false)
        _ = try self.f.AddSucc(nb + 2, args.Items())
        self.avail.Truncate(mark)
    }
    _ = try self.f.StartBlock(helios_ir.NoBlock)
    try self.Params(reps.Items())
}

// A loop: the current block jumps to a header with parameters, which branches to a body (jumping back with new
// arguments) or to the exit block.
BtaTGen.Loop(mut self, a: &Arena): layout.CompileError!void {
    nb := Trunc[u32](self.f.BlockCount())
    var reps := List[helios_ir.Rep].New(a)
    var args := List[u32].New(a)
    np := 1 + self.rng.Below(3)
    try self.ParamReps(np, mut reps)
    try self.Args(reps.Items(), mut args)
    try self.Terminator(false)
    _ = try self.f.AddSucc(nb, args.Items())
    _ = try self.f.StartBlock(helios_ir.NoBlock)
    try self.Params(reps.Items())
    nh := self.rng.Below(3)
    try self.Straight(nh)
    try self.Terminator(true)
    _ = try self.f.AddSucc(nb + 1, BtaTNoArgs)
    _ = try self.f.AddSucc(nb + 2, BtaTNoArgs)
    mark := self.avail.Len()
    _ = try self.f.StartBlock(helios_ir.NoBlock)
    nbody := 1 + self.rng.Below(6)
    try self.Straight(nbody)
    try self.Args(reps.Items(), mut args)
    try self.Terminator(false)
    _ = try self.f.AddSucc(nb, args.Items())
    self.avail.Truncate(mark)
    _ = try self.f.StartBlock(helios_ir.NoBlock)
}

// The whole function: a few values, then straight runs, diamonds and loops, then a return of a value in rax.
BtaTGen.Build(mut self, a: &Arena): layout.CompileError!void {
    _ = try self.f.StartBlock(helios_ir.NoBlock)
    ndefs := 3 + self.rng.Below(self.defs)
    for _ in 0..ndefs {
        try self.DefInst()
    }
    nregions := 2 + self.rng.Below(self.regions)
    for _ in 0..nregions {
        k := self.rng.Below(3)
        if k == 0 {
            n := 1 + self.rng.Below(8)
            try self.Straight(n)
        } else if k == 1 {
            try self.Diamond(a)
        } else {
            try self.Loop(a)
        }
    }
    ntail := self.rng.Below(4)
    try self.Straight(ntail)
    _ = try self.f.AddInst(3, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    self.picked.Clear()
    pick := try self.Pick(true)
    if v := pick {
        try self.f.UseFixed(v, helios_ir.Location.InGpr(helios_ir.Gpr.Rax))
    }
    try self.f.Finish(a)
}

// Generates seed `seed` (size bounds `defs` and `regions`) and allocates it; true when the allocation succeeds, both
// rows and the checker accept it, and (with `stepped`) one unit per step gives the same text. Otherwise prints the
// seed, the function and its allocation.
BtaTStressOne(sys: &System, seed: u64, abi: helios_ir.Abi, defs: int, regions: int, stepped: bool): layout.CompileError!bool {
    var arena := Arena.New(sys.heap) else { fail layout.CompileError.Internal() }
    defer arena.Free()
    var fg := BtaTGen.New(&arena, seed, abi, defs, regions)
    try fg.Build(&arena)
    f := &fg.f
    g := helios_ir.Graph.New(&arena)
    alloc := BacktrackRun(&arena, f, &g, BacktrackWorkLimit) else {
        sys.Print("seed {s}: the allocator failed\n", (s: seed)) else {}
        BtaTDump(sys, f, none, &arena)
        return false
    }
    if !(try BtaTClean(sys, &arena, f, &alloc)) {
        sys.Print("seed {s}: rejected\n", (s: seed)) else {}
        BtaTDump(sys, f, some(&alloc), &arena)
        return false
    }
    if stepped {
        one := try BtaTText(&arena, f, 1)
        all := try BtaTText(&arena, f, 1 << 30)
        if one != all {
            sys.Print("seed {s}: stepping changed the result\n", (s: seed)) else {}
            BtaTDump(sys, f, some(&alloc), &arena)
            return false
        }
    }
    return true
}

// Prints a failing seed's function with its operand locations and, given its allocation, every vreg's ranges and the
// moves at points and on edges (locations as kind:register:offset).
BtaTDump(sys: &System, f: &helios_ir.MachFunc, alloc: ?&helios_ir.MachAlloc, a: &Arena) {
    text := helios_ir.MachText(f, alloc, a) else { "" }
    sys.Print("{t}\n", (t: text)) else {}
    al := alloc else { return }
    for v in 0..f.VregCount() {
        sys.Print("v{v}:", (v: v)) else {}
        for r in al.RangesOf(Trunc[u32](v)) {
            sys.Print(" [{a},{b})", (a: r.from, b: r.to)) else {}
            BtaTLoc(sys, r.loc)
        }
        sys.Print("\n", ()) else {}
    }
    for p in 0..f.InstCount() * 2 {
        ms := al.MovesAt(Trunc[u32](p))
        if ms.Len() > 0 {
            sys.Print("moves@{p}:", (p: p)) else {}
            BtaTMoves(sys, ms)
        }
    }
    for e in 0..f.EdgeCount() {
        ed := f.EdgeAt(Trunc[u32](e))
        sys.Print("edge{e} b{x}->b{y}:", (e: e, x: ed.from, y: ed.to)) else {}
        BtaTMoves(sys, al.EdgeMoves(Trunc[u32](e)))
    }
}

// Prints one location.
BtaTLoc(sys: &System, l: helios_ir.Location) {
    sys.Print(" {k}:{r}:{a}", (k: u8(l.kind), r: l.reg, a: l.at)) else {}
}

// Prints a move run and ends the line.
BtaTMoves(sys: &System, ms: []helios_ir.MachMove) {
    for m in ms {
        BtaTLoc(sys, m.src)
        sys.Print(" ->", ()) else {}
        BtaTLoc(sys, m.dst)
        sys.Print(";", ()) else {}
    }
    sys.Print("\n", ()) else {}
}

test "L7-15 L7-16 backtracking allocator: 2,000 generated functions, both ABIs, all accepted by the rows and the checker" (sys: &System) {
    var failures := 0
    var seed: u64 = 1
    for s in 0..2000 {
        seed = seed *% 0x9E37_79B9_7F4A_7C15 +% 1
        abi := if s % 2 == 0 { helios_ir.Abi.SysV } else { helios_ir.Abi.Win64 }
        if !(try BtaTStressOne(sys, seed, abi, 12, 8, s % 8 == 0)) {
            failures += 1
        }
    }
    Assert(failures == 0)
}

test "L7-16 backtracking allocator: the generated functions that found review R8 and R10 are accepted" (sys: &System) {
    // R8: a loop parameter copied into a two-address def's register at the header's first instruction was stored
    // from there before the body's JS call. R10: a call result in rax, merged with a loop parameter, was copied past
    // its own segment, whose move then overwrote it.
    for abi in [helios_ir.Abi.SysV, helios_ir.Abi.Win64] {
        Assert(try BtaTStressOne(sys, 7036275296996935121, abi, 4, 4, true))
        Assert(try BtaTStressOne(sys, 15840651893070052366, abi, 4, 8, true))
    }
}
