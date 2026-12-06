// Why: Linear-scan register allocation must remain valid, deterministic, and within its 32 MiB memory budget on large randomly generated O1-shaped control-flow graphs.
// What: `LsraGen`, `LsraGenGraph`, `LsraNaiveBarrier`, `LsraDeferredArms`, `LsraBenchAlloc`, `LsraBenchNodes`, 4 correctness `test` blocks, and 1 benchmark `test` block.
// How: Generates seeded graphs mixing arithmetic, divisions, shifts, checks, collecting/non-collecting calls, diamonds, and nested loops, then verifies allocation validity, crossing facts, memory caps, and execution parity.

import helios_ir
import layout
import std.mem
import std.testing

// A generator's state: the values each block may use (those of its dominators), a xorshift seed, the block being
// filled and the node count.
view struct LsraGen {
    ints: List[helios_ir.NodeId]
    floats: List[helios_ir.NodeId]
    refs: List[helios_ir.NodeId]
    rng: u64
    cur: helios_ir.BlockId
    made: int
    one: helios_ir.NodeId
    // One in `flow` of the steps that could open a diamond or a loop does.
    flow: int
    // How far back a long-lived pick reaches.
    reach: int
}

// A number below `n` (xorshift64).
LsraGen.Rand(mut self, n: int): int {
    var x := self.rng
    x ^= x << 13
    x ^= x >> 7
    x ^= x << 17
    self.rng = x
    return Trunc[int](x % Trunc[u64](n))
}

// An index into a pool of `len` values: usually one of the last eight (short intervals), sometimes one of the last
// 64 (long ones), now and then one of the last `reach` (a value live across much of the function).
LsraGen.Index(mut self, len: int): int {
    r := self.Rand(32)
    if len <= 8 {
        return self.Rand(len)
    }
    if r == 0 {
        return len - 1 - self.Rand(if len < self.reach { len } else { self.reach })
    }
    if r < 8 && len > 64 {
        return len - 1 - self.Rand(64)
    }
    return len - 1 - self.Rand(if len < 64 { len } else { 8 })
}

// An int32 value of the pool.
LsraGen.Int(mut self): helios_ir.NodeId {
    k := self.Index(self.ints.Len())
    return self.ints[k]
}

// A double value of the pool.
LsraGen.Float(mut self): helios_ir.NodeId {
    k := self.Index(self.floats.Len())
    return self.floats[k]
}

// A reference value of the pool.
LsraGen.Ref(mut self): helios_ir.NodeId {
    k := self.Index(self.refs.Len())
    return self.refs[k]
}

// Adds node `op` to the current block.
LsraGen.Add(mut self, g: mut helios_ir.Graph, op: helios_ir.Op, rep: helios_ir.Rep, imm: u64, ins: []helios_ir.NodeId): layout.CompileError!helios_ir.NodeId {
    self.made += 1
    return try g.AddImm(self.cur, op, rep, imm, ins)
}

// A graph of about `nodes` nodes from `seed`, in `g` (empty); one in `flow` chances of control flow is taken, and a
// long-lived pick reaches `reach` values back.
LsraGenGraph(g: mut helios_ir.Graph, a: &Arena, nodes: int, seed: u64, flow: int, reach: int): layout.CompileError!void {
    var s := LsraGen(ints: List[helios_ir.NodeId].New(a), floats: List[helios_ir.NodeId].New(a), refs: List[helios_ir.NodeId].New(a), rng: seed | 1, cur: 0, made: 0, one: 0, flow: flow, reach: reach)
    s.cur = try g.AddBlock()
    p0 := try s.Add(g, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    p1 := try s.Add(g, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    x := try s.Add(g, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, 0, [p0][..])
    y := try s.Add(g, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, 0, [p1][..])
    s.one = try s.Add(g, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    s.refs.Push(p0) else { fail LsraOom() }
    s.refs.Push(p1) else { fail LsraOom() }
    s.ints.Push(x) else { fail LsraOom() }
    s.ints.Push(y) else { fail LsraOom() }
    s.ints.Push(s.one) else { fail LsraOom() }
    f := try s.Add(g, helios_ir.Op.Int32ToFloat64, helios_ir.Rep.Float64, 0, [x][..])
    s.floats.Push(f) else { fail LsraOom() }
    for s.made < nodes {
        try s.Step(g, 0)
    }
    r := try s.Add(g, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, 0, [s.Int()][..])
    _ = try g.SetReturn(s.cur, r)
}

// One step in the current block at nesting `depth`: an operation, or a diamond or a loop of further steps.
LsraGen.Step(mut self, g: mut helios_ir.Graph, depth: int): layout.CompileError!void {
    r := self.Rand(27)
    if r >= 24 {
        try self.Check(g)
        return
    }
    if r < 7 {
        ops := [helios_ir.Op.Int32Add, helios_ir.Op.Int32Sub, helios_ir.Op.Int32Mul, helios_ir.Op.Int32Xor]
        v := try self.Add(g, ops[self.Rand(4)], helios_ir.Rep.Int32, 0, [self.Int(), self.Int()][..])
        self.ints.Push(v) else { fail LsraOom() }
    } else if r < 9 {
        ops := [helios_ir.Op.Int32Shl, helios_ir.Op.Int32Div, helios_ir.Op.Int32Mod]
        v := try self.DivOrShift(g, ops[self.Rand(3)])
        self.ints.Push(v) else { fail LsraOom() }
    } else if r < 12 {
        v := if self.Rand(2) == 0 {
            try self.Add(g, helios_ir.Op.Int32ToFloat64, helios_ir.Rep.Float64, 0, [self.Int()][..])
        } else {
            try self.Add(g, helios_ir.Op.Float64Mul, helios_ir.Rep.Float64, 0, [self.Float(), self.Float()][..])
        }
        self.floats.Push(v) else { fail LsraOom() }
    } else if r < 15 {
        try self.Call(g)
    } else if r < 16 {
        x := try self.Add(g, helios_ir.Op.AllocObject, helios_ir.Rep.Index32, 7, helios_ir.NoInputs)
        b := try self.Add(g, helios_ir.Op.BoxIndex, helios_ir.Rep.Tagged, u64(u8(helios_ir.TagKind.Object)), [x][..])
        self.refs.Push(b) else { fail LsraOom() }
    } else if r < 19 && depth < 3 && self.Rand(self.flow) == 0 {
        try self.Diamond(g, depth)
    } else if r < 21 && depth < 3 && self.Rand(self.flow) == 0 {
        try self.Loop(g, depth)
    } else {
        v := try self.Add(g, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, 0, [self.Int(), self.one][..])
        self.ints.Push(v) else { fail LsraOom() }
    }
}

// Keep the dividend and divisor distinct in SSA. A shared input would need a second copy that survives
// the divide, while linear scan reserves a single register for a late register use.
LsraGen.DivOrShift(mut self, g: mut helios_ir.Graph, op: helios_ir.Op): layout.CompileError!helios_ir.NodeId {
    lhs := self.Int()
    var rhs := self.Int()
    if lhs == rhs && op != helios_ir.Op.Int32Shl {
        rhs = try self.Add(g, helios_ir.Op.Copy, helios_ir.Rep.Int32, 0, [rhs][..])
    }
    return try self.Add(g, op, helios_ir.Rep.Int32, 0, [lhs, rhs][..])
}

// A check with a frame state (an instruction that may exit, its frame state's values early uses): a tag check on a
// reference, an overflow-checked add or a checked division.
LsraGen.Check(mut self, g: mut helios_ir.Graph): layout.CompileError!void {
    fs := try g.InternFrameState(0, Trunc[u32](self.made), helios_ir.NoFrameState, helios_ir.NoReg, [self.Ref(), self.Ref(), self.Ref(), self.Ref(), self.Int(), self.Float()][..])
    kind := self.Rand(3)
    var c := helios_ir.NoNode
    if kind == 0 {
        c = try self.Add(g, helios_ir.Op.CheckTag, helios_ir.Rep.None, u64(u8(helios_ir.TagKind.Int32)), [self.Ref()][..])
        try g.SetCheckKind(c, helios_ir.CheckKind.Int32)
    } else {
        c = if kind == 1 {
            try self.Add(g, helios_ir.Op.Int32AddChecked, helios_ir.Rep.Int32, 0, [self.Int(), self.Int()][..])
        } else {
            try self.DivOrShift(g, helios_ir.Op.Int32DivChecked)
        }
        try g.SetCheckKind(c, helios_ir.CheckKind.NoOverflow)
        self.ints.Push(c) else { fail LsraOom() }
    }
    try g.SetFrameState(c, fs)
}

// A runtime call (collecting or not) or a JS call on pool values, with a frame state naming pool values.
LsraGen.Call(mut self, g: mut helios_ir.Graph): layout.CompileError!void {
    t := try self.Add(g, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, 0, [self.Int()][..])
    fs := try g.InternFrameState(0, Trunc[u32](self.made), helios_ir.NoFrameState, helios_ir.NoReg, [self.Ref(), self.Ref(), self.Ref(), self.Ref(), self.Int(), self.Float(), t][..])
    kind := self.Rand(3)
    var c := helios_ir.NoNode
    if kind == 2 {
        c = try self.Add(g, helios_ir.Op.CallJs, helios_ir.Rep.Tagged, 0, [self.Ref(), self.Ref(), t][..])
        try g.SetFlags(c, helios_ir.CallAll)
    } else {
        arg := self.Ref()
        boxed := try self.Add(g, helios_ir.Op.BoxFloat64, helios_ir.Rep.Tagged, 0, [self.Float()][..])
        c = try self.Add(g, helios_ir.Op.CallRuntime, helios_ir.Rep.Tagged, 3, [t, arg, boxed][..])
        try g.SetFlags(c, if kind == 0 { helios_ir.CallMayCollect } else { 0 })
    }
    try g.SetFrameState(c, fs)
    self.refs.Push(c) else { fail LsraOom() }
}

// A diamond on a compare: two arms of a few steps (the second sometimes empty: a critical edge into the join), joined
// by a phi; the arms' values leave the pools at the join.
LsraGen.Diamond(mut self, g: mut helios_ir.Graph, depth: int): layout.CompileError!void {
    c := try self.Add(g, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, 0, [self.Int(), self.Int()][..])
    head := self.cur
    t := try g.AddBlock()
    j := try g.AddBlock()
    empty := self.Rand(2) == 0
    e := if empty { j } else { try g.AddBlock() }
    _ = try g.SetBranch(head, c, t, e)
    vt := try self.Arm(g, t, j, depth)
    ve := if empty { self.Int() } else { try self.Arm(g, e, j, depth) }
    self.cur = j
    phi := try g.AddPhi(j, helios_ir.Rep.Int32)
    // The join's predecessors are in edge order: the head's branch first when the second arm is empty.
    try g.SetInputs(phi, if empty { [ve, vt] } else { [vt, ve] }[..])
    self.made += 1
    self.ints.Push(phi) else { fail LsraOom() }
}

// One arm of a diamond: block `b` filled with a few steps, then a jump to `j`; its last int32 value.
LsraGen.Arm(mut self, g: mut helios_ir.Graph, b: helios_ir.BlockId, j: helios_ir.BlockId, depth: int): layout.CompileError!helios_ir.NodeId {
    keep := [self.ints.Len(), self.floats.Len(), self.refs.Len()]
    self.cur = b
    for _ in 0..1 + self.Rand(6) {
        try self.Step(g, depth + 1)
    }
    v := self.ints[self.ints.Len() - 1]
    _ = try g.SetJump(self.cur, j)
    self.ints.Truncate(keep[0])
    self.floats.Truncate(keep[1])
    self.refs.Truncate(keep[2])
    return v
}

// A counted loop: a header with a counter and an accumulator, a body of a few steps (calls included) and a poll,
// and the exit, where the header's phis stay in the pools.
LsraGen.Loop(mut self, g: mut helios_ir.Graph, depth: int): layout.CompileError!void {
    limit := self.Int()
    init := self.Int()
    // Keep boundary inputs from exhausting the interpreter at different points after inserting edge jumps.
    mask := try self.Add(g, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 3, helios_ir.NoInputs)
    bound := try self.Add(g, helios_ir.Op.Int32And, helios_ir.Rep.Int32, 0, [limit, mask][..])
    zero := try self.Add(g, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    pre := self.cur
    h := try g.AddBlock()
    body := try g.AddBlock()
    exit := try g.AddBlock()
    _ = try g.SetJump(pre, h)
    i := try g.AddPhi(h, helios_ir.Rep.Int32)
    acc := try g.AddPhi(h, helios_ir.Rep.Int32)
    self.made += 2
    self.cur = h
    c := try self.Add(g, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, 0, [i, bound][..])
    _ = try g.SetBranch(h, c, body, exit)
    keep := [self.ints.Len(), self.floats.Len(), self.refs.Len()]
    self.ints.Push(i) else { fail LsraOom() }
    self.ints.Push(acc) else { fail LsraOom() }
    self.cur = body
    for _ in 0..1 + self.Rand(6) {
        try self.Step(g, depth + 1)
    }
    acc2 := try self.Add(g, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, 0, [acc, self.Int()][..])
    i2 := try self.Add(g, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, 0, [i, self.one][..])
    fs := try g.InternFrameState(0, Trunc[u32](self.made), helios_ir.NoFrameState, helios_ir.NoReg, [self.Ref(), self.Ref(), self.Ref(), self.Ref(), acc2][..])
    poll := try self.Add(g, helios_ir.Op.Poll, helios_ir.Rep.None, 0, helios_ir.NoInputs)
    try g.SetFrameState(poll, fs)
    _ = try g.SetJump(self.cur, h)
    try g.SetInputs(i, [zero, i2][..])
    try g.SetInputs(acc, [init, acc2][..])
    self.ints.Truncate(keep[0])
    self.floats.Truncate(keep[1])
    self.refs.Truncate(keep[2])
    self.ints.Push(i) else { fail LsraOom() }
    self.ints.Push(acc) else { fail LsraOom() }
    self.cur = exit
}

test "L5-11 linear scan: generated graphs (calls, divisions, shifts, doubles, diamonds, loops) allocate validly and keep their Outcome" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    for seed in 0..40 {
        var scratch := try Arena.NewIn(arena.Alloc())
        defer scratch.Free()
        a := &scratch
        var before := helios_ir.Graph.New(a)
        var g := helios_ir.Graph.New(a)
        try LsraGenGraph(mut before, a, 150 + seed * 10, Trunc[u64](seed) * 7919 + 13, 1, 1 << 30)
        try LsraGenGraph(mut g, a, 150 + seed * 10, Trunc[u64](seed) * 7919 + 13, 1, 1 << 30)
        abi := if seed % 2 == 0 { helios_ir.Abi.Win64 } else { helios_ir.Abi.SysV }
        l := try LsraRun(mut g, abi, a, if seed % 3 == 0 { 1 } else { 1000 })
        Assert(try LsraTestValid(sys, a, &l))
        Assert(try LsraSameOutcomes(sys, a, &before, &g))
    }
}

// The barrier test of lsra_cross.mk's facts, by the definition (lsra_live.mk's file comment): any value across a JS
// call, a reference across a safepoint or a call, a value whose whole class the instruction clobbers.
LsraNaiveBarrier(f: &helios_ir.MachFunc, j: u32, c: int): bool {
    ins := f.InstAt(j)
    avoid := LsraAvoidOf(ins, f.Operands(j), f.Abi())
    js := (ins.flags & helios_ir.InstCallJs) != 0
    call := js || (ins.flags & helios_ir.InstCallShim) != 0
    return match c {
        0 { js || avoid.Covers(LsraClassRegs(helios_ir.RegClass.General)) }
        1 { call || (ins.flags & helios_ir.InstSafepoint) != 0 || avoid.Covers(LsraClassRegs(helios_ir.RegClass.General)) }
        _ { js || avoid.Covers(LsraClassRegs(helios_ir.RegClass.Xmm)) }
    }
}

test "L5-11 linear scan: the crossing facts answer every run of instructions like a scan of it" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    for seed in 0..4 {
        var scratch := try Arena.NewIn(arena.Alloc())
        defer scratch.Free()
        a := &scratch
        var g := helios_ir.Graph.New(a)
        try LsraGenGraph(mut g, a, 300 + seed * 100, Trunc[u64](seed) * 104729 + 7, 2, 64)
        l := try LsraRun(mut g, if seed % 2 == 0 { helios_ir.Abi.Win64 } else { helios_ir.Abi.SysV }, a, 1000)
        Assert(try LsraTestValid(sys, a, &l))
        f := l.Func()
        n := f.InstCount()
        var rng := LsraGen(ints: List[helios_ir.NodeId].New(a), floats: List[helios_ir.NodeId].New(a), refs: List[helios_ir.NodeId].New(a), rng: Trunc[u64](seed) + 99, cur: 0, made: 0, one: 0, flow: 1, reach: 1)
        for _ in 0..1500 {
            x := rng.Rand(n + 1)
            y := rng.Rand(n + 1)
            ja := Trunc[u32](if x < y { x } else { y })
            jb := Trunc[u32](if x < y { y } else { x })
            var avoid: u32 = 0
            var bar := [false, false, false]
            for j in ja..jb {
                avoid |= LsraAvoidOf(f.InstAt(j), f.Operands(j), f.Abi()).bits
                for c in 0..LsraCats {
                    bar[c] = bar[c] || LsraNaiveBarrier(f, j, c)
                }
            }
            Assert(l.cross.AvoidOver(ja, jb) == avoid)
            for c in 0..LsraCats {
                Assert(l.cross.BarrierIn(c, ja, jb) == bar[c])
            }
        }
    }
}

// Each definition is used only on its deferred arm. RPO visits the chain first, then the arms in reverse.
LsraDeferredArms(g: mut helios_ir.Graph, depth: int): layout.CompileError!helios_ir.NodeId {
    var b := try g.AddBlock()
    p := try g.AddImm(b, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    x := try g.Add(b, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p][..])
    one := try g.AddImm(b, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    cond := try g.Add(b, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [x, one][..])
    var first := helios_ir.NoNode
    for _ in 0..depth {
        v := try g.Add(b, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [x, one][..])
        if first == helios_ir.NoNode {
            first = v
        }
        arm := try g.AddBlock()
        rest := try g.AddBlock()
        _ = try g.SetBranch(b, cond, arm, rest)
        boxed := try g.Add(arm, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [v][..])
        _ = try g.SetReturn(arm, boxed)
        b = rest
    }
    last := try g.Add(b, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [x][..])
    _ = try g.SetReturn(b, last)
    return first
}

test "L5-11 linear scan: deferred arms reuse registers without treating lifetime holes as live" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    first := try LsraDeferredArms(mut g, 512)
    l := try LsraRun(mut g, helios_ir.Abi.Win64, &arena, DefaultStepBudget)
    Assert(l.IsDone() && l.Alloc().FrameSlots() == 0)
    Assert(try LsraTestValid(sys, &arena, &l))
    var split := false
    for p in l.ps.Of(first) {
        if p.nranges > 1 {
            hole := l.ps.spans[int(p.ranges_at)].to
            Assert(l.ps.spans[int(p.ranges_at + 1)].from > hole)
            Assert(l.LocAt(first, hole).IsNone())
            split = true
        }
    }
    Assert(split)
}

test "L5-11 linear scan: a 10,000-node graph allocates in less than 12 section 11's 32 MiB, with nothing per crossing" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g := helios_ir.Graph.New(&arena)
    try LsraGenGraph(mut g, &arena, LsraBenchNodes, 12345, LsraBenchFlow, LsraBenchReach)
    var c := mem.Counting.New(sys.heap.Alloc())
    var a := try Arena.NewIn(c.Alloc())
    defer a.Free()
    l := try LsraRun(mut g, helios_ir.Abi.Win64, &a, DefaultStepBudget)
    Assert(l.IsDone() && c.Peak() < 32 * 1024 * 1024)
    // One event per def, parameter and use point: none per (value, call it crosses), whatever the calls.
    var params := 0
    for b in 0..l.f.BlockCount() {
        params += l.f.Params(Trunc[u32](b)).Len()
    }
    Assert(l.iv.events.Len() <= l.f.OperandCount() + params)
    Assert(try LsraTestValid(sys, &arena, &l))
}

const LsraBenchNodes: int = 10000
// The bench graph's control flow: one in eight chances.
const LsraBenchFlow: int = 8
// The bench graph's longest-lived picks: 512 values back.
const LsraBenchReach: int = 512

// One repetition: a fresh generated graph allocated in steps of the default budget (graph build included).
LsraBenchAlloc(sys: &System, n: int) {
    for _ in 0..n {
        // INVARIANT LSRAB2: the benchmark provides heap space for one graph and its allocation.
        var a := Arena.New(sys.heap) else { Panic("cannot allocate the bench arena") }
        var g := helios_ir.Graph.New(&a)
        // INVARIANT LSRAB2: the benchmark provides heap space for one graph and its allocation.
        LsraGenGraph(mut g, &a, LsraBenchNodes, 12345, LsraBenchFlow, LsraBenchReach) else { Panic("cannot build the bench graph") }
        // INVARIANT LSRAB3: the 32 MiB regression checks this exact allocation with the verifier and checker.
        l := LsraRun(mut g, helios_ir.Abi.Win64, &a, DefaultStepBudget) else { Panic("the bench graph does not allocate") }
        // INVARIANT LSRAB1: the graph allocated whole; a short run would time less than it claims.
        Assert(l.IsDone() && g.NodeCount() >= LsraBenchNodes)
        a.Free()
    }
}

test "L5-11 bench: linear scan of a generated 10,000-node graph (graph build included)" (sys: &System) {
    testing.BenchSys(sys, LsraBenchAlloc)
}
