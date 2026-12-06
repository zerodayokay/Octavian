// Why: Elaboration after e-graph extraction must place loop-invariant computations in loop preheaders, rematerialize constants/addresses per use block, and skip irreducible regions.
// What: Five unit tests and IR test builders (ElabTestPipeline, ElabTestClean, ElabEntry, ElabBuildLoop, ElabBuildNest, ElabBuildIrreducible, ElabBuildAlternate).
// How: Drives full O2 middle-end pipelines on single loops, nested loops, and irreducible CFGs, checking block placement, SSA/Addr dominance, and interpreter outcome equivalence.

import helios_ir
import layout
import tuning

// The O2 middle end over `g`, every pass stepped by `budget`, intake rewriting under `matcher`.
ElabTestPipeline(a: &Arena, g: mut helios_ir.Graph, matcher: EgraphMatcher, budget: int): layout.CompileError!void {
    var split := SkelSplit.New(&*g)
    _ = try RunStepped(mut split, g, budget)
    var shape := try LoopShape.New(a, &*g)
    _ = try RunStepped(mut shape, g, budget)
    var eg := try Egraph.New(a, &*g, matcher)
    _ = try RunStepped(mut eg, g, budget)
    var ext := try Extraction.New(a, eg, tuning.OpCostsX64)
    _ = try RunStepped(mut ext, g, budget)
    var el := try Elaborate.New(a, &*g, ext)
    _ = try RunStepped(mut el, g, budget)
    var dce := try DeadNodes.New(a, &*g)
    _ = try RunStepped(mut dce, g, budget)
}

// True when `g` is in elaborated form: SSA (the test-local check; `oct_jit.verify` is listed after this module), no
// live detached node, and every `Addr` operand defined in its user's block (J26's form before allocation).
ElabTestClean(a: &Arena, g: &helios_ir.Graph): layout.CompileError!bool {
    if !(try LoopTestSsa(g, a)) {
        return false
    }
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if !helios_ir.IsLiveNode(g, n) || g.Resolve(n) != n {
            continue
        }
        if g.IsFloating(n) {
            return false
        }
        for k in 0..g.InputCount(n) {
            d := g.Input(n, k)
            if d != helios_ir.NoNode && g.RepOf(d) == helios_ir.Rep.Addr && g.NodeAt(d).block != g.NodeAt(n).block {
                return false
            }
        }
    }
    return true
}

// True when `n` is a live, placed node of block `b` with op `op`.
ElabTestIs(g: &helios_ir.Graph, n: helios_ir.NodeId, op: helios_ir.Op, b: helios_ir.BlockId): bool {
    return helios_ir.IsLiveNode(g, n) && g.Resolve(n) == n && g.Op(n) == op && g.NodeAt(n).block == b
}

// The number of live placed nodes of op `op` in block `b`.
ElabTestCount(g: &helios_ir.Graph, op: helios_ir.Op, b: helios_ir.BlockId): int {
    var count := 0
    for i in 0..g.NodeCount() {
        if ElabTestIs(g, Trunc[u32](i), op, b) {
            count += 1
        }
    }
    return count
}

// The number of live placed `ConstInt32 k` nodes in block `b`.
ElabTestConsts(g: &helios_ir.Graph, k: u64, b: helios_ir.BlockId): int {
    var count := 0
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if ElabTestIs(g, n, helios_ir.Op.ConstInt32, b) && g.NodeAt(n).imm == k {
            count += 1
        }
    }
    return count
}

// The block of the one live `Int32Mul` with a `ConstInt32 k` operand, or `NoBlock` when there is not exactly one.
ElabTestMulBlock(g: &helios_ir.Graph, k: u64): helios_ir.BlockId {
    var found := helios_ir.NoBlock
    var count := 0
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if !helios_ir.IsLiveNode(g, n) || g.Resolve(n) != n || g.IsFloating(n) || g.Op(n) != helios_ir.Op.Int32Mul {
            continue
        }
        for j in 0..2 {
            d := g.Input(n, j)
            if g.Op(d) == helios_ir.Op.ConstInt32 && g.NodeAt(d).imm == k {
                found = g.NodeAt(n).block
                count += 1
            }
        }
    }
    return if count == 1 { found } else { helios_ir.NoBlock }
}

// The two Int32 arguments, unboxed, and constants 0 and 1, in entry block `b`.
struct ElabEntry {
    p0: helios_ir.NodeId
    x: helios_ir.NodeId
    y: helios_ir.NodeId
    c0: helios_ir.NodeId
    c1: helios_ir.NodeId
}

// Builds `ElabEntry` in block `b`.
ElabBuildEntry(g: mut helios_ir.Graph, b: helios_ir.BlockId): layout.CompileError!ElabEntry {
    p0 := try g.AddImm(b, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    p1 := try g.AddImm(b, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    x := try g.Add(b, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p0][..])
    y := try g.Add(b, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p1][..])
    c0 := try g.AddImm(b, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    c1 := try g.AddImm(b, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    return ElabEntry(p0: p0, x: x, y: y, c0: c0, c1: c1)
}

// Sets the two operands of loop phi `phi` of header `h`: `init` from `pre`, `next` from `latch`.
ElabSetPhi(g: mut helios_ir.Graph, phi: helios_ir.NodeId, h: helios_ir.BlockId, pre: helios_ir.BlockId, init: helios_ir.NodeId, latch: helios_ir.BlockId, next: helios_ir.NodeId): layout.CompileError!void {
    try g.SetInput(phi, LoopTestSlot(&*g, h, pre), init)
    try g.SetInput(phi, LoopTestSlot(&*g, h, latch), next)
}

// if (0 < y) { s = 0; for (i = 0; i < y; i++) s += x * 3 + i * 3; return s } return x. The entry branches, so
// loop shaping makes the preheader; x * 3 is invariant, i * 3 is not, and both use the constant 3.
ElabBuildLoop(g: mut helios_ir.Graph): layout.CompileError!void {
    var b := [helios_ir.NoBlock; 5]
    for k in 0..5 {
        b[k] = try g.AddBlock()
    }
    e := try ElabBuildEntry(g, b[0])
    c3 := try g.AddImm(b[0], helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 3, helios_ir.NoInputs)
    pos := try g.Add(b[0], helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [e.c0, e.y][..])
    _ = try g.SetBranch(b[0], pos, b[1], b[4])
    i := try g.AddPhi(b[1], helios_ir.Rep.Int32)
    s := try g.AddPhi(b[1], helios_ir.Rep.Int32)
    lt := try g.Add(b[1], helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [i, e.y][..])
    _ = try g.SetBranch(b[1], lt, b[2], b[3])
    m := try g.Add(b[2], helios_ir.Op.Int32Mul, helios_ir.Rep.Int32, [e.x, c3][..])
    k := try g.Add(b[2], helios_ir.Op.Int32Mul, helios_ir.Rep.Int32, [i, c3][..])
    t := try g.Add(b[2], helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [m, k][..])
    s2 := try g.Add(b[2], helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [s, t][..])
    i2 := try g.Add(b[2], helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [i, e.c1][..])
    _ = try g.SetJump(b[2], b[1])
    r := try g.Add(b[3], helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [s][..])
    _ = try g.SetReturn(b[3], r)
    r4 := try g.Add(b[4], helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [e.x][..])
    _ = try g.SetReturn(b[4], r4)
    try ElabSetPhi(g, i, b[1], b[0], e.c0, b[2], i2)
    try ElabSetPhi(g, s, b[1], b[0], e.c0, b[2], s2)
}

// acc = 0; for (i = 0; i < y; i++) for (j = 0; j < y; j++) acc += x * 3 + (j + i * 5); return acc. x * 3 is
// invariant in both loops, i * 5 in the inner one only.
ElabBuildNest(g: mut helios_ir.Graph): layout.CompileError!void {
    var b := [helios_ir.NoBlock; 6]
    for k in 0..6 {
        b[k] = try g.AddBlock()
    }
    e := try ElabBuildEntry(g, b[0])
    c3 := try g.AddImm(b[0], helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 3, helios_ir.NoInputs)
    c5 := try g.AddImm(b[0], helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 5, helios_ir.NoInputs)
    _ = try g.SetJump(b[0], b[1])
    // b1: the outer header.
    i := try g.AddPhi(b[1], helios_ir.Rep.Int32)
    acc := try g.AddPhi(b[1], helios_ir.Rep.Int32)
    lti := try g.Add(b[1], helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [i, e.y][..])
    _ = try g.SetBranch(b[1], lti, b[2], b[5])
    // b2: the inner header.
    j := try g.AddPhi(b[2], helios_ir.Rep.Int32)
    acc2 := try g.AddPhi(b[2], helios_ir.Rep.Int32)
    ltj := try g.Add(b[2], helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [j, e.y][..])
    _ = try g.SetBranch(b[2], ltj, b[3], b[4])
    // b3: the inner body.
    ma := try g.Add(b[3], helios_ir.Op.Int32Mul, helios_ir.Rep.Int32, [e.x, c3][..])
    mb := try g.Add(b[3], helios_ir.Op.Int32Mul, helios_ir.Rep.Int32, [i, c5][..])
    mc := try g.Add(b[3], helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [j, mb][..])
    md := try g.Add(b[3], helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [ma, mc][..])
    acc4 := try g.Add(b[3], helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [acc2, md][..])
    j2 := try g.Add(b[3], helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [j, e.c1][..])
    _ = try g.SetJump(b[3], b[2])
    // b4: the outer latch; b5: the exit.
    i2 := try g.Add(b[4], helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [i, e.c1][..])
    _ = try g.SetJump(b[4], b[1])
    r := try g.Add(b[5], helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [acc][..])
    _ = try g.SetReturn(b[5], r)
    try ElabSetPhi(g, i, b[1], b[0], e.c0, b[4], i2)
    try ElabSetPhi(g, acc, b[1], b[0], e.c0, b[4], acc2)
    try ElabSetPhi(g, j, b[2], b[1], e.c0, b[3], j2)
    try ElabSetPhi(g, acc2, b[2], b[1], acc, b[3], acc4)
}

test "L7-05 elaboration: a loop-invariant computation lands in the preheader; constants are rematerialized per use block" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var orig := helios_ir.Graph.New(&arena)
    var g := helios_ir.Graph.New(&arena)
    try ElabBuildLoop(mut orig)
    try ElabBuildLoop(mut g)
    try ElabTestPipeline(&arena, mut g, EgTestNoRules, 1 << 20)
    Assert(try ElabTestClean(&arena, &g))
    Assert(try LoopSameOutcomes(&arena, &orig, &g))
    tree := try LoopTestTree(&g, &arena)
    pre := tree.LoopAt(0).preheader
    // The entry branches, so the preheader is the block loop shaping made; b2 is the body.
    Assert(tree.Count() == 1 && pre != helios_ir.NoBlock && pre != 0 && tree.Contains(0, 2))
    // x * 3 and x itself are in the preheader; i * 3 stays in the body.
    Assert(ElabTestCount(&g, helios_ir.Op.Int32Mul, pre) == 1 && ElabTestCount(&g, helios_ir.Op.Int32Mul, 2) == 1)
    Assert(ElabTestCount(&g, helios_ir.Op.UnboxInt32, pre) == 1)
    // The constant 3 is made once in each block that uses it, the preheader and the body, never hoisted between
    // them; 1 only in the body (i + 1).
    Assert(ElabTestConsts(&g, 3, pre) == 1 && ElabTestConsts(&g, 3, 2) == 1 && ElabTestConsts(&g, 3, 0) == 0)
    Assert(ElabTestConsts(&g, 1, 2) == 1 && ElabTestConsts(&g, 1, pre) == 0 && ElabTestConsts(&g, 1, 0) == 0)
    // Nothing is computed in the loop but what depends on it: the body holds i * 3, the two adds and i + 1.
    Assert(ElabTestCount(&g, helios_ir.Op.Int32Add, 2) == 3)
}

test "L7-05 elaboration: in a nest, work invariant in both loops lands in the outer preheader, in the inner only in the inner one" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var orig := helios_ir.Graph.New(&arena)
    var g := helios_ir.Graph.New(&arena)
    try ElabBuildNest(mut orig)
    try ElabBuildNest(mut g)
    try ElabTestPipeline(&arena, mut g, EgTestNoRules, 1 << 20)
    Assert(try ElabTestClean(&arena, &g))
    Assert(try LoopSameOutcomes(&arena, &orig, &g))
    tree := try LoopTestTree(&g, &arena)
    Assert(tree.Count() == 2)
    outer := tree.LoopAt(0).preheader
    inner := tree.LoopAt(1).preheader
    Assert(outer == 0 && inner != helios_ir.NoBlock && inner != 1 && tree.Contains(0, inner) && !tree.Contains(1, inner))
    Assert(ElabTestMulBlock(&g, 3) == outer && ElabTestMulBlock(&g, 5) == inner)
    // The inner body (b3) keeps j + i * 5, the sum and the accumulation, and j + 1.
    Assert(ElabTestCount(&g, helios_ir.Op.Int32Mul, 3) == 0 && ElabTestCount(&g, helios_ir.Op.Int32Add, 3) == 4)
}

// b0 enters a two-entry cycle b1 <-> b2 at either block (an irreducible region); b2 switches on x * 3 back to
// b1 (0), to itself (3) or out to b3.
ElabBuildIrreducible(g: mut helios_ir.Graph): layout.CompileError!void {
    var b := [helios_ir.NoBlock; 4]
    for k in 0..4 {
        b[k] = try g.AddBlock()
    }
    e := try ElabBuildEntry(g, b[0])
    c3 := try g.AddImm(b[0], helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 3, helios_ir.NoInputs)
    cond := try g.Add(b[0], helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [e.x, e.y][..])
    _ = try g.SetBranch(b[0], cond, b[1], b[2])
    _ = try g.SetJump(b[1], b[2])
    key := try g.Add(b[2], helios_ir.Op.Int32Mul, helios_ir.Rep.Int32, [e.x, c3][..])
    cases: [2]u32 = [0, 3]
    targets: [2]helios_ir.BlockId = [b[1], b[2]]
    _ = try g.SetSwitch(b[2], key, cases[..], targets[..], b[3])
    r := try g.Add(b[3], helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [e.y][..])
    _ = try g.SetReturn(b[3], r)
}

test "L7-05 elaboration: nothing is hoisted out of an irreducible region" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var orig := helios_ir.Graph.New(&arena)
    var g := helios_ir.Graph.New(&arena)
    try ElabBuildIrreducible(mut orig)
    try ElabBuildIrreducible(mut g)
    try ElabTestPipeline(&arena, mut g, EgTestNoRules, 1 << 20)
    Assert(try ElabTestClean(&arena, &g))
    Assert(try LoopSameOutcomes(&arena, &orig, &g))
    tree := try LoopTestTree(&g, &arena)
    Assert(tree.Count() == 1 && tree.LoopAt(0).irreducible && tree.IsIrreducible(2))
    // x * 3 stays in b2, where the switch uses it, though its operand x is computed in the entry (for the branch,
    // and reused from there).
    Assert(ElabTestCount(&g, helios_ir.Op.Int32Mul, 2) == 1 && ElabTestCount(&g, helios_ir.Op.Int32Mul, 0) == 0)
    Assert(ElabTestCount(&g, helios_ir.Op.UnboxInt32, 0) == 2 && ElabTestCount(&g, helios_ir.Op.UnboxInt32, 2) == 0)
}

// for (i = 0; i < y; i++) { enter the cycle b3 <-> b4 at either block; b4 switches on x * 3 back to b3 (0) or on to
// the latch } return i: an irreducible region inside a loop whose entry is a natural preheader (b0 jumps to b1).
ElabBuildIrreducibleInLoop(g: mut helios_ir.Graph): layout.CompileError!void {
    var b := [helios_ir.NoBlock; 7]
    for k in 0..7 {
        b[k] = try g.AddBlock()
    }
    e := try ElabBuildEntry(g, b[0])
    c3 := try g.AddImm(b[0], helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 3, helios_ir.NoInputs)
    _ = try g.SetJump(b[0], b[1])
    i := try g.AddPhi(b[1], helios_ir.Rep.Int32)
    lt := try g.Add(b[1], helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [i, e.y][..])
    _ = try g.SetBranch(b[1], lt, b[2], b[6])
    cond := try g.Add(b[2], helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [e.x, e.y][..])
    _ = try g.SetBranch(b[2], cond, b[3], b[4])
    _ = try g.SetJump(b[3], b[4])
    key := try g.Add(b[4], helios_ir.Op.Int32Mul, helios_ir.Rep.Int32, [e.x, c3][..])
    cases: [1]u32 = [0]
    targets: [1]helios_ir.BlockId = [b[3]]
    _ = try g.SetSwitch(b[4], key, cases[..], targets[..], b[5])
    i2 := try g.Add(b[5], helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [i, e.c1][..])
    _ = try g.SetJump(b[5], b[1])
    r := try g.Add(b[6], helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [i][..])
    _ = try g.SetReturn(b[6], r)
    try ElabSetPhi(g, i, b[1], b[0], e.c0, b[5], i2)
}

test "L7-05 elaboration: a loop holding an irreducible region keeps its invariant work, preheader or not" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var orig := helios_ir.Graph.New(&arena)
    var g := helios_ir.Graph.New(&arena)
    try ElabBuildIrreducibleInLoop(mut orig)
    try ElabBuildIrreducibleInLoop(mut g)
    try ElabTestPipeline(&arena, mut g, EgTestNoRules, 1 << 20)
    Assert(try ElabTestClean(&arena, &g))
    Assert(try LoopSameOutcomes(&arena, &orig, &g))
    tree := try LoopTestTree(&g, &arena)
    // One loop, flagged for the region it holds, with b0 as its preheader: only the flag keeps x * 3 in b4.
    Assert(tree.Count() == 1 && tree.LoopAt(0).irreducible && tree.LoopAt(0).preheader == 0 && tree.IsIrreducible(4))
    Assert(ElabTestCount(&g, helios_ir.Op.Int32Mul, 4) == 1 && ElabTestCount(&g, helios_ir.Op.Int32Mul, 0) == 0)
}

// s = 0; for (i = 0; i < y; i++) s += (x * 3 + i * 3) + (y * 3 + (i + 1) * 3): users of the constant 3 alternate
// between the preheader (x * 3, y * 3, hoisted) and the body (i * 3, (i + 1) * 3), in that elaboration order.
ElabBuildAlternate(g: mut helios_ir.Graph): layout.CompileError!void {
    var b := [helios_ir.NoBlock; 4]
    for k in 0..4 {
        b[k] = try g.AddBlock()
    }
    e := try ElabBuildEntry(g, b[0])
    c3 := try g.AddImm(b[0], helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 3, helios_ir.NoInputs)
    _ = try g.SetJump(b[0], b[1])
    i := try g.AddPhi(b[1], helios_ir.Rep.Int32)
    s := try g.AddPhi(b[1], helios_ir.Rep.Int32)
    lt := try g.Add(b[1], helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [i, e.y][..])
    _ = try g.SetBranch(b[1], lt, b[2], b[3])
    m1 := try g.Add(b[2], helios_ir.Op.Int32Mul, helios_ir.Rep.Int32, [e.x, c3][..])
    k1 := try g.Add(b[2], helios_ir.Op.Int32Mul, helios_ir.Rep.Int32, [i, c3][..])
    a1 := try g.Add(b[2], helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [m1, k1][..])
    m2 := try g.Add(b[2], helios_ir.Op.Int32Mul, helios_ir.Rep.Int32, [e.y, c3][..])
    i2 := try g.Add(b[2], helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [i, e.c1][..])
    k2 := try g.Add(b[2], helios_ir.Op.Int32Mul, helios_ir.Rep.Int32, [i2, c3][..])
    a2 := try g.Add(b[2], helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [m2, k2][..])
    t := try g.Add(b[2], helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [a1, a2][..])
    s2 := try g.Add(b[2], helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [s, t][..])
    _ = try g.SetJump(b[2], b[1])
    r := try g.Add(b[3], helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [s][..])
    _ = try g.SetReturn(b[3], r)
    try ElabSetPhi(g, i, b[1], b[0], e.c0, b[2], i2)
    try ElabSetPhi(g, s, b[1], b[0], e.c0, b[2], s2)
}

test "L7-05 elaboration: a constant whose users alternate between the body and its preheader has one copy in each" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var orig := helios_ir.Graph.New(&arena)
    var g := helios_ir.Graph.New(&arena)
    try ElabBuildAlternate(mut orig)
    try ElabBuildAlternate(mut g)
    try ElabTestPipeline(&arena, mut g, EgTestNoRules, 1 << 20)
    Assert(try ElabTestClean(&arena, &g))
    Assert(try LoopSameOutcomes(&arena, &orig, &g))
    Assert(ElabTestCount(&g, helios_ir.Op.Int32Mul, 0) == 2 && ElabTestCount(&g, helios_ir.Op.Int32Mul, 2) == 2)
    Assert(ElabTestConsts(&g, 3, 0) == 1 && ElabTestConsts(&g, 3, 2) == 1)
}
