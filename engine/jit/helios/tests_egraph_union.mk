// Why: E-graph union-find and e-class circular rings must remain consistent under random rewrites, in-walk unions, no-op self-unions, and mismatched representations.
// What: Five unit tests and a random-graph evaluation oracle (EgTestRng, EgTestValuesAgree, EgTestRingsAreClasses, EgTestWalkJoin, EgTestSelfJoin, EgTestCrossRep).
// How: Generates random Int32 e-graphs under sound rewrites, checks every class evaluates to one value, confirms an unsound oracle catches bugs, and exercises in-walk joins and cross-rep rejection.

import helios_ir
import layout

// A xorshift64* generator: the random tests are seeded, so a failure reproduces.
struct EgTestRng {
    s: u64
}

EgTestRng.Next(mut self): u64 {
    self.s ^= self.s >> 12
    self.s ^= self.s << 25
    self.s ^= self.s >> 27
    return self.s *% 0x2545_F491_4F6C_DD1D
}

// A value in 0..n.
EgTestRng.Below(mut self, n: int): int {
    return Trunc[int](self.Next() % u64(Cast[u32](n)))
}

// Boundary Int32 operands and bit patterns, as interpreter values.
const EgTestEdges: [7]u64 = [0, 1, 0xFFFF_FFFF, 0x7FFF_FFFF, 0x8000_0000, 0x5555_5555, 2]

// The Int32 ops the random graphs use, all evaluated by `EvalPure`.
const EgTestOps: [8]helios_ir.Op = [
    helios_ir.Op.Int32Add,
    helios_ir.Op.Int32Sub,
    helios_ir.Op.Int32Mul,
    helios_ir.Op.Int32Xor,
    helios_ir.Op.Int32And,
    helios_ir.Op.Int32Or,
    helios_ir.Op.Int32Neg,
    helios_ir.Op.Int32Not,
]

// True for an Int32 e-node that is not a constant.
EgTestIsInt32Op(eg: &Egraph, n: EgraphId): bool {
    return eg.Rep(n) == helios_ir.Rep.Int32 && eg.Op(n) != helios_ir.Op.ConstInt32
}

// Rewrites `n` to `(n + k) - k` for `count` fresh constants `k`. Sound, and every right side holds two nodes the rule
// matches again, so only the limits bound it.
EgTestGrow(eg: mut Egraph, n: EgraphId, count: int): layout.CompileError!void {
    ri := helios_ir.Rep.Int32
    for _ in 0..count {
        k := try eg.Make(helios_ir.Op.ConstInt32, ri, u64(Cast[u32](eg.Count())), EgraphNoArgs)
        add := try eg.Make(helios_ir.Op.Int32Add, ri, 0, [n, k][..])
        sub := try eg.Make(helios_ir.Op.Int32Sub, ri, 0, [add, k][..])
        if !try eg.Rewrite(n, sub) {
            return
        }
    }
}

// The four test rules, then one sound growth rewrite per Int32 node (bounded by the depth limit).
EgTestRulesAndGrowOnce(eg: mut Egraph, n: EgraphId): layout.CompileError!void {
    try EgTestMatch(eg, n)
    if EgTestIsInt32Op(&*eg, n) {
        try EgTestGrow(eg, n, 1)
    }
}

// Sound growth with no bound but the limits: eight rewrites per Int32 node, each with two nodes rewritten again.
EgTestGrowUnbounded(eg: mut Egraph, n: EgraphId): layout.CompileError!void {
    if EgTestIsInt32Op(&*eg, n) {
        try EgTestGrow(eg, n, EgraphMaxRewrites)
    }
}

// Builds a random int32 graph of `steps` creations under `eg`'s matcher: leaves, edge constants and ops over earlier
// ids. Returns the number of leaves made (leaf i has immediate i).
EgTestRandomGraph(eg: mut Egraph, rng: mut EgTestRng, steps: int): layout.CompileError!int {
    ri := helios_ir.Rep.Int32
    var leaves := 0
    for _ in 0..steps {
        roll := rng.Below(10)
        if eg.Count() == 0 || roll == 0 {
            _ = try eg.MakeLeaf(Trunc[u32](leaves), helios_ir.Op.UnboxInt32, ri)
            leaves += 1
            continue
        }
        if roll == 1 {
            _ = try eg.Make(helios_ir.Op.ConstInt32, ri, EgTestEdges[rng.Below(EgTestEdges.Len())], EgraphNoArgs)
            continue
        }
        op := EgTestOps[rng.Below(EgTestOps.Len())]
        x := Trunc[u32](rng.Below(eg.Count()))
        y := Trunc[u32](rng.Below(eg.Count()))
        if helios_ir.Info(op).fixed == 1 {
            _ = try eg.Make(op, ri, 0, [x][..])
        } else {
            _ = try eg.Make(op, ri, 0, [x, y][..])
        }
    }
    return leaves
}

// The oracle: every id's value in one pass in id order (a leaf's from `leaf_values`, a node's by `EvalPure` over its
// operands' values, a union's its first half's), true when both halves of every union agree, every id has its
// class root's value, and every operand and half is a lower id.
EgTestValuesAgree(a: &Arena, eg: mut Egraph, leaf_values: []u64): layout.CompileError!bool {
    n := eg.Count()
    var v := a.Slice[u64](n) else { fail EgLimit() }
    for i in 0..n {
        id := Trunc[u32](i)
        for j in 0..3 {
            x := eg.Arg(id, j)
            if x != EgraphNone && x >= id {
                return false
            }
        }
        if eg.IsLeaf(id) {
            v[i] = leaf_values[Trunc[int](eg.Imm(id))]
        } else if eg.IsUnion(id) {
            if v[int(eg.Arg(id, 0))] != v[int(eg.Arg(id, 1))] {
                return false
            }
            v[i] = v[int(eg.Arg(id, 0))]
        } else {
            var o: [3]u64 = [0; 3]
            for j in 0..3 {
                x := eg.Arg(id, j)
                if x != EgraphNone {
                    o[j] = v[int(x)]
                }
            }
            v[i] = EvalPure(eg.Op(id), eg.Imm(id), o[0], o[1], o[2]) else { return false }
        }
    }
    for i in 0..n {
        if v[i] != v[int(eg.Find(Trunc[u32](i)))] {
            return false
        }
    }
    return true
}

// True when the rings are exactly the union-find classes and each class's root is its lowest id.
EgTestRingsAreClasses(eg: mut Egraph): bool {
    var seen := 0
    for i in 0..eg.Count() {
        r := Trunc[u32](i)
        if eg.Find(r) != r {
            continue
        }
        // Walk r's ring: every member has root r and is above it, and the ring closes at r.
        var x := eg.nodes[i].next
        seen += 1
        for x != r {
            if eg.Find(x) != r || x < r || seen > eg.Count() {
                return false
            }
            seen += 1
            x = eg.nodes[int(x)].next
        }
    }
    // Every id lies on its root's ring, and on no other.
    return seen == eg.Count()
}

test "L7-03 e-graph classes: random graphs under sound rules keep every class one value (oracle)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var rng := EgTestRng(s: 0x9E37_79B9_7F4A_7C15)
    for _ in 0..12 {
        var eg := try Egraph.WithLimit(&arena, 0, 1 << 20, EgTestRulesAndGrowOnce)
        leaves := try EgTestRandomGraph(mut eg, mut rng, 60)
        Assert(eg.depth == 0 && EgTestRingsAreClasses(mut eg))
        var vals := try arena.Slice[u64](leaves)
        for _ in 0..8 {
            for k in 0..leaves {
                vals[k] = if rng.Below(4) == 0 { rng.Next() & 0xFFFF_FFFF } else { EgTestEdges[rng.Below(EgTestEdges.Len())] }
            }
            Assert(try EgTestValuesAgree(&arena, mut eg, vals[..]))
        }
    }
}

test "L7-03 e-graph classes: the oracle sees a wrong union" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var eg := try Egraph.WithLimit(&arena, 0, 64, EgTestJoinXor)
    ri := helios_ir.Rep.Int32
    x := try eg.MakeLeaf(0, helios_ir.Op.UnboxInt32, ri)
    y := try eg.MakeLeaf(1, helios_ir.Op.UnboxInt32, ri)
    _ = try eg.Make(helios_ir.Op.Int32Xor, ri, 0, [x, y][..])
    vals: [2]u64 = [3, 5]
    Assert(!try EgTestValuesAgree(&arena, mut eg, vals[..]))
}

// Walks the class of `Int32Not`'s operand and, at its first e-node `m`, rewrites the `Not` to `m` (unsound by design),
// which splices the node's ring into the walked one just after `m`. Each visit leaves a marker constant, `ConstWord64`
// of (visit number << 32) | id, for the test to read.
EgTestWalkJoin(eg: mut Egraph, n: EgraphId): layout.CompileError!void {
    if eg.Op(n) != helios_ir.Op.Int32Not {
        return
    }
    c := eg.Arg(n, 0)
    var visit: u64 = 1
    var m := eg.FirstNode(c)
    for m != EgraphNone {
        _ = try eg.Make(helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, (visit << 32) | u64(m), EgraphNoArgs)
        if visit == 1 {
            _ = try eg.Rewrite(n, m)
        }
        visit += 1
        m = eg.NextNode(c, m)
    }
}

// The four test rules and the walk above.
EgTestRulesAndWalk(eg: mut Egraph, n: EgraphId): layout.CompileError!void {
    try EgTestMatch(eg, n)
    try EgTestWalkJoin(eg, n)
}

test "L7-03 e-graph classes: a union into the class a matcher walks ends the walk with each e-node seen once" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var eg := try Egraph.WithLimit(&arena, 0, 256, EgTestRulesAndWalk)
    ri := helios_ir.Rep.Int32
    x := try eg.MakeLeaf(0, helios_ir.Op.UnboxInt32, ri)
    zero := try eg.Make(helios_ir.Op.ConstInt32, ri, 0, EgraphNoArgs)
    one := try eg.Make(helios_ir.Op.ConstInt32, ri, 1, EgraphNoArgs)
    // x's class gains three e-nodes: x + 0, x * 1 and -(-x).
    _ = try eg.Make(helios_ir.Op.Int32Add, ri, 0, [x, zero][..])
    _ = try eg.Make(helios_ir.Op.Int32Mul, ri, 0, [x, one][..])
    neg := try eg.Make(helios_ir.Op.Int32Neg, ri, 0, [x][..])
    _ = try eg.Make(helios_ir.Op.Int32Neg, ri, 0, [neg][..])
    var before: [8]EgraphId = [EgraphNone; 8]
    var nb := 0
    var m := eg.FirstNode(x)
    for m != EgraphNone {
        before[nb] = m
        nb += 1
        m = eg.NextNode(x, m)
    }
    Assert(nb == 3)
    first := eg.Count()
    inv := try eg.Make(helios_ir.Op.Int32Not, ri, 0, [x][..])
    // The Not e-node is the first id its creation made.
    inv_node := Trunc[u32](first)
    Assert(eg.Same(inv, x) && eg.Op(inv_node) == helios_ir.Op.Int32Not)
    // The walk saw x's three e-nodes and the `Not` spliced in after the first, each once, and nothing else.
    var seen := 0
    for i in first..eg.Count() {
        id := Trunc[u32](i)
        if !eg.IsNode(id) || eg.Op(id) != helios_ir.Op.ConstWord64 {
            continue
        }
        v := Trunc[u32](eg.Imm(id) & 0xFFFF_FFFF)
        var known := v == inv_node
        for k in 0..nb {
            known = known || v == before[k]
        }
        Assert(known && eg.Imm(id) >> 32 == u64(Cast[u32](seen + 1)))
        // No id twice: a later marker never names this one's id.
        for j in (i + 1)..eg.Count() {
            w := Trunc[u32](j)
            Assert(!eg.IsNode(w) || eg.Op(w) != helios_ir.Op.ConstWord64 || Trunc[u32](eg.Imm(w)) != v)
        }
        seen += 1
    }
    Assert(seen == nb + 1 && EgTestRingsAreClasses(mut eg))
}

// On `Int32And` (unsound by design): rewrites the node to itself, to its first operand twice, then to fresh leaves
// until `Rewrite` says the node is full; fails the test's `Make` when a rewrite into the class counted.
EgTestSelfJoin(eg: mut Egraph, n: EgraphId): layout.CompileError!void {
    if eg.Op(n) != helios_ir.Op.Int32And {
        return
    }
    self_ok := try eg.Rewrite(n, n)
    first_ok := try eg.Rewrite(n, eg.Arg(n, 0))
    again_ok := try eg.Rewrite(n, eg.Arg(n, 0))
    if !self_ok || !first_ok || !again_ok {
        fail layout.CompileError.Verify()
    }
    // One rewrite counted, so seven more fit and the seventh is the last.
    for j in 0..7 {
        k := try eg.MakeLeaf(Trunc[u32](2 + j), helios_ir.Op.Param, helios_ir.Rep.Int32)
        more := try eg.Rewrite(n, k)
        if more != (j < 6) {
            fail layout.CompileError.Verify()
        }
    }
}

test "L7-03 e-graph classes: a rewrite into the node's own class makes no union and does not count" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var eg := try Egraph.WithLimit(&arena, 0, 64, EgTestSelfJoin)
    ri := helios_ir.Rep.Int32
    x := try eg.MakeLeaf(0, helios_ir.Op.UnboxInt32, ri)
    y := try eg.MakeLeaf(1, helios_ir.Op.UnboxInt32, ri)
    r := try eg.Make(helios_ir.Op.Int32And, ri, 0, [x, y][..])
    // x, y, the node, one union for the rewrite to x, and a leaf and a union for each of the seven others.
    Assert(eg.Count() == 4 + 2 * 7 && eg.IsUnion(r) && eg.Same(r, x) && !eg.Same(r, y))
    Assert(EgTestRingsAreClasses(mut eg))
}

// Rewrites `Int32Neg` to a Float64 constant: a matcher bug, which `Rewrite` must refuse.
EgTestCrossRep(eg: mut Egraph, n: EgraphId): layout.CompileError!void {
    if eg.Op(n) != helios_ir.Op.Int32Neg {
        return
    }
    f := try eg.Make(helios_ir.Op.ConstFloat64, helios_ir.Rep.Float64, 0, EgraphNoArgs)
    _ = try eg.Rewrite(n, f)
}

test "L7-03 e-graph classes: a right side of another representation is a CompileError, never a union" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var eg := try Egraph.WithLimit(&arena, 0, 64, EgTestCrossRep)
    x := try eg.MakeLeaf(0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32)
    _ = eg.Make(helios_ir.Op.Int32Neg, helios_ir.Rep.Int32, 0, [x][..]) else {
        // Nothing was joined.
        for i in 0..eg.Count() {
            Assert(!eg.IsUnion(Trunc[u32](i)))
        }
        return
    }
    Assert(false)
}
