// Why: The generated decision-tree rewrite matcher must fire every rule whenever its conditions hold and produce the exact same single-level rewrites as a naive backtracking reference matcher.
// What: `RulesMakeOnce`, `RulesUnionsSince`, `RulesOwnFires`, `RulesTestOwnFires`, `RulesRng`, `RulesDiffSide`, `RulesDiffSampleWith`, `RulesDiffCompare`, and 2 differential `test` blocks.
// How: Tests every rule individually on its own left-hand side across constant pairs, then samples 4,000 random e-graphs under both the generated matcher and `RulesRefMatch` to assert identical rewrite sets.

import helios_ir
import layout

// ---- One level ----

/// Makes `op` over `args` under `matcher` at the last rewrite depth: the matcher runs once on the new node and its
/// right sides are not rewritten. The node, or none when it existed already (then no matcher ran).
RulesMakeOnce(eg: mut Egraph, matcher: EgraphMatcher, op: helios_ir.Op, rep: helios_ir.Rep, imm: u64, args: []EgraphId): layout.CompileError!?EgraphId {
    before := eg.Count()
    saved := eg.matcher
    eg.matcher = matcher
    eg.depth = EgraphMaxDepth - 1
    _ = try eg.Make(op, rep, imm, args)
    eg.depth = 0
    eg.matcher = saved
    if eg.Count() == before {
        return none
    }
    return some(Trunc[u32](before))
}

/// The number of unions made after node `n`: under `RulesMakeOnce`, the rewrites the matcher reported for it.
RulesUnionsSince(eg: &Egraph, n: EgraphId): int {
    var k := 0
    for i in int(n) + 1..eg.Count() {
        if eg.IsUnion(Trunc[u32](i)) {
            k += 1
        }
    }
    return k
}

// ---- Own instances ----

/// Rule `ri` of `tab` on its own instance with constants `consts`, under `matcher`: its right side is built first
/// (under no rules), then its left side's operands, then its root once. True when the right side is in the root's
/// class, or when the check does not apply (`ran` false): the conditions do not hold, the root existed already, or
/// the node took the most rewrites.
RulesOwnFires(a: &Arena, matcher: EgraphMatcher, tab: &RulesTable, ri: int, consts: []u32, ran: mut bool): layout.CompileError!bool {
    *ran = false
    var eg := try Egraph.WithLimit(a, 16, RulesMaxIds, EgTestNoRules)
    r := tab.rules[ri]
    lhs := tab.terms[int(r.first)..int(r.first) + int(r.count)]
    b := try RulesBindParams(mut eg, lhs, consts)
    if !RulesCondsHold(tab, ri, &b) {
        return true
    }
    rhs := try RulesBuildTerm(mut eg, tab.exprs, int(tab.fires[ri].rhs), &b)
    root := try RulesBuildArgs(mut eg, lhs, 0, &b)
    n := (try RulesMakeOnce(mut eg, matcher, lhs[0].op, lhs[0].rep, root.imm, root.args[0..int(lhs[0].arity)])) else { return true }
    if RulesUnionsSince(&eg, n) >= EgraphMaxRewrites {
        return true
    }
    *ran = true
    return eg.Same(n, rhs.id)
}

/// `RulesOwnFires` for every rule of the four tables and every pair of `RulesConsts` (paired as the sweep pairs
/// them); the first rule whose right side was missing, or -1. `ran` marks the rules the check applied to.
RulesTestOwnFires(heap: &Heap, matcher: EgraphMatcher, rules: []RulesRule, fires: []RulesFire, terms: []RulesTerm, exprs: []RulesTerm, ran: mut []bool): layout.CompileError!int {
    tab := RulesTable(rules: rules, fires: fires, terms: terms, exprs: exprs)
    n := RulesConsts.Len()
    for ri in 0..rules.Len() {
        for k in 0..n * n {
            var consts: [RulesMaxVars]u32 = [RulesConsts[k % n]; RulesMaxVars]
            consts[1] = RulesConsts[k / n]
            var sub := Arena.New(heap) else { fail EgLimit() }
            defer sub.Free()
            var applied := false
            if !try RulesOwnFires(&sub, matcher, &tab, ri, consts[..], mut applied) {
                return ri
            }
            ran[ri] = ran[ri] || applied
        }
    }
    return -1
}

/// The reference matcher without the last rule of ir.rules (`mul-pow2`): a matcher with one rule dead.
RulesRefMatchButLast(eg: mut Egraph, n: EgraphId): layout.CompileError!void {
    last := RulesRules.Len() - 1
    try RulesRefMatchIn(eg, n, RulesRules[0..last], RulesFires[0..last], RulesTerms[..], RulesExprs[..])
}

test "L7-04 matcher: every rule fires on its own left side whenever its conditions hold" (sys: &System) {
    var ran := sys.arena.Slice[bool](RulesRules.Len()) else { Panic("no arena") }
    Assert((try RulesTestOwnFires(sys.heap, RulesMatch, RulesRules[..], RulesFires[..], RulesTerms[..], RulesExprs[..], ran)) == -1)
    for x in ran {
        Assert(x)
    }
    // The reference passes its own check, and a dead rule fails it: mul-pow2 missing is caught (on c = 2, which no
    // other rule rewrites) ...
    Assert((try RulesTestOwnFires(sys.heap, RulesRefMatch, RulesRules[..], RulesFires[..], RulesTerms[..], RulesExprs[..], ran)) == -1)
    last := RulesRules.Len() - 1
    Assert(RulesRules[last].name == "mul-pow2")
    Assert((try RulesTestOwnFires(sys.heap, RulesRefMatchButLast, RulesRules[..], RulesFires[..], RulesTerms[..], RulesExprs[..], ran)) == last)
    // ... which the sweep's firing check misses: mul-zero and mul-one rewrite mul-pow2's left side for c = 0 and 1.
    var fired := sys.arena.Slice[bool](RulesRules.Len()) else { Panic("no arena") }
    Assert((try RulesTestSweep(sys.heap, RulesRefMatchButLast, RulesRules[..], RulesTerms[..], fired)).IsNone())
    Assert(fired[last])
}

// ---- Random e-graphs ----

/// A splitmix64 sequence, so a random context is a function of its seed.
struct RulesRng {
    s: u64
}

RulesRng.Next(mut self): u64 {
    self.s +%= 0x9E37_79B9_7F4A_7C15
    var z := self.s
    z = (z ^ (z >> 30)) *% 0xBF58_476D_1CE4_E5B9
    z = (z ^ (z >> 27)) *% 0x94D0_49BB_1331_11EB
    return z ^ (z >> 31)
}

RulesRng.Below(mut self, n: int): int {
    return Cast[int](self.Next() % Cast[u64](n))
}

// The ops of a context's nodes (Int32 operands and result), and the ops a root may have: every op a rule is rooted at.
const RulesDiffInner: [12]helios_ir.Op = [
    helios_ir.Op.Int32Add, helios_ir.Op.Int32Sub, helios_ir.Op.Int32Mul, helios_ir.Op.Int32Neg,
    helios_ir.Op.Int32And, helios_ir.Op.Int32Or, helios_ir.Op.Int32Xor, helios_ir.Op.Int32Not,
    helios_ir.Op.Int32Shl, helios_ir.Op.Int32Sar, helios_ir.Op.Int32Min, helios_ir.Op.Int32Max,
]

const RulesDiffRoots: [17]helios_ir.Op = [
    helios_ir.Op.Int32Add, helios_ir.Op.Int32Sub, helios_ir.Op.Int32Mul, helios_ir.Op.Int32Neg,
    helios_ir.Op.Int32And, helios_ir.Op.Int32Or, helios_ir.Op.Int32Xor, helios_ir.Op.Int32Not,
    helios_ir.Op.Int32Shl, helios_ir.Op.Int32Sar, helios_ir.Op.Int32Shr, helios_ir.Op.Int32Min,
    helios_ir.Op.Int32Max, helios_ir.Op.Int32Eq, helios_ir.Op.Int32Ne, helios_ir.Op.Int32Lt, helios_ir.Op.Int32Le,
]

// The ids of a context a root draws its operands from.
const RulesDiffPool: int = 17

// Makes `op` (of the op table's result rep) over operands drawn from `pool[0 .. n]`.
RulesDiffNode(eg: mut Egraph, rng: mut RulesRng, op: helios_ir.Op, pool: []EgraphId): layout.CompileError!EgraphId {
    info := helios_ir.Info(op)
    var args: [2]EgraphId = [EgraphNone; 2]
    for k in 0..int(info.fixed) {
        args[k] = pool[rng.Below(pool.Len())]
    }
    rep := if info.out == helios_ir.RepSpec.Bit { helios_ir.Rep.Bit } else if info.out == helios_ir.RepSpec.Uint32 { helios_ir.Rep.Uint32 } else { helios_ir.Rep.Int32 }
    return try eg.Make(op, rep, 0, args[0..int(info.fixed)])
}

// Builds the context of `rng` in `eg` (under no rules): three params, four constants, ten nodes and three unions of
// two Int32 classes; its ids in `pool`.
RulesDiffContext(eg: mut Egraph, rng: mut RulesRng, pool: mut [RulesDiffPool]EgraphId): layout.CompileError!void {
    var n := 0
    for s in 0..3 {
        pool[n] = try eg.MakeLeaf(Cast[u32](s), helios_ir.Op.Param, helios_ir.Rep.Int32)
        n += 1
    }
    for _ in 0..4 {
        k := rng.Below(RulesConsts.Len() + 1)
        c := if k < RulesConsts.Len() { RulesConsts[k] } else { Trunc[u32](rng.Next()) }
        pool[n] = try eg.Make(helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, u64(c), EgraphNoArgs)
        n += 1
    }
    for _ in 0..10 {
        pool[n] = try RulesDiffNode(eg, rng, RulesDiffInner[rng.Below(RulesDiffInner.Len())], pool[0..n])
        n += 1
    }
    for _ in 0..3 {
        x := pool[rng.Below(n)]
        y := pool[rng.Below(n)]
        rx := eg.Find(x)
        ry := eg.Find(y)
        if rx != ry {
            _ = try eg.Union(x, y, rx, ry)
        }
    }
}

// The canonical text of id `x` after a one-level match: an id made before the root is its class then (`pre`); a
// node made since is its op, rep, immediate and operands, a commutative op's two in byte order.
RulesCanon(a: &Arena, eg: &Egraph, pre: []EgraphId, x: EgraphId): OutOfMemory!str from a {
    if int(x) < pre.Len() {
        return try a.Fmt("P{p}", (p: pre[int(x)]))
    }
    var kids: [3]str = [""; 3]
    var nk := 0
    for k in 0..3 {
        y := eg.Arg(x, k)
        if y != EgraphNone {
            kids[nk] = try RulesCanon(a, eg, pre, y)
            nk += 1
        }
    }
    if nk == 2 && helios_ir.Info(eg.Op(x)).commutative && kids[1] < kids[0] {
        t0 := kids[0]
        kids[0] = kids[1]
        kids[1] = t0
    }
    var t := Text.New(a)
    try t.Push(try a.Fmt("({o} {r} {i}", (o: helios_ir.Info(eg.Op(x)).name, r: eg.Rep(x).Name(), i: eg.Imm(x))))
    for k in 0..nk {
        try t.Push(" ")
        try t.Push(kids[k])
    }
    try t.Push(")")
    return t.Done()
}

/// What one matcher did to one root: the distinct canonical right sides it unioned with the root, its number of
/// unions, the e-nodes in the root's class afterward, and how many of those right sides were classes made before the root.
view struct RulesDiffSide {
    set: List[str]
    unions: int
    nodes: int
    older: int
}

// Takes the set of rewrites of root `n`, whose older ids' classes are `pre`.
RulesDiffTake(a: &Arena, eg: mut Egraph, pre: []EgraphId, n: EgraphId): OutOfMemory!RulesDiffSide from a {
    var side := RulesDiffSide(set: List[str].New(a), unions: 0, nodes: eg.ClassNodes(eg.Find(n)), older: 0)
    for i in int(n) + 1..eg.Count() {
        u := Trunc[u32](i)
        if !eg.IsUnion(u) {
            continue
        }
        side.unions += 1
        c := try RulesCanon(a, &*eg, pre, eg.Arg(u, 1))
        if RulesDiffHas(side.set.Items(), c) {
            continue
        }
        if int(eg.Arg(u, 1)) < pre.Len() {
            side.older += 1
        }
        try side.set.Push(c)
    }
    return side
}

// Makes `op` over `args` once under the reference matcher and reports the new node and whether `Rewrite` stopped it.
RulesMakeOnceRef(eg: mut Egraph, op: helios_ir.Op, rep: helios_ir.Rep, imm: u64, args: []EgraphId): layout.CompileError!?(id: EgraphId, stopped: bool) {
    before := eg.Count()
    saved := eg.matcher
    eg.matcher = EgTestNoRules
    eg.depth = EgraphMaxDepth
    _ = try eg.Make(op, rep, imm, args)
    eg.depth = 0
    eg.matcher = saved
    if eg.Count() == before {
        return none
    }
    n := Trunc[u32](before)
    eg.frames[EgraphMaxDepth - 1] = EgFrame(node: n, value: n, count: 0)
    eg.depth = EgraphMaxDepth
    completed := try RulesRefMatchTracked(eg, n, RulesRules[..], RulesFires[..], RulesTerms[..], RulesExprs[..])
    eg.depth = 0
    eg.nodes[int(n)].result = eg.frames[EgraphMaxDepth - 1].value
    return some((id: n, stopped: !completed))
}

RulesDiffHas(set: []str, s: str): bool {
    for x in set {
        if x == s {
            return true
        }
    }
    return false
}

// The classes of every id of `eg`, now.
RulesDiffClasses(a: &Arena, eg: mut Egraph): OutOfMemory!mut []EgraphId from a {
    var pre := a.Slice[EgraphId](eg.Count()) else { fail OutOfMemory }
    for i in 0..eg.Count() {
        pre[i] = eg.Find(Trunc[u32](i))
    }
    return pre
}

/// One random sample: the context of `seed` built twice, one root over drawn operands made once under `matcher`
/// and once under the reference. Returns the two sides and whether the reference stopped early on `Rewrite`, or none
/// when the root existed already.
RulesDiffSampleWith(a: &Arena, seed: u64, matcher: EgraphMatcher): layout.CompileError!?(generated: RulesDiffSide, reference: RulesDiffSide, ref_stopped: bool) from a {
    var e1 := try Egraph.WithLimit(a, 64, 4096, EgTestNoRules)
    var e2 := try Egraph.WithLimit(a, 64, 4096, EgTestNoRules)
    var g1 := RulesRng(s: seed)
    var g2 := RulesRng(s: seed)
    var p1: [RulesDiffPool]EgraphId = [EgraphNone; RulesDiffPool]
    var p2: [RulesDiffPool]EgraphId = [EgraphNone; RulesDiffPool]
    try RulesDiffContext(mut e1, mut g1, mut p1)
    try RulesDiffContext(mut e2, mut g2, mut p2)
    pre1 := RulesDiffClasses(a, mut e1) else { fail EgLimit() }
    pre2 := RulesDiffClasses(a, mut e2) else { fail EgLimit() }
    op := RulesDiffRoots[g1.Below(RulesDiffRoots.Len())]
    info := helios_ir.Info(op)
    var args: [2]EgraphId = [EgraphNone; 2]
    for k in 0..int(info.fixed) {
        args[k] = p1[g1.Below(RulesDiffPool)]
    }
    rep := if info.out == helios_ir.RepSpec.Bit { helios_ir.Rep.Bit } else if info.out == helios_ir.RepSpec.Uint32 { helios_ir.Rep.Uint32 } else { helios_ir.Rep.Int32 }
    n1 := (try RulesMakeOnce(mut e1, matcher, op, rep, 0, args[0..int(info.fixed)])) else { return none }
    r2 := (try RulesMakeOnceRef(mut e2, op, rep, 0, args[0..int(info.fixed)])) else { return none }
    s1 := RulesDiffTake(a, mut e1, pre1[..], n1) else { fail EgLimit() }
    s2 := RulesDiffTake(a, mut e2, pre2[..], r2.id) else { fail EgLimit() }
    return some((generated: s1, reference: s2, ref_stopped: r2.stopped))
}

/// One random sample under the generated matcher `RulesMatch`.
RulesDiffSample(a: &Arena, seed: u64): layout.CompileError!?(generated: RulesDiffSide, reference: RulesDiffSide, ref_stopped: bool) from a {
    return try RulesDiffSampleWith(a, seed, RulesMatch)
}

// True when every rewrite of `sub` is one of `all`'s.
RulesDiffWithin(sub: &RulesDiffSide, all: &RulesDiffSide): bool {
    for x in &sub.set {
        if !RulesDiffHas(all.set.Items(), *x) {
            return false
        }
    }
    return true
}

// How a sample compares. When the reference neither stopped at a cap nor joined an older class, the generated matcher
// must agree exactly (even if a bug pushes it past a cap). Otherwise, when a cap or two older classes could let the
// rule order change what is built, skip; otherwise the reference's rewrites must be among the generated matcher's.
enum RulesDiffHow: u8 {
    Skipped
    Exact
    Within
}

RulesDiffCompare(s: &(generated: RulesDiffSide, reference: RulesDiffSide, ref_stopped: bool)): (how: RulesDiffHow, agree: bool) {
    g := &s.generated
    r := &s.reference
    if !s.ref_stopped && r.older == 0 {
        return (how: RulesDiffHow.Exact, agree: g.older == 0 && g.set.Len() == r.set.Len() && RulesDiffWithin(g, r))
    }
    if s.ref_stopped || g.unions >= EgraphMaxRewrites || r.unions >= EgraphMaxRewrites || g.nodes >= EgraphMaxClassNodes || r.nodes >= EgraphMaxClassNodes || g.older > 1 || r.older > 1 {
        return (how: RulesDiffHow.Skipped, agree: true)
    }
    return (how: RulesDiffHow.Within, agree: RulesDiffWithin(r, g))
}

// Prints both sides of a sample that disagrees.
RulesDiffPrint(sys: &System, seed: u64, s: &(generated: RulesDiffSide, reference: RulesDiffSide, ref_stopped: bool)) {
    sys.Print("seed {s}: generated {g} rewrites (nodes={gn}, older={gold}), reference {r} (nodes={rn}, older={rold}, stopped={rs})\n", (s: seed, g: s.generated.set.Len(), gn: s.generated.nodes, gold: s.generated.older, r: s.reference.set.Len(), rn: s.reference.nodes, rold: s.reference.older, rs: s.ref_stopped)) else {}
    for x in &s.generated.set {
        sys.Print("  generated {x}\n", (x: *x)) else {}
    }
    for x in &s.reference.set {
        sys.Print("  reference {x}\n", (x: *x)) else {}
    }
}

// The samples of the random differential test.
const RulesDiffSamples: int = 4000

// A broken matcher that floods `Int32Add` with five bogus constants (hitting `EgraphMaxClassNodes`), to verify that
// `RulesDiffCompare` does not mask cap-hitting bugs when the reference did not hit a cap.
RulesDiffBrokenFlood(eg: mut Egraph, n: EgraphId): layout.CompileError!void {
    try RulesMatch(eg, n)
    if eg.Op(n) == helios_ir.Op.Int32Add {
        for j in 0..5 {
            k := try eg.Make(helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 9000 + u64(Cast[u32](j)), EgraphNoArgs)
            if !try eg.Rewrite(n, k) {
                return
            }
        }
    }
}

// A broken matcher that drops the swapped operand order of `add-zero` and skips `sub-self` `Same` check.
RulesDiffBrokenOrder(eg: mut Egraph, n: EgraphId): layout.CompileError!void {
    if eg.Op(n) == helios_ir.Op.Int32Add {
        var m1 := eg.FirstNode(eg.Arg(n, 1))
        for m1 != EgraphNone {
            if eg.Op(m1) == helios_ir.Op.ConstInt32 && Trunc[u32](eg.Imm(m1)) == 0 {
                _ = try eg.Rewrite(n, eg.Arg(n, 0))
            }
            m1 = eg.NextNode(eg.Arg(n, 1), m1)
        }
        return
    }
    try RulesMatch(eg, n)
}

test "L7-04 matcher: on random e-graphs the generated matcher and the naive reference make the same rewrites" (sys: &System) {
    var exact := 0
    var within := 0
    var skipped := 0
    var rewrote := 0
    for k in 0..RulesDiffSamples {
        var sub := try Arena.New(sys.heap)
        defer sub.Free()
        seed := 0x5EED_0000 + Cast[u64](k)
        s := (try RulesDiffSample(&sub, seed)) else { continue }
        c := RulesDiffCompare(&s)
        if !c.agree {
            RulesDiffPrint(sys, seed, &s)
            Assert(false)
        }
        match c.how {
            .Exact { exact += 1 }
            .Within { within += 1 }
            .Skipped { skipped += 1 }
        }
        if c.how != RulesDiffHow.Skipped && s.reference.set.Len() > 0 {
            rewrote += 1
        }
    }
    // Most samples compare, both ways, and many of them rewrite; skips remain rare (< 2%).
    Assert(exact + within > RulesDiffSamples / 2 && exact > RulesDiffSamples / 4 && within > RulesDiffSamples / 40)
    Assert(skipped < RulesDiffSamples / 50)
    Assert(rewrote > RulesDiffSamples / 8)
    // Planted matcher bugs (flooding past EgraphMaxClassNodes, or dropping a commutative order) are caught.
    var caught_flood := false
    var caught_order := false
    for k in 0..200 {
        var sub := try Arena.New(sys.heap)
        defer sub.Free()
        seed := 0x5EED_0000 + Cast[u64](k)
        if s := try RulesDiffSampleWith(&sub, seed, RulesDiffBrokenFlood) {
            if !RulesDiffCompare(&s).agree {
                caught_flood = true
            }
        }
        if s2 := try RulesDiffSampleWith(&sub, seed, RulesDiffBrokenOrder) {
            if !RulesDiffCompare(&s2).agree {
                caught_order = true
            }
        }
        if caught_flood && caught_order {
            break
        }
    }
    Assert(caught_flood && caught_order)
}
