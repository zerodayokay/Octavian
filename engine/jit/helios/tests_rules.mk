// Why: The generated e-graph rewrite matcher must match `helios_ir` op metadata, obey rule semantics across boundary inputs, detect invalid rules via the checker, and preserve execution outcomes.
// What: `RulesTestSweep`, `RulesTestExact`, `RulesTestOpTerm`, `RulesTestPlanted`, `RulesTestPlantedRules`, `RulesTestPlantedTerms`, and 5 `test` blocks.
// How: Validates every rule's ops/arities/reps against the op table, runs `RulesCheck` across boundary sweeps, tests planted wrong-rule detection, and compares e-graph intake/extraction outcomes with the interpreter.

import helios_ir
import layout

// Every rule of `rules`/`terms` under `matcher`, with each pair of `RulesConsts`: slots 0 and 2 take the first of
// the pair and slot 1 the second, so slots (0, 1) and (1, 2), where the rules' constant variables are, see every
// pair, equal and unequal; later slots take the first. Returns the first finding, and whether each rule's left side
// was rewritten (by it or by another rule) on at least one instance.
RulesTestSweep(heap: &Heap, matcher: EgraphMatcher, rules: []RulesRule, terms: []RulesTerm, fired: mut []bool): layout.CompileError!?RulesFinding {
    n := RulesConsts.Len()
    for ri in 0..rules.Len() {
        for k in 0..n * n {
            var consts: [RulesMaxVars]u32 = [RulesConsts[k % n]; RulesMaxVars]
            consts[1] = RulesConsts[k / n]
            var sub := Arena.New(heap) else { fail EgLimit() }
            defer sub.Free()
            var f := false
            no_vectors: [0]u64 = []
            if found := try RulesCheck(&sub, matcher, rules, terms, ri, consts[..], no_vectors[..], mut f) {
                return some(found)
            }
            if f {
                fired[ri] = true
            }
        }
    }
    return none
}

// True when spec `s` is exactly rep `r`. Not `Any` or `Out`: a polymorphic op (`Select`, `Copy`) has one of them, and
// the generated walks test an e-node's op, never its rep, so a rule over such an op would match nodes of every rep.
RulesTestExact(s: helios_ir.RepSpec, r: helios_ir.Rep): bool {
    return s != helios_ir.RepSpec.Any && s != helios_ir.RepSpec.Out && s.Accepts(r, r)
}

// Checks node term `terms[i]` and the nodes below it against the op table: pure, its operand count and immediate,
// an exact result rep, and each operand's rep one the op takes there (never `Any`); returns the index after it, or
// -1 when a node disagrees with the op table.
RulesTestOpTerm(terms: []RulesTerm, i: int): int {
    t := terms[i]
    if t.kind != RulesTermKind.Node {
        return RulesTermEnd(terms, i)
    }
    info := helios_ir.Info(t.op)
    if !info.pure || int(info.fixed) != int(t.arity) || !RulesTestExact(info.out, t.rep) {
        return -1
    }
    if (info.imm == helios_ir.ImmUse.Value) != t.imm {
        return -1
    }
    var j := i + 1
    if t.imm {
        j = RulesTermEnd(terms, j)
    }
    for k in 0..int(t.arity) {
        if info.ins[k] == helios_ir.RepSpec.Any || !info.ins[k].Accepts(terms[j].rep, t.rep) {
            return -1
        }
        j = RulesTestOpTerm(terms, j)
        if j < 0 {
            return -1
        }
    }
    return j
}

test "L7-04 rules: each op the rules use is the op table's: pure, its operand count, exact result and operand reps, immediate, commutativity" (sys: &System) {
    _ = sys
    for r in RulesOps {
        info := helios_ir.Info(r.op)
        Assert(info.pure && int(info.fixed) == int(r.operands) && info.commutative == r.comm)
        Assert(RulesTestExact(info.out, r.rep))
        Assert((info.imm == helios_ir.ImmUse.Value) == r.imm)
    }
    // Every node of every left and right side, and its operands' reps.
    for i, r in RulesRules {
        Assert(RulesTestOpTerm(RulesTerms[..], int(r.first)) == int(r.first) + int(r.count))
        Assert(RulesTestOpTerm(RulesExprs[..], int(RulesFires[i].rhs)) == int(RulesFires[i].rhs) + int(RulesFires[i].nrhs))
    }
    // What the old check let through: `Accepts` takes every rep for `Select`'s `Any` result; an exact rep does not.
    sel := helios_ir.Info(helios_ir.Op.Select).out
    Assert(sel.Accepts(helios_ir.Rep.Int32, helios_ir.Rep.Int32) && !RulesTestExact(sel, helios_ir.Rep.Int32))
}

test "L7-26 rules: every rule is sound on the operand boundaries under the generated matcher, and each left side is rewritten" (sys: &System) {
    var fired := sys.arena.Slice[bool](RulesRules.Len()) else { Panic("no arena") }
    found := try RulesTestSweep(sys.heap, RulesMatch, RulesRules[..], RulesTerms[..], fired)
    Assert(found.IsNone())
    for ri in 0..RulesRules.Len() {
        Assert(fired[ri])
    }
}

// Two wrong rules, written the way the generator writes the matcher:
//
//   (rule sub-as-add (Int32Sub x (ConstInt32 c)) (Int32Add x (ConstInt32 c)))       wrong unless c is 0 or 2^31
//   (rule sar-as-div (Int32Sar x (ConstInt32 1)) (Int32Div x (ConstInt32 2)))       wrong for odd negative x
RulesTestPlanted(eg: mut Egraph, n: EgraphId): layout.CompileError!void {
    match eg.Op(n) {
        .Int32Sub {
            c := eg.Arg(n, 1)
            var m := eg.FirstNode(c)
            for m != EgraphNone {
                if eg.Op(m) == helios_ir.Op.ConstInt32 {
                    r := try eg.Make(helios_ir.Op.Int32Add, helios_ir.Rep.Int32, 0, [eg.Arg(n, 0), c][..])
                    _ = try eg.Rewrite(n, r)
                    return
                }
                m = eg.NextNode(c, m)
            }
        }
        .Int32Sar {
            c := eg.Arg(n, 1)
            var m := eg.FirstNode(c)
            for m != EgraphNone {
                if eg.Op(m) == helios_ir.Op.ConstInt32 && Trunc[u32](eg.Imm(m)) == 1 {
                    two := try eg.Make(helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 2, EgraphNoArgs)
                    r := try eg.Make(helios_ir.Op.Int32Div, helios_ir.Rep.Int32, 0, [eg.Arg(n, 0), two][..])
                    _ = try eg.Rewrite(n, r)
                    return
                }
                m = eg.NextNode(c, m)
            }
        }
        _ {}
    }
}

// The planted rules' left sides.
const RulesTestPlantedRules: [2]RulesRule = [
    RulesRule(name: "sub-as-add", first: 0, count: 4, vars: 2),
    RulesRule(name: "sar-as-div", first: 4, count: 4, vars: 1),
]

const RulesTestPlantedTerms: [8]RulesTerm = [
    RulesTerm(kind: RulesTermKind.Node, op: helios_ir.Op.Int32Sub, rep: helios_ir.Rep.Int32, arity: 2, imm: false, slot: 0, value: 0),
    RulesTerm(kind: RulesTermKind.Var, op: helios_ir.Op.Param, rep: helios_ir.Rep.Int32, arity: 0, imm: false, slot: 0, value: 0),
    RulesTerm(kind: RulesTermKind.Node, op: helios_ir.Op.ConstInt32, rep: helios_ir.Rep.Int32, arity: 0, imm: true, slot: 0, value: 0),
    RulesTerm(kind: RulesTermKind.Const, op: helios_ir.Op.Phi, rep: helios_ir.Rep.None, arity: 0, imm: false, slot: 1, value: 0),
    RulesTerm(kind: RulesTermKind.Node, op: helios_ir.Op.Int32Sar, rep: helios_ir.Rep.Int32, arity: 2, imm: false, slot: 0, value: 0),
    RulesTerm(kind: RulesTermKind.Var, op: helios_ir.Op.Param, rep: helios_ir.Rep.Int32, arity: 0, imm: false, slot: 0, value: 0),
    RulesTerm(kind: RulesTermKind.Node, op: helios_ir.Op.ConstInt32, rep: helios_ir.Rep.Int32, arity: 0, imm: true, slot: 0, value: 0),
    RulesTerm(kind: RulesTermKind.Lit, op: helios_ir.Op.Phi, rep: helios_ir.Rep.None, arity: 0, imm: false, slot: 0, value: 1),
]

test "L7-26 rules: the checker catches planted wrong rules, and the generated matcher passes on the same inputs" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    no_vectors: [0]u64 = []
    // sub-as-add with c = 1: x - 1 is not x + 1 for any x.
    one: [2]u32 = [0, 1]
    var f := false
    found := try RulesCheck(&arena, RulesTestPlanted, RulesTestPlantedRules[..], RulesTestPlantedTerms[..], 0, one[..], no_vectors[..], mut f)
    Assert(f)
    got := found else { Panic("the planted sub-as-add rule was not caught") }
    Assert(got.kind == RulesFindingKind.Differs && got.rule == 0)
    // sar-as-div: -1 >> 1 is -1, -1 / 2 is 0; the boundary sweep has -1.
    found2 := try RulesCheck(&arena, RulesTestPlanted, RulesTestPlantedRules[..], RulesTestPlantedTerms[..], 1, one[..], no_vectors[..], mut f)
    got2 := found2 else { Panic("the planted sar-as-div rule was not caught") }
    Assert(got2.kind == RulesFindingKind.Differs && got2.rule == 1)
    // The planted matcher on the sweep: caught too.
    var fired := arena.Slice[bool](2) else { Panic("no arena") }
    Assert(!(try RulesTestSweep(sys.heap, RulesTestPlanted, RulesTestPlantedRules[..], RulesTestPlantedTerms[..], fired)).IsNone())
    // The generated matcher on the planted left sides is sound (it rewrites x - 1 and x >> 1 only correctly).
    Assert((try RulesCheck(&arena, RulesMatch, RulesTestPlantedRules[..], RulesTestPlantedTerms[..], 0, one[..], no_vectors[..], mut f)).IsNone())
    Assert((try RulesCheck(&arena, RulesMatch, RulesTestPlantedRules[..], RulesTestPlantedTerms[..], 1, one[..], no_vectors[..], mut f)).IsNone())
    // A matcher with no rules fires nothing, so the sweep's firing check fails for it.
    var none_fired := arena.Slice[bool](RulesRules.Len()) else { Panic("no arena") }
    Assert((try RulesTestSweep(sys.heap, EgTestNoRules, RulesRules[..], RulesTerms[..], none_fired)).IsNone())
    for x in none_fired {
        Assert(!x)
    }
}

test "L7-04 matcher: the generated rules in HX05's e-graph test keep the interpreter's Outcome" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    orig := ParseGraph(&arena, EgTestLoop) else { Panic("the e-graph test graph does not parse") }
    var g := ParseGraph(&arena, EgTestLoop) else { Panic("the e-graph test graph does not parse") }
    var eg := try Egraph.New(&arena, &g, RulesMatch)
    _ = try RunStepped(mut eg, mut g, 1 << 30)
    ux := g.Next(g.Next(g.First(0)))
    phi_acc := g.Next(g.FirstPhi(1))
    v18 := g.Input(g.Input(g.Terminator(3), 0), 0)
    v11 := g.Input(g.Input(g.Input(phi_acc, 1), 1), 0)
    // add-zero, mul-one and sub-self fired: acc + (y - y) is acc, 1 * (x + 0) is x.
    Assert(eg.Same(eg.ClassOf(v18), eg.ClassOf(phi_acc)) && eg.Same(eg.ClassOf(v11), eg.ClassOf(ux)))
    _ = try EgTestExtract(&arena, &eg, mut g)
    Assert(g.Resolve(v18) == phi_acc)
    bounds: [5]i32 = [0, -1, 1, 0x7FFF_FFFF, -0x7FFF_FFFF - 1]
    for x in bounds {
        for y in bounds {
            before := try EgTestRun(&arena, &orig, x, y)
            after := try EgTestRun(&arena, &g, x, y)
            Assert(before.kind == OutcomeKind.Returned && before.Same(&after))
        }
    }
}

test "L7-04 matcher: intake under the generated rules, stepped with budget 1, equals unstepped (12 8.3)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var g1 := ParseGraph(&arena, EgTestLoop) else { Panic("the e-graph test graph does not parse") }
    var g2 := ParseGraph(&arena, EgTestLoop) else { Panic("the e-graph test graph does not parse") }
    var e1 := try Egraph.New(&arena, &g1, RulesMatch)
    var e2 := try Egraph.New(&arena, &g2, RulesMatch)
    steps1 := try RunStepped(mut e1, mut g1, 1)
    steps2 := try RunStepped(mut e2, mut g2, 1 << 30)
    Assert(steps1 > 1 && steps2 == 1)
    Assert(e1.Count() == e2.Count())
    for i in 0..e1.Count() {
        n := Trunc[u32](i)
        Assert(e1.Op(n) == e2.Op(n) && e1.IsUnion(n) == e2.IsUnion(n) && e1.IsLeaf(n) == e2.IsLeaf(n) && e1.Imm(n) == e2.Imm(n))
        Assert(e1.Arg(n, 0) == e2.Arg(n, 0) && e1.Arg(n, 1) == e2.Arg(n, 1) && e1.Arg(n, 2) == e2.Arg(n, 2))
        Assert(e1.Result(n) == e2.Result(n) && e1.Find(n) == e2.Find(n))
    }
    for i in 0..g1.NodeCount() {
        Assert(e1.ClassOf(Trunc[u32](i)) == e2.ClassOf(Trunc[u32](i)))
    }
}
