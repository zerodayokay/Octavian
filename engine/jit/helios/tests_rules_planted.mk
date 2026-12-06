// Why: The rule soundness checker must reliably catch representative classes of buggy rewrite rules (wrong constants, missing shift masks, swapped non-commutative operands, non-boundary bugs, and non-canonical constants).
// What: `RulesPlantedRules`, `RulesPlantedFires`, `RulesPlantedTerms`, `RulesPlantedExprs`, `RulesPlantedMatch`, `RulesPlantedCheck`, `RulesPlantedCaught`, `RulesPlantedWide`, and 4 `test` blocks.
// How: Encodes five planted buggy rules and a non-canonical wide-constant rule as static tables and runs them through the reference matcher and `RulesCheck` to confirm each failure mode is detected.
//
// Planted wrong rules:
//   (rule not-neg-off (Int32Not (Int32Neg x)) (Int32Sub x (ConstInt32 2)))                    wrong constant (should be 1)
//   (rule shl-big (Int32Shl x (ConstInt32 c)) (if (ne (and c 32) 0)) (ConstInt32 0))          missing shift mask (count is mod 32)
//   (rule neg-sub-swapped (Int32Neg (Int32Sub x y)) (Int32Sub x y))                           swapped operands of non-commutative op
//   (rule bit1-from-bit2 (Int32Not (Int32Not x))
//         (Int32Xor x (Int32And (Int32Xor x (Int32Sar x (ConstInt32 1))) (ConstInt32 2))))   fails off-boundary (e.g. x = 2)
//   (rule shl-shl (Int32Shl (Int32Shl x (ConstInt32 a)) (ConstInt32 b))
//         (Int32Shl x (ConstInt32 (add a b))))                                                valid only while a + b < 32

import helios_ir
import layout

const RulesPlantedRules: [5]RulesRule = [
    RulesRule(name: "not-neg-off", first: 0, count: 3, vars: 1),
    RulesRule(name: "shl-big", first: 3, count: 4, vars: 2),
    RulesRule(name: "neg-sub-swapped", first: 7, count: 4, vars: 2),
    RulesRule(name: "bit1-from-bit2", first: 11, count: 3, vars: 1),
    RulesRule(name: "shl-shl", first: 14, count: 7, vars: 3),
]

const RulesPlantedFires: [5]RulesFire = [
    RulesFire(prio: 0, cond: 0, ncond: 0, rhs: 0, nrhs: 4),
    RulesFire(prio: 0, cond: 4, ncond: 5, rhs: 9, nrhs: 2),
    RulesFire(prio: 0, cond: 11, ncond: 0, rhs: 11, nrhs: 3),
    RulesFire(prio: 0, cond: 14, ncond: 0, rhs: 14, nrhs: 11),
    RulesFire(prio: 0, cond: 25, ncond: 0, rhs: 25, nrhs: 6),
]

// A node term, a value variable, a constant variable, a literal and a call, for the tables below.
RulesPlantedNode(op: helios_ir.Op, arity: u8, imm: bool): RulesTerm {
    return RulesTerm(kind: RulesTermKind.Node, op: op, rep: helios_ir.Rep.Int32, arity: arity, imm: imm, slot: 0, value: 0)
}

RulesPlantedVar(slot: u8): RulesTerm {
    return RulesTerm(kind: RulesTermKind.Var, op: helios_ir.Op.Param, rep: helios_ir.Rep.Int32, arity: 0, imm: false, slot: slot, value: 0)
}

RulesPlantedConst(slot: u8): RulesTerm {
    return RulesTerm(kind: RulesTermKind.Const, op: helios_ir.Op.Phi, rep: helios_ir.Rep.None, arity: 0, imm: false, slot: slot, value: 0)
}

RulesPlantedLit(v: u64): RulesTerm {
    return RulesTerm(kind: RulesTermKind.Lit, op: helios_ir.Op.Phi, rep: helios_ir.Rep.None, arity: 0, imm: false, slot: 0, value: v)
}

RulesPlantedCall(f: RulesFn): RulesTerm {
    return RulesTerm(kind: RulesTermKind.Call, op: helios_ir.Op.Phi, rep: helios_ir.Rep.None, arity: 2, imm: false, slot: u8(f), value: 0)
}

const RulesPlantedTerms: [21]RulesTerm = [
    // not-neg-off
    RulesPlantedNode(helios_ir.Op.Int32Not, 1, false), RulesPlantedNode(helios_ir.Op.Int32Neg, 1, false), RulesPlantedVar(0),
    // shl-big
    RulesPlantedNode(helios_ir.Op.Int32Shl, 2, false), RulesPlantedVar(0), RulesPlantedNode(helios_ir.Op.ConstInt32, 0, true), RulesPlantedConst(1),
    // neg-sub-swapped
    RulesPlantedNode(helios_ir.Op.Int32Neg, 1, false), RulesPlantedNode(helios_ir.Op.Int32Sub, 2, false), RulesPlantedVar(0), RulesPlantedVar(1),
    // bit1-from-bit2
    RulesPlantedNode(helios_ir.Op.Int32Not, 1, false), RulesPlantedNode(helios_ir.Op.Int32Not, 1, false), RulesPlantedVar(0),
    // shl-shl
    RulesPlantedNode(helios_ir.Op.Int32Shl, 2, false), RulesPlantedNode(helios_ir.Op.Int32Shl, 2, false), RulesPlantedVar(0),
    RulesPlantedNode(helios_ir.Op.ConstInt32, 0, true), RulesPlantedConst(1), RulesPlantedNode(helios_ir.Op.ConstInt32, 0, true), RulesPlantedConst(2),
]

const RulesPlantedExprs: [31]RulesTerm = [
    // not-neg-off: (Int32Sub x (ConstInt32 2))
    RulesPlantedNode(helios_ir.Op.Int32Sub, 2, false), RulesPlantedVar(0), RulesPlantedNode(helios_ir.Op.ConstInt32, 0, true), RulesPlantedLit(2),
    // shl-big: (ne (and c 32) 0), then (ConstInt32 0)
    RulesPlantedCall(RulesFn.Ne), RulesPlantedCall(RulesFn.And), RulesPlantedConst(1), RulesPlantedLit(32), RulesPlantedLit(0),
    RulesPlantedNode(helios_ir.Op.ConstInt32, 0, true), RulesPlantedLit(0),
    // neg-sub-swapped: (Int32Sub x y)
    RulesPlantedNode(helios_ir.Op.Int32Sub, 2, false), RulesPlantedVar(0), RulesPlantedVar(1),
    // bit1-from-bit2: (Int32Xor x (Int32And (Int32Xor x (Int32Sar x (ConstInt32 1))) (ConstInt32 2)))
    RulesPlantedNode(helios_ir.Op.Int32Xor, 2, false), RulesPlantedVar(0), RulesPlantedNode(helios_ir.Op.Int32And, 2, false),
    RulesPlantedNode(helios_ir.Op.Int32Xor, 2, false), RulesPlantedVar(0), RulesPlantedNode(helios_ir.Op.Int32Sar, 2, false), RulesPlantedVar(0),
    RulesPlantedNode(helios_ir.Op.ConstInt32, 0, true), RulesPlantedLit(1), RulesPlantedNode(helios_ir.Op.ConstInt32, 0, true), RulesPlantedLit(2),
    // shl-shl: (Int32Shl x (ConstInt32 (add a b)))
    RulesPlantedNode(helios_ir.Op.Int32Shl, 2, false), RulesPlantedVar(0), RulesPlantedNode(helios_ir.Op.ConstInt32, 0, true),
    RulesPlantedCall(RulesFn.Add), RulesPlantedConst(1), RulesPlantedConst(2),
]

// The planted rules, run by the reference matcher.
RulesPlantedMatch(eg: mut Egraph, n: EgraphId): layout.CompileError!void {
    try RulesRefMatchIn(eg, n, RulesPlantedRules[..], RulesPlantedFires[..], RulesPlantedTerms[..], RulesPlantedExprs[..])
}

// The checker's finding on planted rule `ri` with constants `consts` and operand vectors `vectors`, and whether the
// rule's left side was rewritten.
RulesPlantedCheck(a: &Arena, ri: int, consts: []u32, vectors: []u64): layout.CompileError!(found: ?RulesFinding, fired: bool) {
    var fired := false
    found := try RulesCheck(a, RulesPlantedMatch, RulesPlantedRules[..], RulesPlantedTerms[..], ri, consts, vectors, mut fired)
    return (found: found, fired: fired)
}

// True when planted rule `ri` is refused as `Differs` with constants `consts` and operand vectors `vectors`.
RulesPlantedCaught(a: &Arena, ri: int, consts: []u32, vectors: []u64): layout.CompileError!bool {
    r := try RulesPlantedCheck(a, ri, consts, vectors)
    f := r.found else { return false }
    return r.fired && f.rule == ri && f.kind == RulesFindingKind.Differs
}

test "L7-26 rules: a planted wrong constant, missing mask and swapped operand are caught on the boundaries" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    no_vectors: [0]u64 = []
    small: [3]u32 = [0, 1, 2]
    big: [3]u32 = [0, 32, 0]
    Assert(try RulesPlantedCaught(&arena, 0, small[..], no_vectors[..]))
    Assert(try RulesPlantedCaught(&arena, 1, big[..], no_vectors[..]))
    Assert(try RulesPlantedCaught(&arena, 2, small[..], no_vectors[..]))
    // shl-big is right on counts without bit 5 (it does not fire on them).
    Assert((try RulesPlantedCheck(&arena, 1, small[..], no_vectors[..])).found.IsNone())
}

test "L7-26 rules: a planted rule right on every boundary is caught only on other operands, which the corpus gives" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    no_vectors: [0]u64 = []
    zero: [1]u32 = [0]
    // The boundary sweep alone passes it: bits 1 and 2 agree in 0, 1, -1, 2^31 - 1, -2^31, 32 and 33.
    passed := try RulesPlantedCheck(&arena, 3, zero[..], no_vectors[..])
    Assert(passed.fired && passed.found.IsNone())
    // One operand vector with x = 2 catches it: why each corpus seed carries vectors and T2 fuzzes them.
    var two: [RulesMaxVars]u64 = [0; RulesMaxVars]
    two[0] = 2
    Assert(try RulesPlantedCaught(&arena, 3, zero[..], two[..]))
}

test "L7-26 rules: a planted rule right for small shift counts only is caught on the shift-count edges" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    no_vectors: [0]u64 = []
    small: [3]u32 = [0, 1, 2]
    Assert((try RulesPlantedCheck(&arena, 4, small[..], no_vectors[..])).found.IsNone())
    edge: [3]u32 = [0, 1, 31]
    Assert(try RulesPlantedCaught(&arena, 4, edge[..], no_vectors[..]))
    // The sweep's constant pairs include (1, 31): it catches the rule without help.
    var fired := arena.Slice[bool](RulesPlantedRules.Len()) else { Panic("no arena") }
    found := (try RulesTestSweep(sys.heap, RulesPlantedMatch, RulesPlantedRules[4..5], RulesPlantedTerms[..], fired)) else { Panic("the sweep missed shl-shl") }
    Assert(found.kind == RulesFindingKind.Differs)
}

// A matcher that rewrites `x | 0` to `x | k`, `k` a ConstInt32 whose immediate is 2^32: equal in value (a 32-bit
// constant is its immediate's low 32 bits) but not canonical.
RulesPlantedWide(eg: mut Egraph, n: EgraphId): layout.CompileError!void {
    if eg.Op(n) != helios_ir.Op.Int32Or {
        return
    }
    c := eg.Arg(n, 1)
    var m := eg.FirstNode(c)
    for m != EgraphNone {
        if eg.Op(m) == helios_ir.Op.ConstInt32 && eg.Imm(m) == 0 {
            k := try eg.Make(helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1 << 32, EgraphNoArgs)
            r := try eg.Make(helios_ir.Op.Int32Or, helios_ir.Rep.Int32, 0, [eg.Arg(n, 0), k][..])
            _ = try eg.Rewrite(n, r)
            return
        }
        m = eg.NextNode(c, m)
    }
}

const RulesPlantedWideRules: [1]RulesRule = [RulesRule(name: "or-zero-wide", first: 0, count: 4, vars: 1)]

const RulesPlantedWideTerms: [4]RulesTerm = [
    RulesPlantedNode(helios_ir.Op.Int32Or, 2, false), RulesPlantedVar(0), RulesPlantedNode(helios_ir.Op.ConstInt32, 0, true), RulesPlantedLit(0),
]

test "L7-26 rules: a right side with a non-canonical constant is caught" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    no_vectors: [0]u64 = []
    zero: [1]u32 = [0]
    var fired := false
    found := try RulesCheck(&arena, RulesPlantedWide, RulesPlantedWideRules[..], RulesPlantedWideTerms[..], 0, zero[..], no_vectors[..], mut fired)
    got := found else { Panic("the non-canonical constant was not caught") }
    Assert(fired && got.kind == RulesFindingKind.Noncanonical)
    // The generated matcher builds no such constant on it.
    Assert((try RulesCheck(&arena, RulesMatch, RulesPlantedWideRules[..], RulesPlantedWideTerms[..], 0, zero[..], no_vectors[..], mut fired)).IsNone())
}
