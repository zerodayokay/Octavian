// Why: Tests Helios matcher code generation, split table emission, up-to-date checks, and SMT-LIB2 hashing.
// What: `RuleTestEmitRules`, `RuleTestAllListed`, `RuleTestMatcher`, `RuleTestCount`, `RuleTestBlames`, and eight `test` blocks.
// How: Covers deterministic generation, unlisted-rule rejection, blame attribution by input file, trie prefix sharing, commutative variants, and split `matcher.mk`/`matcher_tables.mk` output.

const RuleTestEmitRules: str = """
    (rule add-zero (Int32Add x (ConstInt32 0)) x)
    (rule add-neg (Int32Add x (Int32Neg y)) (Int32Shl x y))
    (rule add-neg-neg (Int32Add x (Int32Neg (Int32Neg y))) (Int32Add x y))
    (rule mul-pow2 5 (Int32Mul x (ConstInt32 c)) (if (is_pow2 c)) (Int32Shl x (ConstInt32 (log2 c))))
    """

// Every rule of `rules` on the fuzz-only list.
RuleTestAllListed(a: &Arena, rules: str into a): OutOfMemory!str from a {
    f := RuleParse(a, rules) else { return "" }
    var t := Text.New(a)
    for r in &f.rules {
        try t.Push(try a.Fmt("{n} | unproved until L7-25\n", (n: f.Name(r.name))))
    }
    return t.Done()
}

// The matcher of the test decls plus `rules`, every rule listed.
RuleTestMatcher(a: &Arena, rules: str into a): str from a {
    src := RuleTestSrc(a, rules).Must()
    return RuleGenerate(a, src, RuleTestAllListed(a, src).Must(), "").Must()
}

// The number of times `sub` occurs in `s`.
RuleTestCount(s: str, sub: str): int {
    sb := s.AsBytes()
    nb := sub.AsBytes()
    var n := 0
    var at := 0
    for at + nb.Len() <= sb.Len() {
        var eq := true
        for k in 0..nb.Len() {
            if sb[at + k] != nb[k] {
                eq = false
                break
            }
        }
        if eq {
            n += 1
            at += nb.Len()
        } else {
            at += 1
        }
    }
    return n
}

test "L7-04 matcher: generation is deterministic, a hand edit fails the up-to-date test, regeneration passes it" (sys: &System) {
    a := sys.arena
    out := RuleTestMatcher(a, RuleTestEmitRules)
    Assert(RuleUpToDate(out, RuleTestMatcher(a, RuleTestEmitRules)))
    // A hand edit: one rule's constant changed in the committed text.
    edited := out.Replace(a, "u32(0)", "u32(1)").Must()
    Assert(edited != out)
    Assert(!RuleUpToDate(edited, RuleTestMatcher(a, RuleTestEmitRules)))
    // Regenerating gives the generator's text back, which passes.
    Assert(RuleUpToDate(RuleTestMatcher(a, RuleTestEmitRules), out))
    // A changed rule changes the matcher.
    Assert(!RuleUpToDate(out, RuleTestMatcher(a, "(rule add-zero (Int32Add x (ConstInt32 1)) x)")))
    // An edit of whitespace only fails too: a trailing newline, a tab for an indent, CRLF line ends.
    Assert(!RuleUpToDate(a.Fmt("{o}\n", (o: out)).Must(), out))
    Assert(!RuleUpToDate(out.Replace(a, "    return true", "\treturn true").Must(), out))
    Assert(!RuleUpToDate(out.Replace(a, "\n", "\r\n").Must(), out))
}

test "L7-04 matcher: the generator refuses a rule with neither a proved line nor a fuzz-only line (J31)" (sys: &System) {
    a := sys.arena
    src := RuleTestSrc(a, RuleTestEmitRules).Must()
    _ = RuleGenerate(a, src, "add-zero | r\nadd-neg | r\nadd-neg-neg | r\n", "") else e {
        match e {
            RuleError(line, code) { Assert(code == RuleErrorCode.Unlisted && line == 11) }
            OutOfMemory { Assert(false) }
        }
        return
    }
    Assert(false)
}

// True when `RuleGenerateIn` refuses `rules` with these lists and blames input `want`.
RuleTestBlames(a: &Arena, rules: str into a, fuzz: str into a, cache: str into a, want: RuleInput): bool {
    var failed := RuleInput.Rules
    _ = RuleGenerateIn(a, rules, fuzz, cache, mut failed) else { return failed == want }
    return false
}

test "L7-04 matcher: a refusal names the input its line is in" (sys: &System) {
    a := sys.arena
    src := RuleTestSrc(a, RuleTestEmitRules).Must()
    listed := RuleTestAllListed(a, src).Must()
    _ = RuleGenerate(a, src, listed, "").Must()
    Assert(RuleTestBlames(a, "(frob)", listed, "", RuleInput.Rules))
    // An unlisted rule is the rules' line.
    Assert(RuleTestBlames(a, src, "add-zero | r\n", "", RuleInput.Rules))
    // A malformed or stale fuzz-only line, and a malformed cache line, are theirs.
    Assert(RuleTestBlames(a, src, "add-zero\n", "", RuleInput.FuzzOnly))
    Assert(RuleTestBlames(a, src, a.Fmt("{l}gone | r\n", (l: listed)).Must(), "", RuleInput.FuzzOnly))
    Assert(RuleTestBlames(a, src, listed, "ab | cd | proved\n", RuleInput.Cache))
}

test "L7-04 matcher: one dispatch per op, shared prefixes tested once, both orders of commutative ops" (sys: &System) {
    a := sys.arena
    m := RuleTestMatcher(a, RuleTestEmitRules)
    // The root op is tested once: one arm, one call of its helper, whose tree holds both orders.
    Assert(RuleTestCount(m, "\n        .Int32Add {\n") == 1)
    Assert(RuleTestCount(m, "RuleMatchInt32Add(eg, n, eg.Arg(n, 0), eg.Arg(n, 1))") == 1)
    Assert(RuleTestCount(m, "RuleMatchInt32Add(eg, n, eg.Arg(n, 1), eg.Arg(n, 0))") == 0)
    Assert(RuleTestCount(m, "\n        .Int32Neg {\n") == 0)
    // Each operand class is walked once per helper (Int32Add's and Int32Mul's): add-zero, add-neg and add-neg-neg
    // in one order and the other share one loop over operand 1's class and one over operand 0's, and add-neg and
    // add-neg-neg one Int32Neg arm in each.
    Assert(RuleTestCount(m, "var m0 := eg.FirstNode(a0)") == 2 && RuleTestCount(m, "var m1 := eg.FirstNode(a1)") == 2)
    Assert(RuleTestCount(m, "\n        match eg.Op(m0) {\n") == 1 && RuleTestCount(m, "\n        match eg.Op(m1) {\n") == 1)
    Assert(RuleTestCount(m, "\n            .Int32Neg {\n") == 2)
    Assert(RuleTestCount(m, "// add-neg\n") == 2 && RuleTestCount(m, "// add-neg-neg\n") == 2)
    Assert(RuleTestCount(m, "import std.math") == 1)
    // A rule that tests the same thing in both orders of its root is written once.
    x := RuleTestMatcher(a, "(rule s (Int32Add x x) (Int32Shl x (ConstInt32 1)))")
    Assert(RuleTestCount(x, "// s\n") == 1 && RuleTestCount(x, "if eg.Same(a0, a1) {") == 1)
    // Below the root a commutative node is tried in both orders.
    s := RuleTestMatcher(a, "(rule c (Int32Neg (Int32Add x (Int32Neg y))) (Int32Neg x))")
    Assert(RuleTestCount(s, "var m01 := eg.FirstNode(eg.Arg(m0, 1))") == 1)
    Assert(RuleTestCount(s, "var m00 := eg.FirstNode(eg.Arg(m0, 0))") == 1)
    Assert(RuleTestCount(s, "// c\n") == 2)
    // Two orders that test the same thing are one variant.
    d := RuleTestMatcher(a, "(rule d (Int32Neg (Int32Mul x x)) (Int32Neg x))")
    Assert(RuleTestCount(d, "// d\n") == 1)
    Assert(RuleTestCount(d, "import std.math") == 0)
}

test "L7-04 matcher: a decl with more operands than an e-node holds is refused, never a panic (G1)" (sys: &System) {
    a := sys.arena
    // Three operands are an e-node's limit: accepted, the helper takes a0 to a2.
    tri := RuleTestSrc(a, "(decl Tri (I32 I32 I32) I32)\n(rule t (Tri x y (Int32Neg z)) z)").Must()
    m := RuleGenerate(a, tri, RuleTestAllListed(a, tri).Must(), "").Must()
    Assert(RuleTestCount(m, "RuleMatchTri(eg: mut Egraph, n: EgraphId, a0: EgraphId, a1: EgraphId, a2: EgraphId)") == 1)
    Assert(RuleTestCount(m, "var m2 := eg.FirstNode(a2)") == 1)
    // Four are refused at the decl's line (the eighth: seven test decls come first).
    quad := RuleTestSrc(a, "(decl Quad (I32 I32 I32 I32) I32)\n(rule q (Quad w x y z) z)").Must()
    _ = RuleGenerate(a, quad, RuleTestAllListed(a, quad).Must(), "") else e {
        match e {
            RuleError(line, code) { Assert(code == RuleErrorCode.BadDecl && line == 8) }
            OutOfMemory { Assert(false) }
        }
        return
    }
    Assert(false)
}

test "L7-04 matcher: the tables describe each rule's left side in preorder" (sys: &System) {
    a := sys.arena
    m := RuleTestMatcher(a, "(rule p (Int32Mul x (ConstInt32 c)) (if (is_pow2 c)) (Int32Shl x (ConstInt32 (log2 c))))")
    Assert(RuleTestCount(m, "RulesRule(name: \"p\", first: 0, count: 4, vars: 2),") == 1)
    Assert(RuleTestCount(m, "RulesTerm(kind: RulesTermKind.Node, op: helios_ir.Op.Int32Mul, rep: helios_ir.Rep.Int32, arity: 2, imm: false, slot: 0, value: 0),") == 1)
    // ConstInt32 is in the left side and in the right side.
    Assert(RuleTestCount(m, "RulesTerm(kind: RulesTermKind.Node, op: helios_ir.Op.ConstInt32, rep: helios_ir.Rep.Int32, arity: 0, imm: true, slot: 0, value: 0),") == 2)
    Assert(RuleTestCount(m, "RulesOp(op: helios_ir.Op.Int32Add, rep: helios_ir.Rep.Int32, operands: 2, imm: false, comm: true),") == 1)
    // The condition (two terms) and the right side (five, the immediate's expression first) follow as data.
    Assert(RuleTestCount(m, "RulesFire(prio: 0, cond: 0, ncond: 2, rhs: 2, nrhs: 5),") == 1)
    Assert(RuleTestCount(m, "const RulesExprs: [7]RulesTerm = [") == 1)
    Assert(RuleTestCount(m, "RulesTerm(kind: RulesTermKind.Call, op: helios_ir.Op.Phi, rep: helios_ir.Rep.None, arity: 1, imm: false, slot: 0, value: 0),") == 1)
    Assert(RuleTestCount(m, "RulesTerm(kind: RulesTermKind.Node, op: helios_ir.Op.Int32Shl, rep: helios_ir.Rep.Int32, arity: 2, imm: false, slot: 0, value: 0),") == 1)
    Assert(RuleTestCount(m, "RulesTerm(kind: RulesTermKind.Call, op: helios_ir.Op.Phi, rep: helios_ir.Rep.None, arity: 1, imm: false, slot: 12, value: 0),") == 1)
    // The constant variable `c`: once in the left side, once in the condition, once in the right side.
    Assert(RuleTestCount(m, "RulesTerm(kind: RulesTermKind.Const, op: helios_ir.Op.Phi, rep: helios_ir.Rep.None, arity: 0, imm: false, slot: 1, value: 0),") == 3)
    // `RulesFn` lists the functions in tag order, so a call's slot names the same function in both.
    Assert(RuleTestCount(m, "enum RulesFn: u8 {\n    IsPow2\n    Eq\n    Ne\n    Add\n    Sub\n    Mul\n    And\n    Or\n    Xor\n    Shl\n    Not\n    Neg\n    Log2\n}") == 1)
    for k, f in RuleFns {
        Assert(int(u8(f)) == k && RuleFnFromName(f.Name()).Must() == f)
    }
}

test "L7-04 review: asymmetric rules over commutative ops emit both variants while symmetric fold-add emits once" (sys: &System) {
    a := sys.arena
    // Asymmetric condition on commutative Int32Add: both orders of (ConstInt32 a) and (ConstInt32 b) must fire.
    cond_m := RuleTestMatcher(a, "(rule pick1 (Int32Add (ConstInt32 a) (ConstInt32 b)) (if (eq a 1)) (ConstInt32 (add b 1)))")
    Assert(RuleTestCount(cond_m, "// pick1\n") == 2)
    Assert(RuleTestCount(cond_m, "(Trunc[u32](eg.Imm(m0)) == u32(1))") == 1)
    Assert(RuleTestCount(cond_m, "(Trunc[u32](eg.Imm(m1)) == u32(1))") == 1)
    // Asymmetric RHS over nested commutative Int32Add without condition: both orders must fire.
    asym_m := RuleTestMatcher(a, "(decl Int32Sub (I32 I32) I32)\n(rule asym (Int32Sub (Int32Add x y) z) (Int32Add x (Int32Sub y z)))")
    Assert(RuleTestCount(asym_m, "// asym\n") == 2)
    // Symmetric commutative fold-add keeps one firing variant.
    sym_m := RuleTestMatcher(a, "(rule fold-add 10 (Int32Add (ConstInt32 a) (ConstInt32 b)) (ConstInt32 (add a b)))")
    Assert(RuleTestCount(sym_m, "// fold-add\n") == 1)
    // Deep commutative Call expression does not trigger exponential hang in RuleVarsEquiv (G1).
    var deep := Text.New(a)
    deep.Push("(rule deep-comm (Int32Add (ConstInt32 a) (ConstInt32 b)) (ConstInt32 ") else {}
    for _ in 0..40 {
        deep.Push("(add a ") else {}
    }
    deep.Push("b") else {}
    for _ in 0..40 {
        deep.Push(")") else {}
    }
    deep.Push("))") else {}
    _ = RuleTestMatcher(a, deep.Done())
}

test "O12A split matcher + SMT-LIB2 emission: matcher.mk and matcher_tables.mk stay disjoint and SMT hashes are deterministic" (sys: &System) {
    a := sys.arena
    src := RuleTestSrc(a, RuleTestEmitRules).Must()
    listed := RuleTestAllListed(a, src).Must()
    var failed := RuleInput.Rules
    out := RuleGenerateSplitIn(a, src, listed, "", mut failed).Must()
    Assert(RuleTestCount(out.matcher, "export RulesMatch(") == 1)
    Assert(RuleTestCount(out.matcher, "const RulesRules:") == 0)
    Assert(RuleTestCount(out.tables, "const RulesRules:") == 1)
    Assert(RuleTestCount(out.tables, "export RulesMatch(") == 0)
    f := RuleParse(a, src).Must()
    for r in &f.rules {
        q := RuleEmitSmtQuery(a, &f, r).Must().Must()
        mh1 := RuleMeaningsHash(a, &f, r).Must().Must()
        mh2 := RuleMeaningsHash(a, &f, r).Must().Must()
        Assert(mh1 == mh2 && mh1.Len() == 64)
        Assert(RuleTestCount(q, "(set-logic QF_BV)") == 1)
        Assert(RuleTestCount(q, "(assert (not (= ") == 1)
        Assert(RuleTestCount(q, "(check-sat)") == 1)
    }
}
