// Why: Tests the Helios rule lexer, parser, type checker, canonical hashing, and proof-list validation.
// What: `RuleTestDecls`, `RuleTestRules`, test helpers, and ten `test` blocks including prefix and random fuzzing.
// How: Verifies malformed-input diagnostics, nesting-depth refusal, panic-freedom on arbitrary byte streams, and proof-cache/fuzz-only checks.

const RuleTestDecls: str = """
    (decl ConstInt32 (u32) I32)
    (decl Int32Add (I32 I32) I32 comm)
    (decl Int32Mul (I32 I32) I32 comm)
    (decl Int32Shl (I32 I32) I32)
    (decl Int32Neg (I32) I32)
    (decl Int32Shr (I32 I32) U32)
    (decl Int32Eq (I32 I32) Bit comm)
    """

const RuleTestRules: str = """
    (rule add-zero (Int32Add x (ConstInt32 0)) x)
    (rule mul-pow2 5 (Int32Mul x (ConstInt32 c))
          (if (is_pow2 c))
          (Int32Shl x (ConstInt32 (log2 c))))   ; equal modulo 2^32 for every x
    (rule neg-neg (Int32Neg (Int32Neg x)) x)
    """

// The source of the test decls followed by `rules`.
RuleTestSrc(a: &Arena, rules: str): OutOfMemory!str from a {
    return try a.Fmt("{d}{r}", (d: RuleTestDecls, r: rules))
}

// The refusal of `src` as (line, code), or none when it parses.
RuleTestRefusal(a: &Arena, src: str into a): ?(line: u32, code: RuleErrorCode) {
    _ = RuleParse(a, src) else e {
        return match e {
            RuleError(line, code) { some((line: line, code: code)) }
            OutOfMemory { none }
        }
    }
    return none
}

// True when the test decls plus `rules` are refused with `code` on line `line` of `rules` (1-based).
RuleTestRefuses(a: &Arena, rules: str, line: u32, code: RuleErrorCode): bool {
    src := RuleTestSrc(a, rules) else { return false }
    r := RuleTestRefusal(a, src) else { return false }
    // RuleTestDecls is seven lines.
    return r.code == code && r.line == line + 7
}

// No proved lines.
const RuleTestNone: [0]str = []

// True when the fuzz-only list `src` is refused.
RuleTestFuzzRefused(a: &Arena, src: str into a): bool {
    _ = RuleFuzzOnly(a, src) else { return true }
    return false
}

// True when the proof cache `src` is refused.
RuleTestCacheRefused(a: &Arena, src: str into a): bool {
    _ = RuleProved(a, src) else { return true }
    return false
}

// True when `RuleCheckListed` refuses `f` with these lists.
RuleTestUnlisted(a: &Arena, f: &RuleFile, fuzz: []RuleListed, proved: []str): bool {
    RuleCheckListed(a, f, fuzz, proved) else { return true }
    return false
}

test "L7-04 rules: the spec's example parses, typed, with priorities, conditions and variables" (sys: &System) {
    a := sys.arena
    f := RuleParse(a, RuleTestSrc(a, RuleTestRules).Must()).Must()
    Assert(f.decls.Len() == 7)
    Assert(f.decls[1].comm && !f.decls[3].comm)
    Assert(f.decls[0].ImmAt() == 0 && f.decls[0].Operands() == 0 && f.decls[1].Operands() == 2)
    Assert(f.decls[5].result == RuleType.U32)
    Assert(f.rules.Len() == 3)
    r := f.rules[1]
    Assert(f.Name(r.name) == "mul-pow2" && r.prio == 5 && r.nconds == 1 && r.nvars == 2)
    Assert(f.vars[int(r.vars)].ty == RuleType.I32 && f.vars[int(r.vars) + 1].ty == RuleType.Imm)
    Assert(f.rules[0].prio == 0 && f.rules[0].nconds == 0)
    Assert(f.terms[int(f.rules[2].rhs)].kind == RuleTermKind.Var)
}

test "L7-04 rules: normalized text ignores layout and comments, and the hash follows it" (sys: &System) {
    a := sys.arena
    f := RuleParse(a, RuleTestSrc(a, RuleTestRules).Must()).Must()
    Assert(RuleText(a, &f, &f.rules[0]).Must() == "(rule add-zero 0 (Int32Add x (ConstInt32 0)) x)")
    Assert(RuleText(a, &f, &f.rules[1]).Must() == "(rule mul-pow2 5 (Int32Mul x (ConstInt32 c)) (if (is_pow2 c)) (Int32Shl x (ConstInt32 (log2 c))))")
    g := RuleParse(a, RuleTestSrc(a, "(rule mul-pow2 5 (Int32Mul   x\n (ConstInt32 c)) ; c\n (if (is_pow2 c)) (Int32Shl x (ConstInt32 (log2 c))))").Must()).Must()
    h1 := RuleHash(a, &f, &f.rules[1]).Must()
    Assert(h1.Len() == 64)
    Assert(RuleHash(a, &g, &g.rules[0]).Must() == h1)
    k := RuleParse(a, RuleTestSrc(a, "(rule mul-pow2 6 (Int32Mul x (ConstInt32 c)) (if (is_pow2 c)) (Int32Shl x (ConstInt32 (log2 c))))").Must()).Must()
    Assert(RuleHash(a, &k, &k.rules[0]).Must() != h1)
    // Hex numbers print in decimal.
    m := RuleParse(a, RuleTestSrc(a, "(rule m1 (Int32Mul x (ConstInt32 0xFFFF_FFFF)) (Int32Neg x))").Must()).Must()
    Assert(RuleText(a, &m, &m.rules[0]).Must() == "(rule m1 0 (Int32Mul x (ConstInt32 4294967295)) (Int32Neg x))")
}

test "L7-04 rules: malformed rules are refused with their line and why" (sys: &System) {
    a := sys.arena
    Assert(RuleTestRefuses(a, "(rule r (Int32Add x (ConstInt32 0)) y)", 1, RuleErrorCode.UnknownName))
    Assert(RuleTestRefuses(a, "\n(rule r (Int32Add x) x)", 2, RuleErrorCode.Arity))
    Assert(RuleTestRefuses(a, "(rule r (Int32Neg x x) x)", 1, RuleErrorCode.Arity))
    Assert(RuleTestRefuses(a, "(rule r (Int32Shr x (ConstInt32 0)) x)", 1, RuleErrorCode.TypeMismatch))
    Assert(RuleTestRefuses(a, "(rule r (Int32Add x (Int32Eq x x)) x)", 1, RuleErrorCode.TypeMismatch))
    Assert(RuleTestRefuses(a, "(rule r (Int32Add (ConstInt32 c) (ConstInt32 c)) (ConstInt32 c))", 1, RuleErrorCode.RepeatedConstant))
    Assert(RuleTestRefuses(a, "(rule r (Int32Add x (ConstInt32 c)) (if (add c 1)) x)", 1, RuleErrorCode.TypeMismatch))
    Assert(RuleTestRefuses(a, "(rule r (Int32Add x (ConstInt32 c)) (if (is_pow2 x)) x)", 1, RuleErrorCode.TypeMismatch))
    Assert(RuleTestRefuses(a, "(rule r (Int32Add x (ConstInt32 c)) (if (frob c)) x)", 1, RuleErrorCode.UnknownName))
    Assert(RuleTestRefuses(a, "(rule r x x)", 1, RuleErrorCode.BadPattern))
    Assert(RuleTestRefuses(a, "(rule r (Int32Add x 0) x)", 1, RuleErrorCode.BadPattern))
    Assert(RuleTestRefuses(a, "(rule r (Int32Add x (Frob 0)) x)", 1, RuleErrorCode.BadPattern))
    Assert(RuleTestRefuses(a, "(rule r (Int32Add x (ConstInt32 0x1_0000_0000)) x)", 1, RuleErrorCode.BadPattern))
    Assert(RuleTestRefuses(a, "(rule r (Int32Add x x) x)\n(rule r (Int32Neg x) x)", 2, RuleErrorCode.DuplicateRule))
    Assert(RuleTestRefuses(a, "(rule r (Int32Add x x) x", 1, RuleErrorCode.Syntax))
    Assert(RuleTestRefuses(a, "(rule r (Int32Add x x) x) #", 1, RuleErrorCode.Syntax))
    Assert(RuleTestRefuses(a, "(frob)", 1, RuleErrorCode.UnknownForm))
    Assert(RuleTestRefuses(a, "(decl Int32Add (I32 I32) I32)", 1, RuleErrorCode.DuplicateDecl))
    Assert(RuleTestRefuses(a, "(decl D (u32 u32) I32)", 1, RuleErrorCode.BadDecl))
    Assert(RuleTestRefuses(a, "(decl D (I32 U32) I32 comm)", 1, RuleErrorCode.BadDecl))
    Assert(RuleTestRefuses(a, "(decl D (F128) I32)", 1, RuleErrorCode.BadType))
}

test "L7-04 rules: deep nesting is refused, never recursed into" (sys: &System) {
    a := sys.arena
    var t := Text.New(a)
    t.Push("(rule deep ") else {}
    for _ in 0..200 {
        t.Push("(Int32Neg ") else {}
    }
    t.Push("x") else {}
    for _ in 0..200 {
        t.Push(")") else {}
    }
    t.Push(" x)") else {}
    Assert(RuleTestRefuses(a, t.Str(), 1, RuleErrorCode.TooDeep))
}

test "L7-04 rules: every prefix of a rule file parses or is refused, without a panic" (sys: &System) {
    a := sys.arena
    src := RuleTestSrc(a, RuleTestRules).Must()
    var refused := 0
    for n in 0..src.Len() {
        var sub := Arena.New(sys.heap).Must()
        defer sub.Free()
        if !RuleTestRefusal(&sub, src[0..n]).IsNone() {
            refused += 1
        }
    }
    Assert(refused > 0)
}

// The words random rule texts are made of: ops of the test decls, constant functions and `if` (each with the number
// of parameters it takes), and variables, numbers and misplaced keywords.
const RuleTestHeads: [12]str = ["Int32Add", "Int32Mul", "Int32Neg", "Int32Shl", "Int32Shr", "Int32Eq", "ConstInt32", "is_pow2", "add", "log2", "eq", "if"]
const RuleTestArity: [12]int = [2, 2, 1, 2, 2, 2, 1, 1, 2, 1, 2, 1]
const RuleTestAtoms: [10]str = ["x", "y", "c", "d", "0", "1", "31", "0xFFFF_FFFF", "Int32Neg", "comm"]

// A linear congruential step: the random texts are a function of their seed.
RuleTestNext(s: mut u64): int {
    *s = *s *% 6364136223846793005 +% 1442695040888963407
    return Cast[int](*s >> 33)
}

// Appends a random S-expression of depth at most `d`: an atom, or a head over its number of parameters (one time in
// five, zero to three).
RuleTestRandExpr(t: mut Text, s: mut u64, d: int): OutOfMemory!void {
    if d == 0 || RuleTestNext(mut *s) % 3 == 0 {
        try t.Push(RuleTestAtoms[RuleTestNext(mut *s) % RuleTestAtoms.Len()])
        return
    }
    h := RuleTestNext(mut *s) % RuleTestHeads.Len()
    try t.Push("(")
    try t.Push(RuleTestHeads[h])
    n := if RuleTestNext(mut *s) % 5 == 0 { RuleTestNext(mut *s) % 4 } else { RuleTestArity[h] }
    for _ in 0..n {
        try t.Push(" ")
        try RuleTestRandExpr(t, s, d - 1)
    }
    try t.Push(")")
}

// The state of one random well-typed rule: the value variables its pattern bound, and its constant variables.
struct RuleTestRand {
    s: u64
    bound: [3]bool
    consts: int
}

const RuleTestVars: [3]str = ["x", "y", "z"]
const RuleTestOps: [4]str = ["Int32Add", "Int32Mul", "Int32Shl", "Int32Neg"]

// Appends a random I32 pattern of depth at most `d` (an op at the root): variables, repeated ones included, constants
// (a literal or a fresh constant variable), and the test decls' I32 ops, two of them commutative.
RuleTestRandPat(a: &Arena, t: mut Text, r: mut RuleTestRand, d: int, root: bool): OutOfMemory!void {
    pick := RuleTestNext(mut r.s) % 6
    if !root && (d == 0 || pick < 2) {
        v := RuleTestNext(mut r.s) % 3
        r.bound[v] = true
        try t.Push(RuleTestVars[v])
        return
    }
    if !root && pick == 2 {
        if RuleTestNext(mut r.s) % 2 == 0 {
            try t.Push(try a.Fmt("(ConstInt32 k{n})", (n: r.consts)))
            r.consts += 1
        } else {
            try t.Push("(ConstInt32 0)")
        }
        return
    }
    op := RuleTestNext(mut r.s) % RuleTestOps.Len()
    try t.Push("(")
    try t.Push(RuleTestOps[op])
    for _ in 0..(if op == 3 { 1 } else { 2 }) {
        try t.Push(" ")
        try RuleTestRandPat(a, t, r, d - 1, false)
    }
    try t.Push(")")
}

// A random well-typed rule `r<k>`: a pattern, a condition on its first constant variable when it has one, and a
// right side over a variable it bound.
RuleTestRandRule(a: &Arena, k: int, s: mut u64): OutOfMemory!str from a {
    var r := RuleTestRand(s: *s, bound: [false; 3], consts: 0)
    var t := Text.New(a)
    try t.Push(try a.Fmt("(rule r{k} {p} ", (k, p: k % 7)))
    try RuleTestRandPat(a, mut t, mut r, 4, true)
    if r.consts > 0 {
        try t.Push(" (if (ne (and k0 31) 0))")
    }
    var rhs := "(ConstInt32 (add 1 2))"
    for v in 0..3 {
        if r.bound[v] {
            rhs = try a.Fmt("(Int32Add {x} (ConstInt32 {c}))", (x: RuleTestVars[v], c: if r.consts > 0 { "(neg k0)" } else { "7" }))
        }
    }
    try t.Push(" ")
    try t.Push(rhs)
    try t.Push(")")
    *s = r.s
    return t.Done()
}

test "L7-04 matcher: random well-typed rules all generate, odd shapes included (G1)" (sys: &System) {
    var s: u64 = 0xC0FFEE
    var refused := 0
    for k in 0..2000 {
        var sub := Arena.New(sys.heap).Must()
        defer sub.Free()
        src := RuleTestSrc(&sub, RuleTestRandRule(&sub, k, mut s).Must()).Must()
        listed := RuleTestAllListed(&sub, src).Must()
        _ = RuleGenerate(&sub, src, listed, "") else e {
            // Only the tree's limits refuse a well-typed rule: more commutative nodes than RuleMaxSwaps.
            match e {
                RuleError(code) { Assert(code == RuleErrorCode.BadPattern) }
                OutOfMemory { Assert(false) }
            }
            refused += 1
            continue
        }
    }
    Assert(refused < 100)
}

test "L7-04 rules: random rule texts are refused or generated, never a panic (G1)" (sys: &System) {
    var s: u64 = 0x5EED
    var generated := 0
    for k in 0..4000 {
        var sub := Arena.New(sys.heap).Must()
        defer sub.Free()
        var t := Text.New(&sub)
        // `(rule r<k> [prio] <pattern> [(if <condition>)] <right side>)`, each part random.
        t.Push(sub.Fmt("(rule r{k} ", (k)).Must()) else {}
        if k % 3 == 0 {
            t.Push("5 ") else {}
        }
        RuleTestRandExpr(mut t, mut s, 3) else {}
        if k % 4 == 0 {
            t.Push(" (if ") else {}
            RuleTestRandExpr(mut t, mut s, 2) else {}
            t.Push(")") else {}
        }
        t.Push(" ") else {}
        RuleTestRandExpr(mut t, mut s, 3) else {}
        t.Push(")") else {}
        src := RuleTestSrc(&sub, t.Str()).Must()
        listed := RuleTestAllListed(&sub, src).Must()
        _ = RuleGenerate(&sub, src, listed, "") else { continue }
        generated += 1
    }
    // A few are well-typed (the typed test above is the emitter's).
    Assert(generated > 0)
}

test "L7-04 lists: the fuzz-only list and the proof cache are read, and malformed lines refused" (sys: &System) {
    a := sys.arena
    fuzz := RuleFuzzOnly(a, "# rule | reason\n\nadd-zero | unproved until L7-25\n  neg-neg|unproved until L7-25  \n").Must()
    Assert(fuzz.Len() == 2 && fuzz[1].name == "neg-neg" && fuzz[1].reason == "unproved until L7-25" && fuzz[1].line == 4)
    Assert(RuleTestFuzzRefused(a, "add-zero\n"))
    Assert(RuleTestFuzzRefused(a, "add-zero | \n"))
    Assert(RuleTestFuzzRefused(a, "a | r\na | s\n"))
    proved := RuleProved(a, "# header\nab12 | cd34 | 4.13.0 | proved | 2026-11-26\nef56 | cd34 | 4.13.0 | timeout | 2026-11-26\n").Must()
    Assert(proved.Len() == 1 && proved[0] == "ab12")
    Assert(RuleTestCacheRefused(a, "ab12 | cd34 | proved\n"))
}

test "L7-04 J31: a rule with neither a proved line nor a fuzz-only line is refused" (sys: &System) {
    a := sys.arena
    f := RuleParse(a, RuleTestSrc(a, RuleTestRules).Must()).Must()
    all := RuleFuzzOnly(a, "add-zero | r\nmul-pow2 | r\nneg-neg | r\n").Must()
    Assert(!RuleTestUnlisted(a, &f, all.Items(), RuleTestNone[..]))
    two := RuleFuzzOnly(a, "add-zero | r\nneg-neg | r\n").Must()
    _ = RuleCheckListed(a, &f, two.Items(), RuleTestNone[..]) else e {
        match e {
            RuleError(line, code) { Assert(code == RuleErrorCode.Unlisted && line == 9) }
            OutOfMemory { Assert(false) }
        }
    }
    Assert(RuleTestUnlisted(a, &f, two.Items(), RuleTestNone[..]))
    // A proved line with the rule's hash lists it; one with another hash does not.
    h := RuleHash(a, &f, &f.rules[1]).Must()
    good := [h]
    Assert(!RuleTestUnlisted(a, &f, two.Items(), good[..]))
    bad := ["00"]
    Assert(RuleTestUnlisted(a, &f, two.Items(), bad[..]))
    // A rule edited after its hash was proved is refused under the old hash (a layout-only edit keeps the hash: the
    // normalized-text test).
    edited := RuleParse(a, RuleTestSrc(a, "(rule add-zero (Int32Add x (ConstInt32 0)) x)\n(rule mul-pow2 5 (Int32Mul x (ConstInt32 c)) (if (is_pow2 c)) (Int32Shl x (ConstInt32 (add (log2 c) 1))))\n(rule neg-neg (Int32Neg (Int32Neg x)) x)").Must()).Must()
    Assert(RuleTestUnlisted(a, &edited, two.Items(), good[..]))
    // A fuzz-only line naming no rule is stale.
    stale := RuleFuzzOnly(a, "add-zero | r\nmul-pow2 | r\nneg-neg | r\ngone | r\n").Must()
    Assert(RuleTestUnlisted(a, &f, stale.Items(), RuleTestNone[..]))
}

test "L7-04 review: decl names reject non-ident bytes, depth limits reject Const/Rhs/Vars > 255, and CRLF layout keeps RuleHash" (sys: &System) {
    a := sys.arena
    Assert(RuleTestRefuses(a, "(decl Int32-Bad (I32) I32)", 1, RuleErrorCode.BadDecl))
    Assert(RuleTestRefuses(a, "(decl Int32.Bad (I32) I32)", 1, RuleErrorCode.BadDecl))
    // Deep nesting in Const and Rhs is refused by TooDeep.
    var tc := Text.New(a)
    tc.Push("(rule dc (Int32Add x (ConstInt32 c)) (if (eq ") else {}
    for _ in 0..80 {
        tc.Push("(neg ") else {}
    }
    tc.Push("c") else {}
    for _ in 0..80 {
        tc.Push(")") else {}
    }
    tc.Push(" 0)) x)") else {}
    Assert(RuleTestRefuses(a, tc.Str(), 1, RuleErrorCode.TooDeep))
    var tr := Text.New(a)
    tr.Push("(rule dr (Int32Neg x) ") else {}
    for _ in 0..80 {
        tr.Push("(Int32Neg ") else {}
    }
    tr.Push("x") else {}
    for _ in 0..80 {
        tr.Push(")") else {}
    }
    tr.Push(")") else {}
    Assert(RuleTestRefuses(a, tr.Str(), 1, RuleErrorCode.TooDeep))
    // A rule with > 255 variables is refused cleanly rather than overflowing u8 table slots.
    var leaf_tree := Text.New(a)
    leaf_tree.Push("(rule wide ") else {}
    var cur := List[str].New(a)
    for k in 0..256 {
        cur.Push(a.Fmt("v{k}", (k)).Must()) else {}
    }
    for cur.Len() > 1 {
        var nxt := List[str].New(a)
        var j := 0
        for j < cur.Len() {
            nxt.Push(a.Fmt("(Int32Add {l} {r})", (l: cur[j], r: cur[j + 1])).Must()) else {}
            j += 2
        }
        cur = nxt
    }
    leaf_tree.Push(cur[0]) else {}
    leaf_tree.Push(" v0)") else {}
    wide_src := RuleTestSrc(a, leaf_tree.Str()).Must()
    _ = RuleGenerate(a, wide_src, "wide | test\n", "") else e {
        match e {
            RuleError(code) { Assert(code == RuleErrorCode.BadPattern) }
            OutOfMemory { Assert(false) }
        }
        // CRLF layout keeps RuleHash, and RuleGenerate accepts via valid proved cache line.
        crlf := RuleTestSrc(a, "(rule r1 (Int32Add x (ConstInt32 0)) x)\r\n").Must()
        lf := RuleTestSrc(a, "(rule r1 (Int32Add x (ConstInt32 0)) x)\n").Must()
        fc := RuleParse(a, crlf).Must()
        fl := RuleParse(a, lf).Must()
        hc := RuleHash(a, &fc, &fc.rules[0]).Must()
        hl := RuleHash(a, &fl, &fl.rules[0]).Must()
        Assert(hc == hl)
        mh := RuleMeaningsHash(a, &fl, &fl.rules[0]).Must().Must()
        cache_ok := a.Fmt("{h} | {m} | 5.4.2 | proved | 2026-12-04\r\n", (h: hl, m: mh)).Must()
        _ = RuleGenerate(a, crlf, "", cache_ok).Must()
        cache_bad_m := a.Fmt("{h} | badmeanings | 5.4.2 | proved | 2026-12-04\n", (h: hl)).Must()
        Assert(RuleTestBlames(a, crlf, "", cache_bad_m, RuleInput.Rules))
        cache_sat := a.Fmt("{h} | {m} | 5.4.2 | sat | 2026-12-04\n", (h: hl, m: mh)).Must()
        Assert(RuleTestBlames(a, crlf, "", cache_sat, RuleInput.Rules))
        return
    }
    Assert(false)
}
