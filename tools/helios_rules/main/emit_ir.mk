// Why: Builds per-op decision-tree tries from parsed Helios IR rewrite rules.
// What: `RuleMaxPath`, `RuleMaxSwaps`, `RuleMaxOperands`, `RuleStepKind`, `RuleStep`, `RuleVariant`, `RuleTrieNode`, `RuleTree`, `RuleBuildTree`, and operand-path helpers.
// How: Expands each rule into preorder operand-path steps across commutative permutations, deduplicates equivalent variants, and merges shared prefixes into a trie per root op.

// Decision-tree construction over node opcodes, operand opcodes, and constant conditions.
// Each rule becomes a preorder step list; rules sharing a root op share a trie so common prefixes are tested once.
//
// Positions. A pattern node's position is its operand path from the root (operand indices, the immediate not
// counted), packed as two bits per level under the length. At run time the root is the node `n` being matched, its
// operand classes are the helper's parameters `a0 .. a2`, and a nested node at position p is the loop variable `m<p>`
// that walks the class at p for an e-node of the pattern's op (operands are e-classes).
// class's e-nodes).
//
// Commutative ops: operands are normalized lower root first, so the matcher tries both orders. Each commutative
// pattern node, the root's included, doubles the rule's step lists, one per order, and identical lists are dropped
// (a `Same` step names its two positions in one order, so `(Int32And x x)` is one list). Both orders of the root are
// in its one tree, so the helper walks each operand class once for the rules of both orders.

// The longest operand path a left side may have, and the most commutative nodes in it (the root's included).
const RuleMaxPath: int = 16
const RuleMaxSwaps: int = 5

// The most value operands an IR decl may have: an e-node holds three (egraph.mk's `EgNode.args`), and a position
// keeps two bits per level.
const RuleMaxOperands: int = 3

/// What a step tests or does.
enum RuleStepKind: u8 {
    /// Walk the class at `pos` for e-nodes of decl `op`, binding the loop variable of `pos`.
    Walk
    /// The low 32 bits of the immediate of the node at `pos` are `value`.
    ImmEq
    /// The class at `pos` is the class at `other` (a value variable named twice).
    Same
    /// Condition term `term` of rule `rule` holds.
    Cond
    /// Rule `rule` fires: build its right side, report it.
    Fire
}

/// One step of a rule's decision path. `rule` indexes `RuleTree.variants`.
struct RuleStep {
    kind: RuleStepKind
    pos: u64
    other: u64
    op: u32
    value: u64
    rule: u32
    term: u32
}

/// One rule with one order of each commutative node below its root. Its variables' positions are
/// `RuleTree.varpos[varpos .. varpos + nvars]`.
struct RuleVariant {
    rule: u32
    varpos: u32
}

/// A node of the tree: its step, its first and last child and its next sibling (-1 for none).
struct RuleTrieNode {
    step: RuleStep
    child: int
    last: int
    next: int
}

/// The decision trees of a rule file: one root per decl that some rule's left side is rooted at.
view struct RuleTree {
    file: &RuleFile
    variants: List[RuleVariant]
    varpos: List[u64]
    nodes: List[RuleTrieNode]
    // Per decl: its tree's root node, or -1.
    roots: List[int]
}

// ---- Positions ----

// The length of position `p`.
RulePosLen(p: u64): int {
    return Cast[int](p >> 40)
}

// Operand `d`'s position below `p`.
RulePosChild(p: u64, d: int): u64 {
    n := RulePosLen(p)
    return (Cast[u64](n + 1) << 40) | (p & 0xFF_FFFF_FFFF) | (Cast[u64](d) << Cast[u64](2 * n))
}

// The operand index at level `k` of `p`.
RulePosDigit(p: u64, k: int): int {
    return Cast[int]((p >> Cast[u64](2 * k)) & 3)
}

// `p` without its last level.
RulePosParent(p: u64): u64 {
    n := RulePosLen(p) - 1
    mask: u64 = (u64(1) << Cast[u64](2 * n)) - 1
    return (Cast[u64](n) << 40) | (p & mask)
}

// ---- Steps ----

// Two steps test the same thing (only tests are shared; a condition or a firing belongs to its rule).
RuleStepSame(x: &RuleStep, y: &RuleStep): bool {
    if x.kind != y.kind {
        return false
    }
    return match x.kind {
        .Walk { x.pos == y.pos && x.op == y.op }
        .ImmEq { x.pos == y.pos && x.value == y.value }
        .Same { x.pos == y.pos && x.other == y.other }
        .Cond | .Fire { false }
    }
}

// The steps of one variant while they are built.
view struct RuleWalk {
    file: &RuleFile
    rule: &Rule
    swap: u32
    // The next commutative node's bit in `swap`.
    bit: int
    steps: List[RuleStep]
    varpos: mut []u64
}

RuleStepOf(kind: RuleStepKind, pos: u64, other: u64, op: u32, value: u64): RuleStep {
    return RuleStep(kind: kind, pos: pos, other: other, op: op, value: value, rule: 0, term: 0)
}

// The steps of pattern node `t` at position `p` (the root when `p` has length 0).
RuleWalk.Node(mut self, t: u32, p: u64): RuleFailure!void {
    f := self.file
    if RulePosLen(p) > RuleMaxPath {
        fail RuleError(line: self.rule.line, code: RuleErrorCode.BadPattern)
    }
    d := f.DeclOf(t)
    if RulePosLen(p) > 0 {
        try self.steps.Push(RuleStepOf(RuleStepKind.Walk, p, 0, f.terms[int(t)].ref, 0))
    }
    kids := f.Kids(t)
    var swapped := false
    if d.comm {
        if self.bit >= RuleMaxSwaps {
            fail RuleError(line: self.rule.line, code: RuleErrorCode.BadPattern)
        }
        swapped = (self.swap >> Cast[u32](self.bit)) & 1 != 0
        self.bit += 1
    }
    var operand := 0
    for j in 0..kids.Len() {
        // Operands go in order, or reversed for a swapped commutative node (which has exactly two).
        k := if swapped { kids[1 - j] } else { kids[j] }
        kt := f.terms[int(k)]
        if d.params[if swapped { 1 - j } else { j }] == RuleType.Imm {
            if kt.kind == RuleTermKind.Lit {
                try self.steps.Push(RuleStepOf(RuleStepKind.ImmEq, p, 0, 0, kt.value))
            } else {
                self.varpos[int(kt.ref)] = p
            }
            continue
        }
        if RulePosLen(p) >= RuleMaxPath {
            fail RuleError(line: self.rule.line, code: RuleErrorCode.BadPattern)
        }
        cp := RulePosChild(p, operand)
        operand += 1
        if kt.kind == RuleTermKind.Node {
            try self.Node(k, cp)
        } else if self.varpos[int(kt.ref)] == RuleNoPos {
            self.varpos[int(kt.ref)] = cp
        } else {
            // In one order (the lower position first): both are bound here, and two variants that test the same
            // pair of classes are then one.
            vp := self.varpos[int(kt.ref)]
            lo := if vp < cp { vp } else { cp }
            hi := if vp < cp { cp } else { vp }
            try self.steps.Push(RuleStepOf(RuleStepKind.Same, lo, hi, 0, 0))
        }
    }
}

// No position yet.
const RuleNoPos: u64 = 0xFFFF_FFFF_FFFF_FFFF

// The number of commutative nodes in left side `t`.
RuleSwaps(f: &RuleFile, t: u32): int {
    var n := if f.DeclOf(t).comm { 1 } else { 0 }
    for k in f.Kids(t) {
        if f.terms[int(k)].kind == RuleTermKind.Node {
            n += RuleSwaps(f, k)
        }
    }
    return n
}

// ---- The tree ----

/// The decision trees of `f`, in `a`: rules in priority order (higher first, then file order), each inserted into
/// its root decl's tree. Linear in the rules' sizes times the tree's fan-out at each step. Refuses a decl with more
/// value operands than an e-node holds.
RuleBuildTree(a: &Arena, f: &RuleFile): RuleFailure!RuleTree from a, f {
    for d in &f.decls {
        if d.Operands() > RuleMaxOperands {
            fail RuleError(line: d.line, code: RuleErrorCode.BadDecl)
        }
    }
    var tree := RuleTree(
        file: f,
        variants: List[RuleVariant].New(a),
        varpos: List[u64].New(a),
        nodes: List[RuleTrieNode].New(a),
        roots: List[int].New(a),
    )
    for _ in 0..f.decls.Len() {
        try tree.roots.Push(-1)
    }
    var order := List[u32].New(a)
    for i in 0..f.rules.Len() {
        try order.Push(Trunc[u32](i))
    }
    order.SortStableInPlace(fn(x: &u32, y: &u32): bool { return f.rules[int(*x)].prio > f.rules[int(*y)].prio })
    for ri in order {
        try tree.AddRule(a, ri)
    }
    return tree
}

// Inserts every distinct variant of rule `ri`.
RuleTree.AddRule(mut self, a: &Arena, ri: u32): RuleFailure!void {
    f := self.file
    r := &f.rules[int(ri)]
    nswaps := RuleSwaps(f, r.lhs)
    if nswaps > RuleMaxSwaps {
        fail RuleError(line: r.line, code: RuleErrorCode.BadPattern)
    }
    var nvariants := 1
    for _ in 0..nswaps {
        nvariants *= 2
    }
    // The distinct variants' tests and variable positions so far, one after another, and where each ends.
    var seen := List[RuleStep].New(a)
    var ends := List[int].New(a)
    var seen_vps := List[u64].New(a)
    for swap in 0..nvariants {
        var vp := a.Slice[u64](int(r.nvars)) else { fail OutOfMemory }
        for k in 0..vp.Len() {
            vp[k] = RuleNoPos
        }
        var w := RuleWalk(file: f, rule: r, swap: Trunc[u32](swap), bit: 0, steps: List[RuleStep].New(a), varpos: vp)
        try w.Node(r.lhs, 0)
        if RuleSeen(f, r, seen.Items(), ends.Items(), seen_vps.Items(), w.steps.Items(), w.varpos[..]) {
            continue
        }
        for s in w.steps {
            try seen.Push(s)
        }
        try ends.Push(seen.Len())
        for p in w.varpos {
            try seen_vps.Push(p)
        }
        v := Trunc[u32](self.variants.Len())
        try self.variants.Push(RuleVariant(rule: ri, varpos: Trunc[u32](self.varpos.Len())))
        for p in w.varpos {
            try self.varpos.Push(p)
        }
        for c in f.Conds(r) {
            try w.steps.Push(RuleStep(kind: RuleStepKind.Cond, pos: 0, other: 0, op: 0, value: 0, rule: v, term: c))
        }
        try w.steps.Push(RuleStep(kind: RuleStepKind.Fire, pos: 0, other: 0, op: 0, value: 0, rule: v, term: r.rhs))
        try self.Insert(f.terms[int(r.lhs)].ref, w.steps.Items())
    }
}

// True when constant function `rfn` is symmetric in its two arguments.
RuleFnComm(rfn: RuleFn): bool {
    return match rfn {
        .Eq | .Ne | .Add | .Mul | .And | .Or | .Xor { true }
        _ { false }
    }
}

// True when terms `x` (under `vp1`) and `y` (under `vp2`) evaluate identically, bounded by `budget`.
RuleTermsEquiv(f: &RuleFile, x: u32, vp1: []u64, y: u32, vp2: []u64, budget: mut int): bool {
    if *budget <= 0 {
        return false
    }
    *budget -= 1
    tx := f.terms[int(x)]
    ty := f.terms[int(y)]
    if tx.kind != ty.kind {
        return false
    }
    return match tx.kind {
        .Lit { tx.value == ty.value }
        .Var { vp1[int(tx.ref)] == vp2[int(ty.ref)] }
        .Call {
            if tx.ref != ty.ref {
                return false
            }
            kx := f.Kids(x)
            ky := f.Kids(y)
            rfn := Cast[RuleFn](Trunc[u8](tx.ref))
            if kx.Len() == 1 {
                return RuleTermsEquiv(f, kx[0], vp1, ky[0], vp2, budget)
            }
            if RuleTermsEquiv(f, kx[0], vp1, ky[0], vp2, budget) && RuleTermsEquiv(f, kx[1], vp1, ky[1], vp2, budget) {
                return true
            }
            return RuleFnComm(rfn) && RuleTermsEquiv(f, kx[0], vp1, ky[1], vp2, budget) && RuleTermsEquiv(f, kx[1], vp1, ky[0], vp2, budget)
        }
        .Node {
            if tx.ref != ty.ref {
                return false
            }
            kx := f.Kids(x)
            ky := f.Kids(y)
            for j in 0..kx.Len() {
                if !RuleTermsEquiv(f, kx[j], vp1, ky[j], vp2, budget) {
                    return false
                }
            }
            return true
        }
    }
}

// True when rule `r`'s conditions and right side behave identically under `vp1` and `vp2`.
RuleVarsEquiv(f: &RuleFile, r: &Rule, vp1: []u64, vp2: []u64): bool {
    var all_eq := true
    for k in 0..vp1.Len() {
        if vp1[k] != vp2[k] {
            all_eq = false
            break
        }
    }
    if all_eq {
        return true
    }
    var budget := 256
    for c in f.Conds(r) {
        if !RuleTermsEquiv(f, c, vp1, c, vp2, mut budget) {
            return false
        }
    }
    return RuleTermsEquiv(f, r.rhs, vp1, r.rhs, vp2, mut budget)
}

// True when `steps` and `varpos` duplicate an earlier variant's tests and semantics.
RuleSeen(f: &RuleFile, r: &Rule, seen: []RuleStep, ends: []int, seen_vps: []u64, steps: []RuleStep, varpos: []u64): bool {
    var start := 0
    var vi := 0
    nv := int(r.nvars)
    for end in ends {
        if end - start == steps.Len() {
            var same := true
            for k in 0..steps.Len() {
                if !RuleStepSame(&seen[start + k], &steps[k]) {
                    same = false
                    break
                }
            }
            if same {
                vp := seen_vps[vi * nv..(vi + 1) * nv]
                if RuleVarsEquiv(f, r, vp, varpos) {
                    return true
                }
            }
        }
        vi += 1
        start = end
    }
    return false
}

// Appends a node for `step` under `parent` (-1: none).
RuleTree.Child(mut self, parent: int, step: RuleStep): OutOfMemory!int {
    id := self.nodes.Len()
    try self.nodes.Push(RuleTrieNode(step: step, child: -1, last: -1, next: -1))
    if parent >= 0 {
        if self.nodes[parent].last >= 0 {
            self.nodes[self.nodes[parent].last].next = id
        } else {
            self.nodes[parent].child = id
        }
        self.nodes[parent].last = id
    }
    return id
}

// Inserts `steps` into decl `root`'s tree, sharing the longest prefix of tests already there.
RuleTree.Insert(mut self, root: u32, steps: []RuleStep): OutOfMemory!void {
    var at := self.roots[int(root)]
    if at < 0 {
        at = try self.Child(-1, RuleStepOf(RuleStepKind.Walk, 0, 0, root, 0))
        self.roots[int(root)] = at
    }
    for s in steps {
        var c := self.nodes[at].child
        for c >= 0 && !RuleStepSame(&self.nodes[c].step, &s) {
            c = self.nodes[c].next
        }
        at = if c >= 0 { c } else { try self.Child(at, s) }
    }
}
