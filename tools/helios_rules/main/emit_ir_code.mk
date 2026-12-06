// Why: Emits Mk source code for Helios IR rule decision trees against the e-graph matcher interface.
// What: `RuleOut`, `RuleOut.New`, `RuleOut.Line`, `RuleWriteHelper`, and `RuleWriteDispatch`.
// How: Renders one helper function per root op using nested `if`, `for`, and `match` statements, plus the top-level `RulesMatch` opcode dispatcher.

/// Lines of Mk text at an indentation level.
view struct RuleOut {
    a: &Arena
    t: Text
    level: int
}

RuleOut.New(a: &Arena): RuleOut from a {
    return RuleOut(a: a, t: Text.New(a), level: 0)
}

// Appends `s` as one line at the current level.
RuleOut.Line(mut self, s: str): OutOfMemory!void {
    for _ in 0..self.level {
        try self.t.Push("    ")
    }
    try self.t.Push(s)
    try self.t.Push("\n")
}

// Appends `s`, which opens a block, and indents.
RuleOut.Open(mut self, s: str): OutOfMemory!void {
    try self.Line(s)
    self.level += 1
}

// The text written, which lives in the arena.
RuleOut.Done(self): str from self {
    RuleOut(a, t, level) := self
    _ = a
    _ = level
    return t.Done()
}

// Ends a block.
RuleOut.Close(mut self): OutOfMemory!void {
    self.level -= 1
    try self.Line("}")
}

/// The Mk name of a rule type's representation.
RuleType.Rep(self): str {
    return match self {
        .I32 { "Int32" }
        .U32 { "Uint32" }
        .Bit { "Bit" }
        .Imm { "None" }
    }
}

// The state of writing one root op's helper.
view struct RuleGen {
    a: &Arena
    tree: &RuleTree
    out: RuleOut
    // Which of the helper's operand parameters the code reads.
    used: [3]bool
    temps: int
    // Whether a constant expression called `math`.
    math: bool
    // The tree nodes written already (a `Walk` written with its siblings at the same position).
    done: mut []bool
}

// ---- Names and expressions ----

// The variable of the pattern node at `p`: `n` for the root, else `m` and its operand path.
RuleGen.NodeName(mut self, p: u64): OutOfMemory!str from self.a {
    if RulePosLen(p) == 0 {
        return "n"
    }
    var t := Text.New(self.a)
    try t.Push("m")
    for k in 0..RulePosLen(p) {
        try t.Push(try self.a.Fmt("{d}", (d: RulePosDigit(p, k))))
    }
    return t.Done()
}

// The class at `p` (length at least 1): a helper parameter for a root operand, else the parent's operand.
RuleGen.Class(mut self, p: u64): OutOfMemory!str from self.a {
    last := RulePosDigit(p, RulePosLen(p) - 1)
    if RulePosLen(p) == 1 {
        self.used[last] = true
        return try self.a.Fmt("a{d}", (d: last))
    }
    parent := try self.NodeName(RulePosParent(p))
    return try self.a.Fmt("eg.Arg({m}, {d})", (m: parent, d: last))
}

// The immediate of the node at `p`, as a u32.
RuleGen.Imm(mut self, p: u64): OutOfMemory!str from self.a {
    return try self.a.Fmt("Trunc[u32](eg.Imm({m}))", (m: try self.NodeName(p)))
}

// The position of variable `v` of variant `vi`.
RuleGen.VarPos(&self, vi: u32, v: u32): u64 {
    return self.tree.varpos[int(self.tree.variants[int(vi)].varpos + v)]
}

// Constant expression `x` (a condition or a u32 value) of variant `vi`.
RuleGen.Const(mut self, vi: u32, x: u32): OutOfMemory!str from self.a {
    f := self.tree.file
    tm := f.terms[int(x)]
    a := self.a
    match tm.kind {
        .Lit { return try a.Fmt("u32({v})", (v: tm.value)) }
        .Var { return try self.Imm(self.VarPos(vi, tm.ref)) }
        _ {}
    }
    kids := f.Kids(x)
    p := try self.Const(vi, kids[0])
    q := if kids.Len() > 1 { try self.Const(vi, kids[1]) } else { "" }
    return match Cast[RuleFn](Trunc[u8](tm.ref)) {
        .IsPow2 { try a.Fmt("({p} != 0 && ({p} & ({p} -% 1)) == 0)", (p)) }
        .Eq { try a.Fmt("({p} == {q})", (p, q)) }
        .Ne { try a.Fmt("({p} != {q})", (p, q)) }
        .Add { try a.Fmt("({p} +% {q})", (p, q)) }
        .Sub { try a.Fmt("({p} -% {q})", (p, q)) }
        .Mul { try a.Fmt("({p} *% {q})", (p, q)) }
        .And { try a.Fmt("({p} & {q})", (p, q)) }
        .Or { try a.Fmt("({p} | {q})", (p, q)) }
        .Xor { try a.Fmt("({p} ^ {q})", (p, q)) }
        .Shl { try a.Fmt("({p} << ({q} & 31))", (p, q)) }
        .Not { try a.Fmt("(~{p})", (p)) }
        .Neg { try a.Fmt("(0 -% {p})", (p)) }
        .Log2 {
            self.math = true
            try a.Fmt("Cast[u32](math.TrailingZeros32({p}))", (p))
        }
    }
}

// Right side `x` of variant `vi`: writes a `Make` line per op, innermost first, and returns the id's expression.
RuleGen.Rhs(mut self, vi: u32, x: u32): OutOfMemory!str from self.a {
    f := self.tree.file
    tm := f.terms[int(x)]
    a := self.a
    if tm.kind == RuleTermKind.Var {
        return try self.Class(self.VarPos(vi, tm.ref))
    }
    d := f.DeclOf(x)
    var imm: str = "0"
    var args := Text.New(a)
    for j, k in f.Kids(x) {
        if d.params[j] == RuleType.Imm {
            imm = try a.Fmt("u64({c})", (c: try self.Const(vi, k)))
        } else {
            e := try self.Rhs(vi, k)
            try args.Push(if args.Len() == 0 { "" } else { ", " })
            try args.Push(e)
        }
    }
    list := if args.Len() == 0 { "EgraphNoArgs" } else { try a.Fmt("[{s}][..]", (s: args.Str())) }
    name := try a.Fmt("t{k}", (k: self.temps))
    self.temps += 1
    try self.out.Line(try a.Fmt("{t} := try eg.Make(helios_ir.Op.{o}, helios_ir.Rep.{r}, {i}, {l})", (t: name, o: f.Name(d.name), r: d.result.Rep(), i: imm, l: list)))
    return name
}

// ---- The tree ----

// Writes the children of tree node `at`.
RuleGen.Kids(mut self, at: int): OutOfMemory!void {
    var c := self.tree.nodes[at].child
    for c >= 0 {
        if !self.done[c] {
            try self.Step(c)
        }
        c = self.tree.nodes[c].next
    }
}

// Writes tree node `c` and its subtree.
RuleGen.Step(mut self, c: int): OutOfMemory!void {
    s := self.tree.nodes[c].step
    a := self.a
    self.done[c] = true
    match s.kind {
        .Walk { try self.Walk(c) }
        .ImmEq {
            try self.out.Open(try a.Fmt("if {i} == u32({v}) {{", (i: try self.Imm(s.pos), v: s.value)))
            try self.Kids(c)
            try self.out.Close()
        }
        .Same {
            try self.out.Open(try a.Fmt("if eg.Same({x}, {y}) {{", (x: try self.Class(s.pos), y: try self.Class(s.other))))
            try self.Kids(c)
            try self.out.Close()
        }
        .Cond {
            try self.out.Open(try a.Fmt("if {e} {{", (e: try self.Const(s.rule, s.term))))
            try self.Kids(c)
            try self.out.Close()
        }
        .Fire {
            try self.out.Line(try a.Fmt("// {r}", (r: self.tree.file.Name(self.tree.file.rules[int(self.tree.variants[int(s.rule)].rule)].name))))
            x := try self.Rhs(s.rule, s.term)
            try self.out.Open(try a.Fmt("if !try eg.Rewrite(n, {x}) {{", (x)))
            try self.out.Line("return false")
            try self.out.Close()
        }
    }
}

// Writes `Walk` node `c` with its later siblings that walk the same position: one loop over the class, one test of
// each e-node's op.
RuleGen.Walk(mut self, c: int): OutOfMemory!void {
    a := self.a
    f := self.tree.file
    pos := self.tree.nodes[c].step.pos
    m := try self.NodeName(pos)
    cls := try self.Class(pos)
    var group := List[int].New(a)
    try group.Push(c)
    var s := self.tree.nodes[c].next
    for s >= 0 {
        st := self.tree.nodes[s].step
        if st.kind == RuleStepKind.Walk && st.pos == pos && !self.done[s] {
            self.done[s] = true
            try group.Push(s)
        }
        s = self.tree.nodes[s].next
    }
    try self.out.Line(try a.Fmt("var {m} := eg.FirstNode({c})", (m, c: cls)))
    try self.out.Open(try a.Fmt("for {m} != EgraphNone {{", (m)))
    if group.Len() == 1 {
        try self.out.Open(try a.Fmt("if eg.Op({m}) == helios_ir.Op.{o} {{", (m, o: f.Name(f.decls[int(self.tree.nodes[c].step.op)].name))))
        try self.Kids(c)
        try self.out.Close()
    } else {
        try self.out.Open(try a.Fmt("match eg.Op({m}) {{", (m)))
        for g in group {
            try self.out.Open(try a.Fmt(".{o} {{", (o: f.Name(f.decls[int(self.tree.nodes[g].step.op)].name))))
            try self.Kids(g)
            try self.out.Close()
        }
        try self.out.Line("_ {}")
        try self.out.Close()
    }
    try self.out.Line(try a.Fmt("{m} = eg.NextNode({c}, {m})", (m, c: cls)))
    try self.out.Close()
}

/// Writes the helper of root decl `d` into `out`; returns whether it used `math`.
RuleWriteHelper(a: &Arena, tree: &RuleTree, d: u32, out: mut RuleOut): OutOfMemory!bool {
    f := tree.file
    decl := &f.decls[int(d)]
    var done := a.Slice[bool](tree.nodes.Len()) else { fail OutOfMemory }
    var g := RuleGen(a: a, tree: tree, out: RuleOut.New(a), used: [false; 3], temps: 0, math: false, done: done)
    g.out.level = 1
    try g.Kids(tree.roots[int(d)])
    nops := decl.Operands()
    var params := Text.New(a)
    for i in 0..nops {
        try params.Push(try a.Fmt(", a{i}: EgraphId", (i)))
    }
    try out.Line("")
    try out.Line(try a.Fmt("// The rules rooted at {o}.", (o: f.Name(decl.name))))
    try out.Open(try a.Fmt("RuleMatch{o}(eg: mut Egraph, n: EgraphId{p}): layout.CompileError!bool {{", (o: f.Name(decl.name), p: params.Str())))
    for i in 0..nops {
        if !g.used[i] {
            try out.Line(try a.Fmt("_ = a{i}", (i)))
        }
    }
    try out.t.Push(g.out.t.Str())
    try out.Line("return true")
    try out.Close()
    return g.math
}

/// Writes `RulesMatch`: one arm per root decl, calling its helper with the operands (the helper's tree holds both
/// orders of a commutative root).
RuleWriteDispatch(a: &Arena, tree: &RuleTree, out: mut RuleOut): OutOfMemory!void {
    f := tree.file
    try out.Line("")
    try out.Line("/// The generated matcher of the IR rules (12 6.4), an `EgraphMatcher`: called once on each new pure e-node.")
    try out.Open("export RulesMatch(eg: mut Egraph, n: EgraphId): layout.CompileError!void {")
    try out.Open("match eg.Op(n) {")
    for i, d in &f.decls {
        if tree.roots[i] < 0 {
            continue
        }
        name := f.Name(d.name)
        var args := Text.New(a)
        for k in 0..d.Operands() {
            try args.Push(try a.Fmt(", eg.Arg(n, {k})", (k)))
        }
        try out.Open(try a.Fmt(".{o} {{", (o: name)))
        try out.Line(try a.Fmt("_ = try RuleMatch{o}(eg, n{s})", (o: name, s: args.Str())))
        try out.Close()
    }
    try out.Line("_ {}")
    try out.Close()
    try out.Close()
}
