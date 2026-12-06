// Why: Recursive-descent parser and type checker for Helios IR rewrite rule files.
// What: `RuleMaxDepth`, `RuleMaxConds`, `RuleParser`, and `RuleParse`.
// How: Validates op declarations, operand/immediate types, variable bindings, constant conditions, and bounded term nesting up to `RuleMaxDepth` without panicking.

// The deepest term nesting accepted.
const RuleMaxDepth: int = 64

// The parser's state: the tokens, the file being built, and the first of the current rule's variables.
view struct RuleParser {
    toks: List[RuleTok]
    i: int
    file: RuleFile
    vars: int
}

/// Parses and type-checks the rule file `src`, in `a`.
RuleParse(a: &Arena, src: str into a): RuleFailure!RuleFile from a {
    toks := try RuleLex(a, src)
    var p := RuleParser(
        toks: toks,
        i: 0,
        file: RuleFile(
            src: src,
            decls: List[RuleDecl].New(a),
            rules: List[Rule].New(a),
            terms: List[RuleTerm].New(a),
            kids: List[u32].New(a),
            vars: List[RuleVar].New(a),
        ),
        vars: 0,
    )
    for p.i < p.toks.Len() {
        try p.Expect(RuleTokKind.Open)
        head := try p.Take(RuleTokKind.Sym)
        if p.Is(head, "decl") {
            try p.Decl(a, head.line)
        } else if p.Is(head, "rule") {
            try p.Rule(head.line)
        } else {
            fail RuleError(line: head.line, code: RuleErrorCode.UnknownForm)
        }
    }
    RuleParser(toks: rest, i, file, vars) := p
    _ = rest
    _ = i
    _ = vars
    return file
}

// True when token `t`'s text is `s`.
RuleParser.Is(&self, t: RuleTok, s: str): bool {
    return self.file.Name(t.text) == s
}

// The line of the next token, or of the last one at the end.
RuleParser.Line(&self): u32 {
    if self.i < self.toks.Len() {
        return self.toks[self.i].line
    }
    return if self.toks.Len() > 0 { self.toks[self.toks.Len() - 1].line } else { 0 }
}

// A refusal at the next token.
RuleParser.Err(&self, code: RuleErrorCode): RuleError {
    return RuleError(line: self.Line(), code: code)
}

// True when the next token is of `kind`.
RuleParser.At(&self, kind: RuleTokKind): bool {
    return self.i < self.toks.Len() && self.toks[self.i].kind == kind
}

// Takes the next token, which must be of `kind`.
RuleParser.Take(mut self, kind: RuleTokKind): RuleError!RuleTok {
    if !self.At(kind) {
        fail self.Err(RuleErrorCode.Syntax)
    }
    self.i += 1
    return self.toks[self.i - 1]
}

RuleParser.Expect(mut self, kind: RuleTokKind): RuleError!void {
    _ = try self.Take(kind)
}

// Takes `)` after a term's last parameter, or refuses the arity.
RuleParser.Closes(mut self): RuleError!void {
    if !self.At(RuleTokKind.Close) {
        fail self.Err(RuleErrorCode.Arity)
    }
    self.i += 1
}

// The decl whose name is token `t`'s text, if any.
RuleParser.DeclNamed(&self, t: RuleTok): ?u32 {
    s := self.file.Name(t.text)
    for i, d in &self.file.decls {
        if self.file.Name(d.name) == s {
            return some(Trunc[u32](i))
        }
    }
    return none
}

// The current rule's variable named by token `t`, if any, as its index in the rule.
RuleParser.VarNamed(&self, t: RuleTok): ?u32 {
    s := self.file.Name(t.text)
    for k in self.vars..self.file.vars.Len() {
        if self.file.Name(self.file.vars[k].name) == s {
            return some(Trunc[u32](k - self.vars))
        }
    }
    return none
}

// The type of the current rule's variable `v`.
RuleParser.VarType(&self, v: u32): RuleType {
    return self.file.vars[self.vars + int(v)].ty
}

// True when token `t` names a constant function or `if`, which no decl or variable may be named.
RuleParser.Reserved(&self, t: RuleTok): bool {
    s := self.file.Name(t.text)
    return !RuleFnFromName(s).IsNone() || s == "if"
}

// Appends a term with `count` kid slots reserved, to be filled with `SetKid`.
RuleParser.Term(mut self, kind: RuleTermKind, ref: u32, value: u64, count: int, line: u32): OutOfMemory!u32 {
    first := Trunc[u32](self.file.kids.Len())
    for _ in 0..count {
        try self.file.kids.Push(0)
    }
    t := Trunc[u32](self.file.terms.Len())
    try self.file.terms.Push(RuleTerm(kind: kind, ref: ref, value: value, first: first, count: Trunc[u32](count), line: line))
    return t
}

RuleParser.SetKid(mut self, t: u32, j: int, kid: u32) {
    first := self.file.terms[int(t)].first
    self.file.kids[int(first) + j] = kid
}

// Parameter `j` of decl `d`.
RuleParser.Param(&self, d: u32, j: int): RuleType {
    return self.file.decls[int(d)].params[j]
}

// ---- decl ----

// True when `s` is a valid Mk identifier (letters, digits, `_`, starting with letter or `_`).
RuleIsIdent(s: str): bool {
    if s.Len() == 0 || !RuleSymStart(s.Byte(0)) {
        return false
    }
    for k in 1..s.Len() {
        b := s.Byte(k)
        if !((b >= 0x30 && b < 0x3A) || (b >= 0x41 && b < 0x5B) || (b >= 0x61 && b < 0x7B) || b == 0x5F) {
            return false
        }
    }
    return true
}

// `(decl Name (T ...) R [comm])`, after `decl`.
RuleParser.Decl(mut self, a: &Arena into self, line: u32): RuleFailure!void {
    name := try self.Take(RuleTokKind.Sym)
    if !RuleIsIdent(self.file.Name(name.text)) {
        fail RuleError(line: line, code: RuleErrorCode.BadDecl)
    }
    if !self.DeclNamed(name).IsNone() || self.Reserved(name) {
        fail RuleError(line: line, code: RuleErrorCode.DuplicateDecl)
    }
    try self.Expect(RuleTokKind.Open)
    var params := List[RuleType].New(a)
    for self.At(RuleTokKind.Sym) {
        t := try self.Take(RuleTokKind.Sym)
        try params.Push(RuleTypeFromName(self.file.Name(t.text)) else { fail RuleError(line: t.line, code: RuleErrorCode.BadType) })
    }
    try self.Expect(RuleTokKind.Close)
    rt := try self.Take(RuleTokKind.Sym)
    result := RuleTypeFromName(self.file.Name(rt.text)) else { fail RuleError(line: rt.line, code: RuleErrorCode.BadType) }
    var comm := false
    if self.At(RuleTokKind.Sym) {
        c := try self.Take(RuleTokKind.Sym)
        if !self.Is(c, "comm") {
            fail RuleError(line: c.line, code: RuleErrorCode.BadDecl)
        }
        comm = true
    }
    try self.Expect(RuleTokKind.Close)
    d := RuleDecl(name: name.text, params: params.Done()[..], result: result, comm: comm, line: line)
    if !RuleDeclValid(&d) {
        fail RuleError(line: line, code: RuleErrorCode.BadDecl)
    }
    try self.file.decls.Push(d)
}

// A value result, one immediate at most, and `comm` only on two operands of one type with no immediate.
RuleDeclValid(d: &RuleDecl): bool {
    if d.result == RuleType.Imm {
        return false
    }
    var imms := 0
    for p in d.params {
        if p == RuleType.Imm {
            imms += 1
        }
    }
    if imms > 1 {
        return false
    }
    return !d.comm || (d.params.Len() == 2 && imms == 0 && d.params[0] == d.params[1])
}

// ---- rule ----

// The most conditions a rule may have.
const RuleMaxConds: int = 8

// `(rule name [prio] lhs (if cond)* rhs)`, after `rule`.
RuleParser.Rule(mut self, line: u32): RuleFailure!void {
    name := try self.Take(RuleTokKind.Sym)
    for r in &self.file.rules {
        if self.file.Name(r.name) == self.file.Name(name.text) {
            fail RuleError(line: line, code: RuleErrorCode.DuplicateRule)
        }
    }
    var prio: i64 = 0
    if self.At(RuleTokKind.Num) {
        v := (try self.Take(RuleTokKind.Num)).value
        if v > 1_000_000 {
            fail RuleError(line: line, code: RuleErrorCode.Syntax)
        }
        prio = Cast[i64](v)
    }
    self.vars = self.file.vars.Len()
    if !self.At(RuleTokKind.Open) {
        fail self.Err(RuleErrorCode.BadPattern)
    }
    lhs := try self.Pattern(RuleType.I32, true, 0)
    root := self.file.DeclOf(lhs).result
    // The conditions, each `(if <condition>)`; their term ids go in `kids` after the rule's last term.
    var cond_terms: [RuleMaxConds]u32 = [0; RuleMaxConds]
    var nconds := 0
    for self.AtIf() {
        if nconds == RuleMaxConds {
            fail self.Err(RuleErrorCode.Syntax)
        }
        self.i += 2
        cond_terms[nconds] = try self.Const(true, 0)
        nconds += 1
        try self.Expect(RuleTokKind.Close)
    }
    rhs := try self.Rhs(root, 0)
    try self.Expect(RuleTokKind.Close)
    first := Trunc[u32](self.file.kids.Len())
    for k in 0..nconds {
        try self.file.kids.Push(cond_terms[k])
    }
    try self.file.rules.Push(
        Rule(
            name: name.text,
            prio: prio,
            lhs: lhs,
            conds: first,
            nconds: Trunc[u32](nconds),
            rhs: rhs,
            vars: Trunc[u32](self.vars),
            nvars: Trunc[u32](self.file.vars.Len() - self.vars),
            line: line,
        ),
    )
}

// True at `(if`.
RuleParser.AtIf(&self): bool {
    if !self.At(RuleTokKind.Open) || self.i + 1 >= self.toks.Len() {
        return false
    }
    t := self.toks[self.i + 1]
    return t.kind == RuleTokKind.Sym && self.Is(t, "if")
}

// A left-side pattern of type `want` (any value type when `root`, which must be an op).
RuleParser.Pattern(mut self, want: RuleType, root: bool, depth: int): RuleFailure!u32 {
    if depth > RuleMaxDepth {
        fail self.Err(RuleErrorCode.TooDeep)
    }
    line := self.Line()
    if self.At(RuleTokKind.Num) {
        v := (try self.Take(RuleTokKind.Num)).value
        if want != RuleType.Imm || v > 0xFFFF_FFFF {
            fail RuleError(line: line, code: RuleErrorCode.BadPattern)
        }
        return try self.Term(RuleTermKind.Lit, 0, v, 0, line)
    }
    if self.At(RuleTokKind.Sym) {
        s := try self.Take(RuleTokKind.Sym)
        if root || !self.DeclNamed(s).IsNone() || self.Reserved(s) {
            fail RuleError(line: line, code: RuleErrorCode.BadPattern)
        }
        return try self.PatternVar(s, want, line)
    }
    try self.Expect(RuleTokKind.Open)
    ds := try self.Take(RuleTokKind.Sym)
    di := self.DeclNamed(ds) else { fail RuleError(line: line, code: RuleErrorCode.BadPattern) }
    if want == RuleType.Imm || (!root && self.file.decls[int(di)].result != want) {
        fail RuleError(line: line, code: RuleErrorCode.TypeMismatch)
    }
    np := self.file.decls[int(di)].params.Len()
    t := try self.Term(RuleTermKind.Node, di, 0, np, line)
    for j in 0..np {
        if self.At(RuleTokKind.Close) {
            fail self.Err(RuleErrorCode.Arity)
        }
        k := try self.Pattern(self.Param(di, j), false, depth + 1)
        self.SetKid(t, j, k)
    }
    try self.Closes()
    return t
}

// A variable of a pattern at a parameter of type `want`: a new one, or a value variable named again.
RuleParser.PatternVar(mut self, s: RuleTok, want: RuleType, line: u32): RuleFailure!u32 {
    if v := self.VarNamed(s) {
        vt := self.VarType(v)
        if vt == RuleType.Imm && want == RuleType.Imm {
            fail RuleError(line: line, code: RuleErrorCode.RepeatedConstant)
        }
        if vt != want {
            fail RuleError(line: line, code: RuleErrorCode.TypeMismatch)
        }
        return try self.Term(RuleTermKind.Var, v, 0, 0, line)
    }
    v := Trunc[u32](self.file.vars.Len() - self.vars)
    try self.file.vars.Push(RuleVar(name: s.text, ty: want))
    return try self.Term(RuleTermKind.Var, v, 0, 0, line)
}

// A constant expression: a condition when `cond`, else a u32 value.
RuleParser.Const(mut self, cond: bool, depth: int): RuleFailure!u32 {
    if depth > RuleMaxDepth {
        fail self.Err(RuleErrorCode.TooDeep)
    }
    line := self.Line()
    if !cond && self.At(RuleTokKind.Num) {
        v := (try self.Take(RuleTokKind.Num)).value
        if v > 0xFFFF_FFFF {
            fail RuleError(line: line, code: RuleErrorCode.Syntax)
        }
        return try self.Term(RuleTermKind.Lit, 0, v, 0, line)
    }
    if !cond && self.At(RuleTokKind.Sym) {
        s := try self.Take(RuleTokKind.Sym)
        v := self.VarNamed(s) else { fail RuleError(line: line, code: RuleErrorCode.UnknownName) }
        if self.VarType(v) != RuleType.Imm {
            fail RuleError(line: line, code: RuleErrorCode.TypeMismatch)
        }
        return try self.Term(RuleTermKind.Var, v, 0, 0, line)
    }
    if self.At(RuleTokKind.Sym) {
        // A variable where a condition goes.
        fail self.Err(RuleErrorCode.TypeMismatch)
    }
    try self.Expect(RuleTokKind.Open)
    fs := try self.Take(RuleTokKind.Sym)
    f := RuleFnFromName(self.file.Name(fs.text)) else { fail RuleError(line: line, code: RuleErrorCode.UnknownName) }
    if f.IsCondition() != cond {
        fail RuleError(line: line, code: RuleErrorCode.TypeMismatch)
    }
    t := try self.Term(RuleTermKind.Call, u32(u8(f)), 0, f.Arity(), line)
    for j in 0..f.Arity() {
        if self.At(RuleTokKind.Close) {
            fail self.Err(RuleErrorCode.Arity)
        }
        k := try self.Const(false, depth + 1)
        self.SetKid(t, j, k)
    }
    try self.Closes()
    return t
}

// A right side of value type `want`: a variable of the left side, or an op over right sides and constants.
RuleParser.Rhs(mut self, want: RuleType, depth: int): RuleFailure!u32 {
    if depth > RuleMaxDepth {
        fail self.Err(RuleErrorCode.TooDeep)
    }
    line := self.Line()
    if self.At(RuleTokKind.Sym) {
        s := try self.Take(RuleTokKind.Sym)
        v := self.VarNamed(s) else { fail RuleError(line: line, code: RuleErrorCode.UnknownName) }
        if self.VarType(v) != want {
            fail RuleError(line: line, code: RuleErrorCode.TypeMismatch)
        }
        return try self.Term(RuleTermKind.Var, v, 0, 0, line)
    }
    if !self.At(RuleTokKind.Open) {
        fail self.Err(RuleErrorCode.BadPattern)
    }
    self.i += 1
    ds := try self.Take(RuleTokKind.Sym)
    di := self.DeclNamed(ds) else { fail RuleError(line: line, code: RuleErrorCode.UnknownName) }
    if self.file.decls[int(di)].result != want {
        fail RuleError(line: line, code: RuleErrorCode.TypeMismatch)
    }
    np := self.file.decls[int(di)].params.Len()
    t := try self.Term(RuleTermKind.Node, di, 0, np, line)
    for j in 0..np {
        if self.At(RuleTokKind.Close) {
            fail self.Err(RuleErrorCode.Arity)
        }
        p := self.Param(di, j)
        k := if p == RuleType.Imm { try self.Const(false, depth + 1) } else { try self.Rhs(p, depth + 1) }
        self.SetKid(t, j, k)
    }
    try self.Closes()
    return t
}
