// Why: Enforces ECMA-262 static semantic early errors across body declarations, class private names, and module import/export records.
// What: `BodyEarlyChecker`, `Parser.AnalyzeBodies`, `Parser.CheckClassDuplicatePrivateNames`, `Parser.CheckCrossBodyEarlyErrors`, and `Parser.CheckModuleEarlyErrors`.
// How: Phase A walks each finished body's lexical/var/catch frames with Annex B relaxations; Phase B validates cross-body private names and module export uniqueness/bindings.

// A lexical declaration of a frame.
struct LexEntry {
    // A plain function declaration in a sloppy block: it may repeat (Annex B.3.2.4).
    sloppy_fn: bool
    // A catch parameter that is a single name: a `var` of that name is allowed (Annex B.3.4).
    simple_catch: bool
}

// A scope being walked (a block, a `for` head, a case block, a catch clause,
// the body's top level): its lexical names, and the order it opened in.
struct LexFrame {
    id: u32
    names: Map[u32, LexEntry]
}

// How a name a pattern binds is declared.
enum DeclMode {
    Var
    Lexical
    // A catch parameter that is a pattern.
    CatchParam
    // A catch parameter that is one name.
    SimpleCatchParam
}

// Body-analysis rules over one body's declarations (ECMA-262 14.2.1,
// 14.12.1, 14.15.1, 15.2.1, 16.2.1 and their Annex B relaxations), with hash
// lookups only, so a body with thousands of declarations stays linear.
struct BodyEarlyChecker {
    a: &Arena
    strict: bool
    is_module: bool
    frames: List[LexFrame]
    next_frame: u32
    // Per `var` name, the last-opened frame it was declared in. Frames open in
    // walk order and nest, so a `var` declared so far lies inside the open frame
    // `f` iff that number is at least `f.id`.
    var_frames: Map[u32, u32]
    params: Set[u32]
    diags: List[ParseDiagnostic]
}

BodyEarlyChecker.New(a: &Arena, strict: bool, is_module: bool): OutOfMemory!BodyEarlyChecker {
    var c := BodyEarlyChecker(
        a: a,
        strict: strict,
        is_module: is_module,
        frames: List[LexFrame].New(a),
        next_frame: 0,
        var_frames: Map[u32, u32].New(a),
        params: Set[u32].New(a),
        diags: List[ParseDiagnostic].New(a),
    )
    try c.PushFrame()
    return c
}

BodyEarlyChecker.PushFrame(mut self): OutOfMemory!void {
    try self.frames.Push(LexFrame(id: self.next_frame, names: Map[u32, LexEntry].New(self.a)))
    self.next_frame += 1
}

BodyEarlyChecker.PopFrame(mut self) {
    _ = self.frames.Pop()
}

BodyEarlyChecker.Report(mut self, phase: ErrorPhase, kind: ParseErrorKind, pos: u32): OutOfMemory!void {
    try self.diags.Push(ParseDiagnostic(phase: phase, kind: kind, pos: pos, len: 0))
}

// A lexical name of the innermost frame: no other lexical name, no `var`
// inside the frame and, at a function's top level, no parameter may share it.
BodyEarlyChecker.AddLexical(mut self, atom: u32, pos: u32, entry: LexEntry): OutOfMemory!void {
    if atom == NoAtom {
        return
    }
    top := self.frames.Len() - 1
    if top == 0 && self.params.Has(&atom) {
        try self.Report(ErrorPhase.Resolution, ParseErrorKind.DuplicateLexicalBinding, pos)
        return
    }
    frame := mut self.frames.ItemsMut()[top]
    if prev := frame.names.Get(&atom) {
        // Annex B.3.2.4: a sloppy block may declare the same plain function twice.
        if !(entry.sloppy_fn && prev.sloppy_fn) {
            try self.Report(ErrorPhase.BodyAnalysis, ParseErrorKind.DuplicateLexicalBinding, pos)
        }
        return
    }
    try frame.names.Set(atom, entry)
    if vf := self.var_frames.Get(&atom) {
        if *vf >= frame.id && !entry.simple_catch {
            try self.Report(ErrorPhase.BodyAnalysis, ParseErrorKind.VarLexicalConflict, pos)
        }
    }
}

// A `var` name: no lexical name of a frame it lies in may share it, except a
// catch parameter that is that one name (Annex B.3.4).
BodyEarlyChecker.AddVar(mut self, atom: u32, pos: u32): OutOfMemory!void {
    if atom == NoAtom {
        return
    }
    var d := self.frames.Len() - 1
    for d >= 0 {
        if e := self.frames.Items()[d].names.Get(&atom) {
            if !e.simple_catch {
                try self.Report(ErrorPhase.BodyAnalysis, ParseErrorKind.VarLexicalConflict, pos)
                return
            }
        }
        d -= 1
    }
    cur := self.frames.Items()[self.frames.Len() - 1].id
    try self.var_frames.Set(atom, cur)
}

// Declares every name the pattern `pat_idx` binds.
BodyEarlyChecker.DeclarePattern(mut self, b: &BodyBuilder, pat_idx: u32, mode: DeclMode): OutOfMemory!void {
    if pat_idx == 0 {
        return
    }
    n := b.nodes.Items()[int(pat_idx)]
    match n.kind {
        .BindingIdent {
            match mode {
                .Var { try self.AddVar(n.a, n.pos) }
                .Lexical | .CatchParam { try self.AddLexical(n.a, n.pos, LexEntry(sloppy_fn: false, simple_catch: false)) }
                .SimpleCatchParam { try self.AddLexical(n.a, n.pos, LexEntry(sloppy_fn: false, simple_catch: true)) }
            }
        }
        .AssignPattern | .RestElement { try self.DeclarePattern(b, n.a, mode) }
        .PropertyPattern { try self.DeclarePattern(b, n.b, mode) }
        .ArrayPattern | .ObjectPattern {
            start := int(n.a)
            for k in 0..int(n.b) {
                try self.DeclarePattern(b, b.extra.Items()[start + k], mode)
            }
        }
        _ {}
    }
}

// Declares the names of every declarator of a `var` or lexical declaration.
BodyEarlyChecker.DeclareList(mut self, b: &BodyBuilder, n: AstNode, mode: DeclMode): OutOfMemory!void {
    span_i := int(n.a)
    for k in 0..int(b.extra.Items()[span_i]) {
        it := b.nodes.Items()[int(b.extra.Items()[span_i + 1 + k])]
        try self.DeclarePattern(b, it.a, mode)
    }
}

// The statements of a list, in the innermost frame.
BodyEarlyChecker.WalkList(mut self, b: &BodyBuilder, span_i: int, in_block: bool): OutOfMemory!void {
    for k in 0..int(b.extra.Items()[span_i]) {
        try self.WalkStmt(b, b.extra.Items()[span_i + 1 + k], in_block)
    }
}

// A statement in a frame of its own.
BodyEarlyChecker.WalkInFrame(mut self, b: &BodyBuilder, stmt_idx: u32): OutOfMemory!void {
    try self.PushFrame()
    try self.WalkStmt(b, stmt_idx, true)
    self.PopFrame()
}

BodyEarlyChecker.WalkStmt(mut self, b: &BodyBuilder, stmt_idx: u32, in_block: bool): OutOfMemory!void {
    if stmt_idx == 0 {
        return
    }
    n := b.nodes.Items()[int(stmt_idx)]
    match n.kind {
        .Block {
            try self.PushFrame()
            try self.WalkList(b, int(n.a), true)
            self.PopFrame()
        }
        .VarDecl { try self.DeclareList(b, n, DeclMode.Var) }
        .LexicalDecl { try self.DeclareList(b, n, DeclMode.Lexical) }
        .ClassDecl | .SharedStructDecl { try self.AddLexical(b.extra.Items()[int(n.a)], n.pos, LexEntry(sloppy_fn: false, simple_catch: false)) }
        .FunctionDecl {
            if in_block || self.is_module {
                // In a block or a module's top level a function declaration is lexical (14.2.2, 16.2.1.2).
                sloppy_fn := !self.strict && !self.is_module && (n.flags & (NodeFlagAsync | NodeFlagGenerator)) == 0
                try self.AddLexical(n.b, n.pos, LexEntry(sloppy_fn: sloppy_fn, simple_catch: false))
            } else {
                // At a function's or script's top level it is var-scoped (TopLevelVarDeclaredNames).
                try self.AddVar(n.b, n.pos)
            }
        }
        // Annex B.3.3: a function declaration in an `if` arm is in a block of its own.
        .IfStmt {
            ex_i := int(n.b)
            try self.WalkInFrame(b, b.extra.Items()[ex_i])
            try self.WalkInFrame(b, b.extra.Items()[ex_i + 1])
        }
        .WhileStmt | .WithStmt { try self.WalkStmt(b, n.b, true) }
        .DoWhileStmt { try self.WalkStmt(b, n.a, true) }
        .LabelledStmt { try self.WalkStmt(b, n.b, in_block) }
        .ForStmt {
            ex_i := int(n.a)
            try self.PushFrame()
            try self.WalkStmt(b, b.extra.Items()[ex_i], true)
            try self.WalkStmt(b, b.extra.Items()[ex_i + 3], true)
            self.PopFrame()
        }
        .ForInStmt | .ForOfStmt {
            // The head is a declaration or an assignment target; only a declaration declares.
            ex_i := int(n.a)
            try self.PushFrame()
            try self.WalkStmt(b, b.extra.Items()[ex_i], true)
            try self.WalkStmt(b, b.extra.Items()[ex_i + 2], true)
            self.PopFrame()
        }
        .SwitchStmt {
            // One frame for the whole case block (14.12.1).
            span_i := int(n.b)
            try self.PushFrame()
            for k in 0..int(b.extra.Items()[span_i]) {
                cn := b.nodes.Items()[int(b.extra.Items()[span_i + 1 + k])]
                try self.WalkList(b, int(cn.b), true)
            }
            self.PopFrame()
        }
        .TryStmt { try self.WalkTry(b, n) }
        .ImportDecl { try self.DeclareImports(b, n) }
        .ExportDecl { try self.WalkStmt(b, b.extra.Items()[int(n.a)], in_block) }
        .ExportDefaultDecl {
            dk := b.nodes.Items()[int(n.a)].kind
            if dk == NodeKind.FunctionDecl || dk == NodeKind.ClassDecl {
                try self.WalkStmt(b, n.a, in_block)
            }
        }
        _ {}
    }
}

// 14.15.1: the catch parameter's names and the catch block's lexical names are
// one frame, so they may not repeat each other; the block's `var`s may repeat a
// one-name parameter (Annex B.3.4).
BodyEarlyChecker.WalkTry(mut self, b: &BodyBuilder, n: AstNode): OutOfMemory!void {
    try self.WalkStmt(b, n.a, true)
    ex_i := int(n.b)
    catch_n := b.extra.Items()[ex_i]
    if catch_n != 0 {
        cn := b.nodes.Items()[int(catch_n)]
        try self.PushFrame()
        if cn.a != 0 {
            simple := b.nodes.Items()[int(cn.a)].kind == NodeKind.BindingIdent
            try self.DeclarePattern(b, cn.a, if simple { DeclMode.SimpleCatchParam } else { DeclMode.CatchParam })
        }
        try self.WalkList(b, int(b.nodes.Items()[int(cn.b)].a), true)
        self.PopFrame()
    }
    try self.WalkStmt(b, b.extra.Items()[ex_i + 1], true)
}

// A module's import bindings are lexical names of its top level (16.2.1.1).
BodyEarlyChecker.DeclareImports(mut self, b: &BodyBuilder, n: AstNode): OutOfMemory!void {
    ex_i := int(n.a)
    plain := LexEntry(sloppy_fn: false, simple_catch: false)
    try self.AddLexical(b.extra.Items()[ex_i], n.pos, plain)
    try self.AddLexical(b.extra.Items()[ex_i + 1], n.pos, plain)
    for k in 0..int(b.extra.Items()[ex_i + 3]) {
        spn := b.nodes.Items()[int(b.extra.Items()[ex_i + 4 + k])]
        try self.AddLexical(spn.b, spn.pos, plain)
    }
}

// Phase A needs only one body's name tables at a time. Run it after
// finishing the root, once speculative bodies have been discarded. Keep
// diagnostics in the parse output and reuse the frames between bodies.
Parser.AnalyzeBodies(mut self): ParseResultError!void {
    if self.bodies.Len() == 1 {
        try AnalyzeBody(self.a, self.bodies.At(0), mut self.out.diags)
        return
    }
    var scratch := try self.a.Sub()
    defer scratch.Free()
    for i in 0..self.bodies.Len() {
        try AnalyzeBody(&scratch, self.bodies.At(i), mut self.out.diags)
        scratch.Reset()
    }
}

AnalyzeBody(a: &Arena, b: &BodyBuilder, diags: mut List[ParseDiagnostic]): ParseResultError!void {
    var chk := try BodyEarlyChecker.New(a, b.strict, b.is_module)
    if b.params_node != 0 {
        pn := b.nodes.Items()[int(b.params_node)]
        for k in 0..int(pn.b) {
            try CollectBoundNames(b.nodes.Items(), b.extra.Items(), b.extra.Items()[int(pn.a) + k], mut chk.params)
        }
    }
    try chk.WalkList(b, int(b.nodes.Items()[0].a), false)
    for d in chk.diags.Items() {
        try diags.Push(d)
    }
}

// Adds every name the pattern `pat_idx` binds to `out`.
CollectBoundNames(nodes: []AstNode, extra: []u32, pat_idx: u32, out: mut Set[u32]): OutOfMemory!void {
    if pat_idx == 0 {
        return
    }
    n := nodes[int(pat_idx)]
    match n.kind {
        .BindingIdent { _ = try out.Add(n.a) }
        .AssignPattern | .RestElement { try CollectBoundNames(nodes, extra, n.a, out) }
        .PropertyPattern { try CollectBoundNames(nodes, extra, n.b, out) }
        .ArrayPattern | .ObjectPattern {
            start := int(n.a)
            for k in 0..int(n.b) {
                try CollectBoundNames(nodes, extra, extra[start + k], out)
            }
        }
        _ {}
    }
}

// 15.7.1: a class body declares each private name once, except a getter and a
// setter of one name with the same placement.
Parser.CheckClassDuplicatePrivateNames(mut self, cls_id: u32): ParseResultError!void {
    n := self.class_decls.Items()[int(cls_id)].Len()
    for i in 0..n {
        di := self.class_decls.Items()[int(cls_id)].Items()[i]
        for j in 0..i {
            dj := self.class_decls.Items()[int(cls_id)].Items()[j]
            if di.name_atom != dj.name_atom {
                continue
            }
            is_gs_pair := di.is_static == dj.is_static &&
                ((di.is_getter && dj.is_setter) || (di.is_setter && dj.is_getter))
            if !is_gs_pair {
                try self.AddDiag(ErrorPhase.Resolution, ParseErrorKind.DuplicatePrivateName, di.pos, 0)
                break
            }
        }
    }
}

// Phase B cross-body early errors: every private
// name used in a class body is declared by an enclosing class (AllPrivateIdentifiersValid).
Parser.CheckCrossBodyEarlyErrors(mut self, outer: []EvalPrivateBinding): ParseResultError!void {
    for bi in 0..self.bodies.Len() {
        for ui in 0..self.bodies.At(bi).private_uses.Len() {
            u := self.bodies.At(bi).private_uses.Items()[ui]
            if !self.PrivateNameDeclared(u, outer) {
                try self.AddDiag(ErrorPhase.Resolution, ParseErrorKind.UndeclaredPrivateName, u.pos, 0)
            }
        }
    }
}

Parser.PrivateNameDeclared(&self, u: PrivateNameUse, outer: []EvalPrivateBinding): bool {
    var cid := u.class_idx
    for cid >= 0 {
        for d in self.class_decls.Items()[int(cid)].Items() {
            if d.name_atom == u.name_atom {
                return true
            }
        }
        cid = self.classes.Items()[int(cid)].parent_class_id
    }
    for binding in outer {
        if binding.atom == u.name_atom {
            return true
        }
    }
    return false
}

// Module record early errors (ECMA-262 16.2.1.1): no export name
// twice, and every local export names a declaration of the module's top level.
Parser.CheckModuleEarlyErrors(mut self): ParseResultError!void {
    root := self.bodies.At(0)
    nodes := root.nodes.Items()
    extra := root.extra.Items()
    var names := Set[u32].New(self.a)
    var declared := Set[u32].New(self.a)
    for imp in root.imports.Items() {
        _ = try declared.Add(imp.local_atom)
    }
    span_i := int(nodes[0].a)
    for k in 0..int(extra[span_i]) {
        try CollectTopLevelModuleDecls(nodes, extra, extra[span_i + 1 + k], mut declared)
    }
    var diags := List[ParseDiagnostic].New(self.a)
    for ex in root.exports.Items() {
        // A bare `export * from` names no export.
        if !ex.is_star && ex.export_atom != NoAtom && !try names.Add(ex.export_atom) {
            try diags.Push(ParseDiagnostic(phase: ErrorPhase.Module, kind: ParseErrorKind.DuplicateExport, pos: ex.pos, len: 0))
        }
        if !ex.has_from && !ex.is_default && ex.local_atom != NoAtom && !declared.Has(&ex.local_atom) {
            try diags.Push(ParseDiagnostic(phase: ErrorPhase.Module, kind: ParseErrorKind.UndefinedExport, pos: ex.pos, len: 0))
        }
    }
    for d in diags.Items() {
        try self.out.diags.Push(d)
    }
}

// The names a top-level module item declares (16.2.1.1's LexicallyDeclaredNames and VarDeclaredNames).
CollectTopLevelModuleDecls(nodes: []AstNode, extra: []u32, stmt_idx: u32, out: mut Set[u32]): OutOfMemory!void {
    if stmt_idx == 0 {
        return
    }
    n := nodes[int(stmt_idx)]
    match n.kind {
        .VarDecl | .LexicalDecl {
            span_i := int(n.a)
            for k in 0..int(extra[span_i]) {
                it := nodes[int(extra[span_i + 1 + k])]
                try CollectBoundNames(nodes, extra, it.a, out)
            }
        }
        .FunctionDecl { _ = try out.Add(n.b) }
        .ClassDecl | .SharedStructDecl { _ = try out.Add(extra[int(n.a)]) }
        .ExportDecl { try CollectTopLevelModuleDecls(nodes, extra, extra[int(n.a)], out) }
        .ExportDefaultDecl {
            dk := nodes[int(n.a)].kind
            if dk == NodeKind.FunctionDecl || dk == NodeKind.ClassDecl {
                try CollectTopLevelModuleDecls(nodes, extra, n.a, out)
            }
        }
        _ {}
    }
}
