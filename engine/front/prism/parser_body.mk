// Why: Manages per-body parser lifecycles, directive prologues, late strict-mode diagnostics, and function/method/field/static-block body entry points.
// What: `FunctionForm`, `FunctionKindOf`, `Parser.BeginBody`, `Parser.EndBody`, `Parser.ParseBodyStatements`, `Parser.ParseFunction`, `Parser.ParseMethodBody`, `Parser.ParseClassFieldInit`, and `Parser.ParseStaticBlock`.
// How: Creates an isolated `BodyBuilder` per body, tracks late strict-mode violations encountered before `"use strict"`, runs Phase A early-error analysis at the end of the root, and restores the parent body.

// How a `function` is used: the node it makes and whether its name is required.
enum FunctionForm {
    // FunctionDeclaration: a name is required.
    Decl
    // `export default function`: the name is optional, the node a declaration.
    DefaultDecl
    // FunctionExpression: the name is optional and bound in the function's own scope.
    Expr
}

FunctionKindOf(is_async: bool, is_gen: bool): FunctionKind {
    if is_async && is_gen {
        return FunctionKind.AsyncGenerator
    }
    if is_async {
        return FunctionKind.AsyncFunction
    }
    return if is_gen { FunctionKind.Generator } else { FunctionKind.Function }
}

// Begins a body of `kind` as a child of the current one and makes it current.
// It inherits strictness (or is strict when `strict`), the module flag and the class.
Parser.BeginBody(mut self, kind: FunctionKind, head_start: u32, strict: bool): OutOfMemory!u32 {
    new_id := Trunc[u32](self.bodies.Len())
    var nb := try ChildBodyBuilder(self.a, self.CurBody(), new_id, kind, head_start, strict)
    nb.saved_const_enums = self.const_enums.Len()
    nb.saved_jsx = self.MarkJsxDeferred()
    nb.saved_ts_annots = self.ts_annots.Len()
    nb.saved_ts_decls = self.ts_decls.Len()
    try self.OpenBody(nb)
    return new_id
}

// Makes the builder `nb`, the next body by id, the current body.
Parser.OpenBody(mut self, nb: BodyBuilder into self): OutOfMemory!void {
    try self.bodies.Push(nb)
    self.cur_body_idx = self.bodies.Len() - 1
}

// The builder of body `id`, a child of `p`: what it inherits from its parent,
// and what its kind allows. An arrow has no own `new.target`, `super` or
// `arguments`: they are its parent's.
ChildBodyBuilder(a: &Arena, p: &BodyBuilder, id: u32, kind: FunctionKind, head_start: u32, strict: bool): OutOfMemory!BodyBuilder from a {
    var nb := try BodyBuilder.New(a, id, Trunc[i32](p.body_id), kind, strict || p.strict, p.is_module, head_start, p.enclosing_class_idx)
    if kind.IsArrow() {
        nb.allow_return = true
        nb.allow_new_target = p.allow_new_target
        nb.allow_super_prop = p.allow_super_prop
        nb.allow_super_call = p.allow_super_call
        nb.forbids_arguments = p.forbids_arguments
    } else {
        nb.allow_return = kind != FunctionKind.ClassFieldInit && kind != FunctionKind.StaticBlock
        nb.allow_new_target = true
        nb.allow_super_prop = kind.HasHomeObject() || kind == FunctionKind.ClassFieldInit || kind == FunctionKind.StaticBlock
        nb.allow_super_call = kind == FunctionKind.DerivedConstructor
    }
    return nb
}

// Ends the current body at `end` with the statement span `stmt_span`: its root
// node, then the return to its parent or Phase A for the completed program.
Parser.EndBody(mut self, head_start: u32, stmt_span: u32, end: u32): ParseResultError!void {
    b := self.CurBodyMut()
    b.body_end_pos = end
    b.end_pos = end
    b.nodes.ItemsMut()[0] = AstNode(
        kind: NodeKind.Program,
        flags: if b.strict { NodeFlagStrict } else { 0 },
        pos: head_start,
        a: stmt_span,
        b: b.params_node,
    )
    parent := b.parent_body_id
    saved_ce := b.saved_const_enums
    try self.FlushLeftoverCoverErrors()
    // The root body has no parent and stays current after its end.
    if parent >= 0 {
        self.const_enums.Truncate(saved_ce)
        self.cur_body_idx = int(parent)
    } else {
        try self.AnalyzeBodies()
    }
}

// `{ FunctionBody }` of the current body, then its end. `close_goal` lexes the
// token after `}`: a regular expression may follow a declaration, not an expression.
Parser.ParseBlockBodyAndEnd(mut self, head_start: u32, has_prologue: bool, close_goal: LexGoal): ParseResultError!void {
    bopen := try self.Expect(TokenKind.LBrace, LexGoal.RegExp)
    self.CurBodyMut().body_start_pos = bopen.start
    span := try self.ParseBodyStatements(false, false, has_prologue)
    // The token after `}` is the parent's: it is lexed with the parent's
    // strictness, which this body's own directive does not change.
    parent := self.CurBody().parent_body_id
    if parent >= 0 {
        self.lex.SetStrict(self.bodies.At(int(parent)).strict)
    }
    bclose := try self.Expect(TokenKind.RBrace, close_goal)
    try self.EndBody(head_start, span, bclose.start + bclose.len)
}

// An expression body (a concise arrow body, a field initializer): the
// AssignmentExpression is the body's one `return`, then its end.
Parser.ParseExprBodyAndEnd(mut self, head_start: u32): ParseResultError!void {
    self.CurBodyMut().body_start_pos = self.cur.start
    expr := try self.ParseAssignmentExpr(true)
    b := self.CurBodyMut()
    ret := try b.AddNode(AstNode(kind: NodeKind.ReturnStmt, flags: 0, pos: b.nodes.Items()[int(expr)].pos, a: expr, b: 0))
    span := try b.PushExtra(1)
    _ = try b.PushExtra(ret)
    try self.EndBody(head_start, span, self.prev_tok.start + self.prev_tok.len)
}

// A body's statement list with its directive prologue (ECMA-262 11.2.1): a run
// of string-literal statements, a `"use strict"` among them making the body
// strict from its start (late strictness). Returns the extra span.
Parser.ParseBodyStatements(mut self, is_root: bool, allow_import_export: bool, has_prologue: bool): ParseResultError!u32 {
    mark := self.scratch.Len()
    var in_prologue := has_prologue
    var saw_octal := false
    var octal_pos: u32 = 0
    for self.cur.kind != TokenKind.Eof && (is_root || self.cur.kind != TokenKind.RBrace) {
        if !in_prologue || self.cur.kind != TokenKind.String {
            in_prologue = false
            try self.ScratchPush(try self.ParseStatementListItem(true, allow_import_export))
            continue
        }
        stok := self.cur
        if stok.HasLegacyOctalEscape() && !saw_octal {
            saw_octal = true
            octal_pos = stok.start
        }
        item := try self.ParseStatementListItem(true, allow_import_export)
        try self.ScratchPush(item)
        // Only a statement that is a lone string literal is a directive.
        node := self.CurBody().nodes.Items()[int(item)]
        if node.kind != NodeKind.ExprStmt || self.CurBody().nodes.Items()[int(node.a)].kind != NodeKind.LiteralStr {
            in_prologue = false
            continue
        }
        self.CurBodyMut().nodes.ItemsMut()[int(item)].flags = node.flags | NodeFlagDirective
        if TokIsUseStrict(self.src.bytes, stok) {
            try self.ActivateUseStrict(stok.start, saw_octal, octal_pos)
        }
    }
    if self.ts && self.CurBody().ts_param_props.Len() > 0 {
        try self.InjectTsParamProps(mark)
    }
    if is_root && self.tsx && self.opts.jsx.IsAutomatic() {
        var ssr_def_atom := NoAtom
        if self.CurBody().is_module {
            ssr_def_atom = try self.InjectJsxAutoImport(mark)
        }
        if self.jsx_ssr_templates.Len() > 0 {
            try self.InjectJsxSsrTemplates(mark, ssr_def_atom)
        }
    }
    return try self.ScratchToCountedExtra(mark)
}

// FunctionDeclaration, FunctionExpression and their generator and async forms
// (15.2, 15.5, 15.6, 15.8), with `self.cur` at `function`.
Parser.ParseFunction(mut self, is_async: bool, head_start: u32, form: FunctionForm): ParseResultError!u32 {
    _ = try self.Advance(LexGoal.Div) // 'function'
    is_gen := self.cur.kind == TokenKind.Star
    if is_gen {
        _ = try self.Advance(LexGoal.Div)
    }
    kind := FunctionKindOf(is_async, is_gen)
    // A declaration's name is bound in the enclosing scope and read with its
    // context (`function* yield() {}` is a sloppy declaration); an
    // expression's name is bound in, and read with, the function's own.
    var name_atom: u32 = NoAtom
    var name_tok := self.cur
    has_name := self.cur.kind != TokenKind.LParen && !(self.ts && self.cur.kind == TokenKind.Lt)
    if !has_name && form == FunctionForm.Decl {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
    }
    if has_name && form != FunctionForm.Expr {
        name_tok = try self.Advance(LexGoal.Div)
        name_atom = try self.CookContextIdentAtom(name_tok, true, false)
    }
    new_id := try self.BeginBody(kind, head_start, false)
    if has_name && form == FunctionForm.Expr {
        name_tok = try self.Advance(LexGoal.Div)
        name_atom = try self.CookContextIdentAtom(name_tok, true, true)
    } else if has_name {
        self.NoteLateStrictName(name_tok, name_atom)
    }
    self.CurBodyMut().name_atom = name_atom
    try self.ParseFormalParams(false, false, false)
    is_expr := form == FunctionForm.Expr
    // A TypeScript overload signature: erased.
    if !is_expr && try self.TsSignatureOnly(new_id) {
        return try self.TsErased(head_start)
    }
    try self.ParseBlockBodyAndEnd(head_start, true, if is_expr { LexGoal.Div } else { LexGoal.RegExp })
    var flags: u16 = 0
    if is_async { flags = flags | NodeFlagAsync }
    if is_gen { flags = flags | NodeFlagGenerator }
    return try self.CurBodyMut().AddNode(AstNode(
        kind: if is_expr { NodeKind.FunctionExpr } else { NodeKind.FunctionDecl },
        flags: flags,
        pos: head_start,
        a: new_id,
        b: name_atom,
    ))
}

// 15.2.1: a function whose own `"use strict"` makes it strict may not be named
// `eval`, `arguments` or a strict reserved word; recorded now, checked at the directive.
Parser.NoteLateStrictName(mut self, tok: Token, atom: u32) {
    if atom == self.eval_atom || atom == self.arguments_atom || IsStrictReservedWord(self.out.atoms.Name(atom)) {
        b := self.CurBodyMut()
        b.strict_fn_name_err = true
        b.strict_fn_name_err_pos = tok.start
    }
}

// A method, getter, setter or constructor body (15.4, 15.7), with `self.cur` at
// its `(`. Class code is strict. Returns the body id.
Parser.ParseMethodBody(
    mut self,
    head_start: u32,
    fkind: FunctionKind,
    name_atom: u32,
    is_getter: bool,
    is_setter: bool,
    is_class_method: bool,
): ParseResultError!u32 {
    new_id := try self.BeginBody(fkind, head_start, is_class_method)
    self.CurBodyMut().name_atom = name_atom
    try self.ParseFormalParams(is_getter, is_setter, true)
    // A TypeScript overload or abstract method signature: no body, TsNoBody.
    if is_class_method && try self.TsSignatureOnly(new_id) {
        return TsNoBody
    }
    try self.ParseBlockBodyAndEnd(head_start, true, LexGoal.Div)
    return new_id
}

// A class field's initializer (15.7.10): a body of its own, `self.cur` after the `=`.
Parser.ParseClassFieldInit(mut self, head_start: u32, name_atom: u32): ParseResultError!u32 {
    new_id := try self.BeginBody(FunctionKind.ClassFieldInit, head_start, true)
    self.CurBodyMut().name_atom = name_atom
    try self.ParseExprBodyAndEnd(head_start)
    return new_id
}

// `static { ... }` (15.7.11): a body of its own with no directive prologue.
Parser.ParseStaticBlock(mut self, head_start: u32): ParseResultError!u32 {
    new_id := try self.BeginBody(FunctionKind.StaticBlock, head_start, true)
    try self.ParseBlockBodyAndEnd(head_start, false, LexGoal.Div)
    return new_id
}
