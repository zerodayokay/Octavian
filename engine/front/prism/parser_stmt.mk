// Why: Parses ECMAScript statements, statement-list items, directive prologues, labelled statements, blocks, and variable/lexical declarations.
// What: `Parser.ActivateUseStrict`, `Parser.ParseStatementListItem`, `Parser.ParseStatement`, `Parser.ParseLabelledStmt`, `Parser.ParseBlockStmt`, `Parser.ParseVarStmt`, and `Parser.ParseLexicalDecl`.
// How: Handles ASI and lookahead disambiguation for `let`, `using`, `await using`, `async function`, `shared struct`, and label chains while checking late `"use strict"` constraints.

// Activates `"use strict"` on the current body and checks the facts recorded
// before the directive (late strictness).
Parser.ActivateUseStrict(mut self, dir_pos: u32, saw_octal: bool, octal_pos: u32): ParseResultError!void {
    b := self.CurBodyMut()
    b.has_use_strict = true
    // 15.2.1: FunctionBodyContainsUseStrict with non-simple parameters, whatever the strictness around.
    if b.strict {
        if !b.has_simple_params {
            try self.AddDiag(ErrorPhase.Resolution, ParseErrorKind.UseStrictNonSimpleParams, dir_pos, 12)
        }
        return
    }
    b.strict = true
    has_dup := b.has_dup_params
    dup_pos := b.dup_param_pos
    non_simple := !b.has_simple_params
    has_param_err := b.has_strict_param_err
    param_err_pos := b.strict_param_err_pos
    has_name_err := b.strict_fn_name_err
    name_err_pos := b.strict_fn_name_err_pos
    self.lex.SetStrict(true)
    // Legacy octal lexed before the directive took effect, in an earlier directive
    // or in the token already read after it (12.9.3.1, 12.9.4.1): a syntax error,
    // which stops the parse as a strict lexer would.
    if saw_octal {
        fail ParseError(kind: ParseErrorKind.StrictOctalInDirective, pos: octal_pos, phase: ErrorPhase.Syntax)
    }
    c := self.cur
    if (c.kind == TokenKind.Number && c.HasLegacyOctalLiteral()) || (c.kind == TokenKind.String && c.HasLegacyOctalEscape()) {
        fail ParseError(kind: ParseErrorKind.StrictOctalInDirective, pos: c.start, phase: ErrorPhase.Syntax)
    }
    // 15.2.1: duplicate parameters of a function its own directive makes strict.
    if has_dup {
        try self.AddDiag(ErrorPhase.Resolution, ParseErrorKind.DuplicateParameter, dup_pos, 0)
    }
    if non_simple {
        try self.AddDiag(ErrorPhase.Resolution, ParseErrorKind.UseStrictNonSimpleParams, dir_pos, 12)
    }
    if has_param_err {
        try self.AddDiag(ErrorPhase.Resolution, ParseErrorKind.StrictEvalOrArguments, param_err_pos, 0)
    }
    if has_name_err {
        try self.AddDiag(ErrorPhase.Resolution, ParseErrorKind.StrictEvalOrArguments, name_err_pos, 0)
    }
}

// Parses a `StatementListItem` or `ModuleItem`.
Parser.ParseStatementListItem(mut self, is_top_level: bool, allow_import_export: bool): ParseResultError!u32 {
    try self.CheckStack(self.cur.start)
    self.depth += 1
    defer { self.depth -= 1 }

    if self.ts && self.cur.kind == TokenKind.At {
        try self.TsSkipDecorators()
    }
    tok := self.cur
    match tok.kind {
        .KwImport {
            // `import(...)` and `import.meta` are expressions.
            nk := self.PeekToken().kind
            if nk != TokenKind.LParen && nk != TokenKind.Dot {
                if self.ts && self.TsLookaheadIsImportEquals() {
                    _ = try self.Advance(LexGoal.Div)
                    return try self.ParseTsImportEquals(tok.start, false)
                }
                try self.CheckModuleItemAllowed(tok, is_top_level, allow_import_export)
                return try self.ParseImportDecl()
            }
        }
        .KwExport {
            if self.ts && self.PeekToken().kind == TokenKind.Eq {
                _ = try self.Advance(LexGoal.Div)
                return try self.ParseTsExportEquals(tok.start)
            }
            try self.CheckModuleItemAllowed(tok, is_top_level, allow_import_export)
            return try self.ParseExportDecl()
        }
        .KwFunction { return try self.ParseFunction(false, tok.start, FunctionForm.Decl) }
        .KwClass { return try self.ParseClassDecl() }
        .KwConst {
            if self.ts && self.PeekToken().kind == TokenKind.KwEnum {
                _ = try self.Advance(LexGoal.Div)
                return try self.ParseTsEnumDecl(tok.start, true, false, NoAtom)
            }
            return try self.ParseLexicalDecl(NodeFlagConst, true)
        }
        .KwEnum {
            if self.ts {
                return try self.ParseTsEnumDecl(tok.start, false, true, NoAtom)
            }
        }
        .KwAwait {
            if self.AwaitIsExpr() && self.LookaheadIsAwaitUsingDecl() {
                try self.CheckUsingAllowed(tok, is_top_level)
                _ = try self.Advance(LexGoal.Div) // 'await'
                return try self.ParseLexicalDecl(NodeFlagUsing | NodeFlagAsync, true)
            }
        }
        .Ident {
            if self.ts {
                if d := try self.TsTryDeclaration(tok) {
                    return d
                }
            }
            if self.IsContextual(tok, "shared") && self.LookaheadIsSharedStruct() {
                return try self.ParseSharedStructDecl()
            }
            if self.IsContextual(tok, "async") && self.LookaheadIsAsyncFunction() {
                _ = try self.Advance(LexGoal.Div) // 'async'
                return try self.ParseFunction(true, tok.start, FunctionForm.Decl)
            }
            if self.IsContextual(tok, "let") && self.LetStartsDecl(false) {
                return try self.ParseLexicalDecl(0, true)
            }
            if self.IsContextual(tok, "using") && self.LookaheadIsUsingDecl() {
                try self.CheckUsingAllowed(tok, is_top_level)
                return try self.ParseLexicalDecl(NodeFlagUsing, true)
            }
        }
        _ {}
    }
    return try self.ParseStatement(false)
}

Parser.CheckModuleItemAllowed(&self, tok: Token, is_top_level: bool, allow_import_export: bool): ParseError!void {
    if !allow_import_export || !is_top_level {
        fail ParseError(kind: ParseErrorKind.ModuleDeclInScript, pos: tok.start, phase: ErrorPhase.Syntax)
    }
}

// Explicit resource management: no `using` at a script's top level.
Parser.CheckUsingAllowed(&self, tok: Token, is_top_level: bool): ParseError!void {
    if is_top_level && (self.CurBody().kind == FunctionKind.Script || self.CurBody().kind == FunctionKind.Eval) {
        fail ParseError(kind: ParseErrorKind.InvalidUsingDeclaration, pos: tok.start, phase: ErrorPhase.Syntax)
    }
}

// `let` at `self.cur` begins a LexicalDeclaration: a binding follows it
// (`[`, `{`, a name). Where only a Statement may stand (`same_line`), a
// declaration is an error, and `let` with a line break before a name or `{` is
// the identifier `let` (ASI): only `let [` is excluded there (14.5).
Parser.LetStartsDecl(mut self, same_line: bool): bool {
    next := self.PeekToken()
    if next.kind == TokenKind.LBracket {
        return true
    }
    if same_line && next.HasNewlineBefore() {
        return false
    }
    return match next.kind {
        .LBrace | .Ident | .KwYield | .KwAwait { true }
        _ { false }
    }
}

// Lookahead for `using [no LineTerminator here] BindingIdentifier` (`explicit-resource-management`).
Parser.LookaheadIsUsingDecl(mut self): bool {
    next := self.PeekToken()
    return !next.HasNewlineBefore() && self.IsIdentTokenAllowed(next)
}

// `async [no LineTerminator here] function`.
Parser.LookaheadIsAsyncFunction(mut self): bool {
    next := self.PeekToken()
    return !next.HasNewlineBefore() && next.kind == TokenKind.KwFunction
}

// `shared [no LineTerminator here] struct`.
Parser.LookaheadIsSharedStruct(mut self): bool {
    next := self.PeekToken()
    return !next.HasNewlineBefore() && self.IsContextual(next, "struct")
}

// Lookahead for `await [no LineTerminator here] using [no LineTerminator here] BindingIdentifier`.
Parser.LookaheadIsAwaitUsingDecl(mut self): bool {
    m := self.Mark()
    _ = self.Advance(LexGoal.Div) else {
        self.Rewind(m)
        return false
    }
    var res := false
    if !self.cur.HasNewlineBefore() && self.IsContextual(self.cur, "using") {
        next := self.PeekToken()
        res = !next.HasNewlineBefore() && self.IsIdentTokenAllowed(next)
    }
    self.Rewind(m)
    return res
}

// Parses a `Statement` (14). `allow_sloppy_fn` is true for `IfStatement` arms (Annex B.3.3).
Parser.ParseStatement(mut self, allow_sloppy_fn: bool): ParseResultError!u32 {
    try self.CheckStack(self.cur.start)
    self.depth += 1
    defer { self.depth -= 1 }
    // The labels directly before this statement (`a: b: while`) label it too.
    chain := self.label_chain
    self.label_chain = 0

    tok := self.cur
    match tok.kind {
        .LBrace { return try self.ParseBlockStmt() }
        .Semicolon {
            _ = try self.Advance(LexGoal.RegExp)
            return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.EmptyStmt, flags: 0, pos: tok.start, a: 0, b: 0))
        }
        .KwVar { return try self.ParseVarStmt(true) }
        .KwIf { return try self.ParseIfStmt() }
        .KwWhile {
            self.MarkLoopLabels(chain)
            return try self.ParseWhileStmt()
        }
        .KwDo {
            self.MarkLoopLabels(chain)
            return try self.ParseDoWhileStmt()
        }
        .KwFor {
            self.MarkLoopLabels(chain)
            return try self.ParseForStmt()
        }
        .KwSwitch { return try self.ParseSwitchStmt() }
        .KwBreak { return try self.ParseBreakOrContinue(true) }
        .KwContinue { return try self.ParseBreakOrContinue(false) }
        .KwReturn { return try self.ParseReturnStmt() }
        .KwThrow { return try self.ParseThrowStmt() }
        .KwTry { return try self.ParseTryStmt() }
        .KwWith { return try self.ParseWithStmt() }
        .KwDebugger {
            _ = try self.Advance(LexGoal.RegExp)
            try self.ConsumeSemicolon(LexGoal.RegExp)
            return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.DebuggerStmt, flags: 0, pos: tok.start, a: 0, b: 0))
        }
        .KwFunction {
            // Annex B.3.3: a plain function declaration as a sloppy `if` arm.
            if allow_sloppy_fn && !self.CurBody().strict && self.PeekToken().kind != TokenKind.Star {
                return try self.ParseFunction(false, tok.start, FunctionForm.Decl)
            }
            fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: tok.start, phase: ErrorPhase.Syntax)
        }
        .KwClass | .KwConst {
            fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: tok.start, phase: ErrorPhase.Syntax)
        }
        _ {}
    }
    return try self.ParseExprOrLabelledStmt(tok, chain)
}

// `LabelIdentifier : LabelledItem`, or an ExpressionStatement, whose lookahead
// excludes `let [`, a `let` declaration and `async function` (14.5).
Parser.ParseExprOrLabelledStmt(mut self, tok: Token, chain: u32): ParseResultError!u32 {
    if self.IsIdentTokenAllowed(tok) {
        // Only `:` after the name makes a label. The byte after the name tells
        // so without lexing ahead, unless a comment, a line break or a
        // non-ASCII byte comes first (avoids lexer rewind for plain JavaScript).
        nb := self.ByteAfterCur()
        if (nb == 0x3A || nb == 0) && self.PeekToken().kind == TokenKind.Colon { // ':'
            return try self.ParseLabelledStmt(chain)
        }
        if (self.IsContextual(tok, "let") && self.LetStartsDecl(true)) ||
            (self.IsContextual(tok, "async") && self.LookaheadIsAsyncFunction()) {
            fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: tok.start, phase: ErrorPhase.Syntax)
        }
    }
    expr := try self.ParseExpression(true)
    try self.ConsumeSemicolon(LexGoal.RegExp)
    return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.ExprStmt, flags: 0, pos: tok.start, a: expr, b: 0))
}

// `LabelIdentifier : LabelledItem` (14.13), `self.cur` at the label; the
// `chain` labels right before it label the same item.
Parser.ParseLabelledStmt(mut self, chain: u32): ParseResultError!u32 {
    itok := try self.Advance(LexGoal.Div)
    lbl_atom := try self.CookContextIdentAtom(itok, false, false)
    _ = try self.Advance(LexGoal.RegExp) // ':'
    for prev_l in self.CurBody().active_labels.Items() {
        if prev_l == lbl_atom {
            try self.AddDiag(ErrorPhase.BodyAnalysis, ParseErrorKind.DuplicateLabel, itok.start, itok.len)
            break
        }
    }
    try self.CurBodyMut().active_labels.Push(lbl_atom)
    try self.CurBodyMut().active_label_is_loop.Push(false)
    body_stmt := try self.ParseLabelledItem(chain + 1)
    _ = self.CurBodyMut().active_labels.Pop()
    _ = self.CurBodyMut().active_label_is_loop.Pop()
    return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.LabelledStmt, flags: 0, pos: itok.start, a: lbl_atom, b: body_stmt))
}

// LabelledItem: a Statement, or a plain function declaration in sloppy code
// (Annex B.3.1); no other declaration.
Parser.ParseLabelledItem(mut self, chain: u32): ParseResultError!u32 {
    cur := self.cur
    if cur.kind == TokenKind.KwFunction {
        if self.CurBody().strict || self.PeekToken().kind == TokenKind.Star {
            fail ParseError(kind: ParseErrorKind.IllegalLabelledDecl, pos: cur.start, phase: ErrorPhase.Syntax)
        }
        return try self.ParseFunction(false, cur.start, FunctionForm.Decl)
    }
    if cur.kind == TokenKind.KwClass || cur.kind == TokenKind.KwConst ||
        (self.IsContextual(cur, "let") && self.LetStartsDecl(true)) ||
        (self.IsContextual(cur, "using") && self.LookaheadIsUsingDecl()) ||
        (self.IsContextual(cur, "async") && self.LookaheadIsAsyncFunction()) {
        fail ParseError(kind: ParseErrorKind.IllegalLabelledDecl, pos: cur.start, phase: ErrorPhase.Syntax)
    }
    self.label_chain = chain
    return try self.ParseStatement(false)
}

// The `count` innermost labels label the loop about to be parsed, so
// `continue` may name them (ContainsUndefinedContinueTarget, 14.1.1).
Parser.MarkLoopLabels(mut self, count: u32) {
    // INVARIANT label-chain: `count` labels were pushed on this body's list by the
    // ParseLabelledStmt calls that set it, and `label_chain` never outlives one statement.
    is_loop := mut self.CurBodyMut().active_label_is_loop
    n := is_loop.Len()
    for i in 0..int(count) {
        is_loop.ItemsMut()[n - 1 - i] = true
    }
}

Parser.ParseBlockStmt(mut self): ParseResultError!u32 {
    ltok := try self.Expect(TokenKind.LBrace, LexGoal.RegExp)
    saved_ce := self.const_enums.Len()
    defer { self.const_enums.Truncate(saved_ce) }
    mark := self.scratch.Len()
    for self.cur.kind != TokenKind.RBrace && self.cur.kind != TokenKind.Eof {
        try self.ScratchPush(try self.ParseStatementListItem(false, false))
    }
    _ = try self.Expect(TokenKind.RBrace, LexGoal.RegExp)
    span_idx := try self.ScratchToCountedExtra(mark)
    return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.Block, flags: 0, pos: ltok.start, a: span_idx, b: 0))
}

// Parses `VariableStatement` (`var ...`); `in_stmt` is false in a `for` head,
// where the declaration is no statement and `in` ends an initializer.
Parser.ParseVarStmt(mut self, in_stmt: bool): ParseResultError!u32 {
    vtok := try self.Advance(LexGoal.Div) // 'var'
    span_idx := try self.ParseDeclarators(false, 0, in_stmt)
    return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.VarDecl, flags: 0, pos: vtok.start, a: span_idx, b: 0))
}

// Parses `LexicalDeclaration` (`let`, `const`, `using`, `await using`, as
// `decl_flags` says), `self.cur` at `let`, `const` or `using`; `in_stmt` as for `ParseVarStmt`.
Parser.ParseLexicalDecl(mut self, decl_flags: u16, in_stmt: bool): ParseResultError!u32 {
    start_tok := try self.Advance(LexGoal.Div)
    span_idx := try self.ParseDeclarators(true, decl_flags, in_stmt)
    return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.LexicalDecl, flags: decl_flags, pos: start_tok.start, a: span_idx, b: 0))
}

// The declarators of a declaration (14.3.1, 14.3.2): their counted span. A
// `using` binds names only; outside a `for` head `const` and `using` need an initializer.
Parser.ParseDeclarators(mut self, is_lexical: bool, flags: u16, in_stmt: bool): ParseResultError!u32 {
    is_using := (flags & NodeFlagUsing) != 0
    is_const := (flags & NodeFlagConst) != 0
    mark := self.scratch.Len()
    for {
        ipos := self.cur.start
        var pat: u32 = 0
        if is_using {
            if !self.IsIdentTokenAllowed(self.cur) {
                fail ParseError(kind: ParseErrorKind.InvalidUsingDeclaration, pos: self.cur.start, phase: ErrorPhase.Syntax)
            }
            pat = try self.ParseBindingIdent(true, false)
        } else {
            pat = try self.ParseBindingPattern(is_lexical, false)
        }
        if self.ts {
            pat_pos := self.CurBody().nodes.Items()[int(pat)].pos
            try self.TsSkipBindingSuffix(pat_pos)
        }
        var init_node: u32 = 0
        if self.cur.kind == TokenKind.Eq {
            _ = try self.Advance(LexGoal.RegExp)
            init_node = try self.ParseAssignmentExpr(in_stmt)
        } else if is_using && in_stmt {
            fail ParseError(kind: ParseErrorKind.InvalidUsingDeclaration, pos: ipos, phase: ErrorPhase.Syntax)
        } else if is_const && in_stmt {
            fail ParseError(kind: ParseErrorKind.MissingConstInitializer, pos: ipos, phase: ErrorPhase.Syntax)
        }
        try self.ScratchPush(try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.DeclItem, flags: 0, pos: ipos, a: pat, b: init_node)))
        if self.cur.kind != TokenKind.Comma {
            break
        }
        _ = try self.Advance(LexGoal.Div)
    }
    if in_stmt {
        try self.ConsumeSemicolon(LexGoal.RegExp)
    }
    return try self.ScratchToCountedExtra(mark)
}
