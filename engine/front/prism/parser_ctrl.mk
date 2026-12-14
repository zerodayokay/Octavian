// Why: Parses ECMAScript control-flow statements (`if`, `while`, `do-while`, `for`/`for-in`/`for-of`/`for-await`, `switch`, `break`/`continue`, `return`, `throw`, `with`, `try`).
// What: `ForHead`, `Parser.ParseIfStmt`, `Parser.ParseWhileStmt`, `Parser.ParseDoWhileStmt`, `Parser.ParseForStmt`, `Parser.ParseSwitchStmt`, `Parser.ParseBreakOrContinue`, `Parser.ParseReturnStmt`, `Parser.ParseThrowStmt`, `Parser.ParseWithStmt`, and `Parser.ParseTryStmt`.
// How: Disambiguates `for (let ...)` / `for (using ...)` / `for (async of ...)` lookaheads, validates `break`/`continue` label targets, and checks loop-head assignment targets via cover rewriting.

Parser.ParseIfStmt(mut self): ParseResultError!u32 {
    itok := try self.Advance(LexGoal.Div)
    _ = try self.Expect(TokenKind.LParen, LexGoal.RegExp)
    cond := try self.ParseExpression(true)
    _ = try self.Expect(TokenKind.RParen, LexGoal.RegExp)
    then_stmt := try self.ParseSubStatement(true)
    var alt_stmt: u32 = 0
    if self.cur.kind == TokenKind.KwElse {
        _ = try self.Advance(LexGoal.RegExp)
        alt_stmt = try self.ParseSubStatement(true)
    }
    ex := try self.CurBodyMut().PushExtra(then_stmt)
    _ = try self.CurBodyMut().PushExtra(alt_stmt)
    return try self.CurBodyMut().AddNode(AstNode(
        kind: NodeKind.IfStmt,
        flags: 0,
        pos: itok.start,
        a: cond,
        b: ex,
    ))
}

Parser.ParseWhileStmt(mut self): ParseResultError!u32 {
    wtok := try self.Advance(LexGoal.Div)
    _ = try self.Expect(TokenKind.LParen, LexGoal.RegExp)
    cond := try self.ParseExpression(true)
    _ = try self.Expect(TokenKind.RParen, LexGoal.RegExp)
    body := try self.ParseLoopBody()
    return try self.CurBodyMut().AddNode(AstNode(
        kind: NodeKind.WhileStmt,
        flags: 0,
        pos: wtok.start,
        a: cond,
        b: body,
    ))
}

Parser.ParseDoWhileStmt(mut self): ParseResultError!u32 {
    dtok := try self.Advance(LexGoal.RegExp)
    body := try self.ParseLoopBody()
    _ = try self.Expect(TokenKind.KwWhile, LexGoal.Div)
    _ = try self.Expect(TokenKind.LParen, LexGoal.RegExp)
    cond := try self.ParseExpression(true)
    _ = try self.Expect(TokenKind.RParen, LexGoal.RegExp)
    if self.cur.kind == TokenKind.Semicolon {
        _ = try self.Advance(LexGoal.RegExp)
    }
    return try self.CurBodyMut().AddNode(AstNode(
        kind: NodeKind.DoWhileStmt,
        flags: 0,
        pos: dtok.start,
        a: body,
        b: cond,
    ))
}

// What a `for (` head starts with (14.7.4, 14.7.5).
struct ForHead {
    node: u32
    is_decl: bool
    is_var: bool
    is_using: bool
    // An expression head that began with the word `let` or `async` (`of` may follow neither
    // a head starting with `let` nor the lone `async`, 14.7.5).
    bare_let: bool
    bare_async: bool
}

// ForStatement and ForIn/OfStatement (14.7.4, 14.7.5), including `for await`.
Parser.ParseForStmt(mut self): ParseResultError!u32 {
    ftok := try self.Advance(LexGoal.Div)
    is_for_await := self.cur.kind == TokenKind.KwAwait
    if is_for_await {
        if !self.AwaitIsExpr() {
            fail ParseError(kind: ParseErrorKind.IllegalAwait, pos: self.cur.start, phase: ErrorPhase.Syntax)
        }
        _ = try self.Advance(LexGoal.Div)
    }
    _ = try self.Expect(TokenKind.LParen, LexGoal.RegExp)
    head := try self.ParseForHead()
    if !is_for_await && self.cur.kind == TokenKind.KwIn {
        return try self.ParseForInOfRest(ftok.start, head, true, false)
    }
    if self.IsContextual(self.cur, "of") {
        return try self.ParseForInOfRest(ftok.start, head, false, is_for_await)
    }
    if is_for_await {
        fail ParseError(kind: ParseErrorKind.InvalidForInOfHead, pos: self.cur.start, phase: ErrorPhase.Syntax)
    }
    return try self.ParseForClassicRest(ftok.start, head)
}

// The declaration or expression a `for` head starts with, before `;`, `in` or `of`.
Parser.ParseForHead(mut self): ParseResultError!ForHead {
    var h := ForHead(node: 0, is_decl: false, is_var: false, is_using: false, bare_let: false, bare_async: false)
    if self.cur.kind == TokenKind.Semicolon {
        return h
    }
    if self.cur.kind == TokenKind.KwVar {
        h.is_decl = true
        h.is_var = true
        h.node = try self.ParseVarStmt(false)
    } else if self.cur.kind == TokenKind.KwConst {
        h.is_decl = true
        h.node = try self.ParseLexicalDecl(NodeFlagConst, false)
    } else if self.IsContextual(self.cur, "let") && self.LetStartsDecl(false) {
        // `let` and a name declare it, `of` included (`for (let of of x)`,
        // `for (let of = 0;;)`): `of` may not follow the word `let` (14.7.5).
        h.is_decl = true
        h.node = try self.ParseLexicalDecl(0, false)
    } else if self.IsContextual(self.cur, "using") && self.LookaheadIsUsingDecl() && try self.UsingStartsForDecl() {
        h.is_decl = true
        h.is_using = true
        h.node = try self.ParseLexicalDecl(NodeFlagUsing, false)
    } else if self.cur.kind == TokenKind.KwAwait && self.AwaitIsExpr() && self.LookaheadIsAwaitUsingDecl() {
        _ = try self.Advance(LexGoal.Div)
        h.is_decl = true
        h.is_using = true
        h.node = try self.ParseLexicalDecl(NodeFlagUsing | NodeFlagAsync, false)
    } else {
        h.bare_let = self.IsContextual(self.cur, "let")
        h.bare_async = self.IsContextual(self.cur, "async")
        // A target of `in` or `of` may yet be a pattern, so its cover errors wait.
        h.node = try self.ParseExpressionCover(false)
    }
    return h
}

// `using` at `self.cur` in a `for` head begins a declaration: a declaration
// never begins `using of` before `of` (14.7.5's lookahead), so `using of`
// declares `of` only in a classic head (`for (using of = x;;)`), and is
// otherwise the identifier `using` iterated with. The lexer is left where it was.
Parser.UsingStartsForDecl(mut self): ParseResultError!bool {
    m := self.Mark()
    _ = try self.Advance(LexGoal.Div) // 'using'
    var decl := true
    if self.IsContextual(self.cur, "of") {
        k := self.PeekToken().kind
        decl = k == TokenKind.Eq || k == TokenKind.Semicolon || k == TokenKind.Comma
    }
    self.Rewind(m)
    return decl
}

// `in Expression )` or `of AssignmentExpression )` and the body.
Parser.ParseForInOfRest(mut self, pos: u32, head: ForHead, is_in: bool, is_await: bool): ParseResultError!u32 {
    if head.node == 0 || (is_in && head.is_using) {
        fail ParseError(kind: ParseErrorKind.InvalidForInOfHead, pos: self.cur.start, phase: ErrorPhase.Syntax)
    }
    // 14.7.5: `[lookahead != let]` and `[lookahead != async of]` before a plain `of` head.
    if !is_in && !head.is_decl {
        hn := self.CurBody().nodes.Items()[int(head.node)]
        // `for await (async of x)` is allowed: the lookahead is ForInOfStatement's plain `of` form.
        if head.bare_let || (head.bare_async && !is_await && hn.kind == NodeKind.IdentRef) {
            fail ParseError(kind: ParseErrorKind.InvalidForInOfHead, pos: hn.pos, phase: ErrorPhase.Syntax)
        }
    }
    try self.ValidateForInOfLhs(head.node, head.is_decl, head.is_var, is_in)
    _ = try self.Advance(LexGoal.RegExp)
    rhs := if is_in { try self.ParseExpression(true) } else { try self.ParseAssignmentExpr(true) }
    _ = try self.Expect(TokenKind.RParen, LexGoal.RegExp)
    body := try self.ParseLoopBody()
    b := self.CurBodyMut()
    ex := try b.PushExtra(head.node)
    _ = try b.PushExtra(rhs)
    _ = try b.PushExtra(body)
    return try b.AddNode(AstNode(
        kind: if is_in { NodeKind.ForInStmt } else { NodeKind.ForOfStmt },
        flags: if is_await { NodeFlagAsync } else { 0 },
        pos: pos,
        a: ex,
        b: 0,
    ))
}

// `; test ; update )` and the body of a classic `for`.
Parser.ParseForClassicRest(mut self, pos: u32, head: ForHead): ParseResultError!u32 {
    if head.is_decl {
        try self.CheckConstInitializers(head.node)
    }
    // The head stays an expression: the cover errors it kept are errors now.
    try self.FlushSubtreeCoverErrors(head.node)
    _ = try self.Expect(TokenKind.Semicolon, LexGoal.RegExp)
    var test_node: u32 = 0
    if self.cur.kind != TokenKind.Semicolon {
        test_node = try self.ParseExpression(true)
    }
    _ = try self.Expect(TokenKind.Semicolon, LexGoal.RegExp)
    var update_node: u32 = 0
    if self.cur.kind != TokenKind.RParen {
        update_node = try self.ParseExpression(true)
    }
    _ = try self.Expect(TokenKind.RParen, LexGoal.RegExp)
    body := try self.ParseLoopBody()
    b := self.CurBodyMut()
    ex := try b.PushExtra(head.node)
    _ = try b.PushExtra(test_node)
    _ = try b.PushExtra(update_node)
    _ = try b.PushExtra(body)
    return try b.AddNode(AstNode(kind: NodeKind.ForStmt, flags: 0, pos: pos, a: ex, b: 0))
}

// 14.3.1.1: every declarator of a constant declaration (`const`, `using`, `await
// using`: IsConstantDeclaration) in a classic `for` head has an initializer.
Parser.CheckConstInitializers(&self, decl: u32): ParseError!void {
    dn := self.CurBody().nodes.Items()[int(decl)]
    if dn.kind != NodeKind.LexicalDecl || (dn.flags & (NodeFlagConst | NodeFlagUsing)) == 0 {
        return
    }
    kind := if (dn.flags & NodeFlagUsing) != 0 { ParseErrorKind.InvalidUsingDeclaration } else { ParseErrorKind.MissingConstInitializer }
    span_i := int(dn.a)
    for k in 0..int(self.CurBody().extra.Items()[span_i]) {
        it := self.CurBody().nodes.Items()[int(self.CurBody().extra.Items()[span_i + 1 + k])]
        if it.b == 0 {
            fail ParseError(kind: kind, pos: it.pos, phase: ErrorPhase.Syntax)
        }
    }
}

// A loop body, inside which `continue` and an unlabelled `break` are allowed.
Parser.ParseLoopBody(mut self): ParseResultError!u32 {
    prev_loop := self.CurBody().in_loop
    self.CurBodyMut().in_loop = true
    body := try self.ParseSubStatement(false)
    self.CurBodyMut().in_loop = prev_loop
    return body
}

// The Statement of an `if` arm, a loop or a `with`: never a labelled function
// (IsLabelledFunction, 14.6.1, 14.7.1.1, 14.11.1; Annex B.3.3 lets a sloppy `if`
// arm be an unlabelled function).
Parser.ParseSubStatement(mut self, allow_sloppy_fn: bool): ParseResultError!u32 {
    stmt := try self.ParseStatement(allow_sloppy_fn)
    var n := self.CurBody().nodes.Items()[int(stmt)]
    for n.kind == NodeKind.LabelledStmt {
        n = self.CurBody().nodes.Items()[int(n.b)]
        if n.kind == NodeKind.FunctionDecl {
            fail ParseError(kind: ParseErrorKind.IllegalLabelledDecl, pos: n.pos, phase: ErrorPhase.Syntax)
        }
    }
    return stmt
}

Parser.ValidateForInOfLhs(mut self, lhs: u32, is_decl: bool, is_var: bool, is_for_in: bool): ParseResultError!void {
    if is_decl {
        dn := self.CurBody().nodes.Items()[int(lhs)]
        span_i := int(dn.a)
        cnt := int(self.CurBody().extra.Items()[span_i])
        if cnt != 1 {
            fail ParseError(kind: ParseErrorKind.InvalidForInOfHead, pos: dn.pos, phase: ErrorPhase.Syntax)
        }
        it_idx := self.CurBody().extra.Items()[span_i + 1]
        it := self.CurBody().nodes.Items()[int(it_idx)]
        if it.b != 0 {
            // Annex B.3.5: `for (var x = init in obj)` allowed ONLY in sloppy mode for simple BindingIdentifier!
            pat := self.CurBody().nodes.Items()[int(it.a)]
            if !(is_for_in && is_var && !self.CurBody().strict && pat.kind == NodeKind.BindingIdent) {
                fail ParseError(kind: ParseErrorKind.InvalidForInOfHead, pos: it.pos, phase: ErrorPhase.Syntax)
            }
        }
        return
    }
    if !self.LegacyCallTarget(lhs) {
        try self.RewriteExprAsAssignTarget(lhs, true)
    }
}

Parser.ParseSwitchStmt(mut self): ParseResultError!u32 {
    stok := try self.Advance(LexGoal.Div)
    _ = try self.Expect(TokenKind.LParen, LexGoal.RegExp)
    disc := try self.ParseExpression(true)
    _ = try self.Expect(TokenKind.RParen, LexGoal.Div)
    _ = try self.Expect(TokenKind.LBrace, LexGoal.RegExp)

    prev_sw := self.CurBody().in_switch
    self.CurBodyMut().in_switch = true
    cases_mark := self.scratch.Len()
    var default_count := 0
    for self.cur.kind != TokenKind.RBrace && self.cur.kind != TokenKind.Eof {
        cpos := self.cur.start
        var test_node: u32 = 0
        if self.cur.kind == TokenKind.KwCase {
            _ = try self.Advance(LexGoal.RegExp)
            test_node = try self.ParseExpression(true)
        } else if self.cur.kind == TokenKind.KwDefault {
            _ = try self.Advance(LexGoal.Div)
            default_count += 1
            if default_count == 2 {
                try self.AddDiag(ErrorPhase.BodyAnalysis, ParseErrorKind.MultipleSwitchDefault, cpos, 7)
            }
        } else {
            fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
        }
        _ = try self.Expect(TokenKind.Colon, LexGoal.RegExp)
        stmts_mark := self.scratch.Len()
        for self.cur.kind != TokenKind.RBrace && self.cur.kind != TokenKind.Eof &&
            self.cur.kind != TokenKind.KwCase && self.cur.kind != TokenKind.KwDefault {
            st := try self.ParseStatementListItem(false, false)
            // Explicit resource management: no `using` directly in a case clause.
            sn := self.CurBody().nodes.Items()[int(st)]
            if sn.kind == NodeKind.LexicalDecl && (sn.flags & NodeFlagUsing) != 0 {
                fail ParseError(kind: ParseErrorKind.InvalidUsingDeclaration, pos: sn.pos, phase: ErrorPhase.Syntax)
            }
            try self.ScratchPush(st)
        }
        cspan := try self.ScratchToCountedExtra(stmts_mark)
        cnode := try self.CurBodyMut().AddNode(AstNode(
            kind: NodeKind.SwitchCase,
            flags: if test_node == 0 { NodeFlagDefault } else { 0 },
            pos: cpos,
            a: test_node,
            b: cspan,
        ))
        try self.ScratchPush(cnode)
    }
    self.CurBodyMut().in_switch = prev_sw
    _ = try self.Expect(TokenKind.RBrace, LexGoal.RegExp)
    sw_span := try self.ScratchToCountedExtra(cases_mark)
    return try self.CurBodyMut().AddNode(AstNode(
        kind: NodeKind.SwitchStmt,
        flags: 0,
        pos: stok.start,
        a: disc,
        b: sw_span,
    ))
}

Parser.ParseBreakOrContinue(mut self, is_break: bool): ParseResultError!u32 {
    btok := try self.Advance(LexGoal.RegExp)
    var lbl_atom: u32 = NoAtom
    if !self.cur.HasNewlineBefore() && self.cur.kind != TokenKind.Semicolon &&
        self.cur.kind != TokenKind.RBrace && self.cur.kind != TokenKind.Eof {
        if !self.IsIdentTokenAllowed(self.cur) {
            fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
        }
        ltok := try self.Advance(LexGoal.RegExp)
        lbl_atom = try self.CookContextIdentAtom(ltok, false, false)
    }
    try self.ConsumeSemicolon(LexGoal.RegExp)

    // Validate break/continue target in the `BodyAnalysis` phase.
    if lbl_atom != NoAtom {
        var found := false
        var is_loop := false
        lbls := self.CurBody().active_labels.Items()
        loops := self.CurBody().active_label_is_loop.Items()
        var k := lbls.Len() - 1
        for k >= 0 {
            if lbls[k] == lbl_atom {
                found = true
                is_loop = loops[k]
                break
            }
            k -= 1
        }
        if !found {
            ek := if is_break { ParseErrorKind.IllegalBreak } else { ParseErrorKind.IllegalContinue }
            try self.AddDiag(ErrorPhase.BodyAnalysis, ek, btok.start, btok.len)
        } else if !is_break && !is_loop {
            try self.AddDiag(ErrorPhase.BodyAnalysis, ParseErrorKind.IllegalContinue, btok.start, btok.len)
        }
    } else {
        if is_break {
            if !self.CurBody().in_loop && !self.CurBody().in_switch {
                try self.AddDiag(ErrorPhase.BodyAnalysis, ParseErrorKind.IllegalBreak, btok.start, btok.len)
            }
        } else {
            if !self.CurBody().in_loop {
                try self.AddDiag(ErrorPhase.BodyAnalysis, ParseErrorKind.IllegalContinue, btok.start, btok.len)
            }
        }
    }

    return try self.CurBodyMut().AddNode(AstNode(
        kind: if is_break { NodeKind.BreakStmt } else { NodeKind.ContinueStmt },
        flags: 0,
        pos: btok.start,
        a: lbl_atom,
        b: 0,
    ))
}

Parser.ParseReturnStmt(mut self): ParseResultError!u32 {
    rtok := try self.Advance(LexGoal.RegExp)
    if !self.CurBody().allow_return {
        fail ParseError(kind: ParseErrorKind.IllegalReturn, pos: rtok.start, phase: ErrorPhase.Syntax)
    }
    var arg: u32 = 0
    if !self.cur.HasNewlineBefore() && self.cur.kind != TokenKind.Semicolon &&
        self.cur.kind != TokenKind.RBrace && self.cur.kind != TokenKind.Eof {
        arg = try self.ParseExpression(true)
    }
    try self.ConsumeSemicolon(LexGoal.RegExp)
    return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.ReturnStmt, flags: 0, pos: rtok.start, a: arg, b: 0))
}

Parser.ParseThrowStmt(mut self): ParseResultError!u32 {
    ttok := try self.Advance(LexGoal.RegExp)
    if self.cur.HasNewlineBefore() {
        fail ParseError(kind: ParseErrorKind.IllegalLineTerminator, pos: ttok.start, phase: ErrorPhase.Syntax)
    }
    arg := try self.ParseExpression(true)
    try self.ConsumeSemicolon(LexGoal.RegExp)
    return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.ThrowStmt, flags: 0, pos: ttok.start, a: arg, b: 0))
}

Parser.ParseWithStmt(mut self): ParseResultError!u32 {
    wtok := try self.Advance(LexGoal.Div)
    if self.CurBody().strict {
        try self.AddDiag(ErrorPhase.BodyAnalysis, ParseErrorKind.StrictWithStatement, wtok.start, wtok.len)
    }
    self.CurBodyMut().has_with = true
    _ = try self.Expect(TokenKind.LParen, LexGoal.RegExp)
    obj := try self.ParseExpression(true)
    _ = try self.Expect(TokenKind.RParen, LexGoal.RegExp)
    body := try self.ParseSubStatement(false)
    return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.WithStmt, flags: 0, pos: wtok.start, a: obj, b: body))
}

Parser.ParseTryStmt(mut self): ParseResultError!u32 {
    ttok := try self.Advance(LexGoal.RegExp)
    blk := try self.ParseBlockStmt()
    var catch_node: u32 = 0
    if self.cur.kind == TokenKind.KwCatch {
        ctok := try self.Advance(LexGoal.Div)
        var param: u32 = 0
        if self.cur.kind == TokenKind.LParen {
            _ = try self.Advance(LexGoal.Div)
            param = try self.ParseBindingPattern(true, false)
            if self.ts {
                if self.cur.kind == TokenKind.Colon {
                    _ = try self.Advance(LexGoal.Div)
                    ts := self.cur.start
                    try self.TsSkipType()
                    te := self.prev_tok.start +% self.prev_tok.len
                    ppos := self.CurBody().nodes.Items()[int(param)].pos
                    try self.TsRecordAnnot(TsAnnotKind.CatchParam, 0, ppos, ts, te)
                }
            }
            _ = try self.Expect(TokenKind.RParen, LexGoal.RegExp)
        }
        cblk := try self.ParseBlockStmt()
        catch_node = try self.CurBodyMut().AddNode(AstNode(
            kind: NodeKind.CatchClause,
            flags: 0,
            pos: ctok.start,
            a: param,
            b: cblk,
        ))
    }
    var fin_node: u32 = 0
    if self.cur.kind == TokenKind.KwFinally {
        _ = try self.Advance(LexGoal.RegExp)
        fin_node = try self.ParseBlockStmt()
    }
    if catch_node == 0 && fin_node == 0 {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
    }
    ex := try self.CurBodyMut().PushExtra(catch_node)
    _ = try self.CurBodyMut().PushExtra(fin_node)
    return try self.CurBodyMut().AddNode(AstNode(
        kind: NodeKind.TryStmt,
        flags: 0,
        pos: ttok.start,
        a: blk,
        b: ex,
    ))
}
