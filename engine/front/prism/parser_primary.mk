// Why: Parses ECMAScript primary expressions: `this`, literals, regular expressions, template literals, and array and object literals.
// What: `Parser.ParsePrimaryExpr`, `Parser.ParseTemplateLiteral`, `Parser.ParseArrayLiteral`, `Parser.ParseObjectLiteral`, `Parser.ParseObjectProperty`, and `Parser.ParsePropertyName`.
// How: Records cover-grammar errors on object/array literals until destructuring rewrites or flushes them, and tracks duplicate `__proto__` properties and tagged-template invalid escapes.

import oct_base.num

// Parses `PrimaryExpression`.
Parser.ParsePrimaryExpr(mut self): ParseResultError!u32 {
    tok := self.cur
    if tok.kind == TokenKind.KwThis {
        _ = try self.Advance(LexGoal.Div)
        self.CurBodyMut().uses.this = true
        return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.ThisExpr, flags: 0, pos: tok.start, a: 0, b: 0))
    }
    if tok.kind == TokenKind.KwNull {
        _ = try self.Advance(LexGoal.Div)
        return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.LiteralNull, flags: 0, pos: tok.start, a: 0, b: 0))
    }
    if tok.kind == TokenKind.KwTrue || tok.kind == TokenKind.KwFalse {
        _ = try self.Advance(LexGoal.Div)
        val: u32 = if tok.kind == TokenKind.KwTrue { 1 } else { 0 }
        return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.LiteralBool, flags: 0, pos: tok.start, a: val, b: 0))
    }
    if tok.kind == TokenKind.Number {
        _ = try self.Advance(LexGoal.Div)
        nv := NumericValue(self.src.bytes, tok)
        lidx := try self.out.lits.AddNumber(NumberLit(val: nv, start: tok.start, len: tok.len))
        return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.LiteralNum, flags: 0, pos: tok.start, a: lidx, b: 0))
    }
    if tok.kind == TokenKind.BigInt {
        _ = try self.Advance(LexGoal.Div)
        span := try CopyBytesToArena(self.a, BigIntRawSpan(self.src.bytes, tok))
        lidx := try self.out.lits.AddBigInt(BigIntLit(raw_span: span, start: tok.start, len: tok.len))
        return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.LiteralBigInt, flags: 0, pos: tok.start, a: lidx, b: 0))
    }
    if tok.kind == TokenKind.String {
        _ = try self.Advance(LexGoal.Div)
        cooked := try CookString(self.a, self.src.bytes, tok)
        lidx := try self.out.lits.AddString(StringLit(
            cooked: cooked,
            has_legacy_octal: tok.HasLegacyOctalEscape(),
            has_escape: tok.HasEscape(),
        ))
        return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.LiteralStr, flags: 0, pos: tok.start, a: lidx, b: 0))
    }
    if tok.kind == TokenKind.RegExp {
        _ = try self.Advance(LexGoal.Div)
        parsed := try ValidateRegExpToken(self.a, self.src.bytes, tok)
        parts := RegexParts(self.src.bytes, tok)
        pat_copy := try CopyBytesToArena(self.a, parts.pattern)
        flg_copy := try CopyBytesToArena(self.a, parts.flags)
        lidx := try self.out.lits.AddRegex(RegexLit(pattern: pat_copy, flags_bytes: flg_copy, parsed: parsed))
        return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.LiteralRegex, flags: 0, pos: tok.start, a: lidx, b: 0))
    }
    if tok.kind == TokenKind.TemplateNoSub || tok.kind == TokenKind.TemplateHead {
        return try self.ParseTemplateLiteral(false)
    }
    if tok.kind == TokenKind.LBracket {
        return try self.ParseArrayLiteral()
    }
    if tok.kind == TokenKind.LBrace {
        return try self.ParseObjectLiteral()
    }
    if tok.kind == TokenKind.LParen {
        return try self.ParseParenOrArrow()
    }
    if tok.kind == TokenKind.Lt && self.ts {
        return try self.TsParseAngleExpr()
    }
    if tok.kind == TokenKind.KwFunction {
        return try self.ParseFunction(false, tok.start, FunctionForm.Expr)
    }
    if tok.kind == TokenKind.KwClass {
        return try self.ParseClassExpr()
    }
    if self.IsContextual(tok, "async") && self.LookaheadIsAsyncFunction() {
        _ = try self.Advance(LexGoal.Div) // 'async'
        return try self.ParseFunction(true, tok.start, FunctionForm.Expr)
    }
    if self.IsIdentTokenAllowed(tok) {
        itok := try self.Advance(LexGoal.Div)
        atom := try self.CookContextIdentAtom(itok, false, false)
        if atom == self.arguments_atom {
            self.CurBodyMut().uses.arguments = true
            if self.CurBody().forbids_arguments {
                try self.AddDiag(ErrorPhase.BodyAnalysis, ParseErrorKind.ArgumentsInClassFieldOrStatic, itok.start, itok.len)
            }
        }
        return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.IdentRef, flags: 0, pos: itok.start, a: atom, b: 0))
    }
    if tok.kind == TokenKind.KwYield {
        fail ParseError(kind: ParseErrorKind.IllegalYield, pos: tok.start, phase: ErrorPhase.Syntax)
    }
    if tok.kind == TokenKind.KwAwait {
        fail ParseError(kind: ParseErrorKind.IllegalAwait, pos: tok.start, phase: ErrorPhase.Syntax)
    }
    k := if tok.kind == TokenKind.Eof { ParseErrorKind.UnexpectedEof } else { ParseErrorKind.UnexpectedToken }
    fail ParseError(kind: k, pos: tok.start, phase: ErrorPhase.Syntax)
}

// Parses a template literal (untagged rejects invalid escapes; tagged tolerates them with `cooked: none`).
Parser.ParseTemplateLiteral(mut self, is_tagged: bool): ParseResultError!u32 {
    first := self.cur
    if first.kind == TokenKind.TemplateNoSub {
        _ = try self.Advance(LexGoal.Div)
        if !is_tagged && first.HasInvalidTemplateEscape() {
            fail ParseError(kind: ParseErrorKind.InvalidTemplateEscape, pos: first.start, phase: ErrorPhase.Syntax)
        }
        qn := try self.AddQuasiNode(first)
        ex_start := try self.CurBodyMut().PushExtra(qn)
        return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.TemplateExpr, flags: 0, pos: first.start, a: ex_start, b: 1))
    }
    // TemplateHead ...
    _ = try self.Advance(LexGoal.RegExp)
    if !is_tagged && first.HasInvalidTemplateEscape() {
        fail ParseError(kind: ParseErrorKind.InvalidTemplateEscape, pos: first.start, phase: ErrorPhase.Syntax)
    }
    mark := self.scratch.Len()
    try self.ScratchPush(try self.AddQuasiNode(first))

    for {
        try self.ScratchPush(try self.ParseExpression(true))
        if self.cur.kind != TokenKind.RBrace {
            fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
        }
        rbrace := self.cur
        cont := try self.lex.RescanTemplateTail(rbrace)
        if !is_tagged && cont.HasInvalidTemplateEscape() {
            fail ParseError(kind: ParseErrorKind.InvalidTemplateEscape, pos: cont.start, phase: ErrorPhase.Syntax)
        }
        try self.ScratchPush(try self.AddQuasiNode(cont))
        if cont.kind == TokenKind.TemplateTail {
            self.prev_tok = cont
            self.cur = try self.lex.NextToken(LexGoal.Div)
            break
        }
        // TemplateMiddle
        self.prev_tok = cont
        self.cur = try self.lex.NextToken(LexGoal.RegExp)
    }
    count := Trunc[u32](self.scratch.Len() - mark)
    ex_start := try self.ScratchToExtra(mark)
    return try self.CurBodyMut().AddNode(AstNode(
        kind: NodeKind.TemplateExpr,
        flags: 0,
        pos: first.start,
        a: ex_start,
        b: count,
    ))
}

// A template chunk's literal (raw and cooked) and its node.
Parser.AddQuasiNode(mut self, tok: Token): ParseResultError!u32 {
    raw := try RawTemplate(self.a, self.src.bytes, tok)
    cooked := try CookTemplate(self.a, self.src.bytes, tok)
    lidx := try self.out.lits.AddQuasi(TemplateQuasiLit(raw: raw, cooked: cooked))
    return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.TemplateQuasi, flags: 0, pos: tok.start, a: lidx, b: 0))
}

// Parses `ArrayLiteral` (`[a, , ...b]`) as cover grammar for `ArrayAssignmentPattern`.
Parser.ParseArrayLiteral(mut self): ParseResultError!u32 {
    ltok := try self.Advance(LexGoal.RegExp)
    mark := self.scratch.Len()
    var trailing_after_rest := false
    for self.cur.kind != TokenKind.RBracket {
        if self.cur.kind == TokenKind.Comma {
            ctok := try self.Advance(LexGoal.RegExp)
            try self.ScratchPush(try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.Elision, flags: 0, pos: ctok.start, a: 0, b: 0)))
            continue
        }
        if self.cur.kind == TokenKind.DotDotDot {
            stok := try self.Advance(LexGoal.RegExp)
            arg := try self.ParseAssignmentOrCover(true)
            try self.ScratchPush(try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.SpreadExpr, flags: 0, pos: stok.start, a: arg, b: 0)))
            if self.cur.kind == TokenKind.Comma {
                _ = try self.Advance(LexGoal.RegExp)
                if self.cur.kind == TokenKind.RBracket {
                    trailing_after_rest = true
                    break
                }
            } else {
                break
            }
            continue
        }
        try self.ScratchPush(try self.ParseAssignmentOrCover(true))
        if self.cur.kind == TokenKind.Comma {
            _ = try self.Advance(LexGoal.RegExp)
        } else {
            break
        }
    }
    _ = try self.Expect(TokenKind.RBracket, LexGoal.Div)
    count := Trunc[u32](self.scratch.Len() - mark)
    ex_start := try self.ScratchToExtra(mark)
    return try self.CurBodyMut().AddNode(AstNode(
        kind: NodeKind.ArrayExpr,
        flags: if trailing_after_rest { NodeFlagDefault } else { 0 },
        pos: ltok.start,
        a: ex_start,
        b: count,
    ))
}

// ObjectLiteral (ECMA-262 13.2.5), parsed as the cover of an ObjectAssignmentPattern.
Parser.ParseObjectLiteral(mut self): ParseResultError!u32 {
    ltok := try self.Advance(LexGoal.Div)
    mark := self.scratch.Len()
    var trailing_after_rest := false
    var proto_count := 0
    var proto_second_pos: u32 = 0
    for self.cur.kind != TokenKind.RBrace {
        is_spread := self.cur.kind == TokenKind.DotDotDot
        try self.ScratchPush(try self.ParseObjectProperty(mut proto_count, mut proto_second_pos))
        if self.cur.kind != TokenKind.Comma {
            break
        }
        _ = try self.Advance(LexGoal.Div)
        if self.cur.kind == TokenKind.RBrace {
            // A pattern's rest element takes no trailing comma (13.15.5).
            trailing_after_rest = is_spread
            break
        }
    }
    _ = try self.Expect(TokenKind.RBrace, LexGoal.Div)
    count := Trunc[u32](self.scratch.Len() - mark)
    ex_start := try self.ScratchToExtra(mark)
    obj_node := try self.CurBodyMut().AddNode(AstNode(
        kind: NodeKind.ObjectExpr,
        flags: if trailing_after_rest { NodeFlagDefault } else { 0 },
        pos: ltok.start,
        a: ex_start,
        b: count,
    ))
    // 13.2.5.1: two `__proto__: value` properties are an error only if the
    // literal stays a literal (a pattern may repeat them): a cover error.
    if proto_count >= 2 {
        try self.CurBodyMut().AddCoverErr(obj_node, CoverKind.DuplicateProto, proto_second_pos)
    }
    return obj_node
}

// PropertyDefinition (13.2.5): a spread, a method or accessor, `key: value`, or
// a shorthand name with an optional cover initializer.
Parser.ParseObjectProperty(mut self, proto_count: mut int, proto_second_pos: mut u32): ParseResultError!u32 {
    prop_start := self.cur.start
    if self.cur.kind == TokenKind.DotDotDot {
        stok := try self.Advance(LexGoal.RegExp)
        arg := try self.ParseAssignmentOrCover(true)
        return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.SpreadExpr, flags: 0, pos: stok.start, a: arg, b: 0))
    }
    m := try self.ParseElementModifiers(false)
    key := try self.ParsePropertyName()
    if m.is_async || m.is_gen || m.is_get || m.is_set || self.cur.kind == TokenKind.LParen || (self.ts && self.cur.kind == TokenKind.Lt) {
        if (m.is_get || m.is_set) && self.cur.kind != TokenKind.LParen {
            fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
        }
        body_id := try self.ParseMethodBody(prop_start, MethodKindOf(m), key.name_atom, m.is_get, m.is_set, false)
        computed: u16 = if key.computed { NodeFlagComputed } else { 0 }
        flags := MethodFlagsOf(m) | computed
        return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.MethodProperty, flags: flags, pos: prop_start, a: key.node, b: body_id))
    }
    if self.cur.kind == TokenKind.Colon {
        _ = try self.Advance(LexGoal.RegExp)
        if !key.computed && key.name_atom == self.proto_atom {
            *proto_count += 1
            if *proto_count == 2 {
                *proto_second_pos = prop_start
            }
        }
        val := try self.ParseAssignmentOrCover(true)
        return try self.CurBodyMut().AddNode(AstNode(
            kind: NodeKind.Property,
            flags: if key.computed { NodeFlagComputed } else { 0 },
            pos: prop_start,
            a: key.node,
            b: val,
        ))
    }
    return try self.ParseShorthandProperty(prop_start, key.node, key.tok, key.computed || !key.is_ident)
}

// `{ a }` or the CoverInitializedName `{ a = 1 }`, whose initializer is a cover
// error unless the literal becomes a pattern (ECMA-262 13.2.5.1).
Parser.ParseShorthandProperty(mut self, prop_start: u32, key_node: u32, key_tok: Token, not_ident: bool): ParseResultError!u32 {
    if not_ident {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
    }
    ident_atom := try self.CookContextIdentAtom(key_tok, false, false)
    var value := try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.IdentRef, flags: 0, pos: key_tok.start, a: ident_atom, b: 0))
    var eq_pos: u32 = 0
    has_init := self.cur.kind == TokenKind.Eq
    if has_init {
        eq_pos = (try self.Advance(LexGoal.RegExp)).start
        init_val := try self.ParseAssignmentExpr(true)
        value = try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.AssignPattern, flags: 0, pos: key_tok.start, a: value, b: init_val))
    }
    pn := try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.Property, flags: NodeFlagShorthand, pos: prop_start, a: key_node, b: value))
    if has_init {
        try self.CurBodyMut().AddCoverErr(pn, CoverKind.InitName, eq_pos)
    }
    return pn
}

// Parses a property name (`IdentifierName`, `StringLiteral`, `NumericLiteral`, or `[AssignmentExpression]`).
Parser.ParsePropertyName(mut self): ParseResultError!(node: u32, name_atom: u32, computed: bool, is_ident: bool, tok: Token) {
    if self.cur.kind == TokenKind.LBracket {
        btok := try self.Advance(LexGoal.RegExp)
        expr := try self.ParseAssignmentExpr(true)
        _ = try self.Expect(TokenKind.RBracket, LexGoal.Div)
        return (node: expr, name_atom: NoAtom, computed: true, is_ident: false, tok: btok)
    }
    if self.cur.kind == TokenKind.String {
        stok := try self.Advance(LexGoal.Div)
        cooked := try CookString(self.a, self.src.bytes, stok)
        lidx := try self.out.lits.AddString(StringLit(cooked: cooked, has_legacy_octal: stok.HasLegacyOctalEscape(), has_escape: stok.HasEscape()))
        // A key with a lone surrogate has no atom; it is no `__proto__` or `constructor` either.
        interned := try self.out.atoms.InternBytes(cooked)
        atom := interned else { NoAtom }
        n := try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.LiteralStr, flags: 0, pos: stok.start, a: lidx, b: 0))
        return (node: n, name_atom: atom, computed: false, is_ident: false, tok: stok)
    }
    if self.cur.kind == TokenKind.Number {
        ntok := try self.Advance(LexGoal.Div)
        nv := NumericValue(self.src.bytes, ntok)
        lidx := try self.out.lits.AddNumber(NumberLit(val: nv, start: ntok.start, len: ntok.len))
        // PropName of a NumericLiteral is ToString of its value (13.2.5.3): `0x10` names "16".
        atom := try self.out.atoms.Intern(try num.NumberToString(self.a, nv))
        n := try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.LiteralNum, flags: 0, pos: ntok.start, a: lidx, b: 0))
        return (node: n, name_atom: atom, computed: false, is_ident: false, tok: ntok)
    }
    if self.cur.kind == TokenKind.BigInt {
        btok := try self.Advance(LexGoal.Div)
        span := try CopyBytesToArena(self.a, BigIntRawSpan(self.src.bytes, btok))
        lidx := try self.out.lits.AddBigInt(BigIntLit(raw_span: span, start: btok.start, len: btok.len))
        n := try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.LiteralBigInt, flags: 0, pos: btok.start, a: lidx, b: 0))
        return (node: n, name_atom: NoAtom, computed: false, is_ident: false, tok: btok)
    }
    if self.cur.kind == TokenKind.Ident || self.cur.kind.IsKeyword() {
        itok := try self.Advance(LexGoal.Div)
        atom := try self.CookIdentNameAtom(itok)
        n := try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.IdentRef, flags: 0, pos: itok.start, a: atom, b: 0))
        return (node: n, name_atom: atom, computed: false, is_ident: self.IsIdentTokenAllowed(itok), tok: itok)
    }
    fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
}
