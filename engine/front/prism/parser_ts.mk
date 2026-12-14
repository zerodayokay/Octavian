// Why: Parses and erases TypeScript-only syntax embedded in JavaScript productions (type aliases, interfaces, ambient `declare`, overload signatures, annotations, assertions, and speculative type arguments).
// What: `TsNoBody`, `Parser.TsTryDeclaration`, `Parser.TsSkipAsOrSatisfies`, `Parser.TsTryTypeArgsInExpr`, `Parser.TsGenericArrowHead`, `Parser.TsCoverItem`, `Parser.TsSkipMemberModifiers`, and `Parser.TsTypeOnlyImport`.
// How: Guarded by `self.ts` so plain JS pays no cost; type-skipping routines in `parser_ts_type.mk` add no AST nodes, allowing failed speculations to rewind via lexer checkpoints alone.

// What ParseMethodBody returns for a TypeScript signature without a body.
const TsNoBody: u32 = 0xFFFF_FFFF

// Whether `self.cur` is `implements` (or `<`) right after `class`: a class with no name.
Parser.TsClassHeadWord(&self): bool {
    return self.ts && (self.cur.kind == TokenKind.Lt || self.IsContextual(self.cur, "implements"))
}

// What an erased declaration leaves in the tree: an empty statement, which compiles to nothing.
Parser.TsErased(mut self, pos: u32): OutOfMemory!u32 {
    return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.EmptyStmt, flags: 0, pos: pos, a: 0, b: 0))
}

// The TypeScript declaration that starts at `tok` (an identifier or `enum`), parsed and erased (or,
// for `abstract class`, parsed as the class), or none when `tok` begins something else. Each
// contextual word is a declaration only with its name on the same line (tsc's
// nextTokenIsIdentifierOnSameLine): `type\nx` is two expression statements.
Parser.TsTryDeclaration(mut self, tok: Token): ParseResultError!?u32 {
    if tok.kind == TokenKind.KwEnum {
        return some(try self.ParseTsEnumDecl(tok.start, false, true, NoAtom))
    }
    if tok.kind != TokenKind.Ident || tok.HasEscape() || !TsDeclarationWord(self.src.bytes, tok) {
        return none
    }
    next := self.PeekToken()
    if next.HasNewlineBefore() {
        return none
    }
    if self.IsContextual(tok, "type") && next.kind == TokenKind.Ident {
        _ = try self.Advance(LexGoal.Div)
        try self.TsSkipTypeAliasRest()
    } else if self.IsContextual(tok, "interface") && next.kind == TokenKind.Ident {
        _ = try self.Advance(LexGoal.Div)
        try self.TsSkipInterfaceRest()
    } else if self.IsContextual(tok, "abstract") && next.kind == TokenKind.KwClass {
        _ = try self.Advance(LexGoal.Div)
        return some(try self.ParseClassDecl())
    } else if self.IsContextual(tok, "declare") && self.TsDeclareStarts(next) {
        _ = try self.Advance(LexGoal.Div)
        try self.TsSkipAmbient(tok.start)
    } else if (self.IsContextual(tok, "namespace") || self.IsContextual(tok, "module")) &&
        (next.kind == TokenKind.Ident || next.kind == TokenKind.String) {
        return some(try self.ParseTsNamespaceDecl(tok.start, NoAtom))
    } else {
        return none
    }
    return some(try self.TsErased(tok.start))
}

// Whether `tok` is one of the words a TypeScript declaration starts with: one length test and one
// compare for most identifiers, so no statement pays for a lookahead it does not need.
TsDeclarationWord(src: []u8, tok: Token): bool {
    return match tok.len {
        4 { TokIsContextual(src, tok, "type") }
        6 { TokIsContextual(src, tok, "module") }
        7 { TokIsContextual(src, tok, "declare") }
        8 { TokIsContextual(src, tok, "abstract") }
        9 { TokIsContextual(src, tok, "interface") || TokIsContextual(src, tok, "namespace") }
        _ { false }
    }
}

// `Name TypeParameters? = Type ;` after `type`.
Parser.TsSkipTypeAliasRest(mut self): ParseResultError!void {
    decl_start := self.cur.start
    name_tok := try self.Expect(TokenKind.Ident, LexGoal.Div)
    if self.cur.kind == TokenKind.Lt {
        try self.TsSkipTypeParams()
    }
    _ = try self.Expect(TokenKind.Eq, LexGoal.Div)
    try self.TsSkipType()
    decl_end := self.prev_tok.start +% self.prev_tok.len
    if self.opts.velox_schema_lowering {
        try self.RecordVxTypeDecl(name_tok, false, decl_start, decl_end)
    }
    try self.TsRecordDecl(TsDeclKind.TypeAlias, false, false, decl_start, decl_end, name_tok.start, name_tok.len)
    try self.ConsumeSemicolon(LexGoal.RegExp)
}

// `Name TypeParameters? (extends A, B)? { members }` after `interface`.
Parser.TsSkipInterfaceRest(mut self): ParseResultError!void {
    decl_start := self.cur.start
    name_tok := try self.Expect(TokenKind.Ident, LexGoal.Div)
    if self.cur.kind == TokenKind.Lt {
        try self.TsSkipTypeParams()
    }
    if self.cur.kind == TokenKind.KwExtends {
        _ = try self.Advance(LexGoal.Div)
        try self.TsSkipTypeReferenceList()
    }
    try self.TsSkipTypeLiteral()
    decl_end := self.prev_tok.start +% self.prev_tok.len
    if self.opts.velox_schema_lowering {
        try self.RecordVxTypeDecl(name_tok, true, decl_start, decl_end)
    }
    try self.TsRecordDecl(TsDeclKind.Interface, false, false, decl_start, decl_end, name_tok.start, name_tok.len)
}

// `A<T>, B.C, ...`: an `extends` list of an interface, an `implements` list of a class.
Parser.TsSkipTypeReferenceList(mut self): ParseResultError!void {
    try self.TsSkipTypeReference()
    for self.cur.kind == TokenKind.Comma {
        _ = try self.Advance(LexGoal.Div)
        try self.TsSkipTypeReference()
    }
}

// Whether `next`, after `declare` on its line, begins an ambient declaration.
Parser.TsDeclareStarts(&self, next: Token): bool {
    return match next.kind {
        .KwVar | .KwConst | .KwFunction | .KwClass | .KwEnum { true }
        .Ident {
            self.IsContextual(next, "let") || self.IsContextual(next, "abstract") || self.IsContextual(next, "namespace") ||
                self.IsContextual(next, "module") || self.IsContextual(next, "global") || self.IsContextual(next, "type") ||
                self.IsContextual(next, "interface")
        }
        _ { false }
    }
}

// An ambient declaration after `declare`: it describes what exists elsewhere, so nothing of it
// runs; bodies (a class's, an enum's, a namespace's) are skipped as balanced runs.
Parser.TsSkipAmbient(mut self, decl_start: u32): ParseResultError!void {
    match self.cur.kind {
        .KwVar | .KwConst | .Ident {
            if self.cur.kind == TokenKind.KwConst && self.PeekToken().kind == TokenKind.KwEnum {
                _ = try self.Advance(LexGoal.Div) // 'const'
                try self.TsSkipNamedBody()
                end := self.prev_tok.start +% self.prev_tok.len
                try self.TsRecordDecl(TsDeclKind.AmbientEnum, false, false, decl_start, end, 0, 0)
                return
            }
            if self.cur.kind == TokenKind.Ident && !self.IsContextual(self.cur, "let") {
                try self.TsSkipAmbientWord(decl_start)
                return
            }
            _ = try self.Advance(LexGoal.Div) // 'var', 'let', 'const'
            try self.TsSkipAmbientDeclarators()
            end := self.prev_tok.start +% self.prev_tok.len
            try self.TsRecordDecl(TsDeclKind.AmbientVar, false, false, decl_start, end, 0, 0)
        }
        .KwFunction {
            _ = try self.Advance(LexGoal.Div)
            if self.cur.kind == TokenKind.Star {
                _ = try self.Advance(LexGoal.Div)
            }
            name_tok := try self.Expect(TokenKind.Ident, LexGoal.Div)
            try self.TsSkipSignatureRest()
            end := self.prev_tok.start +% self.prev_tok.len
            try self.TsRecordDecl(TsDeclKind.AmbientFn, false, false, decl_start, end, name_tok.start, name_tok.len)
            try self.ConsumeSemicolon(LexGoal.RegExp)
        }
        .KwClass {
            try self.TsSkipNamedBody()
            end := self.prev_tok.start +% self.prev_tok.len
            try self.TsRecordDecl(TsDeclKind.AmbientClass, false, false, decl_start, end, 0, 0)
        }
        .KwEnum {
            try self.TsSkipNamedBody()
            end := self.prev_tok.start +% self.prev_tok.len
            try self.TsRecordDecl(TsDeclKind.AmbientEnum, false, false, decl_start, end, 0, 0)
        }
        _ { fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax) }
    }
}

// `declare abstract class`, `declare namespace`, `declare module`, `declare global`, `declare type`,
// `declare interface`.
Parser.TsSkipAmbientWord(mut self, decl_start: u32): ParseResultError!void {
    if self.IsContextual(self.cur, "type") {
        _ = try self.Advance(LexGoal.Div)
        try self.TsSkipTypeAliasRest()
        return
    }
    if self.IsContextual(self.cur, "interface") {
        _ = try self.Advance(LexGoal.Div)
        try self.TsSkipInterfaceRest()
        return
    }
    var kind := TsDeclKind.AmbientNamespace
    if self.IsContextual(self.cur, "abstract") {
        kind = TsDeclKind.AmbientClass
        _ = try self.Advance(LexGoal.Div)
    } else if self.IsContextual(self.cur, "module") {
        kind = TsDeclKind.AmbientModule
    } else if self.IsContextual(self.cur, "global") {
        kind = TsDeclKind.AmbientGlobal
    }
    try self.TsSkipNamedBody()
    end := self.prev_tok.start +% self.prev_tok.len
    try self.TsRecordDecl(kind, false, false, decl_start, end, 0, 0)
}

// A keyword, a dotted name or a string, then up to and through a balanced `{ ... }` (or `;` for a
// body-less `declare module "m";`): an ambient class, enum, namespace or module.
Parser.TsSkipNamedBody(mut self): ParseResultError!void {
    _ = try self.Advance(LexGoal.Div) // 'class', 'enum', 'namespace', 'module', 'global'
    for self.cur.kind != TokenKind.LBrace {
        match self.cur.kind {
            .Semicolon {
                _ = try self.Advance(LexGoal.RegExp)
                return
            }
            .Eof | .RBrace { fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax) }
            .Lt { try self.TsSkipTypeArgsOrParams() }
            _ {
                if self.cur.HasNewlineBefore() && self.prev_tok.kind == TokenKind.String {
                    return
                }
                _ = try self.Advance(LexGoal.Div)
            }
        }
    }
    try self.TsSkipBalanced()
}

// `<...>` in an ambient heading: type parameters or a heritage's type arguments.
Parser.TsSkipTypeArgsOrParams(mut self): ParseResultError!void {
    m := self.Mark()
    _ = self.TsSkipTypeParams() else {
        self.Rewind(m)
        try self.TsSkipTypeArgs()
        return
    }
}

// `declare var|let|const` declarators: names with annotations; a `const`'s literal initializer.
Parser.TsSkipAmbientDeclarators(mut self): ParseResultError!void {
    for {
        if self.cur.kind == TokenKind.LBracket || self.cur.kind == TokenKind.LBrace {
            try self.TsSkipBalanced()
        } else {
            _ = try self.Expect(TokenKind.Ident, LexGoal.Div)
        }
        try self.TsSkipAnnotation()
        if self.cur.kind == TokenKind.Eq {
            _ = try self.Advance(LexGoal.Div)
            if self.cur.kind == TokenKind.Minus {
                _ = try self.Advance(LexGoal.Div)
            }
            match self.cur.kind {
                .String | .Number | .BigInt | .TemplateNoSub | .KwTrue | .KwFalse | .KwNull { _ = try self.Advance(LexGoal.Div) }
                _ { fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax) }
            }
        }
        if self.cur.kind != TokenKind.Comma {
            break
        }
        _ = try self.Advance(LexGoal.Div)
    }
    try self.ConsumeSemicolon(LexGoal.RegExp)
}

// A body begun as `new_id` that turns out to be an overload or abstract signature (no `{` after its
// parameters): it and every body begun inside it are dropped, and its parent is current again. Every
// deferred JSX helper/template reference recorded since it began is dropped with it, so no later patch
// indexes a dropped body or the body that reuses its slot (`B-2`).
Parser.TsDropBody(mut self, new_id: u32) {
    parent := self.bodies.At(int(new_id)).parent_body_id
    jsx_mark := self.bodies.At(int(new_id)).saved_jsx
    ts_annots_mark := self.bodies.At(int(new_id)).saved_ts_annots
    ts_decls_mark := self.bodies.At(int(new_id)).saved_ts_decls
    for self.bodies.Len() > int(new_id) {
        _ = self.bodies.Pop()
    }
    self.cur_body_idx = int(parent)
    self.RewindJsxDeferred(jsx_mark)
    self.ts_annots.Truncate(ts_annots_mark)
    self.ts_decls.Truncate(ts_decls_mark)
}

// Whether the function begun as `new_id`, its parameters and return type parsed, is a signature
// without a body (an overload, an abstract method): if so it is dropped and its `;` consumed.
Parser.TsSignatureOnly(mut self, new_id: u32): ParseResultError!bool {
    if !self.ts || self.cur.kind == TokenKind.LBrace {
        return false
    }
    self.TsDropBody(new_id)
    try self.ConsumeSemicolon(LexGoal.RegExp)
    return true
}

// After a function's parameter list: `: ReturnType`.
Parser.TsSkipReturnAnnotation(mut self, owner_pos: u32): ParseResultError!void {
    if self.cur.kind == TokenKind.Colon {
        _ = try self.Advance(LexGoal.Div)
        ts := self.cur.start
        try self.TsSkipReturnType()
        te := self.prev_tok.start +% self.prev_tok.len
        try self.TsRecordAnnot(TsAnnotKind.ReturnType, 0, owner_pos, ts, te)
    }
}

// A binding's `!` (definite assignment, on its line) and `: Type`, in a declarator or a field.
Parser.TsSkipBindingSuffix(mut self, owner_pos: u32): ParseResultError!void {
    var flags: u16 = 0
    if self.cur.kind == TokenKind.Bang && !self.cur.HasNewlineBefore() {
        flags = TsAnnotFlagDefinite
        _ = try self.Advance(LexGoal.Div)
    }
    if self.cur.kind == TokenKind.Colon {
        _ = try self.Advance(LexGoal.Div)
        ts := self.cur.start
        try self.TsSkipType()
        te := self.prev_tok.start +% self.prev_tok.len
        try self.TsRecordAnnot(TsAnnotKind.VarBinding, flags, owner_pos, ts, te)
    }
}

// A formal parameter's `?` and `: Type`, after its name or pattern.
Parser.TsSkipParamSuffix(mut self, owner_pos: u32): ParseResultError!void {
    var flags: u16 = 0
    if self.cur.kind == TokenKind.Question {
        flags = TsAnnotFlagOptional
        _ = try self.Advance(LexGoal.Div)
    }
    if self.cur.kind == TokenKind.Colon {
        _ = try self.Advance(LexGoal.Div)
        ts := self.cur.start
        try self.TsSkipType()
        te := self.prev_tok.start +% self.prev_tok.len
        try self.TsRecordAnnot(TsAnnotKind.Param, flags, owner_pos, ts, te)
    } else if flags != 0 {
        try self.TsRecordAnnot(TsAnnotKind.Param, flags, owner_pos, 0, 0)
    }
}

// A leading `this: Type` parameter (it types `this` and is no parameter at run time), with its comma.
Parser.TsSkipThisParam(mut self): ParseResultError!void {
    if self.cur.kind != TokenKind.KwThis {
        return
    }
    _ = try self.Advance(LexGoal.Div)
    try self.TsSkipAnnotation()
    if self.cur.kind == TokenKind.Comma {
        _ = try self.Advance(LexGoal.Div)
    } else if self.cur.kind != TokenKind.RParen {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
    }
}

// `as Type`, `as const` or `satisfies Type` after the operand `lhs`, at the relational level and on
// the operand's line: erased, the operand stands. False when `self.cur` is neither word.
Parser.TsSkipAsOrSatisfies(mut self, lhs_pos: u32): ParseResultError!bool {
    if self.cur.kind != TokenKind.Ident || self.cur.HasNewlineBefore() {
        return false
    }
    is_as := self.IsContextual(self.cur, "as")
    if !is_as && !self.IsContextual(self.cur, "satisfies") {
        return false
    }
    _ = try self.Advance(LexGoal.Div)
    if self.cur.kind == TokenKind.KwConst {
        _ = try self.Advance(LexGoal.Div)
        try self.TsRecordAnnot(TsAnnotKind.AsExpr, TsAnnotFlagAsConst, lhs_pos, 0, 0)
    } else {
        ts := self.cur.start
        try self.TsSkipType()
        te := self.prev_tok.start +% self.prev_tok.len
        ak := if is_as { TsAnnotKind.AsExpr } else { TsAnnotKind.SatisfiesExpr }
        try self.TsRecordAnnot(ak, 0, lhs_pos, ts, te)
    }
    return true
}

// At `<` after an expression: type arguments (`f<T>(x)`, `new C<T>()`, the instantiation
// expression `f<T>`), kept when the token after `>` may follow them, by the pinned tsc's rule
// (parseTypeArgumentsInExpression); else the parser rewinds to `<`, parsing it as a comparison.
Parser.TsTryTypeArgsInExpr(mut self): bool {
    m := self.Mark()
    ok := self.TsSkipExprTypeArgs() else {
        self.Rewind(m)
        return false
    }
    if !ok || !self.TsCanFollowTypeArgs() {
        self.Rewind(m)
        return false
    }
    return true
}

// `< Type, ... >` after an expression, closed by a `>` of its own: tsc scans `>` alone there, so a
// joined `>=`, `>>`, `>>>` or `>>=` after the last type is an operator (`a < b >= c`), never the
// list's close. A nested list still closes on a split `>>` (`f<A<B>>(x)`). False when unclosed.
Parser.TsSkipExprTypeArgs(mut self): ParseResultError!bool {
    _ = try self.Expect(TokenKind.Lt, LexGoal.Div)
    try self.TsSkipType()
    for self.cur.kind == TokenKind.Comma {
        _ = try self.Advance(LexGoal.Div)
        try self.TsSkipType()
    }
    if self.cur.kind != TokenKind.Gt {
        return false
    }
    _ = try self.Advance(LexGoal.Div)
    return true
}

// tsc's canFollowTypeArgumentsInExpression: `(` and a template always follow type arguments; `<`,
// `>`, `+` and `-` never do (ambiguous with a comparison or a unary operator); anything else does
// after a line break, as a binary operator, or when it cannot start an expression.
Parser.TsCanFollowTypeArgs(&self): bool {
    k := self.cur.kind
    return match k {
        .LParen | .TemplateNoSub | .TemplateHead { true }
        .Lt | .Gt | .Plus | .Minus { false }
        _ {
            self.cur.HasNewlineBefore() || BinaryOpInfo(k, true).prec > 0 || !CanStartExpression(k) ||
                self.IsContextual(self.cur, "as") || self.IsContextual(self.cur, "satisfies")
        }
    }
}

// `<` in primary position. A type parameter list and `(` begin a generic arrow
// (`<T>(x: T) => x`; in `.tsx` only `<T,>` and `<T extends C>`, as `<T>` opens JSX), or, in `.ts`,
// a type assertion of a parenthesized operand (`<T>(x)`), which erases to the same tree. Otherwise
// `.ts` reads `<Type> UnaryExpression`, a type assertion erased to its operand; `.tsx` reads JSX.
Parser.TsParseAngleExpr(mut self): ParseResultError!u32 {
    m := self.Mark()
    tp_mark := self.ts_annots.Len()
    parent_id := self.CurBody().body_id
    if self.TsGenericArrowHead() {
        expr := try self.ParseParenOrArrow()
        if self.opts.collect_ts_meta {
            en := self.CurBody().nodes.Items()[int(expr)]
            if en.kind == NodeKind.ArrowExpr {
                head_pos := self.bodies.At(int(en.a)).start_pos
                self.TsAdoptArrowAnnots(tp_mark, parent_id, en.a, head_pos)
            }
        }
        return expr
    }
    self.Rewind(m)
    if self.tsx {
        return try self.ParseJsxExpr()
    }
    _ = try self.Advance(LexGoal.Div) // '<'
    ts := self.cur.start
    try self.TsSkipType()
    te := self.prev_tok.start +% self.prev_tok.len
    if self.cur.kind != TokenKind.Gt {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
    }
    _ = try self.Advance(LexGoal.RegExp)
    operand := (try self.ParseUnaryExpr()).node
    op_pos := self.CurBody().nodes.Items()[int(operand)].pos
    try self.TsRecordAnnot(TsAnnotKind.AsExpr, 0, op_pos, ts, te)
    return operand
}

// Skips `<T, ...>` when it is a type parameter list followed by `(`; in `.tsx` the list must be
// `<T,` or `<T extends`. False (the parser moved) otherwise.
Parser.TsGenericArrowHead(mut self): bool {
    if self.tsx {
        m := self.Mark()
        _ = self.Advance(LexGoal.Div) else {
            return false
        }
        _ = self.Advance(LexGoal.Div) else {
            return false
        }
        ok := self.cur.kind == TokenKind.Comma || self.cur.kind == TokenKind.KwExtends
        self.Rewind(m)
        if !ok {
            return false
        }
    }
    lt_start := self.cur.start
    _ = self.TsSkipTypeParams() else {
        return false
    }
    if self.cur.kind != TokenKind.LParen {
        return false
    }
    gt_end := self.prev_tok.start +% self.prev_tok.len
    _ = self.TsRecordAnnot(TsAnnotKind.TypeParams, 0, lt_start, lt_start, gt_end) else {}
    return true
}

// An item of a parenthesized list that may be an arrow's parameter: `name?`, `item: Type` and
// `item: Type = default` are TypeScript-only parameter syntax, which makes the list an arrow's
// (Parser.TsCoverEnd). `allow_cover` as for ParseAssignmentOrCover.
Parser.TsCoverItem(mut self): ParseResultError!u32 {
    if self.TsOptionalParamAhead() {
        self.TsNoteCover(self.cur.start)
        item := try self.ParsePrimaryExpr()
        _ = try self.Advance(LexGoal.Div) // '?'
        return try self.TsCoverAnnotationWith(item, TsAnnotFlagOptional)
    }
    item := try self.ParseAssignmentOrCover(true)
    return try self.TsCoverAnnotationWith(item, 0)
}

// `: Type` and a default after a cover item.
Parser.TsCoverAnnotation(mut self, item: u32): ParseResultError!u32 {
    return try self.TsCoverAnnotationWith(item, 0)
}

Parser.TsCoverAnnotationWith(mut self, item: u32, flags: u16): ParseResultError!u32 {
    item_pos := self.CurBody().nodes.Items()[int(item)].pos
    if self.cur.kind != TokenKind.Colon {
        if flags != 0 {
            try self.TsRecordAnnot(TsAnnotKind.Param, flags, item_pos, 0, 0)
        }
        return item
    }
    self.TsNoteCover(self.cur.start)
    _ = try self.Advance(LexGoal.Div)
    ts := self.cur.start
    try self.TsSkipType()
    te := self.prev_tok.start +% self.prev_tok.len
    try self.TsRecordAnnot(TsAnnotKind.Param, flags, item_pos, ts, te)
    if self.cur.kind == TokenKind.Eq {
        return try self.ParseAssignmentRest(item, true)
    }
    return item
}

// Whether `self.cur` is a name followed by `?` and then `:`, `,`, `)` or `=`: an optional
// parameter. The byte after the name rules out almost every item without lexing ahead.
Parser.TsOptionalParamAhead(mut self): bool {
    if self.cur.kind != TokenKind.Ident || self.ByteAfterCur() != 0x3F { // '?'
        return false
    }
    m := self.Mark()
    _ = self.Advance(LexGoal.Div) else {
        self.Rewind(m)
        return false
    }
    _ = self.Advance(LexGoal.Div) else {
        self.Rewind(m)
        return false
    }
    k := self.cur.kind
    self.Rewind(m)
    return k == TokenKind.Colon || k == TokenKind.Comma || k == TokenKind.RParen || k == TokenKind.Eq
}

// Records the first TypeScript-only parameter syntax of the list being parsed.
Parser.TsNoteCover(mut self, pos: u32) {
    if self.ts_cover_pos == NoTsCover {
        self.ts_cover_pos = pos
    }
}

// After a parenthesized list's `)`: `: ReturnType =>` makes it an arrow's parameters, the return
// type skipped (rewound when no `=>` follows: `c ? (x) : y`). True when `=>` is next. In a
// conditional's true arm a list with no TypeScript-only parameter syntax takes no return type
// (tsc's allowReturnTypeInArrowFunction), so `c ? (x) : y => y` keeps its `:`.
Parser.TsArrowReturnType(mut self): bool {
    if self.cur.kind != TokenKind.Colon || (self.ts_in_cond_true && self.ts_cover_pos == NoTsCover) {
        return false
    }
    m := self.Mark()
    _ = self.Advance(LexGoal.Div) else {
        self.Rewind(m)
        return false
    }
    ts := self.cur.start
    _ = self.TsSkipReturnType() else {
        self.Rewind(m)
        return false
    }
    te := self.prev_tok.start +% self.prev_tok.len
    if self.cur.kind == TokenKind.Arrow && !self.cur.HasNewlineBefore() {
        _ = self.TsRecordAnnot(TsAnnotKind.ReturnType, 0, 0, ts, te) else {}
        return true
    }
    self.Rewind(m)
    return false
}

// The end of a list that is no arrow's parameters: TypeScript-only parameter syntax in it is an
// error. Restores the enclosing list's record, `saved`.
Parser.TsCoverEnd(mut self, saved: u32): ParseError!void {
    pos := self.ts_cover_pos
    self.ts_cover_pos = saved
    if pos != NoTsCover {
        fail ParseError(kind: ParseErrorKind.InvalidCoverGrammar, pos: pos, phase: ErrorPhase.Syntax)
    }
}

// A class heritage's type arguments (`extends B<T>`: always type arguments here, as tsc's
// parseExpressionWithTypeArguments reads them) and its `implements` list.
Parser.TsSkipHeritageRest(mut self, cls_pos: u32): ParseResultError!void {
    hs := self.cur.start
    var had_any := false
    if self.cur.kind == TokenKind.Lt {
        had_any = true
        try self.TsSkipTypeArgs()
    }
    if self.IsContextual(self.cur, "implements") {
        had_any = true
        _ = try self.Advance(LexGoal.Div)
        try self.TsSkipTypeReferenceList()
    }
    if had_any {
        he := self.prev_tok.start +% self.prev_tok.len
        try self.TsRecordAnnot(TsAnnotKind.ClassHeritage, 0, cls_pos, hs, he)
    }
}

// A class member's TypeScript modifiers, read with `static` in any order (`public static
// readonly x`): true when one of them (`abstract`, `declare`) erases the member.
Parser.TsSkipMemberModifiers(mut self, is_static: mut bool): ParseResultError!bool {
    var erase := false
    for {
        if !*is_static && try self.TakeModifierWord("static", false, true) {
            *is_static = true
            continue
        }
        md := self.TsModifierAt() else {
            return erase
        }
        erase = erase || md.ErasesMember()
        _ = try self.Advance(LexGoal.Div)
    }
}

// A class's index signature `[key: K]: V` (after its modifiers): erased. False when `self.cur`
// begins no index signature.
Parser.TsSkipClassIndexSignature(mut self): ParseResultError!bool {
    if self.cur.kind != TokenKind.LBracket || !self.TsIndexSignatureAhead() {
        return false
    }
    try self.TsSkipIndexSignature()
    try self.ConsumeSemicolon(LexGoal.Div)
    return true
}

// After `import`: `import type ...` is type-only and erased whole (verbatimModuleSyntax: only a
// `type`-marked import is elided, never elided solely by use). `import type from "m"` imports a
// default named `type`. True when erased.
Parser.TsTypeOnlyImport(mut self, stmt_pos: u32): ParseResultError!bool {
    if !self.IsContextual(self.cur, "type") {
        return false
    }
    m := self.Mark()
    _ = try self.Advance(LexGoal.Div) // 'type'
    var type_only := self.cur.kind == TokenKind.LBrace || self.cur.kind == TokenKind.Star
    if self.cur.kind == TokenKind.Ident {
        // `type from "m"`: the default binding `type`; `type from from "m"`: a type-only default.
        type_only = !self.IsContextual(self.cur, "from") || self.PeekToken().kind != TokenKind.String
    }
    if !type_only {
        self.Rewind(m)
        return false
    }
    if self.opts.velox_schema_lowering {
        try self.TsParseVxTypeOnlyImportClause()
    } else {
        try self.TsSkipTypeOnlyClause(false, stmt_pos)
    }
    return true
}

// The rest of `import type` or `export type`: a clause, then `from "m"` and its attributes when
// present, then the statement's end. Also handles `import type x = require("m") | A.B`.
Parser.TsSkipTypeOnlyClause(mut self, is_export: bool, stmt_pos: u32): ParseResultError!void {
    clause_start := self.cur.start
    if self.cur.kind == TokenKind.Ident {
        _ = try self.Advance(LexGoal.Div)
        if self.cur.kind == TokenKind.Eq {
            _ = try self.Advance(LexGoal.Div)
            if self.IsContextual(self.cur, "require") && self.PeekToken().kind == TokenKind.LParen {
                _ = try self.Advance(LexGoal.Div)
                try self.TsSkipBalanced()
            } else {
                _ = try self.Advance(LexGoal.Div)
                for self.cur.kind == TokenKind.Dot {
                    _ = try self.Advance(LexGoal.Div)
                    try self.TsSkipIdentifierName()
                }
            }
            clause_end := self.prev_tok.start +% self.prev_tok.len
            try self.TsRecordImport(true, is_export, stmt_pos, 0, 0, clause_start, clause_end)
            try self.ConsumeSemicolon(LexGoal.RegExp)
            return
        }
        if self.cur.kind == TokenKind.Comma {
            _ = try self.Advance(LexGoal.Div)
        }
    }
    if self.cur.kind == TokenKind.LBrace {
        try self.TsSkipBalanced()
    } else if self.cur.kind == TokenKind.Star {
        _ = try self.Advance(LexGoal.Div)
        if self.IsContextual(self.cur, "as") {
            _ = try self.Advance(LexGoal.Div)
            try self.TsSkipIdentifierName()
        }
    }
    clause_end := self.prev_tok.start +% self.prev_tok.len
    var spec_start: u32 = 0
    var spec_end: u32 = 0
    if self.IsContextual(self.cur, "from") {
        _ = try self.Advance(LexGoal.Div)
        stok := try self.Expect(TokenKind.String, LexGoal.Div)
        spec_start = stok.start
        spec_end = stok.start +% stok.len
        if self.cur.kind == TokenKind.KwWith {
            _ = try self.Advance(LexGoal.Div)
            try self.TsSkipBalanced()
        }
    }
    try self.TsRecordImport(true, is_export, stmt_pos, spec_start, spec_end, clause_start, clause_end)
    try self.ConsumeSemicolon(LexGoal.RegExp)
}

// After `export`: `export type { ... }`, `export type * from`, and `export as namespace N;`
// are type-only and erased. True when erased.
Parser.TsExportFormErased(mut self, stmt_pos: u32): ParseResultError!bool {
    if self.IsContextual(self.cur, "type") {
        k := self.PeekToken().kind
        if k == TokenKind.LBrace || k == TokenKind.Star {
            _ = try self.Advance(LexGoal.Div) // 'type'
            if self.opts.velox_schema_lowering {
                try self.TsParseVxTypeOnlyExportClause()
            } else {
                try self.TsSkipTypeOnlyClause(true, stmt_pos)
            }
            return true
        }
        return false
    }
    if self.IsContextual(self.cur, "as") && self.IsContextual(self.PeekToken(), "namespace") {
        _ = try self.Advance(LexGoal.Div) // 'as'
        _ = try self.Advance(LexGoal.Div) // 'namespace'
        _ = try self.Expect(TokenKind.Ident, LexGoal.Div)
        try self.ConsumeSemicolon(LexGoal.RegExp)
        return true
    }
    return false
}

// A `type`-marked specifier in an import or export list (`{ type A, b }`, `{ type A as B }`):
// skipped, binding and exporting nothing. `{ type }` and `{ type as x }` name `type` itself.
Parser.TsSkipTypeSpecifier(mut self): ParseResultError!bool {
    if !self.IsContextual(self.cur, "type") {
        return false
    }
    next := self.PeekToken()
    named := next.kind == TokenKind.String || ((next.kind == TokenKind.Ident || next.kind.IsKeyword()) && !self.IsContextual(next, "as"))
    if !named {
        return false
    }
    _ = try self.Advance(LexGoal.Div) // 'type'
    _ = try self.Advance(LexGoal.Div) // the name
    if self.IsContextual(self.cur, "as") {
        _ = try self.Advance(LexGoal.Div)
        _ = try self.Advance(LexGoal.Div)
    }
    return true
}
