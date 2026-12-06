// Why: Parses and skips TypeScript type grammar productions without building AST nodes, interning atoms, or emitting diagnostics.
// What: `Parser.TsSkipType`, `Parser.TsSkipAnnotation`, `Parser.TsSkipReturnType`, `Parser.TsSkipTypeParams`, `Parser.TsSkipTypeArgs`, and supporting type-skipping methods.
// How: Moves only the lexer under `LexGoal.Div` so speculative checks (type arguments, arrow return types, mapped/index signatures) can rewind cleanly via `Parser.Mark` and `Parser.Rewind`.

import prism.ts

// Type: a function or constructor type, else a union that may be a conditional type's check type.
Parser.TsSkipType(mut self): ParseResultError!void {
    try self.TsSkipTypeIn(true)
}

// `allow_cond` is false in a conditional type's `extends` clause, which holds no conditional type
// of its own unparenthesized (tsc's disallow-conditional-types context).
Parser.TsSkipTypeIn(mut self, allow_cond: bool): ParseResultError!void {
    try self.CheckStack(self.cur.start)
    self.depth += 1
    defer { self.depth -= 1 }
    if self.TsStartsFunctionType() {
        try self.TsSkipFunctionType()
        return
    }
    try self.TsSkipUnion()
    if allow_cond && self.cur.kind == TokenKind.KwExtends && !self.cur.HasNewlineBefore() {
        // `Check extends Extends ? True : False`
        _ = try self.Advance(LexGoal.Div)
        try self.TsSkipTypeIn(false)
        _ = try self.Expect(TokenKind.Question, LexGoal.Div)
        try self.TsSkipType()
        _ = try self.Expect(TokenKind.Colon, LexGoal.Div)
        try self.TsSkipType()
    }
}

// Whether a function or constructor type starts at `self.cur`: `<`, `new`, `abstract new`, or a
// `(` that only a parameter list can begin (tsc's isUnambiguouslyStartOfFunctionType).
Parser.TsStartsFunctionType(mut self): bool {
    return match self.cur.kind {
        .Lt | .KwNew { true }
        .LParen { self.TsParenStartsParams() }
        .Ident { self.IsContextual(self.cur, "abstract") && self.PeekToken().kind == TokenKind.KwNew }
        _ { false }
    }
}

// At `(`: `()`, `(...`, `(name:`, `(name,`, `(name?`, `(name=` or `(name) =>` start parameters,
// anything else a parenthesized type. The parser is left where it was.
Parser.TsParenStartsParams(mut self): bool {
    m := self.Mark()
    res := self.TsParenStartsParamsAhead() else {
        self.Rewind(m)
        return false
    }
    self.Rewind(m)
    return res
}

Parser.TsParenStartsParamsAhead(mut self): ParseResultError!bool {
    _ = try self.Advance(LexGoal.Div)
    if self.cur.kind == TokenKind.RParen || self.cur.kind == TokenKind.DotDotDot {
        return true
    }
    if !(try self.TsSkipParamStart()) {
        return false
    }
    match self.cur.kind {
        .Colon | .Comma | .Question | .Eq { return true }
        .RParen {
            _ = try self.Advance(LexGoal.Div)
            return self.cur.kind == TokenKind.Arrow
        }
        _ { return false }
    }
}

// A parameter's modifiers and its name or binding pattern; false when none starts here.
Parser.TsSkipParamStart(mut self): ParseResultError!bool {
    try self.TsSkipModifierWords()
    match self.cur.kind {
        .Ident | .KwThis | .KwYield | .KwAwait {
            _ = try self.Advance(LexGoal.Div)
            return true
        }
        .LBracket | .LBrace {
            try self.TsSkipBalanced()
            return true
        }
        _ { return false }
    }
}

// Modifier words (`public`, `readonly`, ...) followed on their line by a name or a pattern.
Parser.TsSkipModifierWords(mut self): ParseResultError!void {
    for self.TsModifierAt().IsSome() {
        _ = try self.Advance(LexGoal.Div)
    }
}

// The modifier `self.cur` is when a name, a pattern, `[`, `#name` or another word follows it on the
// same line; a modifier word followed by anything else is a name itself (`readonly: T`).
Parser.TsModifierAt(mut self): ?ts.Modifier {
    if self.cur.kind != TokenKind.Ident || self.cur.HasEscape() {
        return none
    }
    s := int(self.cur.start)
    m := ts.ModifierOf(self.src.bytes[s..s + int(self.cur.len)]) else {
        return none
    }
    next := self.PeekToken()
    if next.HasNewlineBefore() {
        return none
    }
    return match next.kind {
        .Ident | .String | .Number | .BigInt | .LBracket | .LBrace | .PrivateIdent | .Star | .DotDotDot | .KwThis { some(m) }
        _ { if next.kind.IsKeyword() { some(m) } else { none } }
    }
}

// `abstract`? `new`? TypeParameters? `( Params ) => ReturnType`.
Parser.TsSkipFunctionType(mut self): ParseResultError!void {
    if self.cur.kind == TokenKind.Ident {
        _ = try self.Advance(LexGoal.Div) // 'abstract'
    }
    if self.cur.kind == TokenKind.KwNew {
        _ = try self.Advance(LexGoal.Div)
    }
    if self.cur.kind == TokenKind.Lt {
        try self.TsSkipTypeParams()
    }
    try self.TsSkipParams()
    _ = try self.Expect(TokenKind.Arrow, LexGoal.Div)
    try self.TsSkipReturnType()
}

// `( Param, ... )` of a signature: each modifiers, `...`, a name or pattern, `?`, `: Type`.
Parser.TsSkipParams(mut self): ParseResultError!void {
    _ = try self.Expect(TokenKind.LParen, LexGoal.Div)
    for self.cur.kind != TokenKind.RParen {
        if self.cur.kind == TokenKind.DotDotDot {
            _ = try self.Advance(LexGoal.Div)
        }
        if !(try self.TsSkipParamStart()) {
            fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
        }
        if self.cur.kind == TokenKind.Question {
            _ = try self.Advance(LexGoal.Div)
        }
        try self.TsSkipAnnotation()
        if self.cur.kind != TokenKind.Comma {
            break
        }
        _ = try self.Advance(LexGoal.Div)
    }
    _ = try self.Expect(TokenKind.RParen, LexGoal.Div)
}

// `: Type`, when `self.cur` is the colon.
Parser.TsSkipAnnotation(mut self): ParseResultError!void {
    if self.cur.kind == TokenKind.Colon {
        _ = try self.Advance(LexGoal.Div)
        try self.TsSkipType()
    }
}

// A return type: a type, or a predicate `x is T`, `this is T`, `asserts x` or `asserts x is T`.
Parser.TsSkipReturnType(mut self): ParseResultError!void {
    if self.IsContextual(self.cur, "asserts") {
        next := self.PeekToken()
        if !next.HasNewlineBefore() && (next.kind == TokenKind.Ident || next.kind == TokenKind.KwThis) {
            _ = try self.Advance(LexGoal.Div) // 'asserts'
            _ = try self.Advance(LexGoal.Div) // the name
            if self.IsContextual(self.cur, "is") && !self.cur.HasNewlineBefore() {
                _ = try self.Advance(LexGoal.Div)
                try self.TsSkipType()
            }
            return
        }
    }
    if self.cur.kind == TokenKind.Ident || self.cur.kind == TokenKind.KwThis {
        next := self.PeekToken()
        if !next.HasNewlineBefore() && self.IsContextual(next, "is") {
            _ = try self.Advance(LexGoal.Div) // the name
            _ = try self.Advance(LexGoal.Div) // 'is'
            try self.TsSkipType()
            return
        }
    }
    try self.TsSkipType()
}

// `|`? A `|` B ...
Parser.TsSkipUnion(mut self): ParseResultError!void {
    if self.cur.kind == TokenKind.Pipe {
        _ = try self.Advance(LexGoal.Div)
    }
    try self.TsSkipIntersection()
    for self.cur.kind == TokenKind.Pipe {
        _ = try self.Advance(LexGoal.Div)
        try self.TsSkipIntersection()
    }
}

// `&`? A `&` B ...
Parser.TsSkipIntersection(mut self): ParseResultError!void {
    if self.cur.kind == TokenKind.Amp {
        _ = try self.Advance(LexGoal.Div)
    }
    try self.TsSkipTypeOperator()
    for self.cur.kind == TokenKind.Amp {
        _ = try self.Advance(LexGoal.Div)
        try self.TsSkipTypeOperator()
    }
}

// `keyof T`, `unique symbol`, `readonly T[]`, `infer X (extends C)?`, else a postfix type.
Parser.TsSkipTypeOperator(mut self): ParseResultError!void {
    try self.CheckStack(self.cur.start)
    self.depth += 1
    defer { self.depth -= 1 }
    if self.IsContextual(self.cur, "keyof") || self.IsContextual(self.cur, "unique") || self.IsContextual(self.cur, "readonly") {
        _ = try self.Advance(LexGoal.Div)
        try self.TsSkipTypeOperator()
        return
    }
    if self.IsContextual(self.cur, "infer") {
        _ = try self.Advance(LexGoal.Div)
        _ = try self.Expect(TokenKind.Ident, LexGoal.Div)
        if self.cur.kind == TokenKind.KwExtends {
            // A constraint, unless the `extends` begins a conditional type around the `infer`
            // (tsc's tryParseConstraintOfInferType): rewound when a `?` follows it.
            m := self.Mark()
            _ = try self.Advance(LexGoal.Div)
            try self.TsSkipTypeIn(false)
            if self.cur.kind == TokenKind.Question {
                self.Rewind(m)
            }
        }
        return
    }
    try self.TsSkipPrimaryType()
    // `T[]` and `T[K]`, on the type's line.
    for self.cur.kind == TokenKind.LBracket && !self.cur.HasNewlineBefore() {
        _ = try self.Advance(LexGoal.Div)
        if self.cur.kind != TokenKind.RBracket {
            try self.TsSkipType()
        }
        _ = try self.Expect(TokenKind.RBracket, LexGoal.Div)
    }
}

// A type reference, keyword, literal, query, import, template, object, mapped, tuple or
// parenthesized type.
Parser.TsSkipPrimaryType(mut self): ParseResultError!void {
    match self.cur.kind {
        .Ident { try self.TsSkipTypeReference() }
        .KwVoid | .KwNull | .KwTrue | .KwFalse | .KwThis | .String | .Number | .BigInt | .TemplateNoSub {
            _ = try self.Advance(LexGoal.Div)
        }
        .Minus {
            _ = try self.Advance(LexGoal.Div)
            if self.cur.kind != TokenKind.Number && self.cur.kind != TokenKind.BigInt {
                fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
            }
            _ = try self.Advance(LexGoal.Div)
        }
        .KwTypeof {
            // A type query: `typeof x.y`, `typeof import("m")`, with type arguments.
            _ = try self.Advance(LexGoal.Div)
            if self.cur.kind == TokenKind.KwImport {
                try self.TsSkipImportType()
            } else {
                try self.TsSkipEntityName()
                try self.TsSkipTypeArgsOnLine()
            }
        }
        .KwImport { try self.TsSkipImportType() }
        .TemplateHead { try self.TsSkipTemplateType() }
        .LBrace {
            if self.TsMappedTypeAhead() {
                try self.TsSkipMappedType()
            } else {
                try self.TsSkipTypeLiteral()
            }
        }
        .LBracket { try self.TsSkipTupleType() }
        .LParen {
            _ = try self.Advance(LexGoal.Div)
            try self.TsSkipType()
            _ = try self.Expect(TokenKind.RParen, LexGoal.Div)
        }
        .Eof { fail ParseError(kind: ParseErrorKind.UnexpectedEof, pos: self.cur.start, phase: ErrorPhase.Syntax) }
        _ { fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax) }
    }
}

// `A.B.C<T>`.
Parser.TsSkipTypeReference(mut self): ParseResultError!void {
    try self.TsSkipEntityName()
    try self.TsSkipTypeArgsOnLine()
}

// `A.B.C`: a name, or `this`, then IdentifierNames.
Parser.TsSkipEntityName(mut self): ParseResultError!void {
    if self.cur.kind != TokenKind.Ident && self.cur.kind != TokenKind.KwThis {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
    }
    _ = try self.Advance(LexGoal.Div)
    for self.cur.kind == TokenKind.Dot {
        _ = try self.Advance(LexGoal.Div)
        try self.TsSkipIdentifierName()
    }
}

// An IdentifierName: an identifier or any reserved word.
Parser.TsSkipIdentifierName(mut self): ParseResultError!void {
    if self.cur.kind != TokenKind.Ident && !self.cur.kind.IsKeyword() {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
    }
    _ = try self.Advance(LexGoal.Div)
}

// A type reference's arguments: `<` on the reference's line.
Parser.TsSkipTypeArgsOnLine(mut self): ParseResultError!void {
    if self.cur.kind == TokenKind.Lt && !self.cur.HasNewlineBefore() {
        try self.TsSkipTypeArgs()
    }
}

// `import("m", { with: ... }).A.B<T>`.
Parser.TsSkipImportType(mut self): ParseResultError!void {
    _ = try self.Advance(LexGoal.Div) // 'import'
    _ = try self.Expect(TokenKind.LParen, LexGoal.Div)
    _ = try self.Expect(TokenKind.String, LexGoal.Div)
    if self.cur.kind == TokenKind.Comma {
        _ = try self.Advance(LexGoal.Div)
        if self.cur.kind == TokenKind.LBrace {
            try self.TsSkipBalanced()
        }
        if self.cur.kind == TokenKind.Comma {
            _ = try self.Advance(LexGoal.Div)
        }
    }
    _ = try self.Expect(TokenKind.RParen, LexGoal.Div)
    for self.cur.kind == TokenKind.Dot {
        _ = try self.Advance(LexGoal.Div)
        try self.TsSkipIdentifierName()
    }
    try self.TsSkipTypeArgsOnLine()
}

// A template literal type: a type in each substitution.
Parser.TsSkipTemplateType(mut self): ParseResultError!void {
    _ = try self.Advance(LexGoal.Div) // the head
    for {
        try self.TsSkipType()
        if self.cur.kind != TokenKind.RBrace {
            fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
        }
        cont := try self.lex.RescanTemplateTail(self.cur)
        self.prev_tok = cont
        self.cur = try self.lex.NextToken(LexGoal.Div)
        if cont.kind == TokenKind.TemplateTail {
            return
        }
    }
}

// `[ A, B?, ...C, name: D, name?: E ]`.
Parser.TsSkipTupleType(mut self): ParseResultError!void {
    _ = try self.Advance(LexGoal.Div) // '['
    for self.cur.kind != TokenKind.RBracket {
        if self.cur.kind == TokenKind.DotDotDot {
            _ = try self.Advance(LexGoal.Div)
        }
        try self.TsSkipTupleLabel()
        try self.TsSkipType()
        if self.cur.kind == TokenKind.Question {
            _ = try self.Advance(LexGoal.Div)
        }
        if self.cur.kind != TokenKind.Comma {
            break
        }
        _ = try self.Advance(LexGoal.Div)
    }
    _ = try self.Expect(TokenKind.RBracket, LexGoal.Div)
}

// A named tuple member's `name:` or `name?:`, when one is there.
Parser.TsSkipTupleLabel(mut self): ParseResultError!void {
    if self.cur.kind != TokenKind.Ident && !self.cur.kind.IsKeyword() {
        return
    }
    m := self.Mark()
    _ = try self.Advance(LexGoal.Div)
    if self.cur.kind == TokenKind.Question {
        _ = try self.Advance(LexGoal.Div)
    }
    if self.cur.kind == TokenKind.Colon {
        _ = try self.Advance(LexGoal.Div)
        return
    }
    self.Rewind(m)
}

// `{ readonly? [K in T as N]?: V }` starts at `self.cur`, the `{` (tsc's isMappedTypeStart).
Parser.TsMappedTypeAhead(mut self): bool {
    m := self.Mark()
    res := self.TsMappedTypeAheadIn() else {
        self.Rewind(m)
        return false
    }
    self.Rewind(m)
    return res
}

Parser.TsMappedTypeAheadIn(mut self): ParseResultError!bool {
    _ = try self.Advance(LexGoal.Div) // '{'
    if self.cur.kind == TokenKind.Plus || self.cur.kind == TokenKind.Minus {
        _ = try self.Advance(LexGoal.Div)
        return self.IsContextual(self.cur, "readonly")
    }
    if self.IsContextual(self.cur, "readonly") {
        _ = try self.Advance(LexGoal.Div)
    }
    if self.cur.kind != TokenKind.LBracket {
        return false
    }
    _ = try self.Advance(LexGoal.Div)
    if self.cur.kind != TokenKind.Ident {
        return false
    }
    _ = try self.Advance(LexGoal.Div)
    return self.cur.kind == TokenKind.KwIn
}

Parser.TsSkipMappedType(mut self): ParseResultError!void {
    _ = try self.Advance(LexGoal.Div) // '{'
    if self.cur.kind == TokenKind.Plus || self.cur.kind == TokenKind.Minus {
        _ = try self.Advance(LexGoal.Div)
    }
    if self.IsContextual(self.cur, "readonly") {
        _ = try self.Advance(LexGoal.Div)
    }
    _ = try self.Expect(TokenKind.LBracket, LexGoal.Div)
    _ = try self.Expect(TokenKind.Ident, LexGoal.Div)
    _ = try self.Expect(TokenKind.KwIn, LexGoal.Div)
    try self.TsSkipType()
    if self.IsContextual(self.cur, "as") {
        _ = try self.Advance(LexGoal.Div)
        try self.TsSkipType()
    }
    _ = try self.Expect(TokenKind.RBracket, LexGoal.Div)
    if self.cur.kind == TokenKind.Plus || self.cur.kind == TokenKind.Minus {
        _ = try self.Advance(LexGoal.Div)
    }
    if self.cur.kind == TokenKind.Question {
        _ = try self.Advance(LexGoal.Div)
    }
    try self.TsSkipAnnotation()
    if self.cur.kind == TokenKind.Semicolon || self.cur.kind == TokenKind.Comma {
        _ = try self.Advance(LexGoal.Div)
    }
    _ = try self.Expect(TokenKind.RBrace, LexGoal.Div)
}

// `{ member; member, ... }`: an object type, or an interface's body.
Parser.TsSkipTypeLiteral(mut self): ParseResultError!void {
    _ = try self.Expect(TokenKind.LBrace, LexGoal.Div)
    for self.cur.kind != TokenKind.RBrace {
        if self.cur.kind == TokenKind.Eof {
            fail ParseError(kind: ParseErrorKind.UnexpectedEof, pos: self.cur.start, phase: ErrorPhase.Syntax)
        }
        try self.TsSkipTypeMember()
        if self.cur.kind == TokenKind.Semicolon || self.cur.kind == TokenKind.Comma {
            _ = try self.Advance(LexGoal.Div)
        } else if self.cur.kind != TokenKind.RBrace && !self.cur.HasNewlineBefore() {
            fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
        }
    }
    _ = try self.Advance(LexGoal.Div) // '}'
}

// A type member: a call or construct signature, an index signature, a property or a method
// signature, a `get`/`set` accessor signature, each after its `readonly`.
Parser.TsSkipTypeMember(mut self): ParseResultError!void {
    try self.CheckStack(self.cur.start)
    self.depth += 1
    defer { self.depth -= 1 }
    if self.cur.kind == TokenKind.LParen || self.cur.kind == TokenKind.Lt {
        try self.TsSkipSignatureRest()
        return
    }
    if self.cur.kind == TokenKind.KwNew {
        k := self.PeekToken().kind
        if k == TokenKind.LParen || k == TokenKind.Lt {
            _ = try self.Advance(LexGoal.Div)
            try self.TsSkipSignatureRest()
            return
        }
    }
    try self.TsSkipModifierWords()
    if (self.IsContextual(self.cur, "get") || self.IsContextual(self.cur, "set")) && self.TsNameFollows() {
        _ = try self.Advance(LexGoal.Div)
    }
    if self.cur.kind == TokenKind.LBracket && self.TsIndexSignatureAhead() {
        try self.TsSkipIndexSignature()
        return
    }
    try self.TsSkipPropertyName()
    if self.cur.kind == TokenKind.Question {
        _ = try self.Advance(LexGoal.Div)
    }
    if self.cur.kind == TokenKind.LParen || self.cur.kind == TokenKind.Lt {
        try self.TsSkipSignatureRest()
        return
    }
    try self.TsSkipAnnotation()
}

// Whether a property name follows `self.cur` on its line (`get x` against a property named `get`).
Parser.TsNameFollows(mut self): bool {
    next := self.PeekToken()
    if next.HasNewlineBefore() {
        return false
    }
    return match next.kind {
        .Ident | .String | .Number | .BigInt | .LBracket | .PrivateIdent { true }
        _ { next.kind.IsKeyword() }
    }
}

// A property name: an IdentifierName, a string or number, `#name`, or `[expression]` (skipped as
// a balanced run: a type member's key is a constant's name, never code that runs).
Parser.TsSkipPropertyName(mut self): ParseResultError!void {
    match self.cur.kind {
        .Ident | .String | .Number | .BigInt | .PrivateIdent { _ = try self.Advance(LexGoal.Div) }
        .LBracket { try self.TsSkipBalanced() }
        _ { try self.TsSkipIdentifierName() }
    }
}

// `TypeParameters? ( Params ) (: ReturnType)?` of a call, construct or method signature.
Parser.TsSkipSignatureRest(mut self): ParseResultError!void {
    if self.cur.kind == TokenKind.Lt {
        try self.TsSkipTypeParams()
    }
    try self.TsSkipParams()
    if self.cur.kind == TokenKind.Colon {
        _ = try self.Advance(LexGoal.Div)
        try self.TsSkipReturnType()
    }
}

// At `[`: `[name:` or `[name,` begins an index signature (tsc's isUnambiguouslyIndexSignature).
Parser.TsIndexSignatureAhead(mut self): bool {
    m := self.Mark()
    _ = self.Advance(LexGoal.Div) else {
        self.Rewind(m)
        return false
    }
    var res := false
    if self.cur.kind == TokenKind.Ident || self.cur.kind.IsKeyword() {
        next := self.PeekToken()
        res = next.kind == TokenKind.Colon || next.kind == TokenKind.Comma
    }
    self.Rewind(m)
    return res
}

// `[name: Type]: Type`.
Parser.TsSkipIndexSignature(mut self): ParseResultError!void {
    _ = try self.Advance(LexGoal.Div) // '['
    _ = try self.Advance(LexGoal.Div) // the name
    try self.TsSkipAnnotation()
    _ = try self.Expect(TokenKind.RBracket, LexGoal.Div)
    try self.TsSkipAnnotation()
}

// `< in? out? const? T extends C = D, ... >`.
Parser.TsSkipTypeParams(mut self): ParseResultError!void {
    _ = try self.Expect(TokenKind.Lt, LexGoal.Div)
    for {
        // Variance and const modifiers: each followed by the parameter's name.
        for (self.cur.kind == TokenKind.KwIn || self.cur.kind == TokenKind.KwConst || self.IsContextual(self.cur, "out")) &&
            self.PeekToken().kind == TokenKind.Ident {
            _ = try self.Advance(LexGoal.Div)
        }
        _ = try self.Expect(TokenKind.Ident, LexGoal.Div)
        if self.cur.kind == TokenKind.KwExtends {
            _ = try self.Advance(LexGoal.Div)
            try self.TsSkipType()
        }
        if self.cur.kind == TokenKind.Eq {
            _ = try self.Advance(LexGoal.Div)
            try self.TsSkipType()
        }
        if self.cur.kind != TokenKind.Comma {
            break
        }
        _ = try self.Advance(LexGoal.Div)
        if self.TsAtGt() {
            break
        }
    }
    try self.TsExpectGt()
}

// `< Type, ... >`.
Parser.TsSkipTypeArgs(mut self): ParseResultError!void {
    _ = try self.Expect(TokenKind.Lt, LexGoal.Div)
    try self.TsSkipType()
    for self.cur.kind == TokenKind.Comma {
        _ = try self.Advance(LexGoal.Div)
        try self.TsSkipType()
    }
    try self.TsExpectGt()
}

// Whether `self.cur` begins with `>`: the lexer joins `>>`, `>>>`, `>=`, `>>=` and `>>>=`, which close
// nested lists (`A<B<C>>`) one `>` at a time.
Parser.TsAtGt(&self): bool {
    return match self.cur.kind {
        .Gt | .GtGt | .GtGtGt | .GtEq | .GtGtEq | .GtGtGtEq { true }
        _ { false }
    }
}

// Consumes one `>`: a joined token leaves its tail as the current token, at the next byte.
Parser.TsExpectGt(mut self): ParseResultError!void {
    var rest := TokenKind.Gt
    match self.cur.kind {
        .Gt {
            _ = try self.Advance(LexGoal.Div)
            return
        }
        .GtGt { rest = TokenKind.Gt }
        .GtGtGt { rest = TokenKind.GtGt }
        .GtEq { rest = TokenKind.Eq }
        .GtGtEq { rest = TokenKind.GtEq }
        .GtGtGtEq { rest = TokenKind.GtGtEq }
        _ { fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax) }
    }
    c := self.cur
    self.prev_tok = Token(kind: TokenKind.Gt, flags: c.flags, start: c.start, len: 1, aux: 0)
    self.cur = Token(kind: rest, flags: 0, start: c.start + 1, len: c.len - 1, aux: 0)
}

// A balanced `( ... )`, `[ ... ]` or `{ ... }` run of tokens, `self.cur` at its opening token: a
// binding pattern in a signature, a computed key, an ambient body. No production of a type holds an
// unbalanced bracket; a template inside one is lexed as tokens (an error the caller reports).
Parser.TsSkipBalanced(mut self): ParseResultError!void {
    var depth := 0
    for {
        match self.cur.kind {
            .LParen | .LBracket | .LBrace { depth += 1 }
            .RParen | .RBracket | .RBrace { depth -= 1 }
            .Eof { fail ParseError(kind: ParseErrorKind.UnexpectedEof, pos: self.cur.start, phase: ErrorPhase.Syntax) }
            _ {}
        }
        _ = try self.Advance(LexGoal.Div)
        if depth == 0 {
            return
        }
    }
}
