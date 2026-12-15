import std.math

// Velox Phase-A single-unit TypeScript structural type lowerer.
// Parses same-file `interface` / `type` declarations and inline TypeScript type expressions into
// resolved structural `VxVal` trees and emits exact `"VXSP"` v1 binary `ShapePlan` payloads.
// Zero inter-file I/O (preserves `TS1`), zero `tsc`, zero `unsafe`, G1 panic-free on arbitrary input.

const VxByteSpace: u8 = 0x20
const VxByteTab: u8 = 0x09
const VxByteLf: u8 = 0x0A
const VxByteCr: u8 = 0x0D
const VxByteBacktick: u8 = 0x60
const VxByteBackslash: u8 = 0x5C
const VxByteLowerA: u8 = 0x61
const VxByteLowerZ: u8 = 0x7A
const VxByteUpperA: u8 = 0x41
const VxByteUpperZ: u8 = 0x5A
const VxByteDigit0: u8 = 0x30
const VxByteDigit9: u8 = 0x39
const VxByteUnderscore: u8 = 0x5F
const VxByteDollar: u8 = 0x24
const VxMaxU32AsF64: f64 = 4294967295.0
const VxMaxSafeIntF64: f64 = 9007199254740991.0

// Token cursor over a TypeScript type slice using Prism's own `Lexer`.
view struct VxTypeCursor {
    a: &Arena
    bytes: []u8
    base_off: u32
    lex: Lexer
    cur: Token
    prev: Token
}

struct VxCursorMark {
    lex: LexerCheckpoint
    cur: Token
    prev: Token
}

VxTypeCursor.New(a: &Arena, bytes: []u8, base_off: u32): VxspError!VxTypeCursor from a, bytes {
    var lex := try Lexer.NewBytes(a, bytes, true, true)
    lex.SetTs(true)
    first := try lex.NextToken(LexGoal.Div)
    return VxTypeCursor(
        a: a,
        bytes: bytes,
        base_off: base_off,
        lex: lex,
        cur: first,
        prev: Token(kind: TokenKind.Eof, flags: 0, start: 0, len: 0, aux: 0),
    )
}

VxTypeCursor.AbsPos(&self, tok: Token): u32 {
    return self.base_off +% tok.start
}

VxTypeCursor.Mark(&self): VxCursorMark {
    return VxCursorMark(lex: self.lex.Save(), cur: self.cur, prev: self.prev)
}

VxTypeCursor.Rewind(mut self, m: VxCursorMark) {
    self.lex.Restore(m.lex)
    self.cur = m.cur
    self.prev = m.prev
}

VxTypeCursor.Advance(mut self): VxspError!Token {
    old := self.cur
    self.prev = old
    self.cur = try self.lex.NextToken(LexGoal.Div)
    return old
}

VxTypeCursor.Expect(mut self, k: TokenKind): VxspError!Token {
    if self.cur.kind != k {
        fail VxspLowerError(pos: self.AbsPos(self.cur), reason: "unexpected token in TypeScript schema type")
    }
    return try self.Advance()
}

VxTypeCursor.IsContextual(&self, tok: Token, word: str): bool {
    return TokIsContextual(self.bytes, tok, word)
}

VxTypeCursor.AtGt(&self): bool {
    return match self.cur.kind {
        .Gt | .GtGt | .GtGtGt | .GtEq | .GtGtEq | .GtGtGtEq { true }
        _ { false }
    }
}

VxTypeCursor.ExpectGt(mut self): VxspError!void {
    var rest := TokenKind.Gt
    match self.cur.kind {
        .Gt {
            _ = try self.Advance()
            return
        }
        .GtGt { rest = TokenKind.Gt }
        .GtGtGt { rest = TokenKind.GtGt }
        .GtEq { rest = TokenKind.Eq }
        .GtGtEq { rest = TokenKind.GtEq }
        .GtGtGtEq { rest = TokenKind.GtGtEq }
        _ { fail VxspLowerError(pos: self.AbsPos(self.cur), reason: "expected '>' closing generic type arguments") }
    }
    c := self.cur
    self.prev = Token(kind: TokenKind.Gt, flags: c.flags, start: c.start, len: 1, aux: 0)
    self.cur = Token(kind: rest, flags: 0, start: c.start + 1, len: c.len - 1, aux: 0)
}

VxTypeCursor.CookIdentName(&self, tok: Token): VxspError!str from self.a {
    if tok.kind == TokenKind.Ident {
        cooked := try CookIdentifier(self.a, self.bytes, tok)
        return try self.a.Dup(cooked)
    }
    s := int(tok.start)
    e := s + int(tok.len)
    if s < 0 || e > self.bytes.Len() {
        fail VxspLowerError(pos: self.AbsPos(tok), reason: "invalid identifier token in schema type")
    }
    raw := str.From(self.bytes[s..e]) else {
        fail VxspLowerError(pos: self.AbsPos(tok), reason: "non-UTF-8 identifier in schema type")
    }
    return try self.a.Dup(raw)
}

VxTypeCursor.CookStringTok(&self, tok: Token): VxspError!str from self.a {
    if tok.kind == TokenKind.TemplateNoSub {
        s := int(tok.start)
        e := s + int(tok.len)
        if e < s + 2 || self.bytes[s] != VxByteBacktick || self.bytes[e - 1] != VxByteBacktick {
            fail VxspLowerError(pos: self.AbsPos(tok), reason: "invalid template string literal in schema type")
        }
        inner := self.bytes[s + 1..e - 1]
        for b in inner {
            if b == VxByteBackslash {
                fail VxspLowerError(pos: self.AbsPos(tok), reason: "escaped template literal type is not supported in Phase-A schema lowering")
            }
        }
        raw := str.From(inner) else {
            fail VxspLowerError(pos: self.AbsPos(tok), reason: "non-UTF-8 template string literal in schema type")
        }
        return try self.a.Dup(raw)
    }
    cooked_bytes := try CookString(self.a, self.bytes, tok)
    cooked := str.From(cooked_bytes) else {
        fail VxspLowerError(pos: self.AbsPos(tok), reason: "invalid UTF-8 string literal in schema type")
    }
    return try self.a.Dup(cooked)
}

// Immutable evaluation context shared across all `VxEvaluator` steps (`a` and active `scope_idx`).
plain view struct VxEvalCtx {
    a: &Arena
    scope_idx: int
}

// Mutable evaluator state holding structural `VxValStore`, active recursion guard, type-param bindings,
// and loaded module scopes (scope 0 = root unit, scopes 1.. = lazily loaded cross-file `"VXTS"` summaries).
view struct VxEvaluator {
    store: VxValStore
    resolving: List[VxResolvingKey]
    bindings: List[VxTypeBinding]
    bindings_base: int
    eval_steps: int
    scopes: List[VxModuleScope]
}

VxEvaluator.NewWithRoot(a: &Arena, root_scope: VxModuleScope into a): OutOfMemory!VxEvaluator from a {
    var scopes := List[VxModuleScope].New(a)
    try scopes.Push(root_scope)
    return VxEvaluator(
        store: VxValStore.New(a),
        resolving: List[VxResolvingKey].New(a),
        bindings: List[VxTypeBinding].New(a),
        bindings_base: 0,
        eval_steps: 0,
        scopes: scopes,
    )
}

VxEvaluator.BumpEvalStep(mut self, pos: u32): VxspError!void {
    self.eval_steps += 1
    if self.eval_steps > VxMaxTypeEvalSteps {
        fail VxspLowerError(pos: pos, reason: "type evaluation step budget exceeded")
    }
}

VxEvaluator.LookupBinding(&self, name_id: u32): ?u32 {
    items := self.bindings.Items()
    var i := items.Len()
    for i > self.bindings_base {
        i -= 1
        if items[i].name_id == name_id {
            return some(items[i].val_idx)
        }
    }
    return none
}

VxEvaluator.IsResolving(&self, scope_idx: int, name_id: u32): bool {
    for r in self.resolving.Items() {
        if r.scope_idx == scope_idx && r.name_id == name_id {
            return true
        }
    }
    return false
}

VxEvaluator.EvalSlice[R: VxTypeResolver](mut self, ctx: VxEvalCtx into self, resolver: mut R, slice: []u8, base_off: u32, depth: int): VxspError!u32 {
    var cur := try VxTypeCursor.New(ctx.a, slice, base_off)
    v := try self.EvalType(ctx, resolver, mut cur, true, depth)
    if cur.cur.kind != TokenKind.Eof {
        fail VxspLowerError(pos: cur.AbsPos(cur.cur), reason: "unexpected trailing tokens in TypeScript schema type")
    }
    return v
}

VxEvaluator.EvalType[R: VxTypeResolver](mut self, ctx: VxEvalCtx into self, resolver: mut R, cur: mut VxTypeCursor, allow_cond: bool, depth: int): VxspError!u32 {
    if depth >= VxMaxTypeEvalDepth {
        fail VxspLowerError(pos: cur.AbsPos(cur.cur), reason: "type evaluation nesting depth limit exceeded")
    }
    try self.BumpEvalStep(cur.AbsPos(cur.cur))
    if cur.cur.kind == TokenKind.Lt || cur.cur.kind == TokenKind.KwNew {
        fail VxspLowerError(pos: cur.AbsPos(cur.cur), reason: "function/constructor type is not supported in Phase-A schema lowering")
    }
    if cur.cur.kind == TokenKind.Ident && cur.IsContextual(cur.cur, "abstract") {
        fail VxspLowerError(pos: cur.AbsPos(cur.cur), reason: "abstract constructor type is not supported in Phase-A schema lowering")
    }
    v := try self.EvalUnion(ctx, resolver, cur, depth + 1)
    if allow_cond && cur.cur.kind == TokenKind.KwExtends && !cur.cur.HasNewlineBefore() {
        fail VxspLowerError(pos: cur.AbsPos(cur.cur), reason: "conditional type 'A extends B ? C : D' is not supported in Phase-A schema lowering")
    }
    return v
}

VxEvaluator.EvalUnion[R: VxTypeResolver](mut self, ctx: VxEvalCtx into self, resolver: mut R, cur: mut VxTypeCursor, depth: int): VxspError!u32 {
    start_pos := cur.AbsPos(cur.cur)
    if cur.cur.kind == TokenKind.Pipe {
        _ = try cur.Advance()
    }
    first := try self.EvalIntersection(ctx, resolver, cur, depth + 1)
    if cur.cur.kind != TokenKind.Pipe {
        return first
    }
    var parts := List[u32].New(ctx.a)
    try parts.Push(first)
    for cur.cur.kind == TokenKind.Pipe {
        _ = try cur.Advance()
        try parts.Push(try self.EvalIntersection(ctx, resolver, cur, depth + 1))
    }
    return try self.CombineUnion(&ctx, start_pos, parts.Items())
}

VxEvaluator.EvalIntersection[R: VxTypeResolver](mut self, ctx: VxEvalCtx into self, resolver: mut R, cur: mut VxTypeCursor, depth: int): VxspError!u32 {
    start_pos := cur.AbsPos(cur.cur)
    if cur.cur.kind == TokenKind.Amp {
        _ = try cur.Advance()
    }
    first := try self.EvalTypeOp(ctx, resolver, cur, depth + 1)
    if cur.cur.kind != TokenKind.Amp {
        return first
    }
    var parts := List[u32].New(ctx.a)
    try parts.Push(first)
    for cur.cur.kind == TokenKind.Amp {
        _ = try cur.Advance()
        try parts.Push(try self.EvalTypeOp(ctx, resolver, cur, depth + 1))
    }
    return try self.CombineIntersection(&ctx, start_pos, parts.Items())
}

VxEvaluator.EvalTypeOp[R: VxTypeResolver](mut self, ctx: VxEvalCtx into self, resolver: mut R, cur: mut VxTypeCursor, depth: int): VxspError!u32 {
    if depth >= VxMaxTypeEvalDepth {
        fail VxspLowerError(pos: cur.AbsPos(cur.cur), reason: "type evaluation nesting depth limit exceeded")
    }
    if cur.cur.kind == TokenKind.Ident {
        if cur.IsContextual(cur.cur, "readonly") {
            _ = try cur.Advance()
            return try self.EvalTypeOp(ctx, resolver, cur, depth + 1)
        }
        if cur.IsContextual(cur.cur, "keyof") {
            fail VxspLowerError(pos: cur.AbsPos(cur.cur), reason: "'keyof' type operator is not supported in Phase-A schema lowering")
        }
        if cur.IsContextual(cur.cur, "unique") {
            fail VxspLowerError(pos: cur.AbsPos(cur.cur), reason: "'unique' type operator is not supported in Phase-A schema lowering")
        }
        if cur.IsContextual(cur.cur, "infer") {
            fail VxspLowerError(pos: cur.AbsPos(cur.cur), reason: "'infer' type operator is not supported in Phase-A schema lowering")
        }
    }
    var base := try self.EvalPrimary(ctx, resolver, cur, depth + 1)
    var arr_depth := 0
    for cur.cur.kind == TokenKind.LBracket && !cur.cur.HasNewlineBefore() {
        bpos := cur.AbsPos(cur.cur)
        arr_depth += 1
        if depth + arr_depth >= VxMaxTypeEvalDepth {
            fail VxspLowerError(pos: bpos, reason: "type evaluation nesting depth limit exceeded")
        }
        try self.BumpEvalStep(bpos)
        _ = try cur.Advance()
        if cur.cur.kind != TokenKind.RBracket {
            fail VxspLowerError(pos: bpos, reason: "indexed access type 'T[K]' is not supported in Phase-A schema lowering")
        }
        _ = try cur.Advance()
        var arr := VxVal.OfKind(VxValKind.Array)
        arr.child_idx = base
        base = try self.store.Add(arr)
    }
    return base
}

VxEvaluator.EvalPrimary[R: VxTypeResolver](mut self, ctx: VxEvalCtx into self, resolver: mut R, cur: mut VxTypeCursor, depth: int): VxspError!u32 {
    pos := cur.AbsPos(cur.cur)
    match cur.cur.kind {
        .Ident { return try self.EvalTypeRef(ctx, resolver, cur, depth) }
        .KwNull {
            _ = try cur.Advance()
            return try self.store.Add(VxVal.Prim(VxPlanTag.Null))
        }
        .KwVoid {
            fail VxspLowerError(pos: pos, reason: "'void' is not a valid JSON schema type")
        }
        .KwTrue | .KwFalse {
            fail VxspLowerError(pos: pos, reason: "boolean literal type is not supported in Phase-A schema lowering; use 'boolean'")
        }
        .KwThis {
            fail VxspLowerError(pos: pos, reason: "'this' type is not supported in Phase-A schema lowering")
        }
        .KwTypeof {
            fail VxspLowerError(pos: pos, reason: "'typeof' type query is not supported in Phase-A schema lowering")
        }
        .KwImport {
            fail VxspLowerError(pos: pos, reason: "'import(...)' type is not supported in Phase-A schema lowering")
        }
        .TemplateHead {
            fail VxspLowerError(pos: pos, reason: "template literal type is not supported in Phase-A schema lowering")
        }
        .String | .TemplateNoSub {
            tok := try cur.Advance()
            s := try cur.CookStringTok(tok)
            sid := try self.store.InternStr(ctx.a, s)
            var v := VxVal.OfKind(VxValKind.StrLit)
            v.str_id = sid
            return try self.store.Add(v)
        }
        .Number {
            tok := try cur.Advance()
            nv := NumericValue(cur.bytes, tok)
            if math.IsNan(nv) || math.IsInf(nv) {
                fail VxspLowerError(pos: pos, reason: "non-finite numeric literal in schema type")
            }
            var v := VxVal.OfKind(VxValKind.NumLit)
            v.num_val = nv
            return try self.store.Add(v)
        }
        .Minus {
            _ = try cur.Advance()
            if cur.cur.kind != TokenKind.Number {
                fail VxspLowerError(pos: cur.AbsPos(cur.cur), reason: "expected numeric literal after '-' in schema type")
            }
            tok := try cur.Advance()
            nv := -NumericValue(cur.bytes, tok)
            if math.IsNan(nv) || math.IsInf(nv) {
                fail VxspLowerError(pos: pos, reason: "non-finite numeric literal in schema type")
            }
            var v := VxVal.OfKind(VxValKind.NumLit)
            v.num_val = nv
            return try self.store.Add(v)
        }
        .LBrace { return try self.EvalObjectOrMapped(ctx, resolver, cur, depth) }
        .LBracket { return try self.EvalTuple(ctx, resolver, cur, depth) }
        .LParen { return try self.EvalParenOrFn(ctx, resolver, cur, depth) }
        _ { fail VxspLowerError(pos: pos, reason: "unexpected token in TypeScript schema type") }
    }
}

VxEvaluator.EvalParenOrFn[R: VxTypeResolver](mut self, ctx: VxEvalCtx into self, resolver: mut R, cur: mut VxTypeCursor, depth: int): VxspError!u32 {
    pos := cur.AbsPos(cur.cur)
    _ = try cur.Advance() // '('
    if cur.cur.kind == TokenKind.RParen || cur.cur.kind == TokenKind.DotDotDot {
        fail VxspLowerError(pos: pos, reason: "function type is not supported in Phase-A schema lowering")
    }
    // Peek for parameter list `(x: T)` / `(x?: T)`.
    if cur.cur.kind == TokenKind.Ident || cur.cur.kind == TokenKind.KwThis {
        m := cur.Mark()
        _ = try cur.Advance()
        is_param := cur.cur.kind == TokenKind.Colon || cur.cur.kind == TokenKind.Question || cur.cur.kind == TokenKind.Comma
        cur.Rewind(m)
        if is_param {
            fail VxspLowerError(pos: pos, reason: "function type is not supported in Phase-A schema lowering")
        }
    }
    inner := try self.EvalType(ctx, resolver, cur, true, depth + 1)
    _ = try cur.Expect(TokenKind.RParen)
    if cur.cur.kind == TokenKind.Arrow {
        fail VxspLowerError(pos: pos, reason: "function type is not supported in Phase-A schema lowering")
    }
    return inner
}

VxEvaluator.EvalTuple[R: VxTypeResolver](mut self, ctx: VxEvalCtx into self, resolver: mut R, cur: mut VxTypeCursor, depth: int): VxspError!u32 {
    _ = try cur.Expect(TokenKind.LBracket)
    var elems := List[u32].New(ctx.a)
    for cur.cur.kind != TokenKind.RBracket {
        if cur.cur.kind == TokenKind.Eof {
            fail VxspLowerError(pos: cur.AbsPos(cur.cur), reason: "unterminated tuple type")
        }
        if cur.cur.kind == TokenKind.DotDotDot {
            fail VxspLowerError(pos: cur.AbsPos(cur.cur), reason: "variadic/rest tuple element is not supported in Phase-A schema lowering")
        }
        // Optional tuple element label `name: T` (reject `name?: T`).
        if cur.cur.kind == TokenKind.Ident || cur.cur.kind.IsKeyword() {
            m := cur.Mark()
            _ = try cur.Advance()
            if cur.cur.kind == TokenKind.Question {
                _ = try cur.Advance()
                if cur.cur.kind == TokenKind.Colon {
                    fail VxspLowerError(pos: cur.AbsPos(cur.cur), reason: "optional tuple element is not supported in Phase-A schema lowering")
                }
                cur.Rewind(m)
            } else if cur.cur.kind == TokenKind.Colon {
                _ = try cur.Advance()
            } else {
                cur.Rewind(m)
            }
        }
        ev := try self.EvalType(ctx, resolver, cur, true, depth + 1)
        if cur.cur.kind == TokenKind.Question {
            fail VxspLowerError(pos: cur.AbsPos(cur.cur), reason: "optional tuple element is not supported in Phase-A schema lowering")
        }
        try elems.Push(ev)
        if cur.cur.kind != TokenKind.Comma {
            break
        }
        _ = try cur.Advance()
    }
    _ = try cur.Expect(TokenKind.RBracket)
    start := Trunc[u32](Cast[u64](self.store.elems.Len()))
    for e in elems.Items() {
        try self.store.elems.Push(e)
    }
    var tup := VxVal.OfKind(VxValKind.Tuple)
    tup.list_start = start
    tup.list_len = Trunc[u32](Cast[u64](elems.Len()))
    return try self.store.Add(tup)
}

VxCursorIsMappedType(cur: mut VxTypeCursor): bool {
    m := cur.Mark()
    _ = cur.Advance() else {
        cur.Rewind(m)
        return false
    }
    if cur.cur.kind == TokenKind.Plus || cur.cur.kind == TokenKind.Minus {
        cur.Rewind(m)
        return true
    }
    if cur.cur.kind == TokenKind.Ident && cur.IsContextual(cur.cur, "readonly") {
        _ = cur.Advance() else {
            cur.Rewind(m)
            return false
        }
    }
    if cur.cur.kind != TokenKind.LBracket {
        cur.Rewind(m)
        return false
    }
    _ = cur.Advance() else {
        cur.Rewind(m)
        return false
    }
    if cur.cur.kind != TokenKind.Ident {
        cur.Rewind(m)
        return false
    }
    _ = cur.Advance() else {
        cur.Rewind(m)
        return false
    }
    is_in := cur.cur.kind == TokenKind.KwIn
    cur.Rewind(m)
    return is_in
}

VxEvaluator.EvalObjectOrMapped[R: VxTypeResolver](mut self, ctx: VxEvalCtx into self, resolver: mut R, cur: mut VxTypeCursor, depth: int): VxspError!u32 {
    if VxCursorIsMappedType(cur) {
        fail VxspLowerError(pos: cur.AbsPos(cur.cur), reason: "mapped type '{ [K in ...]: ... }' is not supported in Phase-A schema lowering")
    }
    var obj_fields := List[VxValField].New(ctx.a)
    try self.ParseObjectBodyInto(ctx, resolver, cur, mut obj_fields, depth)
    if obj_fields.Len() == 1 && self.store.Str(obj_fields.Items()[0].name_id) == "__vxBrand" {
        return try self.store.Add(VxVal.OfKind(VxValKind.BrandMarker))
    }
    return try self.MakeSortedObject(ctx.a, obj_fields.Items(), false)
}

VxEvaluator.ParseObjectBodyInto[R: VxTypeResolver](
    mut self,
    ctx: VxEvalCtx into self,
    resolver: mut R,
    cur: mut VxTypeCursor,
    out: mut List[VxValField],
    depth: int,
): VxspError!void {
    _ = try cur.Expect(TokenKind.LBrace)
    for cur.cur.kind != TokenKind.RBrace {
        if cur.cur.kind == TokenKind.Eof {
            fail VxspLowerError(pos: cur.AbsPos(cur.cur), reason: "unterminated object type literal")
        }
        mpos := cur.AbsPos(cur.cur)
        if cur.cur.kind == TokenKind.LParen || cur.cur.kind == TokenKind.Lt {
            fail VxspLowerError(pos: mpos, reason: "call signature in object type is not supported in Phase-A schema lowering")
        }
        if cur.cur.kind == TokenKind.KwNew {
            m := cur.Mark()
            _ = try cur.Advance()
            is_ctor := cur.cur.kind == TokenKind.LParen || cur.cur.kind == TokenKind.Lt
            cur.Rewind(m)
            if is_ctor {
                fail VxspLowerError(pos: mpos, reason: "construct signature in object type is not supported in Phase-A schema lowering")
            }
        }
        // Optional `readonly` modifier (unless followed by `:`, `?`, `;`, `,`, `}` meaning property named `readonly`).
        if cur.cur.kind == TokenKind.Ident && cur.IsContextual(cur.cur, "readonly") {
            m := cur.Mark()
            _ = try cur.Advance()
            is_mod := cur.cur.kind != TokenKind.Colon && cur.cur.kind != TokenKind.Question &&
                cur.cur.kind != TokenKind.Semicolon && cur.cur.kind != TokenKind.Comma && cur.cur.kind != TokenKind.RBrace
            if !is_mod {
                cur.Rewind(m)
            }
        }
        if cur.cur.kind == TokenKind.LBracket {
            fail VxspLowerError(pos: cur.AbsPos(cur.cur), reason: "index signature or computed property in object type is not supported in Phase-A schema lowering")
        }
        var fname: str = ""
        if cur.cur.kind == TokenKind.String {
            tok := try cur.Advance()
            fname = try cur.CookStringTok(tok)
        } else if cur.cur.kind == TokenKind.Ident || cur.cur.kind.IsKeyword() {
            tok := try cur.Advance()
            fname = try cur.CookIdentName(tok)
        } else {
            fail VxspLowerError(pos: cur.AbsPos(cur.cur), reason: "unsupported property key in object type")
        }
        fname_id := try self.store.InternStr(ctx.a, fname)
        var is_opt := false
        if cur.cur.kind == TokenKind.Question {
            is_opt = true
            _ = try cur.Advance()
        }
        if cur.cur.kind == TokenKind.LParen || cur.cur.kind == TokenKind.Lt {
            fail VxspLowerError(pos: mpos, reason: "method signature in object type is not supported in Phase-A schema lowering")
        }
        _ = try cur.Expect(TokenKind.Colon)
        var fval := try self.EvalType(ctx, resolver, cur, true, depth + 1)
        // Unwrap outer `Optional` from `T | undefined` onto `is_opt` so we never double-wrap `Optional`.
        fv := self.store.Get(fval)
        if fv.kind == VxValKind.Optional {
            is_opt = true
            fval = fv.child_idx
        }
        try VxUpsertField(out, VxValField(name_id: fname_id, val_idx: fval, optional: is_opt))
        if cur.cur.kind == TokenKind.Semicolon || cur.cur.kind == TokenKind.Comma {
            _ = try cur.Advance()
        } else if cur.cur.kind != TokenKind.RBrace && !cur.cur.HasNewlineBefore() {
            fail VxspLowerError(pos: cur.AbsPos(cur.cur), reason: "expected ';', ',', or '}' after object property type")
        }
    }
    _ = try cur.Expect(TokenKind.RBrace)
}

VxUpsertField(dst_fields: mut List[VxValField], nf: VxValField): OutOfMemory!void {
    items := dst_fields.ItemsMut()
    for i in 0..items.Len() {
        if items[i].name_id == nf.name_id {
            items[i] = nf
            return
        }
    }
    try dst_fields.Push(nf)
}

VxEvaluator.MakeSortedObject(mut self, a: &Arena, raw: []VxValField, reject_unknown: bool): VxspError!u32 {
    n := raw.Len()
    order := try a.Slice[int](n)
    for i in 0..n {
        order[i] = i
    }
    for i in 1..n {
        cur := order[i]
        cur_name_id := raw[cur].name_id
        var j := i
        for j > 0 && self.store.CompareIds(raw[order[j - 1]].name_id, cur_name_id) > 0 {
            order[j] = order[j - 1]
            j -= 1
        }
        order[j] = cur
    }
    start := Trunc[u32](Cast[u64](self.store.val_fields.Len()))
    for i in 0..n {
        try self.store.val_fields.Push(raw[order[i]])
    }
    var obj := VxVal.OfKind(VxValKind.Object)
    obj.list_start = start
    obj.list_len = Trunc[u32](Cast[u64](n))
    obj.reject_unknown = reject_unknown
    return try self.store.Add(obj)
}

VxCheckIntF64(v: f64): ?i64 {
    if math.IsNan(v) || math.IsInf(v) || math.Floor(v) != v || v < -VxMaxSafeIntF64 || v > VxMaxSafeIntF64 {
        return none
    }
    return some(Cast[i64](v))
}

VxCheckNonNegU32F64(v: f64): ?u32 {
    if math.IsNan(v) || math.IsInf(v) || math.Floor(v) != v || v < 0.0 || v > VxMaxU32AsF64 {
        return none
    }
    return some(Cast[u32](v))
}

VxEvaluator.CollectKeyIds(&self, pos: u32, val_idx: u32, out: mut List[u32]): VxspError!void {
    v := self.store.Get(val_idx)
    if v.kind == VxValKind.StrLit {
        try out.Push(v.str_id)
        return
    }
    if v.kind == VxValKind.EnumStr {
        s0 := Cast[int](v.list_start)
        sn := Cast[int](v.list_len)
        strs := self.store.strs.Items()
        for i in 0..sn {
            try out.Push(strs[s0 + i])
        }
        return
    }
    fail VxspLowerError(pos: pos, reason: "expected string literal or string-literal union as key type argument")
}

VxU32InList(items: []u32, needle: u32): bool {
    for s in items {
        if s == needle {
            return true
        }
    }
    return false
}

VxEvaluator.EvalTypeRef[R: VxTypeResolver](mut self, ctx: VxEvalCtx into self, resolver: mut R, cur: mut VxTypeCursor, depth: int): VxspError!u32 {
    pos := cur.AbsPos(cur.cur)
    name_tok := try cur.Advance()
    name := try ctx.a.Dup(try cur.CookIdentName(name_tok))
    var ns_parts := List[str].New(ctx.a)
    if cur.cur.kind == TokenKind.Dot {
        try ns_parts.Push(name)
        for cur.cur.kind == TokenKind.Dot {
            _ = try cur.Advance()
            if cur.cur.kind != TokenKind.Ident && !cur.cur.kind.IsKeyword() {
                fail VxspLowerError(pos: cur.AbsPos(cur.cur), reason: "expected type identifier after '.' in qualified type reference")
            }
            mtok := try cur.Advance()
            try ns_parts.Push(try ctx.a.Dup(try cur.CookIdentName(mtok)))
        }
    }
    var targs := List[u32].New(ctx.a)
    if cur.cur.kind == TokenKind.Lt && !cur.cur.HasNewlineBefore() {
        _ = try cur.Advance()
        for {
            try targs.Push(try self.EvalType(ctx, resolver, cur, true, depth + 1))
            if cur.cur.kind != TokenKind.Comma {
                break
            }
            _ = try cur.Advance()
            if cur.AtGt() {
                break
            }
        }
        try cur.ExpectGt()
    }
    args := targs.Items()
    if ns_parts.Len() > 1 {
        return try self.EvalQualifiedTypeRef(ctx, resolver, pos, ns_parts.Items(), args, depth + 1)
    }

    // 1. Bound generic type parameter from an enclosing `type` / `interface` declaration.
    name_id := try self.store.InternStr(ctx.a, name)
    if bound := self.LookupBinding(name_id) {
        if args.Len() != 0 {
            fail VxspLowerError(pos: pos, reason: "type parameter does not accept type arguments")
        }
        return bound
    }

    // 2. Built-in TypeScript primitives.
    if name == "string" {
        if args.Len() != 0 { fail VxspLowerError(pos: pos, reason: "'string' takes no type arguments") }
        return try self.store.Add(VxVal.Prim(VxPlanTag.Str))
    }
    if name == "number" {
        if args.Len() != 0 { fail VxspLowerError(pos: pos, reason: "'number' takes no type arguments") }
        return try self.store.Add(VxVal.Prim(VxPlanTag.F64))
    }
    if name == "boolean" {
        if args.Len() != 0 { fail VxspLowerError(pos: pos, reason: "'boolean' takes no type arguments") }
        return try self.store.Add(VxVal.Prim(VxPlanTag.Bool))
    }
    if name == "null" {
        if args.Len() != 0 { fail VxspLowerError(pos: pos, reason: "'null' takes no type arguments") }
        return try self.store.Add(VxVal.Prim(VxPlanTag.Null))
    }
    if name == "undefined" {
        if args.Len() != 0 { fail VxspLowerError(pos: pos, reason: "'undefined' takes no type arguments") }
        return try self.store.Add(VxVal.OfKind(VxValKind.Undefined))
    }
    if name == "unknown" || name == "any" {
        if args.Len() != 0 { fail VxspLowerError(pos: pos, reason: "'unknown'/'any' takes no type arguments") }
        return try self.store.Add(VxVal.Prim(VxPlanTag.AnyJson))
    }

    // 3. Same-file `interface` / `type` declarations or non-`velox/types` imports take precedence
    //    over built-in Velox refinements and TS utility types.
    if try self.HasUserDecl(ctx.a, ctx.scope_idx, name) {
        return try self.EvalLocalDecl(ctx, resolver, pos, name, args, depth + 1)
    }

    // 4. Built-in Velox branded refinements (`velox/types`).
    if built := try self.TryEvalVxRefinement(ctx.a, pos, name, args) {
        return built
    }

    // 5. Built-in TypeScript structural containers & utility types.
    if util := try self.TryEvalTsUtility(ctx.a, pos, name, args) {
        return util
    }

    // 6. Cross-file `import type` resolution (including aliased `velox/types` imports).
    return try self.EvalLocalDecl(ctx, resolver, pos, name, args, depth + 1)
}

// True iff `name` is declared locally in `scope_idx` or imported from a module other than `"velox/types"`.
VxEvaluator.HasUserDecl(mut self, a: &Arena, scope_idx: int, name: str): VxspError!bool {
    decls := self.scopes.Items()[scope_idx].decls
    for i in 0..decls.Len() {
        if decls[i].name == name {
            return true
        }
    }
    if imp := try self.FindScopeImport(a, scope_idx, name) {
        if imp.specifier != "velox/types" {
            return true
        }
    }
    return false
}

VxEvaluator.TryEvalVxRefinement(mut self, a: &Arena, pos: u32, name: str, args: []u32): VxspError!?u32 {
    if name == "Uuid" {
        if args.Len() != 0 { fail VxspLowerError(pos: pos, reason: "'Uuid' takes no type arguments") }
        return some(try self.store.Add(VxVal.Prim(VxPlanTag.Uuid)))
    }
    if name == "Email" {
        if args.Len() != 0 { fail VxspLowerError(pos: pos, reason: "'Email' takes no type arguments") }
        return some(try self.store.Add(VxVal.Prim(VxPlanTag.Email)))
    }
    if name == "IsoDate" {
        if args.Len() != 0 { fail VxspLowerError(pos: pos, reason: "'IsoDate' takes no type arguments") }
        return some(try self.store.Add(VxVal.Prim(VxPlanTag.IsoDate)))
    }
    if name == "UrlStr" {
        if args.Len() != 0 { fail VxspLowerError(pos: pos, reason: "'UrlStr' takes no type arguments") }
        return some(try self.store.Add(VxVal.Prim(VxPlanTag.Url)))
    }
    if name == "Bytes" || name == "Base64Bytes" {
        if args.Len() != 0 { fail VxspLowerError(pos: pos, reason: "'Bytes' takes no type arguments") }
        return some(try self.store.Add(VxVal.Prim(VxPlanTag.Bytes)))
    }
    if name == "Int" {
        if args.Len() != 0 { fail VxspLowerError(pos: pos, reason: "'Int' takes no type arguments") }
        return some(try self.store.Add(VxVal.Prim(VxPlanTag.I64)))
    }
    if name == "IntRange" {
        if args.Len() != 2 { fail VxspLowerError(pos: pos, reason: "'IntRange<Min, Max>' requires 2 integer literal arguments") }
        a0 := self.store.Get(args[0])
        a1 := self.store.Get(args[1])
        if a0.kind != VxValKind.NumLit || a1.kind != VxValKind.NumLit {
            fail VxspLowerError(pos: pos, reason: "'IntRange<Min, Max>' bounds must be numeric literals")
        }
        lo := VxCheckIntF64(a0.num_val) else {
            fail VxspLowerError(pos: pos, reason: "'IntRange' min bound must be a finite integer")
        }
        hi := VxCheckIntF64(a1.num_val) else {
            fail VxspLowerError(pos: pos, reason: "'IntRange' max bound must be a finite integer")
        }
        if lo > hi { fail VxspLowerError(pos: pos, reason: "'IntRange' min bound exceeds max bound") }
        var v := VxVal.Prim(VxPlanTag.I64)
        v.flags = VxConstraintHasMinI64 | VxConstraintHasMaxI64
        v.min_i64 = lo
        v.max_i64 = hi
        return some(try self.store.Add(v))
    }
    if name == "FloatRange" {
        if args.Len() != 2 { fail VxspLowerError(pos: pos, reason: "'FloatRange<Min, Max>' requires 2 numeric literal arguments") }
        a0 := self.store.Get(args[0])
        a1 := self.store.Get(args[1])
        if a0.kind != VxValKind.NumLit || a1.kind != VxValKind.NumLit {
            fail VxspLowerError(pos: pos, reason: "'FloatRange<Min, Max>' bounds must be numeric literals")
        }
        if a0.num_val > a1.num_val { fail VxspLowerError(pos: pos, reason: "'FloatRange' min bound exceeds max bound") }
        var v := VxVal.Prim(VxPlanTag.F64)
        v.flags = VxConstraintHasMinF64 | VxConstraintHasMaxF64
        v.min_f64 = a0.num_val
        v.max_f64 = a1.num_val
        return some(try self.store.Add(v))
    }
    if name == "MinLen" {
        if args.Len() != 1 { fail VxspLowerError(pos: pos, reason: "'MinLen<N>' requires 1 non-negative integer argument") }
        a0 := self.store.Get(args[0])
        if a0.kind != VxValKind.NumLit { fail VxspLowerError(pos: pos, reason: "'MinLen<N>' bound must be a numeric literal") }
        n := VxCheckNonNegU32F64(a0.num_val) else {
            fail VxspLowerError(pos: pos, reason: "'MinLen<N>' bound must be a non-negative integer")
        }
        var v := VxVal.Prim(VxPlanTag.Str)
        v.flags = VxConstraintHasMinLen
        v.min_len = n
        v.is_len_refinement = true
        return some(try self.store.Add(v))
    }
    if name == "MaxLen" {
        if args.Len() != 1 { fail VxspLowerError(pos: pos, reason: "'MaxLen<N>' requires 1 non-negative integer argument") }
        a0 := self.store.Get(args[0])
        if a0.kind != VxValKind.NumLit { fail VxspLowerError(pos: pos, reason: "'MaxLen<N>' bound must be a numeric literal") }
        n := VxCheckNonNegU32F64(a0.num_val) else {
            fail VxspLowerError(pos: pos, reason: "'MaxLen<N>' bound must be a non-negative integer")
        }
        var v := VxVal.Prim(VxPlanTag.Str)
        v.flags = VxConstraintHasMaxLen
        v.max_len = n
        v.is_len_refinement = true
        return some(try self.store.Add(v))
    }
    if name == "MinBytes" {
        if args.Len() != 1 { fail VxspLowerError(pos: pos, reason: "'MinBytes<N>' requires 1 non-negative integer argument") }
        a0 := self.store.Get(args[0])
        if a0.kind != VxValKind.NumLit { fail VxspLowerError(pos: pos, reason: "'MinBytes<N>' bound must be a numeric literal") }
        n := VxCheckNonNegU32F64(a0.num_val) else {
            fail VxspLowerError(pos: pos, reason: "'MinBytes<N>' bound must be a non-negative integer")
        }
        var v := VxVal.Prim(VxPlanTag.Str)
        v.flags = VxConstraintHasMinBytes
        v.min_bytes = n
        v.is_bytes_refinement = true
        return some(try self.store.Add(v))
    }
    if name == "MaxBytes" {
        if args.Len() != 1 { fail VxspLowerError(pos: pos, reason: "'MaxBytes<N>' requires 1 non-negative integer argument") }
        a0 := self.store.Get(args[0])
        if a0.kind != VxValKind.NumLit { fail VxspLowerError(pos: pos, reason: "'MaxBytes<N>' bound must be a numeric literal") }
        n := VxCheckNonNegU32F64(a0.num_val) else {
            fail VxspLowerError(pos: pos, reason: "'MaxBytes<N>' bound must be a non-negative integer")
        }
        var v := VxVal.Prim(VxPlanTag.Str)
        v.flags = VxConstraintHasMaxBytes
        v.max_bytes = n
        v.is_bytes_refinement = true
        return some(try self.store.Add(v))
    }
    if name == "Pattern" {
        if args.Len() != 1 { fail VxspLowerError(pos: pos, reason: "'Pattern<Rx>' requires 1 string literal argument") }
        a0 := self.store.Get(args[0])
        if a0.kind != VxValKind.StrLit { fail VxspLowerError(pos: pos, reason: "'Pattern<Rx>' argument must be a string literal") }
        var v := VxVal.Prim(VxPlanTag.RegexStr)
        v.str_id = a0.str_id
        return some(try self.store.Add(v))
    }
    if name == "Strict" {
        if args.Len() != 1 { fail VxspLowerError(pos: pos, reason: "'Strict<T>' requires 1 type argument") }
        return some(try self.MarkStrict(a, pos, args[0]))
    }
    return none
}

VxEvaluator.MarkStrict(mut self, a: &Arena, pos: u32, idx: u32): VxspError!u32 {
    v := self.store.Get(idx)
    if v.kind == VxValKind.Object {
        var copy := v
        copy.reject_unknown = true
        return try self.store.Add(copy)
    }
    if v.kind == VxValKind.DiscrimUnion {
        s0 := Cast[int](v.list_start)
        sn := Cast[int](v.list_len)
        var new_arms := List[VxValArm].New(a)
        for i in 0..sn {
            arm := self.store.arms.Items()[s0 + i]
            strict_obj := try self.MarkStrict(a, pos, arm.obj_val_idx)
            try new_arms.Push(VxValArm(tag_id: arm.tag_id, obj_val_idx: strict_obj))
        }
        astart := Trunc[u32](Cast[u64](self.store.arms.Len()))
        for na in new_arms.Items() {
            try self.store.arms.Push(na)
        }
        var u := self.store.Get(idx)
        u.list_start = astart
        u.list_len = Trunc[u32](Cast[u64](new_arms.Len()))
        return try self.store.Add(u)
    }
    fail VxspLowerError(pos: pos, reason: "'Strict<T>' requires an object or discriminated union type")
}

VxEvaluator.TryEvalTsUtility(mut self, a: &Arena, pos: u32, name: str, args: []u32): VxspError!?u32 {
    if name == "Array" || name == "ReadonlyArray" {
        if args.Len() != 1 { fail VxspLowerError(pos: pos, reason: "'Array<T>' requires 1 type argument") }
        var arr := VxVal.OfKind(VxValKind.Array)
        arr.child_idx = args[0]
        return some(try self.store.Add(arr))
    }
    if name == "Readonly" {
        if args.Len() != 1 { fail VxspLowerError(pos: pos, reason: "'Readonly<T>' requires 1 type argument") }
        return some(args[0])
    }
    if name == "NonNullable" {
        if args.Len() != 1 { fail VxspLowerError(pos: pos, reason: "'NonNullable<T>' requires 1 type argument") }
        var cur_i := args[0]
        for {
            cv := self.store.Get(cur_i)
            if cv.kind == VxValKind.Nullable || cv.kind == VxValKind.Optional {
                cur_i = cv.child_idx
            } else {
                break
            }
        }
        return some(cur_i)
    }
    if name == "Partial" || name == "Required" {
        if args.Len() != 1 { fail VxspLowerError(pos: pos, reason: "'Partial<T>'/'Required<T>' requires 1 type argument") }
        target := self.store.Get(args[0])
        if target.kind != VxValKind.Object {
            fail VxspLowerError(pos: pos, reason: "'Partial<T>'/'Required<T>' target must resolve to an object type")
        }
        make_opt := name == "Partial"
        f0 := Cast[int](target.list_start)
        fn_len := Cast[int](target.list_len)
        reject_unk := target.reject_unknown
        var out := List[VxValField].New(a)
        for i in 0..fn_len {
            f := self.store.val_fields.Items()[f0 + i]
            try out.Push(VxValField(name_id: f.name_id, val_idx: f.val_idx, optional: make_opt))
        }
        return some(try self.MakeSortedObject(a, out.Items(), reject_unk))
    }
    if name == "Pick" || name == "Omit" {
        if args.Len() != 2 { fail VxspLowerError(pos: pos, reason: "'Pick<T, K>'/'Omit<T, K>' requires 2 type arguments") }
        target := self.store.Get(args[0])
        if target.kind != VxValKind.Object {
            fail VxspLowerError(pos: pos, reason: "'Pick<T, K>'/'Omit<T, K>' target must resolve to an object type")
        }
        f0 := Cast[int](target.list_start)
        fn_len := Cast[int](target.list_len)
        reject_unk := target.reject_unknown
        var keys := List[u32].New(a)
        try self.CollectKeyIds(pos, args[1], mut keys)
        is_pick := name == "Pick"
        if is_pick {
            for k in keys.Items() {
                var found := false
                for i in 0..fn_len {
                    if self.store.val_fields.Items()[f0 + i].name_id == k {
                        found = true
                        break
                    }
                }
                if !found {
                    fail VxspLowerError(pos: pos, reason: "'Pick<T, K>' references a property not present on T")
                }
            }
        }
        var out := List[VxValField].New(a)
        for i in 0..fn_len {
            f := self.store.val_fields.Items()[f0 + i]
            in_k := VxU32InList(keys.Items(), f.name_id)
            if (is_pick && in_k) || (!is_pick && !in_k) {
                try out.Push(f)
            }
        }
        return some(try self.MakeSortedObject(a, out.Items(), reject_unk))
    }
    if name == "Record" {
        if args.Len() != 2 { fail VxspLowerError(pos: pos, reason: "'Record<K, V>' requires 2 type arguments") }
        kv := self.store.Get(args[0])
        vv := self.store.Get(args[1])
        if kv.kind == VxValKind.Primitive && kv.tag == VxPlanTag.Str && vv.kind == VxValKind.Primitive && vv.tag == VxPlanTag.AnyJson {
            return some(try self.store.Add(VxVal.Prim(VxPlanTag.AnyJson)))
        }
        var keys := List[u32].New(a)
        try self.CollectKeyIds(pos, args[0], mut keys)
        var out := List[VxValField].New(a)
        for k in keys.Items() {
            try VxUpsertField(mut out, VxValField(name_id: k, val_idx: args[1], optional: false))
        }
        return some(try self.MakeSortedObject(a, out.Items(), false))
    }
    return none
}
