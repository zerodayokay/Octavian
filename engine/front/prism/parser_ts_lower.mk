// Why: Lowers runtime TypeScript constructs (`enum`, `const enum`, `namespace`, parameter properties, `import =` / `export =`, and `@decorator` syntax) into standard ECMAScript AST nodes.
// What: `EnumConstVal`, `Parser.TsSkipDecorators`, `Parser.ParseTsImportEquals`, `Parser.ParseTsExportEquals`, `Parser.ParseTsEnumDecl`, `Parser.TryInlineConstEnum`, `Parser.ParseTsNamespaceDecl`, and `Parser.InjectTsParamProps`.
// How: Evaluates constant enum expressions and builds synthetic IIFE/assignment/property AST nodes directly in the active `BodyBuilder` so downstream scope analysis and bytecode generation need no TS-specific opcodes.

import std.math

// Result of evaluating a TypeScript constant enum expression.
struct EnumConstVal {
    is_str: bool
    num_val: f64
    str_lit: u32
}

// ECMA-262 7.1.6 `ToInt32` for constant enum bitwise folding.
TsEnumToInt32(x: f64): i32 {
    return math.WrapI32(x)
}

// ECMA-262 7.1.7 `ToUint32` for constant enum unsigned shift folding.
TsEnumToUint32(x: f64): u32 {
    return math.WrapU32(x)
}

// --- Synthetic AST builders (preserving source byte positions) ---

Parser.TsIdentNode(mut self, atom: u32, pos: u32): OutOfMemory!u32 {
    return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.IdentRef, flags: 0, pos: pos, a: atom, b: 0))
}

Parser.TsBindingIdentNode(mut self, atom: u32, pos: u32): OutOfMemory!u32 {
    return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.BindingIdent, flags: 0, pos: pos, a: atom, b: 0))
}

Parser.TsNumNode(mut self, val: f64, pos: u32): OutOfMemory!u32 {
    lidx := try self.out.lits.AddNumber(NumberLit(val: val, start: pos, len: 0))
    return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.LiteralNum, flags: 0, pos: pos, a: lidx, b: 0))
}

Parser.TsStrNodeFromBytes(mut self, bytes: []u8, pos: u32): OutOfMemory!u32 {
    copied := try CopyBytesToArena(self.a, bytes)
    lidx := try self.out.lits.AddString(StringLit(cooked: copied, has_legacy_octal: false, has_escape: false))
    return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.LiteralStr, flags: 0, pos: pos, a: lidx, b: 0))
}

Parser.TsStrNodeFromStr(mut self, s: str, pos: u32): OutOfMemory!u32 {
    return try self.TsStrNodeFromBytes(s.AsBytes(), pos)
}

Parser.TsBoolNode(mut self, v: bool, pos: u32): OutOfMemory!u32 {
    return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.LiteralBool, flags: 0, pos: pos, a: if v { 1 } else { 0 }, b: 0))
}

Parser.TsNullNode(mut self, pos: u32): OutOfMemory!u32 {
    return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.LiteralNull, flags: 0, pos: pos, a: 0, b: 0))
}

Parser.TsMemberNode(mut self, obj: u32, prop_atom: u32, pos: u32): OutOfMemory!u32 {
    return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.MemberExpr, flags: 0, pos: pos, a: obj, b: prop_atom))
}

Parser.TsKeyedMemberNode(mut self, obj: u32, key: u32, pos: u32): OutOfMemory!u32 {
    return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.KeyedMemberExpr, flags: 0, pos: pos, a: obj, b: key))
}

Parser.TsAssignNode(mut self, lhs: u32, rhs: u32, pos: u32): OutOfMemory!u32 {
    b := self.CurBodyMut()
    ex := try b.PushExtra(AstOpEq)
    _ = try b.PushExtra(lhs)
    _ = try b.PushExtra(rhs)
    return try b.AddNode(AstNode(kind: NodeKind.AssignExpr, flags: 0, pos: pos, a: ex, b: 0))
}

Parser.TsLogicalOrNode(mut self, lhs: u32, rhs: u32, pos: u32): OutOfMemory!u32 {
    b := self.CurBodyMut()
    ex := try b.PushExtra(TokenKindToOpCode(TokenKind.PipePipe))
    _ = try b.PushExtra(lhs)
    _ = try b.PushExtra(rhs)
    return try b.AddNode(AstNode(kind: NodeKind.LogicalExpr, flags: 0, pos: pos, a: ex, b: 0))
}

Parser.TsCallNode(mut self, callee: u32, args: []u32, pos: u32): OutOfMemory!u32 {
    b := self.CurBodyMut()
    span := try b.PushExtra(Trunc[u32](args.Len()))
    _ = try b.PushExtraSlice(args)
    return try b.AddNode(AstNode(kind: NodeKind.CallExpr, flags: 0, pos: pos, a: callee, b: span))
}

Parser.TsExprStmtNode(mut self, expr: u32, pos: u32): OutOfMemory!u32 {
    return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.ExprStmt, flags: 0, pos: pos, a: expr, b: 0))
}

Parser.TsEmptyObjNode(mut self, pos: u32): OutOfMemory!u32 {
    b := self.CurBodyMut()
    ex := Trunc[u32](b.extra.Len())
    return try b.AddNode(AstNode(kind: NodeKind.ObjectExpr, flags: 0, pos: pos, a: ex, b: 0))
}

Parser.TsSingleDeclNode(mut self, is_const: bool, name_atom: u32, init_node: u32, pos: u32): OutOfMemory!u32 {
    pat := try self.TsBindingIdentNode(name_atom, pos)
    item := try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.DeclItem, flags: 0, pos: pos, a: pat, b: init_node))
    span := try self.CurBodyMut().PushExtra(1)
    _ = try self.CurBodyMut().PushExtra(item)
    return try self.CurBodyMut().AddNode(AstNode(
        kind: if is_const { NodeKind.LexicalDecl } else { NodeKind.VarDecl },
        flags: if is_const { NodeFlagConst } else { 0 },
        pos: pos,
        a: span,
        b: 0,
    ))
}

// --- Decorators erasure (`@dec`, `@a.b(x)`, `@(expr)`) ---

Parser.TsSkipDecorators(mut self): ParseResultError!void {
    for self.cur.kind == TokenKind.At {
        _ = try self.Advance(LexGoal.Div) // '@'
        if self.cur.kind == TokenKind.LParen {
            try self.TsSkipBalanced()
        } else if self.cur.kind == TokenKind.Ident || self.cur.kind.IsKeyword() {
            _ = try self.Advance(LexGoal.Div)
        } else {
            fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
        }
        for {
            if self.cur.kind == TokenKind.Dot {
                _ = try self.Advance(LexGoal.Div)
                if self.cur.kind != TokenKind.Ident && !self.cur.kind.IsKeyword() {
                    fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
                }
                _ = try self.Advance(LexGoal.Div)
            } else if self.cur.kind == TokenKind.Lt && self.TsTryTypeArgsInExpr() {
                continue
            } else if self.cur.kind == TokenKind.LParen && !self.cur.HasNewlineBefore() {
                try self.TsSkipBalanced()
            } else if self.cur.kind == TokenKind.LBracket && !self.cur.HasNewlineBefore() {
                try self.TsSkipBalanced()
            } else {
                break
            }
        }
    }
}

// --- `import x = require("m")` / `import x = A.B` and `export = expr` ---

// True when `self.cur` is `import` followed by `Ident =` (TypeScript import-equals declaration).
Parser.TsLookaheadIsImportEquals(mut self): bool {
    m := self.Mark()
    _ = self.Advance(LexGoal.Div) else {
        self.Rewind(m)
        return false
    }
    var ok := false
    if self.cur.kind == TokenKind.Ident {
        next := self.PeekToken()
        ok = next.kind == TokenKind.Eq
    }
    self.Rewind(m)
    return ok
}

// Parses `import x = require("m");` or `import x = A.B.C;`, with `self.cur` at `x`.
// Lowers to `const x = require("m");` or `const x = A.B.C;`. When `wrap_export` is true (module
// `export import x = ...`), wraps the declaration in `ExportDecl` and records the export.
Parser.ParseTsImportEquals(mut self, start_pos: u32, wrap_export: bool): ParseResultError!u32 {
    ntok := try self.Advance(LexGoal.Div)
    name_atom := try self.CookContextIdentAtom(ntok, true, false)
    _ = try self.Expect(TokenKind.Eq, LexGoal.Div)
    var rhs: u32 = 0
    if self.IsContextual(self.cur, "require") && self.PeekToken().kind == TokenKind.LParen {
        rtok := try self.Advance(LexGoal.Div) // 'require'
        _ = try self.Advance(LexGoal.RegExp)  // '('
        spec_lit := try self.ParseModuleSpecifierLit()
        _ = try self.Expect(TokenKind.RParen, LexGoal.Div)
        req_atom := try self.out.atoms.Intern("require")
        callee := try self.TsIdentNode(req_atom, rtok.start)
        arg := try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.LiteralStr, flags: 0, pos: rtok.start, a: spec_lit, b: 0))
        rhs = try self.TsCallNode(callee, &[arg], rtok.start)
    } else {
        first_tok := try self.Advance(LexGoal.Div)
        first_atom := try self.CookContextIdentAtom(first_tok, false, false)
        rhs = try self.TsIdentNode(first_atom, first_tok.start)
        for self.cur.kind == TokenKind.Dot {
            _ = try self.Advance(LexGoal.Div)
            if self.cur.kind != TokenKind.Ident && !self.cur.kind.IsKeyword() {
                fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
            }
            ptok := try self.Advance(LexGoal.Div)
            patom := try self.CookIdentNameAtom(ptok)
            rhs = try self.TsMemberNode(rhs, patom, ptok.start)
        }
    }
    try self.ConsumeSemicolon(LexGoal.RegExp)
    decl := try self.TsSingleDeclNode(true, name_atom, rhs, start_pos)
    if !wrap_export {
        return decl
    }
    try self.RecordDeclaredExports(decl)
    b := self.CurBodyMut()
    ex := try b.PushExtra(decl)
    _ = try b.PushExtra(0)
    _ = try b.PushExtra(0)
    _ = try b.PushExtra(0)
    return try b.AddNode(AstNode(kind: NodeKind.ExportDecl, flags: 0, pos: start_pos, a: ex, b: 0))
}

// Parses `export = AssignmentExpression;` with `self.cur` at `=`.
// Lowers to `module.exports = expr;`.
Parser.ParseTsExportEquals(mut self, start_pos: u32): ParseResultError!u32 {
    _ = try self.Advance(LexGoal.RegExp) // '='
    rhs := try self.ParseAssignmentExpr(true)
    try self.ConsumeSemicolon(LexGoal.RegExp)
    mod_atom := try self.out.atoms.Intern("module")
    exp_atom := try self.out.atoms.Intern("exports")
    lhs := try self.TsMemberNode(try self.TsIdentNode(mod_atom, start_pos), exp_atom, start_pos)
    assign := try self.TsAssignNode(lhs, rhs, start_pos)
    return try self.TsExprStmtNode(assign, start_pos)
}

// --- `enum` and `const enum` lowering + compile-time constant evaluation ---

// Builds `var <name> = (function (<name>) { ...; return <name>; })(<target> || (<target> = {}));`,
// where `<target>` is `<name>` when `ns_owner == NoAtom`, or `<ns_owner>.<name>` inside a namespace.
Parser.BuildTsIifeContainer(
    mut self,
    name_atom: u32,
    ns_owner: u32,
    body_id: u32,
    pos: u32,
): OutOfMemory!u32 {
    fn_expr := try self.CurBodyMut().AddNode(AstNode(
        kind: NodeKind.FunctionExpr,
        flags: 0,
        pos: pos,
        a: body_id,
        b: NoAtom,
    ))
    target_read := if ns_owner == NoAtom {
        try self.TsIdentNode(name_atom, pos)
    } else {
        try self.TsMemberNode(try self.TsIdentNode(ns_owner, pos), name_atom, pos)
    }
    target_write := if ns_owner == NoAtom {
        try self.TsIdentNode(name_atom, pos)
    } else {
        try self.TsMemberNode(try self.TsIdentNode(ns_owner, pos), name_atom, pos)
    }
    empty_obj := try self.TsEmptyObjNode(pos)
    init_assign := try self.TsAssignNode(target_write, empty_obj, pos)
    arg := try self.TsLogicalOrNode(target_read, init_assign, pos)
    call := try self.TsCallNode(fn_expr, &[arg], pos)
    return try self.TsSingleDeclNode(false, name_atom, call, pos)
}

// Begins an IIFE body `function (<param_atom>) { ... }` with one simple parameter.
Parser.BeginTsIifeBody(mut self, param_atom: u32, pos: u32): OutOfMemory!u32 {
    body_id := try self.BeginBody(FunctionKind.Function, pos, false)
    b := self.CurBodyMut()
    b.name_atom = NoAtom
    b.has_simple_params = true
    b.declared_param_count = 1
    b.length_count = 1
    p_ident := try self.TsBindingIdentNode(param_atom, pos)
    ex := try self.CurBodyMut().PushExtra(p_ident)
    p_node := try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.FormalParams, flags: 0, pos: pos, a: ex, b: 1))
    self.CurBodyMut().params_node = p_node
    self.CurBodyMut().body_start_pos = pos
    return body_id
}

// Finishes the active IIFE body started by `BeginTsIifeBody`, appending `return <param_atom>;`.
Parser.EndTsIifeBody(mut self, param_atom: u32, start_pos: u32, stmt_mark: int, end_pos: u32): ParseResultError!void {
    ret_val := try self.TsIdentNode(param_atom, end_pos)
    ret_stmt := try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.ReturnStmt, flags: 0, pos: end_pos, a: ret_val, b: 0))
    try self.ScratchPush(ret_stmt)
    span := try self.ScratchToCountedExtra(stmt_mark)
    try self.EndBody(start_pos, span, end_pos)
}

// Looks up an enum member in `local_entries` first, then `self.const_enums` (most recent first).
Parser.LookupEnumConst(
    &self,
    enum_atom: u32,
    member_atom: u32,
    local_entries: &List[ConstEnumEntry],
): ?EnumConstVal {
    var i := local_entries.Len() - 1
    for i >= 0 {
        e := local_entries.Items()[i]
        if e.enum_atom == enum_atom && e.member_atom == member_atom {
            return some(EnumConstVal(is_str: e.is_str, num_val: e.num_val, str_lit: e.str_lit))
        }
        i -= 1
    }
    var j := self.const_enums.Len() - 1
    for j >= 0 {
        e := self.const_enums.Items()[j]
        if e.enum_atom == enum_atom && e.member_atom == member_atom {
            return some(EnumConstVal(is_str: e.is_str, num_val: e.num_val, str_lit: e.str_lit))
        }
        j -= 1
    }
    return none
}

// Evaluates a constant enum initializer AST node in the current body. Returns `none` if computed.
Parser.EvalTsEnumExpr(
    mut self,
    node_idx: u32,
    cur_enum_atom: u32,
    local_entries: &List[ConstEnumEntry],
): OutOfMemory!?EnumConstVal {
    n := self.CurBody().nodes.Items()[int(node_idx)]
    match n.kind {
        .ParenExpr {
            return try self.EvalTsEnumExpr(n.a, cur_enum_atom, local_entries)
        }
        .LiteralNum {
            nv := self.out.lits.numbers.Items()[int(n.a)].val
            return some(EnumConstVal(is_str: false, num_val: nv, str_lit: 0))
        }
        .LiteralStr {
            return some(EnumConstVal(is_str: true, num_val: 0.0, str_lit: n.a))
        }
        .TemplateExpr {
            if n.b == 1 {
                qn := self.CurBody().nodes.Items()[int(self.CurBody().extra.Items()[int(n.a)])]
                q := self.out.lits.quasis.Items()[int(qn.a)]
                if cooked := q.cooked {
                    lidx := try self.out.lits.AddString(StringLit(cooked: cooked, has_legacy_octal: false, has_escape: false))
                    return some(EnumConstVal(is_str: true, num_val: 0.0, str_lit: lidx))
                }
            }
            return none
        }
        .IdentRef {
            return self.LookupEnumConst(cur_enum_atom, n.a, local_entries)
        }
        .MemberExpr {
            base := self.CurBody().nodes.Items()[int(n.a)]
            if base.kind == NodeKind.IdentRef {
                return self.LookupEnumConst(base.a, n.b, local_entries)
            }
            return none
        }
        .KeyedMemberExpr {
            base := self.CurBody().nodes.Items()[int(n.a)]
            key := self.CurBody().nodes.Items()[int(n.b)]
            if base.kind == NodeKind.IdentRef && key.kind == NodeKind.LiteralStr {
                cooked := self.out.lits.strings.Items()[int(key.a)].cooked
                match str.From(cooked) {
                    ok(s) {
                        ka := self.out.atoms.Lookup(s)
                        if ka != NoAtom {
                            return self.LookupEnumConst(base.a, ka, local_entries)
                        }
                    }
                    err(_) {}
                }
            }
            return none
        }
        .UnaryExpr {
            arg := try self.EvalTsEnumExpr(n.b, cur_enum_atom, local_entries) else {
                return none
            }
            if arg.is_str {
                return none
            }
            if n.a == TokenKindToOpCode(TokenKind.Plus) {
                return some(EnumConstVal(is_str: false, num_val: arg.num_val, str_lit: 0))
            }
            if n.a == TokenKindToOpCode(TokenKind.Minus) {
                return some(EnumConstVal(is_str: false, num_val: -arg.num_val, str_lit: 0))
            }
            if n.a == TokenKindToOpCode(TokenKind.Tilde) {
                v := ~TsEnumToInt32(arg.num_val)
                return some(EnumConstVal(is_str: false, num_val: Cast[f64](v), str_lit: 0))
            }
            return none
        }
        .BinaryExpr {
            ex := int(n.a)
            op := self.CurBody().extra.Items()[ex]
            lhs_idx := self.CurBody().extra.Items()[ex + 1]
            rhs_idx := self.CurBody().extra.Items()[ex + 2]
            lv := try self.EvalTsEnumExpr(lhs_idx, cur_enum_atom, local_entries) else {
                return none
            }
            rv := try self.EvalTsEnumExpr(rhs_idx, cur_enum_atom, local_entries) else {
                return none
            }
            if op == TokenKindToOpCode(TokenKind.Plus) && lv.is_str && rv.is_str {
                lb := self.out.lits.strings.Items()[int(lv.str_lit)].cooked
                rb := self.out.lits.strings.Items()[int(rv.str_lit)].cooked
                var joined := List[u8].New(self.a)
                for b in lb { try joined.Push(b) }
                for b in rb { try joined.Push(b) }
                lidx := try self.out.lits.AddString(StringLit(cooked: joined.Done()[..], has_legacy_octal: false, has_escape: false))
                return some(EnumConstVal(is_str: true, num_val: 0.0, str_lit: lidx))
            }
            if lv.is_str || rv.is_str {
                return none
            }
            if op == TokenKindToOpCode(TokenKind.Plus) {
                return some(EnumConstVal(is_str: false, num_val: lv.num_val + rv.num_val, str_lit: 0))
            }
            if op == TokenKindToOpCode(TokenKind.Minus) {
                return some(EnumConstVal(is_str: false, num_val: lv.num_val - rv.num_val, str_lit: 0))
            }
            if op == TokenKindToOpCode(TokenKind.Star) {
                return some(EnumConstVal(is_str: false, num_val: lv.num_val * rv.num_val, str_lit: 0))
            }
            if op == TokenKindToOpCode(TokenKind.Slash) {
                return some(EnumConstVal(is_str: false, num_val: lv.num_val / rv.num_val, str_lit: 0))
            }
            if op == TokenKindToOpCode(TokenKind.Percent) {
                return some(EnumConstVal(is_str: false, num_val: math.Mod(lv.num_val, rv.num_val), str_lit: 0))
            }
            if op == TokenKindToOpCode(TokenKind.StarStar) {
                return some(EnumConstVal(is_str: false, num_val: math.Pow(lv.num_val, rv.num_val), str_lit: 0))
            }
            if op == TokenKindToOpCode(TokenKind.LtLt) {
                sh := TsEnumToUint32(rv.num_val) & 31
                res := TsEnumToInt32(lv.num_val) << sh
                return some(EnumConstVal(is_str: false, num_val: Cast[f64](res), str_lit: 0))
            }
            if op == TokenKindToOpCode(TokenKind.GtGt) {
                sh := TsEnumToUint32(rv.num_val) & 31
                res := TsEnumToInt32(lv.num_val) >> sh
                return some(EnumConstVal(is_str: false, num_val: Cast[f64](res), str_lit: 0))
            }
            if op == TokenKindToOpCode(TokenKind.GtGtGt) {
                sh := TsEnumToUint32(rv.num_val) & 31
                res := TsEnumToUint32(lv.num_val) >> sh
                return some(EnumConstVal(is_str: false, num_val: Cast[f64](res), str_lit: 0))
            }
            if op == TokenKindToOpCode(TokenKind.Amp) {
                res := TsEnumToInt32(lv.num_val) & TsEnumToInt32(rv.num_val)
                return some(EnumConstVal(is_str: false, num_val: Cast[f64](res), str_lit: 0))
            }
            if op == TokenKindToOpCode(TokenKind.Pipe) {
                res := TsEnumToInt32(lv.num_val) | TsEnumToInt32(rv.num_val)
                return some(EnumConstVal(is_str: false, num_val: Cast[f64](res), str_lit: 0))
            }
            if op == TokenKindToOpCode(TokenKind.Caret) {
                res := TsEnumToInt32(lv.num_val) ^ TsEnumToInt32(rv.num_val)
                return some(EnumConstVal(is_str: false, num_val: Cast[f64](res), str_lit: 0))
            }
            return none
        }
        _ { return none }
    }
}

// Parses `enum E { ... }` or `const enum E { ... }`, with `self.cur` at `enum`.
// Emits `var E = (function (E) { ...; return E; })(owner || (owner = {}));` for regular enums
// and exported `const enum`s; non-exported `const enum`s erase after recording their constants.
Parser.ParseTsEnumDecl(
    mut self,
    start_pos: u32,
    is_const: bool,
    emit_runtime: bool,
    ns_owner: u32,
): ParseResultError!u32 {
    try self.CheckStack(start_pos)
    self.depth += 1
    defer { self.depth -= 1 }
    _ = try self.Expect(TokenKind.KwEnum, LexGoal.Div)
    ntok := try self.Advance(LexGoal.Div)
    enum_atom := try self.CookContextIdentAtom(ntok, true, false)
    _ = try self.Expect(TokenKind.LBrace, LexGoal.Div)

    body_id := try self.BeginTsIifeBody(enum_atom, start_pos)
    mark := self.scratch.Len()
    var local_entries := List[ConstEnumEntry].New(self.a)
    var has_next_num := true
    var next_num: f64 = 0.0

    for self.cur.kind != TokenKind.RBrace && self.cur.kind != TokenKind.Eof {
        mpos := self.cur.start
        var member_atom: u32 = NoAtom
        var member_str_lit: u32 = 0
        if self.cur.kind == TokenKind.String {
            stok := try self.Advance(LexGoal.Div)
            cooked := try CookString(self.a, self.src.bytes, stok)
            member_str_lit = try self.out.lits.AddString(StringLit(cooked: cooked, has_legacy_octal: stok.HasLegacyOctalEscape(), has_escape: stok.HasEscape()))
            interned := try self.out.atoms.InternBytes(cooked)
            member_atom = interned else { NoAtom }
        } else if self.cur.kind == TokenKind.LBracket {
            // Computed enum member name `["name"]`
            _ = try self.Advance(LexGoal.RegExp)
            if self.cur.kind != TokenKind.String {
                fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
            }
            stok := try self.Advance(LexGoal.Div)
            cooked := try CookString(self.a, self.src.bytes, stok)
            member_str_lit = try self.out.lits.AddString(StringLit(cooked: cooked, has_legacy_octal: stok.HasLegacyOctalEscape(), has_escape: stok.HasEscape()))
            interned := try self.out.atoms.InternBytes(cooked)
            member_atom = interned else { NoAtom }
            _ = try self.Expect(TokenKind.RBracket, LexGoal.Div)
        } else if self.cur.kind == TokenKind.Ident || self.cur.kind.IsKeyword() {
            mtok := try self.Advance(LexGoal.Div)
            member_atom = try self.CookIdentNameAtom(mtok)
            name_str := self.out.atoms.Name(member_atom)
            copied := try CopyBytesToArena(self.a, name_str.AsBytes())
            member_str_lit = try self.out.lits.AddString(StringLit(cooked: copied, has_legacy_octal: false, has_escape: false))
        } else {
            fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
        }

        var val_node: u32 = 0
        var is_str_val := false
        if self.cur.kind == TokenKind.Eq {
            _ = try self.Advance(LexGoal.RegExp)
            raw_expr := try self.ParseAssignmentExpr(true)
            if cv := try self.EvalTsEnumExpr(raw_expr, enum_atom, &local_entries) {
                if cv.is_str {
                    is_str_val = true
                    has_next_num = false
                    val_node = try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.LiteralStr, flags: 0, pos: mpos, a: cv.str_lit, b: 0))
                    if member_atom != NoAtom {
                        entry := ConstEnumEntry(enum_atom: enum_atom, member_atom: member_atom, is_str: true, num_val: 0.0, str_lit: cv.str_lit)
                        try local_entries.Push(entry)
                    }
                } else {
                    has_next_num = true
                    next_num = cv.num_val + 1.0
                    val_node = try self.TsNumNode(cv.num_val, mpos)
                    if member_atom != NoAtom {
                        entry := ConstEnumEntry(enum_atom: enum_atom, member_atom: member_atom, is_str: false, num_val: cv.num_val, str_lit: 0)
                        try local_entries.Push(entry)
                    }
                }
            } else {
                if is_const {
                    fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: mpos, phase: ErrorPhase.Syntax)
                }
                has_next_num = false
                val_node = raw_expr
            }
        } else {
            if !has_next_num {
                fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: mpos, phase: ErrorPhase.Syntax)
            }
            cur_val := next_num
            next_num += 1.0
            val_node = try self.TsNumNode(cur_val, mpos)
            if member_atom != NoAtom {
                entry := ConstEnumEntry(enum_atom: enum_atom, member_atom: member_atom, is_str: false, num_val: cur_val, str_lit: 0)
                try local_entries.Push(entry)
            }
        }

        // Emit `E["M"] = val;` (string) or `E[E["M"] = val] = "M";` (numeric/computed reverse mapping).
        if emit_runtime {
            key_str1 := try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.LiteralStr, flags: 0, pos: mpos, a: member_str_lit, b: 0))
            inner_lhs := try self.TsKeyedMemberNode(try self.TsIdentNode(enum_atom, mpos), key_str1, mpos)
            inner_assign := try self.TsAssignNode(inner_lhs, val_node, mpos)
            if is_str_val {
                try self.ScratchPush(try self.TsExprStmtNode(inner_assign, mpos))
            } else {
                outer_lhs := try self.TsKeyedMemberNode(try self.TsIdentNode(enum_atom, mpos), inner_assign, mpos)
                key_str2 := try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.LiteralStr, flags: 0, pos: mpos, a: member_str_lit, b: 0))
                outer_assign := try self.TsAssignNode(outer_lhs, key_str2, mpos)
                try self.ScratchPush(try self.TsExprStmtNode(outer_assign, mpos))
            }
        }

        if self.cur.kind == TokenKind.Comma {
            _ = try self.Advance(LexGoal.Div)
        } else {
            break
        }
    }

    rbrace := try self.Expect(TokenKind.RBrace, LexGoal.RegExp)
    if !emit_runtime {
        self.scratch.Truncate(mark)
        self.TsDropBody(body_id)
        if is_const {
            for e in local_entries.Items() {
                try self.const_enums.Push(e)
            }
        }
        return try self.TsErased(start_pos)
    }
    try self.EndTsIifeBody(enum_atom, start_pos, mark, rbrace.start + rbrace.len)
    if is_const {
        for e in local_entries.Items() {
            try self.const_enums.Push(e)
        }
    }
    return try self.BuildTsIifeContainer(enum_atom, ns_owner, body_id, start_pos)
}

// Inlines `ConstEnum.Member` to a numeric or string literal node when `base` names an in-scope `const enum`.
Parser.TryInlineConstEnum(mut self, base: u32, member_atom: u32, pos: u32): OutOfMemory!?u32 {
    bn := self.CurBody().nodes.Items()[int(base)]
    if bn.kind != NodeKind.IdentRef {
        return none
    }
    var i := self.const_enums.Len() - 1
    for i >= 0 {
        e := self.const_enums.Items()[i]
        if e.enum_atom == bn.a && e.member_atom == member_atom {
            if e.is_str {
                return some(try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.LiteralStr, flags: 0, pos: pos, a: e.str_lit, b: 0)))
            }
            return some(try self.TsNumNode(e.num_val, pos))
        }
        i -= 1
    }
    return none
}

// Inlines `ConstEnum["Member"]` when `key_node` is a static string literal matching an in-scope `const enum`.
Parser.TryInlineConstEnumKeyed(mut self, base: u32, key_node: u32, pos: u32): OutOfMemory!?u32 {
    kn := self.CurBody().nodes.Items()[int(key_node)]
    if kn.kind != NodeKind.LiteralStr {
        return none
    }
    cooked := self.out.lits.strings.Items()[int(kn.a)].cooked
    match str.From(cooked) {
        ok(s) {
            ka := self.out.atoms.Lookup(s)
            if ka != NoAtom {
                return try self.TryInlineConstEnum(base, ka, pos)
            }
        }
        err(_) {}
    }
    return none
}

// --- `namespace` / `module N` lowering (with dotted names, merging, and `export` bindings) ---

// Parses `namespace A.B.C { ... }` or `module N { ... }`, with `self.cur` at `namespace`/`module`.
Parser.ParseTsNamespaceDecl(mut self, start_pos: u32, ns_owner: u32): ParseResultError!u32 {
    try self.CheckStack(start_pos)
    self.depth += 1
    defer { self.depth -= 1 }
    _ = try self.Advance(LexGoal.Div) // 'namespace' or 'module'
    if self.cur.kind == TokenKind.String {
        // String-named `module "m" { ... }` (ambient module augmentation): erase.
        _ = try self.Advance(LexGoal.Div)
        if self.cur.kind == TokenKind.LBrace {
            try self.TsSkipBalanced()
        } else {
            try self.ConsumeSemicolon(LexGoal.RegExp)
        }
        return try self.TsErased(start_pos)
    }
    var segs := List[u32].New(self.a)
    first_tok := try self.Advance(LexGoal.Div)
    try segs.Push(try self.CookContextIdentAtom(first_tok, true, false))
    for self.cur.kind == TokenKind.Dot {
        _ = try self.Advance(LexGoal.Div)
        if self.cur.kind != TokenKind.Ident && !self.cur.kind.IsKeyword() {
            fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
        }
        stok := try self.Advance(LexGoal.Div)
        try segs.Push(try self.CookIdentNameAtom(stok))
    }
    _ = try self.Expect(TokenKind.LBrace, LexGoal.RegExp)
    return try self.ParseTsNamespaceSegments(segs.Items(), 0, start_pos, ns_owner)
}

// Recursively builds nested IIFEs for dotted namespace segments `A.B.C { ... }`.
Parser.ParseTsNamespaceSegments(
    mut self,
    segs: []u32,
    idx: int,
    start_pos: u32,
    ns_owner: u32,
): ParseResultError!u32 {
    ns_atom := segs[idx]
    body_id := try self.BeginTsIifeBody(ns_atom, start_pos)
    mark := self.scratch.Len()
    if idx + 1 < segs.Len() {
        inner := try self.ParseTsNamespaceSegments(segs, idx + 1, start_pos, ns_atom)
        try self.ScratchPush(inner)
        try self.EndTsIifeBody(ns_atom, start_pos, mark, self.prev_tok.start + self.prev_tok.len)
    } else {
        for self.cur.kind != TokenKind.RBrace && self.cur.kind != TokenKind.Eof {
            try self.ParseTsNamespaceItem(ns_atom)
        }
        rbrace := try self.Expect(TokenKind.RBrace, LexGoal.RegExp)
        try self.EndTsIifeBody(ns_atom, start_pos, mark, rbrace.start + rbrace.len)
    }
    return try self.BuildTsIifeContainer(ns_atom, ns_owner, body_id, start_pos)
}

// Parses one item inside a `namespace <ns_atom> { ... }` body, pushing statements to `self.scratch`.
Parser.ParseTsNamespaceItem(mut self, ns_atom: u32): ParseResultError!void {
    if self.cur.kind == TokenKind.At {
        try self.TsSkipDecorators()
    }
    if self.cur.kind != TokenKind.KwExport {
        stmt := try self.ParseStatementListItem(true, false)
        try self.ScratchPush(stmt)
        return
    }
    etok := try self.Advance(LexGoal.RegExp) // 'export'
    if self.cur.kind == TokenKind.At {
        try self.TsSkipDecorators()
    }
    if try self.TsExportFormErased(etok.start) {
        try self.ScratchPush(try self.TsErased(etok.start))
        return
    }
    if self.cur.kind == TokenKind.KwImport {
        _ = try self.Advance(LexGoal.Div)
        decl := try self.ParseTsImportEquals(etok.start, false)
        try self.ScratchPush(decl)
        try self.EmitNsExportsForDecl(ns_atom, decl)
        return
    }
    if self.cur.kind == TokenKind.KwEnum {
        decl := try self.ParseTsEnumDecl(etok.start, false, true, ns_atom)
        try self.ScratchPush(decl)
        return
    }
    if self.cur.kind == TokenKind.KwConst && self.PeekToken().kind == TokenKind.KwEnum {
        _ = try self.Advance(LexGoal.Div) // 'const'
        decl := try self.ParseTsEnumDecl(etok.start, true, true, ns_atom)
        try self.ScratchPush(decl)
        return
    }
    if (self.IsContextual(self.cur, "namespace") || self.IsContextual(self.cur, "module")) &&
        !self.PeekToken().HasNewlineBefore() && self.PeekToken().kind == TokenKind.Ident {
        decl := try self.ParseTsNamespaceDecl(etok.start, ns_atom)
        try self.ScratchPush(decl)
        return
    }
    dpos := self.cur.start
    decl := try self.ParseStatementListItem(false, false)
    try self.ScratchPush(decl)
    dn := self.CurBody().nodes.Items()[int(decl)]
    if dn.kind == NodeKind.EmptyStmt && dn.pos == dpos && self.src.bytes[int(dpos)] != 0x3B {
        return
    }
    try self.EmitNsExportsForDecl(ns_atom, decl)
}

// Appends `<ns_atom>.<name> = <name>;` statements to `self.scratch` for every binding of `decl_idx`.
Parser.EmitNsExportsForDecl(mut self, ns_atom: u32, decl_idx: u32): ParseResultError!void {
    dn := self.CurBody().nodes.Items()[int(decl_idx)]
    match dn.kind {
        .FunctionDecl {
            if dn.b != NoAtom {
                try self.EmitNsExportAssign(ns_atom, dn.b, dn.pos)
            }
        }
        .ClassDecl | .SharedStructDecl {
            name_atom := self.CurBody().extra.Items()[int(dn.a)]
            if name_atom != NoAtom {
                try self.EmitNsExportAssign(ns_atom, name_atom, dn.pos)
            }
        }
        .VarDecl | .LexicalDecl {
            span_i := int(dn.a)
            cnt := int(self.CurBody().extra.Items()[span_i])
            for k in 0..cnt {
                it_idx := self.CurBody().extra.Items()[span_i + 1 + k]
                it := self.CurBody().nodes.Items()[int(it_idx)]
                try self.EmitNsExportsForPattern(ns_atom, it.a)
            }
        }
        _ {
            fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: dn.pos, phase: ErrorPhase.Syntax)
        }
    }
}

Parser.EmitNsExportsForPattern(mut self, ns_atom: u32, pat_idx: u32): ParseResultError!void {
    if pat_idx == 0 {
        return
    }
    n := self.CurBody().nodes.Items()[int(pat_idx)]
    match n.kind {
        .BindingIdent { try self.EmitNsExportAssign(ns_atom, n.a, n.pos) }
        .AssignPattern | .RestElement { try self.EmitNsExportsForPattern(ns_atom, n.a) }
        .PropertyPattern { try self.EmitNsExportsForPattern(ns_atom, n.b) }
        .ArrayPattern | .ObjectPattern {
            start := int(n.a)
            cnt := int(n.b)
            for k in 0..cnt {
                el := self.CurBody().extra.Items()[start + k]
                try self.EmitNsExportsForPattern(ns_atom, el)
            }
        }
        _ {}
    }
}

Parser.EmitNsExportAssign(mut self, ns_atom: u32, name_atom: u32, pos: u32): OutOfMemory!void {
    lhs := try self.TsMemberNode(try self.TsIdentNode(ns_atom, pos), name_atom, pos)
    rhs := try self.TsIdentNode(name_atom, pos)
    assign := try self.TsAssignNode(lhs, rhs, pos)
    try self.ScratchPush(try self.TsExprStmtNode(assign, pos))
}

// --- Constructor parameter properties (`this.x = x;` injection) ---

// Injects `this.<prop> = <prop>;` statements into `self.scratch[mark..]` for constructor parameter
// properties, after directives and (in derived constructors) immediately after top-level `super(...)`.
Parser.InjectTsParamProps(mut self, mark: int): OutOfMemory!void {
    prop_count := self.CurBody().ts_param_props.Len()
    if prop_count == 0 {
        return
    }
    var props := List[TsParamProp].New(self.a)
    for p in self.CurBody().ts_param_props.Items() {
        try props.Push(p)
    }
    self.CurBodyMut().uses.this = true

    // Locate insertion slot in `self.scratch[mark..]`.
    total := self.scratch.Len()
    var insert_at := mark
    for insert_at < total {
        st := self.CurBody().nodes.Items()[int(self.scratch.Items()[insert_at])]
        if (st.flags & NodeFlagDirective) == 0 {
            break
        }
        insert_at += 1
    }
    if self.CurBody().kind == FunctionKind.DerivedConstructor {
        for si in insert_at..total {
            st := self.CurBody().nodes.Items()[int(self.scratch.Items()[si])]
            if st.kind == NodeKind.ExprStmt {
                inner := self.CurBody().nodes.Items()[int(self.UnwrapParens(st.a))]
                if inner.kind == NodeKind.CallExpr &&
                    self.CurBody().nodes.Items()[int(inner.a)].kind == NodeKind.SuperExpr {
                    insert_at = si + 1
                    break
                }
            }
        }
    }

    // Build `this.<prop> = <prop>;` statements and splice them at `insert_at`.
    var tail := List[u32].New(self.a)
    for si in insert_at..total {
        try tail.Push(self.scratch.Items()[si])
    }
    self.scratch.Truncate(insert_at)
    for p in props.Items() {
        this_n := try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.ThisExpr, flags: 0, pos: p.pos, a: 0, b: 0))
        lhs := try self.TsMemberNode(this_n, p.atom, p.pos)
        rhs := try self.TsIdentNode(p.atom, p.pos)
        assign := try self.TsAssignNode(lhs, rhs, p.pos)
        try self.ScratchPush(try self.TsExprStmtNode(assign, p.pos))
    }
    for st in tail.Items() {
        try self.ScratchPush(st)
    }
}
