// Why: Parses destructuring binding patterns, formal parameter lists, parameter defaults, and duplicate-parameter tracking.
// What: `Parser.ParseBindingIdent`, `Parser.ParseBindingPattern`, `Parser.ParseArrayBindingPattern`, `Parser.ParseObjectBindingPattern`, `Parser.ParseBindingElement`, `Parser.ParseTsParamElement`, and `Parser.ParseFormalParams`.
// How: Tracks `has_simple_params` and `first_dup_param_pos` incrementally for late `"use strict"` checks and handles TypeScript parameter modifiers, `?`, and type annotations when enabled.

// Parses `BindingIdentifier` (`is_lexical`: forbids `let`!).
Parser.ParseBindingIdent(mut self, is_lexical: bool, record_late_strict: bool): ParseResultError!u32 {
    itok := try self.Advance(LexGoal.Div)
    atom := try self.CookContextIdentAtom(itok, true, record_late_strict)
    if is_lexical && atom == self.let_atom {
        try self.AddDiag(ErrorPhase.BodyAnalysis, ParseErrorKind.LetInLexicalBinding, itok.start, itok.len)
    }
    return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.BindingIdent, flags: 0, pos: itok.start, a: atom, b: 0))
}

// BindingPattern or BindingIdentifier (14.3.3). `is_lexical` forbids the name `let`.
Parser.ParseBindingPattern(mut self, is_lexical: bool, record_late_strict: bool): ParseResultError!u32 {
    try self.CheckStack(self.cur.start)
    self.depth += 1
    defer { self.depth -= 1 }
    return match self.cur.kind {
        .LBracket { try self.ParseArrayBindingPattern(is_lexical, record_late_strict) }
        .LBrace { try self.ParseObjectBindingPattern(is_lexical, record_late_strict) }
        _ { try self.ParseBindingIdent(is_lexical, record_late_strict) }
    }
}

// ArrayBindingPattern: elisions, elements with defaults, a last rest element.
Parser.ParseArrayBindingPattern(mut self, is_lexical: bool, record_late_strict: bool): ParseResultError!u32 {
    ltok := try self.Advance(LexGoal.Div)
    mark := self.scratch.Len()
    for self.cur.kind != TokenKind.RBracket {
        if self.cur.kind == TokenKind.Comma {
            ctok := try self.Advance(LexGoal.Div)
            try self.ScratchPush(try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.Elision, flags: 0, pos: ctok.start, a: 0, b: 0)))
            continue
        }
        if self.cur.kind == TokenKind.DotDotDot {
            try self.ScratchPush(try self.ParseBindingRest(is_lexical, record_late_strict, true))
            break
        }
        try self.ScratchPush(try self.ParseBindingElement(is_lexical, record_late_strict))
        if self.cur.kind != TokenKind.Comma {
            break
        }
        _ = try self.Advance(LexGoal.Div)
    }
    _ = try self.Expect(TokenKind.RBracket, LexGoal.Div)
    return try self.AddListNode(NodeKind.ArrayPattern, ltok.start, mark)
}

// `...target`, the last element: a pattern in an array, a name in an object.
Parser.ParseBindingRest(mut self, is_lexical: bool, record_late_strict: bool, allow_pattern: bool): ParseResultError!u32 {
    stok := try self.Advance(LexGoal.Div)
    target := if allow_pattern {
        try self.ParseBindingPattern(is_lexical, record_late_strict)
    } else {
        try self.ParseBindingIdent(is_lexical, record_late_strict)
    }
    if self.cur.kind == TokenKind.Comma {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
    }
    return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.RestElement, flags: 0, pos: stok.start, a: target, b: 0))
}

// ObjectBindingPattern: properties and a last rest name.
Parser.ParseObjectBindingPattern(mut self, is_lexical: bool, record_late_strict: bool): ParseResultError!u32 {
    ltok := try self.Advance(LexGoal.Div)
    mark := self.scratch.Len()
    for self.cur.kind != TokenKind.RBrace {
        if self.cur.kind == TokenKind.DotDotDot {
            try self.ScratchPush(try self.ParseBindingRest(is_lexical, record_late_strict, false))
            break
        }
        try self.ScratchPush(try self.ParseBindingProperty(is_lexical, record_late_strict))
        if self.cur.kind != TokenKind.Comma {
            break
        }
        _ = try self.Advance(LexGoal.Div)
    }
    _ = try self.Expect(TokenKind.RBrace, LexGoal.Div)
    return try self.AddListNode(NodeKind.ObjectPattern, ltok.start, mark)
}

// A node of `kind` whose `a`/`b` are the span and count of the items pushed since `mark`.
Parser.AddListNode(mut self, kind: NodeKind, pos: u32, mark: int): OutOfMemory!u32 {
    count := Trunc[u32](self.scratch.Len() - mark)
    ex_start := try self.ScratchToExtra(mark)
    return try self.CurBodyMut().AddNode(AstNode(kind: kind, flags: 0, pos: pos, a: ex_start, b: count))
}

// BindingProperty: `key: element`, or a single name with an optional default.
Parser.ParseBindingProperty(mut self, is_lexical: bool, record_late_strict: bool): ParseResultError!u32 {
    ppos := self.cur.start
    key := try self.ParsePropertyName()
    if self.cur.kind == TokenKind.Colon {
        _ = try self.Advance(LexGoal.Div)
        val := try self.ParseBindingElement(is_lexical, record_late_strict)
        return try self.CurBodyMut().AddNode(AstNode(
            kind: NodeKind.PropertyPattern,
            flags: if key.computed { NodeFlagComputed } else { 0 },
            pos: ppos,
            a: key.node,
            b: val,
        ))
    }
    if key.computed || !key.is_ident {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
    }
    atom := try self.CookContextIdentAtom(key.tok, true, record_late_strict)
    // 14.3.1.1: `let` names no lexical binding.
    if is_lexical && atom == self.let_atom {
        try self.AddDiag(ErrorPhase.BodyAnalysis, ParseErrorKind.LetInLexicalBinding, key.tok.start, key.tok.len)
    }
    var target := try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.BindingIdent, flags: 0, pos: key.tok.start, a: atom, b: 0))
    if self.cur.kind == TokenKind.Eq {
        _ = try self.Advance(LexGoal.RegExp)
        def_val := try self.ParseAssignmentExpr(true)
        target = try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.AssignPattern, flags: 0, pos: key.tok.start, a: target, b: def_val))
    }
    return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.PropertyPattern, flags: NodeFlagShorthand, pos: ppos, a: key.node, b: target))
}

Parser.ParseBindingElement(mut self, is_lexical: bool, record_late_strict: bool): ParseResultError!u32 {
    pat := try self.ParseBindingPattern(is_lexical, record_late_strict)
    return try self.ParseBindingDefault(pat)
}

// A TypeScript formal parameter: optional `@decorators`, optional constructor parameter property
// modifiers (`public`/`private`/`protected`/`readonly`/`override`), its pattern, `?` and `: Type`,
// then its default.
Parser.ParseTsParamElement(mut self): ParseResultError!u32 {
    if self.cur.kind == TokenKind.At {
        try self.TsSkipDecorators()
    }
    var has_param_mod := false
    mod_pos := self.cur.start
    for {
        md := self.TsModifierAt() else { break }
        if md.ErasesMember() {
            fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
        }
        has_param_mod = true
        _ = try self.Advance(LexGoal.Div)
    }
    if has_param_mod {
        bk := self.CurBody().kind
        if bk != FunctionKind.ClassConstructor && bk != FunctionKind.DerivedConstructor {
            fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: mod_pos, phase: ErrorPhase.Syntax)
        }
    }
    pat := try self.ParseBindingPattern(false, true)
    if has_param_mod {
        pn := self.CurBody().nodes.Items()[int(pat)]
        if pn.kind != NodeKind.BindingIdent {
            fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: pn.pos, phase: ErrorPhase.Syntax)
        }
        try self.CurBodyMut().ts_param_props.Push(TsParamProp(atom: pn.a, pos: pn.pos))
    }
    pat_pos := self.CurBody().nodes.Items()[int(pat)].pos
    try self.TsSkipParamSuffix(pat_pos)
    return try self.ParseBindingDefault(pat)
}

// `= AssignmentExpression` after the pattern `pat`, when there: an AssignPattern.
Parser.ParseBindingDefault(mut self, pat: u32): ParseResultError!u32 {
    if self.cur.kind == TokenKind.Eq {
        _ = try self.Advance(LexGoal.RegExp)
        def_val := try self.ParseAssignmentExpr(true)
        return try self.CurBodyMut().AddNode(AstNode(
            kind: NodeKind.AssignPattern,
            flags: 0,
            pos: self.CurBody().nodes.Items()[int(pat)].pos,
            a: pat,
            b: def_val,
        ))
    }
    return pat
}

// Parses formal parameters `(p1, p2 = d, ...rest)` inside the function's own `BodyBuilder` (`cur_body`).
Parser.ParseFormalParams(
    mut self,
    is_getter: bool,
    is_setter: bool,
    forbid_dups: bool,
): ParseResultError!void {
    if self.ts && self.cur.kind == TokenKind.Lt {
        lt_start := self.cur.start
        try self.TsSkipTypeParams()
        gt_end := self.prev_tok.start +% self.prev_tok.len
        try self.TsRecordAnnot(TsAnnotKind.TypeParams, 0, self.CurBody().start_pos, lt_start, gt_end)
    }
    p_open := try self.Expect(TokenKind.LParen, LexGoal.Div)
    if self.ts {
        try self.TsSkipThisParam()
    }
    saved_in_gen := self.CurBody().in_generator
    saved_in_async := self.CurBody().in_async
    self.CurBodyMut().forbid_yield_in_params = saved_in_gen
    self.CurBodyMut().forbid_await_in_params = saved_in_async
    self.CurBodyMut().in_generator = false
    self.CurBodyMut().in_async = false
    defer {
        self.CurBodyMut().in_generator = saved_in_gen
        self.CurBodyMut().in_async = saved_in_async
        self.CurBodyMut().forbid_yield_in_params = false
        self.CurBodyMut().forbid_await_in_params = false
    }
    mark := self.scratch.Len()
    var seen_names := Set[u32].New(self.a)
    var is_simple := true
    var saw_default := false
    var length_cnt: u16 = 0
    var decl_cnt: u16 = 0

    for self.cur.kind != TokenKind.RParen {
        if is_getter {
            fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
        }
        if self.ts && self.cur.kind == TokenKind.At {
            try self.TsSkipDecorators()
        }
        if self.cur.kind == TokenKind.DotDotDot {
            if is_setter {
                fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
            }
            is_simple = false
            stok := try self.Advance(LexGoal.Div)
            target := try self.ParseBindingPattern(false, true)
            if self.ts {
                if self.cur.kind == TokenKind.Colon {
                    _ = try self.Advance(LexGoal.Div)
                    ts := self.cur.start
                    try self.TsSkipType()
                    te := self.prev_tok.start +% self.prev_tok.len
                    tpos := self.CurBody().nodes.Items()[int(target)].pos
                    try self.TsRecordAnnot(TsAnnotKind.Param, TsAnnotFlagRest, tpos, ts, te)
                }
            }
            try self.CollectPatternParamNames(target, mut seen_names)
            try self.ScratchPush(try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.RestElement, flags: 0, pos: stok.start, a: target, b: 0)))
            decl_cnt += 1
            if self.cur.kind == TokenKind.Comma {
                fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
            }
            break
        }
        pel := if self.ts { try self.ParseTsParamElement() } else { try self.ParseBindingElement(false, true) }
        n := self.CurBody().nodes.Items()[int(pel)]
        if n.kind != NodeKind.BindingIdent {
            is_simple = false
        }
        // ExpectedArgumentCount counts a binding pattern as one parameter.
        // Only a top-level initializer (or rest, above) stops the count.
        if n.kind == NodeKind.AssignPattern {
            saw_default = true
        } else if !saw_default {
            length_cnt += 1
        }
        try self.CollectPatternParamNames(pel, mut seen_names)
        try self.ScratchPush(pel)
        decl_cnt += 1

        if self.cur.kind == TokenKind.Comma {
            _ = try self.Advance(LexGoal.Div)
            if self.cur.kind == TokenKind.RParen {
                break
            }
        } else {
            break
        }
    }
    if is_setter && decl_cnt != 1 {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: p_open.start, phase: ErrorPhase.Syntax)
    }
    end_p := try self.Expect(TokenKind.RParen, LexGoal.RegExp)
    if self.ts {
        try self.TsSkipReturnAnnotation(self.CurBody().start_pos)
    }
    self.CurBodyMut().param_end_pos = end_p.start + end_p.len
    self.CurBodyMut().has_simple_params = is_simple
    self.CurBodyMut().declared_param_count = decl_cnt
    self.CurBodyMut().length_count = length_cnt

    // A sloppy function with simple parameters may repeat one; its own
    // `"use strict"` reports it then (ActivateUseStrict).
    b := self.CurBody()
    if b.has_dup_params && (!is_simple || forbid_dups || b.strict) {
        try self.AddDiag(ErrorPhase.Resolution, ParseErrorKind.DuplicateParameter, b.dup_param_pos, 0)
    }

    self.CurBodyMut().params_node = try self.AddListNode(NodeKind.FormalParams, p_open.start, mark)
}

// Records the first parameter name bound twice (15.1.1, 15.2.1: an error where
// the list is not simple, the function strict or its parameters unique).
Parser.CollectPatternParamNames(mut self, node_idx: u32, seen: mut Set[u32]): ParseResultError!void {
    if node_idx == 0 {
        return
    }
    n := self.CurBody().nodes.Items()[int(node_idx)]
    match n.kind {
        .BindingIdent {
            if !try seen.Add(n.a) && !self.CurBody().has_dup_params {
                b := self.CurBodyMut()
                b.has_dup_params = true
                b.dup_param_pos = n.pos
            }
        }
        .AssignPattern | .RestElement {
            try self.CollectPatternParamNames(n.a, seen)
        }
        .PropertyPattern {
            try self.CollectPatternParamNames(n.b, seen)
        }
        .ArrayPattern | .ObjectPattern {
            start := int(n.a)
            cnt := int(n.b)
            for k in 0..cnt {
                el := self.CurBody().extra.Items()[start + k]
                try self.CollectPatternParamNames(el, seen)
            }
        }
        _ {}
    }
}
