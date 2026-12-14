// Why: Parses parenthesized expressions and arrow functions, disambiguating `CoverParenthesizedExpressionAndArrowParameterList` without reparsing.
// What: `Parser.ParseParenOrArrow`, `ArrowParams`, `Parser.ParseArrowFromExprItems`, `Parser.ParseArrowAfterParams`, `Parser.ParseArrowBody`, and `Parser.CloneSubtreeTo`.
// How: Rewrites parsed cover expressions in place into arrow binding patterns and clones parameter default subtrees into the arrow's own `BodyBuilder` while migrating body uses.

// Parses `CoverParenthesizedExpressionAndArrowParameterList` and disambiguates `(...)` vs `(...) => ...`.
Parser.ParseParenOrArrow(mut self): ParseResultError!u32 {
    ltok := try self.Advance(LexGoal.RegExp)
    // What the parent used before the list: an arrow's parameters are parsed
    // in the parent, but what they use belongs to the arrow.
    parent_uses := self.CurBody().uses
    parent_id := self.CurBody().body_id
    annot_mark := self.ts_annots.Len()
    if self.cur.kind == TokenKind.RParen {
        _ = try self.Advance(LexGoal.Div)
        if self.ts {
            _ = self.TsArrowReturnType()
        }
        if !self.cur.HasNewlineBefore() && self.cur.kind == TokenKind.Arrow {
            _ = try self.Advance(LexGoal.RegExp) // consume '=>'
            var no_params := ArrowParams.New(self.a)
            arrow := try self.ParseArrowBody(ltok.start, false, mut no_params)
            arrow_id := self.CurBody().nodes.Items()[int(arrow)].a
            self.TsAdoptArrowAnnots(annot_mark, parent_id, arrow_id, ltok.start)
            return arrow
        }
        fail ParseError(kind: ParseErrorKind.InvalidCoverGrammar, pos: ltok.start, phase: ErrorPhase.Syntax)
    }

    mark := self.scratch.Len()
    var rest_pos: i64 = -1
    var trailing_comma_pos: i64 = -1
    saved_cover := self.ts_cover_pos
    self.ts_cover_pos = NoTsCover
    in_true := self.ts_in_cond_true
    self.ts_in_cond_true = false
    for self.cur.kind != TokenKind.RParen {
        if self.cur.kind == TokenKind.DotDotDot {
            stok := try self.Advance(LexGoal.RegExp)
            rest_pos = i64(stok.start)
            var pat := try self.ParseAssignmentOrCover(true)
            if self.ts {
                pat = try self.TsCoverAnnotationWith(pat, TsAnnotFlagRest)
            }
            try self.ScratchPush(try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.SpreadExpr, flags: 0, pos: stok.start, a: pat, b: 0)))
            // A rest element is last, with no trailing comma, arrow or not.
            if self.cur.kind == TokenKind.Comma {
                fail ParseError(kind: ParseErrorKind.InvalidCoverGrammar, pos: self.cur.start, phase: ErrorPhase.Syntax)
            }
            break
        }
        try self.ScratchPush(if self.ts { try self.TsCoverItem() } else { try self.ParseAssignmentOrCover(true) })
        if self.cur.kind != TokenKind.Comma {
            break
        }
        ctok := try self.Advance(LexGoal.RegExp)
        if self.cur.kind == TokenKind.RParen {
            trailing_comma_pos = i64(ctok.start)
        }
    }
    _ = try self.Expect(TokenKind.RParen, LexGoal.Div)
    self.ts_in_cond_true = in_true
    if self.ts {
        _ = self.TsArrowReturnType()
    }

    if !self.cur.HasNewlineBefore() && self.cur.kind == TokenKind.Arrow {
        self.ts_cover_pos = saved_cover
        _ = try self.Advance(LexGoal.RegExp) // consume '=>'
        self.CurBodyMut().uses = parent_uses
        arrow := try self.ParseArrowFromExprItems(ltok.start, false, mark)
        arrow_id := self.CurBody().nodes.Items()[int(arrow)].a
        self.TsAdoptArrowAnnots(annot_mark, parent_id, arrow_id, ltok.start)
        return arrow
    }
    if self.ts {
        try self.TsCoverEnd(saved_cover)
    }

    // Not an arrow: a rest element or trailing comma is an error, and so is every cover error left.
    if rest_pos >= 0 || trailing_comma_pos >= 0 {
        pos := if rest_pos >= 0 { rest_pos } else { trailing_comma_pos }
        fail ParseError(kind: ParseErrorKind.InvalidCoverGrammar, pos: Trunc[u32](pos), phase: ErrorPhase.Syntax)
    }
    count := self.scratch.Len() - mark
    for i in mark..self.scratch.Len() {
        item := self.scratch.Items()[i]
        try self.FlushSubtreeCoverErrors(item)
    }
    var inner: u32 = 0
    if count == 1 {
        inner = self.scratch.Items()[mark]
        self.scratch.Truncate(mark)
    } else {
        ex_start := try self.ScratchToExtra(mark)
        inner = try self.CurBodyMut().AddNode(AstNode(
            kind: NodeKind.SequenceExpr,
            flags: 0,
            pos: ltok.start,
            a: ex_start,
            b: Trunc[u32](count),
        ))
    }
    return try self.CurBodyMut().AddNode(AstNode(
        kind: NodeKind.ParenExpr,
        flags: 0,
        pos: ltok.start,
        a: inner,
        b: 0,
    ))
}

// What an arrow's parameters, rewritten from a cover, are (15.3.1): the
// first duplicate name (always an error) and the first name that a strict
// body forbids (an error only if the body is strict, known after its prologue).
struct ArrowParams {
    nodes: List[u32]
    seen: List[u32]
    length: u16
    is_simple: bool
    has_dup: bool
    dup_pos: u32
    has_strict_err: bool
    strict_pos: u32
}

ArrowParams.New(a: &Arena): ArrowParams {
    return ArrowParams(
        nodes: List[u32].New(a),
        seen: List[u32].New(a),
        length: 0,
        is_simple: true,
        has_dup: false,
        dup_pos: 0,
        has_strict_err: false,
        strict_pos: 0,
    )
}

// Records a bound name: its first repetition is the duplicate reported.
ArrowParams.NoteName(mut self, atom: u32, pos: u32): OutOfMemory!void {
    if !self.has_dup {
        for prev in self.seen.Items() {
            if prev == atom {
                self.has_dup = true
                self.dup_pos = pos
                break
            }
        }
    }
    try self.seen.Push(atom)
}

ArrowParams.NoteStrictErr(mut self, pos: u32) {
    if !self.has_strict_err {
        self.has_strict_err = true
        self.strict_pos = pos
    }
}

// ArrowFormalParameters from the items of a parenthesized cover or of
// `async(...)` arguments, pushed on the scratch stack since `mark` (15.3.1,
// 15.9.1): each item becomes a binding element.
Parser.ParseArrowFromExprItems(mut self, head_start: u32, is_async: bool, mark: int): ParseResultError!u32 {
    var params := ArrowParams.New(self.a)
    var saw_default := false
    end := self.scratch.Len()
    for k in mark..end {
        idx := self.scratch.Items()[k]
        nd := self.CurBody().nodes.Items()[int(idx)]
        if nd.kind == NodeKind.SpreadExpr {
            // A rest parameter is last, with no initializer and no comma after it.
            if k != end - 1 || (nd.flags & NodeFlagDefault) != 0 || self.CurBody().nodes.Items()[int(nd.a)].kind == NodeKind.AssignExpr {
                fail ParseError(kind: ParseErrorKind.InvalidCoverGrammar, pos: nd.pos, phase: ErrorPhase.Syntax)
            }
            params.is_simple = false
            try self.RewriteExprAsBindingPattern(nd.a, is_async, mut params)
            self.CurBodyMut().nodes.ItemsMut()[int(idx)].kind = NodeKind.RestElement
        } else {
            if nd.kind != NodeKind.IdentRef {
                params.is_simple = false
            }
            // An initializer inside a destructuring pattern does not
            // default the parameter, only the outer assignment does.
            if nd.kind == NodeKind.AssignExpr {
                saw_default = true
            } else if !saw_default {
                params.length += 1
            }
            try self.RewriteExprAsBindingPattern(idx, is_async, mut params)
        }
        try params.nodes.Push(idx)
    }
    self.scratch.Truncate(mark)
    return try self.ParseArrowBody(head_start, is_async, mut params)
}

// `x => body` or `async x => body`, the name already read.
Parser.ParseArrowAfterParams(mut self, head_start: u32, is_async: bool, atom: u32, param_pos: u32): ParseResultError!u32 {
    var params := ArrowParams.New(self.a)
    try self.NoteBindingName(atom, param_pos, mut params)
    params.length = 1
    try params.nodes.Push(try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.BindingIdent, flags: 0, pos: param_pos, a: atom, b: 0)))
    return try self.ParseArrowBody(head_start, is_async, mut params)
}

// The arrow's body, with `self.cur` after `=>`: its parameters, parsed in the
// parent, are copied into the arrow's own AST (one tree per body).
Parser.ParseArrowBody(mut self, head_start: u32, is_async: bool, params: mut ArrowParams): ParseResultError!u32 {
    // 15.3.1: an arrow's parameter list may never hold a duplicate.
    if params.has_dup {
        try self.AddDiag(ErrorPhase.Resolution, ParseErrorKind.DuplicateParameter, params.dup_pos, 0)
    }
    parent_id := self.CurBody().body_id
    kind := if is_async { FunctionKind.AsyncArrow } else { FunctionKind.Arrow }
    new_id := Trunc[u32](self.bodies.Len())
    var nb := try ChildBodyBuilder(self.a, self.CurBody(), new_id, kind, head_start, false)
    nb.has_simple_params = params.is_simple
    nb.has_dup_params = params.has_dup
    nb.dup_param_pos = params.dup_pos
    nb.has_strict_param_err = params.has_strict_err
    nb.strict_param_err_pos = params.strict_pos
    nb.declared_param_count = Trunc[u16](params.nodes.Len())
    nb.length_count = params.length
    // Clones first: a clone appends its own extra entries, so the span follows them.
    for i in 0..params.nodes.Len() {
        params.nodes.ItemsMut()[i] = try self.CloneSubtreeTo(mut nb, params.nodes.Items()[i], 0)
    }
    p_start := try nb.PushExtraSlice(params.nodes.Items())
    nb.params_node = try nb.AddNode(AstNode(kind: NodeKind.FormalParams, flags: 0, pos: head_start, a: p_start, b: Trunc[u32](params.nodes.Len())))
    try self.OpenBody(nb)
    self.AdoptParamBodies(new_id, parent_id, head_start)

    if self.cur.kind == TokenKind.LBrace {
        try self.ParseBlockBodyAndEnd(head_start, true, LexGoal.Div)
    } else {
        try self.ParseExprBodyAndEnd(head_start)
    }
    return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.ArrowExpr, flags: if is_async { NodeFlagAsync } else { 0 }, pos: head_start, a: new_id, b: 0))
}

// The bodies created while the arrow's parameters were parsed (as an expression,
// in the parent) are the arrow's children: a closure in a default sees the
// parameters (ECMA-262 10.2.11). Bodies are created in source order of their
// heads, so they are the run just before the arrow whose heads lie in its head.
Parser.AdoptParamBodies(mut self, arrow_id: u32, parent_id: u32, head_start: u32) {
    var bi := int(arrow_id) - 1
    for bi > int(parent_id) && self.bodies.At(bi).start_pos >= head_start {
        rec := self.bodies.AtMut(bi)
        if rec.parent_body_id == Trunc[i32](parent_id) {
            rec.parent_body_id = Trunc[i32](arrow_id)
        }
        bi -= 1
    }
}

// Clones an AST subtree from `self.CurBody()` into destination `dst` `BodyBuilder` (keeps per-body ASTs independent).
// What the subtree uses becomes the arrow's: `this`, `arguments`, `new.target`, `super` and direct `eval`.
Parser.CloneSubtreeTo(&self, dst: mut BodyBuilder, src_idx: u32, depth: u32): ParseResultError!u32 {
    if src_idx == 0 {
        return 0
    }
    try self.CheckWalkDepth(depth)
    src := self.CurBody()
    n := src.nodes.Items()[int(src_idx)]
    self.NoteClonedUse(dst, src, n)
    return match n.kind {
        .BindingIdent | .IdentRef | .ThisExpr | .SuperExpr | .LiteralNull | .LiteralBool |
            .LiteralNum | .LiteralBigInt | .LiteralStr | .LiteralRegex | .Elision |
            .MetaProperty | .TemplateQuasi | .PrivateIdentRef {
            try dst.AddNode(n)
        }
        .SpreadExpr | .RestElement | .ParenExpr | .AwaitExpr | .YieldExpr | .MemberExpr | .PrivateMemberExpr | .MethodProperty {
            ca := try self.CloneSubtreeTo(dst, n.a, depth + 1)
            try dst.AddNode(AstNode(kind: n.kind, flags: n.flags, pos: n.pos, a: ca, b: n.b))
        }
        .UnaryExpr | .UpdateExpr {
            cb := try self.CloneSubtreeTo(dst, n.b, depth + 1)
            try dst.AddNode(AstNode(kind: n.kind, flags: n.flags, pos: n.pos, a: n.a, b: cb))
        }
        .AssignPattern | .PropertyPattern | .Property | .KeyedMemberExpr | .OptChainExpr | .TaggedTemplateExpr | .DynamicImport {
            ca := try self.CloneSubtreeTo(dst, n.a, depth + 1)
            cb := try self.CloneSubtreeTo(dst, n.b, depth + 1)
            try dst.AddNode(AstNode(kind: n.kind, flags: n.flags, pos: n.pos, a: ca, b: cb))
        }
        .ArrayPattern | .ArrayExpr | .ObjectPattern | .ObjectExpr | .SequenceExpr | .TemplateExpr {
            ex := try self.CloneListTo(dst, int(n.a), int(n.b), depth, false)
            try dst.AddNode(AstNode(kind: n.kind, flags: n.flags, pos: n.pos, a: ex, b: n.b))
        }
        .BinaryExpr | .LogicalExpr | .AssignExpr {
            ex_i := int(n.a)
            lhs := try self.CloneSubtreeTo(dst, src.extra.Items()[ex_i + 1], depth + 1)
            rhs := try self.CloneSubtreeTo(dst, src.extra.Items()[ex_i + 2], depth + 1)
            nex := try dst.PushExtra(src.extra.Items()[ex_i])
            _ = try dst.PushExtra(lhs)
            _ = try dst.PushExtra(rhs)
            try dst.AddNode(AstNode(kind: n.kind, flags: n.flags, pos: n.pos, a: nex, b: 0))
        }
        .ConditionalExpr {
            t := try self.CloneSubtreeTo(dst, n.a, depth + 1)
            ex_i := int(n.b)
            c := try self.CloneSubtreeTo(dst, src.extra.Items()[ex_i], depth + 1)
            a := try self.CloneSubtreeTo(dst, src.extra.Items()[ex_i + 1], depth + 1)
            nex := try dst.PushExtra(c)
            _ = try dst.PushExtra(a)
            try dst.AddNode(AstNode(kind: n.kind, flags: n.flags, pos: n.pos, a: t, b: nex))
        }
        .CallExpr | .NewExpr {
            ca := try self.CloneSubtreeTo(dst, n.a, depth + 1)
            ex_i := int(n.b)
            nex := try self.CloneListTo(dst, ex_i + 1, int(src.extra.Items()[ex_i]), depth, true)
            try dst.AddNode(AstNode(kind: n.kind, flags: n.flags, pos: n.pos, a: ca, b: nex))
        }
        .ClassExpr { try self.CloneClassTo(dst, n, depth) }
        _ {
            try dst.AddNode(n)
        }
    }
}

// Clones the `cnt` child nodes listed at `extra[start..]` and lists the clones
// in `dst`'s extra, after their count when `counted`; returns where that list starts.
Parser.CloneListTo(&self, dst: mut BodyBuilder, start: int, cnt: int, depth: u32, counted: bool): ParseResultError!u32 {
    var out := List[u32].New(self.a)
    for k in 0..cnt {
        try out.Push(try self.CloneSubtreeTo(dst, self.CurBody().extra.Items()[start + k], depth + 1))
    }
    if counted {
        list := try dst.PushExtra(Trunc[u32](cnt))
        _ = try dst.PushExtraSlice(out.Items())
        return list
    }
    return try dst.PushExtraSlice(out.Items())
}

// Transfers body-use flags for a cloned node from the parent body to the arrow body.
Parser.NoteClonedUse(&self, dst: mut BodyBuilder, src: &BodyBuilder, n: AstNode) {
    match n.kind {
        .ThisExpr { dst.uses.this = true }
        .IdentRef { dst.uses.arguments = dst.uses.arguments || n.a == self.arguments_atom }
        .MetaProperty { dst.uses.new_target = dst.uses.new_target || n.a == 0 }
        .MemberExpr | .KeyedMemberExpr {
            dst.uses.super_prop = dst.uses.super_prop || src.nodes.Items()[int(n.a)].kind == NodeKind.SuperExpr
        }
        .CallExpr {
            dst.uses.super_call = dst.uses.super_call || src.nodes.Items()[int(n.a)].kind == NodeKind.SuperExpr
            if (n.flags & NodeFlagDirectEval) != 0 {
                dst.uses.direct_eval = true
                dst.uses.sloppy_direct_eval = dst.uses.sloppy_direct_eval || !dst.strict
            }
        }
        _ {}
    }
}

// A class expression's header and elements (name, heritage, then each
// method, field or static block); the element bodies are trees of their own.
Parser.CloneClassTo(&self, dst: mut BodyBuilder, n: AstNode, depth: u32): ParseResultError!u32 {
    src := self.CurBody()
    ex_i := int(n.a)
    cnt := int(src.extra.Items()[ex_i + 2])
    heritage := try self.CloneSubtreeTo(dst, src.extra.Items()[ex_i + 1], depth + 1)
    var elems := List[u32].New(self.a)
    for k in 0..cnt {
        el := src.nodes.Items()[int(src.extra.Items()[ex_i + 3 + k])]
        var copy := el
        match el.kind {
            .ClassMethod {
                key := try self.CloneSubtreeTo(dst, src.extra.Items()[int(el.a)], depth + 1)
                copy.a = try dst.PushExtra(key)
                _ = try dst.PushExtra(src.extra.Items()[int(el.a) + 1])
            }
            .ClassField { copy.a = try self.CloneSubtreeTo(dst, el.a, depth + 1) }
            _ {}
        }
        try elems.Push(try dst.AddNode(copy))
    }
    hdr := try dst.PushExtra(src.extra.Items()[ex_i])
    _ = try dst.PushExtra(heritage)
    _ = try dst.PushExtra(Trunc[u32](cnt))
    _ = try dst.PushExtraSlice(elems.Items())
    return try dst.AddNode(AstNode(kind: n.kind, flags: n.flags, pos: n.pos, a: hdr, b: n.b))
}
