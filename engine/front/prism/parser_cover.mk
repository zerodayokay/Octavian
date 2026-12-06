// Why: Tracks and flushes expression cover-grammar errors and rewrites cover expressions into destructuring assignment targets or arrow binding patterns.
// What: `Parser.FlushCoverErrorsFor`, `Parser.FlushLeftoverCoverErrors`, `Parser.ClearCoverErrorsFor`, `Parser.RewriteExprAsAssignTarget`, `Parser.CheckArrowParamExpr`, and `Parser.RewriteExprAsBindingPattern`.
// How: Stores deferred syntax/duplicate-`__proto__` cover errors per expression node so valid destructuring/arrow rewrites clear them in place while expression uses flush them once.

// Reports the cover errors attached to `node_idx` now that it stays an
// expression: a shorthand initializer is a syntax error; a duplicate
// `__proto__` is a body-analysis error, reported once.
Parser.FlushCoverErrorsFor(mut self, node_idx: u32): ParseResultError!void {
    i := self.CurBody().FindCoverErr(node_idx)
    if i < 0 {
        return
    }
    ce := self.CurBody().cover_errs.Items()[i]
    if ce.kind == CoverKind.InitName {
        fail ParseError(kind: ParseErrorKind.InvalidCoverGrammar, pos: ce.pos, phase: ErrorPhase.Syntax)
    }
    self.CurBodyMut().DropCoverErr(i)
    try self.AddDiag(ErrorPhase.BodyAnalysis, ParseErrorKind.DuplicateProtoProperty, ce.pos, 9)
}

// At a body's end every cover error was reported where its expression stayed
// one, or cleared where it became a pattern; one left would be a missed site's,
// so it is reported here instead of dropped.
Parser.FlushLeftoverCoverErrors(mut self): ParseResultError!void {
    var i := 0
    // While one is pending it lies at `i` or after: the list empties with the last.
    for self.CurBody().cover_live > 0 {
        ce := self.CurBody().cover_errs.Items()[i]
        i += 1
        if !ce.cleared {
            try self.FlushCoverErrorsFor(ce.node_idx)
        }
    }
}

// Clears the cover error of `node_idx` once it is rewritten to a pattern or arrow parameters.
Parser.ClearCoverErrorsFor(mut self, node_idx: u32) {
    i := self.CurBody().FindCoverErr(node_idx)
    if i >= 0 {
        self.CurBodyMut().DropCoverErr(i)
    }
}

// Reports the cover errors left in the subtree of `node_idx`, which stays an
// expression. Nothing to do, and nothing walked, while none is pending:
// this runs on every operand.
Parser.FlushSubtreeCoverErrors(mut self, node_idx: u32): ParseResultError!void {
    if node_idx == 0 || self.CurBody().cover_live == 0 {
        return
    }
    try self.FlushCoverErrorsFor(node_idx)
    node := self.CurBody().nodes.Items()[int(node_idx)]
    match node.kind {
        .ArrayExpr | .ObjectExpr {
            start := int(node.a)
            for k in 0..int(node.b) {
                elem := self.CurBody().extra.Items()[start + k]
                try self.FlushSubtreeCoverErrors(elem)
            }
        }
        .Property {
            if (node.flags & NodeFlagComputed) != 0 {
                try self.FlushSubtreeCoverErrors(node.a)
            }
            try self.FlushSubtreeCoverErrors(node.b)
        }
        .MethodProperty {
            if (node.flags & NodeFlagComputed) != 0 {
                try self.FlushSubtreeCoverErrors(node.a)
            }
        }
        .SpreadExpr | .ParenExpr {
            try self.FlushSubtreeCoverErrors(node.a)
        }
        _ {}
    }
}

// Rewrites expression `node_idx` in place into an assignment target: the
// AssignmentTargetType rule and the AssignmentPattern refinement of a cover
// object or array literal (ECMA-262 13.15.1, 13.15.5). Nothing is parsed again.
Parser.RewriteExprAsAssignTarget(mut self, node_idx: u32, check_strict_eval: bool): ParseResultError!void {
    try self.CheckStack(self.cur.start)
    self.depth += 1
    defer { self.depth -= 1 }

    if node_idx == 0 || int(node_idx) >= self.CurBody().nodes.Len() {
        fail ParseError(kind: ParseErrorKind.InvalidAssignmentTarget, pos: self.cur.start, phase: ErrorPhase.Syntax)
    }
    node := self.CurBody().nodes.Items()[int(node_idx)]
    match node.kind {
        .IdentRef {
            // 13.15.1: `eval` or `arguments` as a target in strict code.
            if check_strict_eval && self.CurBody().strict && (node.a == self.eval_atom || node.a == self.arguments_atom) {
                try self.AddDiag(ErrorPhase.BodyAnalysis, ParseErrorKind.StrictEvalOrArguments, node.pos, 0)
            }
        }
        // A pattern a nested `=` already rewrote is a target as it stands.
        .MemberExpr | .KeyedMemberExpr | .PrivateMemberExpr | .ArrayPattern | .ObjectPattern {}
        .ParenExpr {
            // `(a) = 1` is a simple target; a parenthesized literal or pattern is not.
            inner := self.CurBody().nodes.Items()[int(node.a)]
            match inner.kind {
                .ArrayExpr | .ObjectExpr | .ArrayPattern | .ObjectPattern | .AssignExpr {
                    fail ParseError(kind: ParseErrorKind.InvalidAssignmentTarget, pos: node.pos, phase: ErrorPhase.Syntax)
                }
                _ { try self.RewriteExprAsAssignTarget(node.a, check_strict_eval) }
            }
        }
        .ArrayExpr { try self.RewriteArrayAssignTarget(node_idx, node, check_strict_eval) }
        .ObjectExpr { try self.RewriteObjectAssignTarget(node_idx, node, check_strict_eval) }
        _ {
            fail ParseError(kind: ParseErrorKind.InvalidAssignmentTarget, pos: node.pos, phase: ErrorPhase.Syntax)
        }
    }
}

// An element or property value with an optional default: `target = init`
// becomes an AssignPattern (13.15.5 AssignmentElement, AssignmentProperty).
Parser.RewriteTargetWithDefault(mut self, idx: u32, check_strict_eval: bool): ParseResultError!void {
    n := self.CurBody().nodes.Items()[int(idx)]
    match n.kind {
        .AssignExpr {
            ex_i := int(n.a)
            if self.CurBody().extra.Items()[ex_i] != AstOpEq {
                fail ParseError(kind: ParseErrorKind.InvalidAssignmentTarget, pos: n.pos, phase: ErrorPhase.Syntax)
            }
            lhs := self.CurBody().extra.Items()[ex_i + 1]
            rhs := self.CurBody().extra.Items()[ex_i + 2]
            try self.RewriteExprAsAssignTarget(lhs, check_strict_eval)
            self.CurBodyMut().nodes.ItemsMut()[int(idx)] = AstNode(kind: NodeKind.AssignPattern, flags: 0, pos: n.pos, a: lhs, b: rhs)
        }
        // The shorthand cover `{ a = 1 }` was built as an AssignPattern already.
        .AssignPattern { try self.RewriteExprAsAssignTarget(n.a, check_strict_eval) }
        _ { try self.RewriteExprAsAssignTarget(idx, check_strict_eval) }
    }
}

// A rest element must be last, with no trailing comma (13.15.5).
Parser.CheckRestPosition(&self, k: int, cnt: int, list: AstNode, elem: AstNode): ParseResultError!void {
    if k != cnt - 1 || (list.flags & NodeFlagDefault) != 0 {
        fail ParseError(kind: ParseErrorKind.InvalidAssignmentTarget, pos: elem.pos, phase: ErrorPhase.Syntax)
    }
}

// 13.15.5 ArrayAssignmentPattern: the elements are rewritten in place and keep their span.
Parser.RewriteArrayAssignTarget(mut self, node_idx: u32, node: AstNode, check_strict_eval: bool): ParseResultError!void {
    self.ClearCoverErrorsFor(node_idx)
    start := int(node.a)
    cnt := int(node.b)
    for k in 0..cnt {
        elem_idx := self.CurBody().extra.Items()[start + k]
        elem := self.CurBody().nodes.Items()[int(elem_idx)]
        match elem.kind {
            .Elision {}
            .SpreadExpr {
                try self.CheckRestPosition(k, cnt, node, elem)
                try self.RewriteExprAsAssignTarget(elem.a, check_strict_eval)
                self.CurBodyMut().nodes.ItemsMut()[int(elem_idx)].kind = NodeKind.RestElement
            }
            _ { try self.RewriteTargetWithDefault(elem_idx, check_strict_eval) }
        }
    }
    self.CurBodyMut().nodes.ItemsMut()[int(node_idx)].kind = NodeKind.ArrayPattern
}

// 13.15.5 ObjectAssignmentPattern: properties become PropertyPatterns, a spread a rest element.
Parser.RewriteObjectAssignTarget(mut self, node_idx: u32, node: AstNode, check_strict_eval: bool): ParseResultError!void {
    self.ClearCoverErrorsFor(node_idx)
    start := int(node.a)
    cnt := int(node.b)
    for k in 0..cnt {
        prop_idx := self.CurBody().extra.Items()[start + k]
        prop := self.CurBody().nodes.Items()[int(prop_idx)]
        match prop.kind {
            .SpreadExpr {
                try self.CheckRestPosition(k, cnt, node, prop)
                // The rest target of an object pattern is a simple target, never a pattern.
                match self.CurBody().nodes.Items()[int(prop.a)].kind {
                    .ArrayExpr | .ObjectExpr | .ArrayPattern | .ObjectPattern {
                        fail ParseError(kind: ParseErrorKind.InvalidAssignmentTarget, pos: prop.pos, phase: ErrorPhase.Syntax)
                    }
                    _ {}
                }
                try self.RewriteExprAsAssignTarget(prop.a, check_strict_eval)
                self.CurBodyMut().nodes.ItemsMut()[int(prop_idx)].kind = NodeKind.RestElement
            }
            .Property {
                self.ClearCoverErrorsFor(prop_idx)
                try self.RewriteTargetWithDefault(prop.b, check_strict_eval)
                self.CurBodyMut().nodes.ItemsMut()[int(prop_idx)].kind = NodeKind.PropertyPattern
            }
            _ {
                // A method, getter or setter is no assignment target.
                fail ParseError(kind: ParseErrorKind.InvalidAssignmentTarget, pos: prop.pos, phase: ErrorPhase.Syntax)
            }
        }
    }
    self.CurBodyMut().nodes.ItemsMut()[int(node_idx)].kind = NodeKind.ObjectPattern
}

// 15.3.1, 15.9.1: an arrow's parameters contain no YieldExpression or
// AwaitExpression, and an async arrow's no `await` at all. Walks an expression
// in them (a default, a computed key), not the bodies of functions inside it.
Parser.CheckArrowParamExpr(&self, idx: u32, is_async: bool, depth: u32): ParseResultError!void {
    try self.CheckParamExprIn(self.cur_body_idx, idx, is_async, depth)
}

// As `CheckArrowParamExpr`, over the tree of body `bi`: an arrow inside an async
// arrow's parameters has its own parameters there too, under [+Await] (15.9).
Parser.CheckParamExprIn(&self, bi: int, idx: u32, is_async: bool, depth: u32): ParseResultError!void {
    if idx == 0 {
        return
    }
    try self.CheckWalkDepth(depth)
    b := &self.bodies.Items()[bi]
    n := b.nodes.Items()[int(idx)]
    extra := b.extra.Items()
    match n.kind {
        .AwaitExpr {
            fail ParseError(kind: ParseErrorKind.IllegalAwait, pos: n.pos, phase: ErrorPhase.Syntax)
        }
        .YieldExpr {
            fail ParseError(kind: ParseErrorKind.IllegalYield, pos: n.pos, phase: ErrorPhase.Syntax)
        }
        .IdentRef | .BindingIdent {
            if is_async && n.a == self.await_atom {
                fail ParseError(kind: ParseErrorKind.IllegalAwait, pos: n.pos, phase: ErrorPhase.Syntax)
            }
        }
        .ArrowExpr {
            inner := int(n.a)
            if is_async && self.bodies.Items()[inner].params_node != 0 {
                try self.CheckParamExprIn(inner, self.bodies.Items()[inner].params_node, true, depth + 1)
            }
        }
        .ParenExpr | .SpreadExpr | .OptChainExpr | .RestElement | .MemberExpr | .PrivateMemberExpr {
            try self.CheckParamExprIn(bi, n.a, is_async, depth + 1)
        }
        .UnaryExpr | .UpdateExpr {
            try self.CheckParamExprIn(bi, n.b, is_async, depth + 1)
        }
        .BinaryExpr | .LogicalExpr | .AssignExpr {
            ex_i := int(n.a)
            try self.CheckParamExprIn(bi, extra[ex_i + 1], is_async, depth + 1)
            try self.CheckParamExprIn(bi, extra[ex_i + 2], is_async, depth + 1)
        }
        .ConditionalExpr {
            try self.CheckParamExprIn(bi, n.a, is_async, depth + 1)
            ex_i := int(n.b)
            try self.CheckParamExprIn(bi, extra[ex_i], is_async, depth + 1)
            try self.CheckParamExprIn(bi, extra[ex_i + 1], is_async, depth + 1)
        }
        .CallExpr | .NewExpr {
            try self.CheckParamExprIn(bi, n.a, is_async, depth + 1)
            ex_i := int(n.b)
            for k in 0..int(extra[ex_i]) {
                try self.CheckParamExprIn(bi, extra[ex_i + 1 + k], is_async, depth + 1)
            }
        }
        .KeyedMemberExpr | .AssignPattern | .TaggedTemplateExpr | .DynamicImport {
            try self.CheckParamExprIn(bi, n.a, is_async, depth + 1)
            try self.CheckParamExprIn(bi, n.b, is_async, depth + 1)
        }
        // A property's key is an expression only when computed (`{ await: 1 }` names a key).
        .Property | .PropertyPattern | .MethodProperty {
            if (n.flags & NodeFlagComputed) != 0 {
                try self.CheckParamExprIn(bi, n.a, is_async, depth + 1)
            }
            if n.kind != NodeKind.MethodProperty {
                try self.CheckParamExprIn(bi, n.b, is_async, depth + 1)
            }
        }
        .ArrayExpr | .SequenceExpr | .TemplateExpr | .ArrayPattern | .ObjectPattern | .ObjectExpr | .FormalParams {
            start := int(n.a)
            for k in 0..int(n.b) {
                try self.CheckParamExprIn(bi, extra[start + k], is_async, depth + 1)
            }
        }
        _ {}
    }
}

// Rewrites a cover expression in place into an arrow parameter's binding
// element (15.3.1, 14.3.3): names, array and object patterns, defaults.
Parser.RewriteExprAsBindingPattern(mut self, node_idx: u32, is_async_arrow: bool, params: mut ArrowParams): ParseResultError!void {
    try self.CheckStack(self.cur.start)
    self.depth += 1
    defer { self.depth -= 1 }
    node := self.CurBody().nodes.Items()[int(node_idx)]
    match node.kind {
        .IdentRef {
            // 15.9.1: `await` binds nothing in an async arrow's parameters.
            if is_async_arrow && node.a == self.await_atom {
                fail ParseError(kind: ParseErrorKind.IllegalAwait, pos: node.pos, phase: ErrorPhase.Syntax)
            }
            try self.NoteBindingName(node.a, node.pos, params)
            self.CurBodyMut().nodes.ItemsMut()[int(node_idx)].kind = NodeKind.BindingIdent
        }
        .AssignExpr {
            ex_i := int(node.a)
            if self.CurBody().extra.Items()[ex_i] != AstOpEq {
                fail ParseError(kind: ParseErrorKind.InvalidCoverGrammar, pos: node.pos, phase: ErrorPhase.Syntax)
            }
            lhs := self.CurBody().extra.Items()[ex_i + 1]
            rhs := self.CurBody().extra.Items()[ex_i + 2]
            try self.CheckParamDefault(rhs, is_async_arrow)
            try self.RewriteExprAsBindingPattern(lhs, is_async_arrow, params)
            self.CurBodyMut().nodes.ItemsMut()[int(node_idx)] = AstNode(kind: NodeKind.AssignPattern, flags: 0, pos: node.pos, a: lhs, b: rhs)
        }
        // The shorthand cover `{ a = 1 }`, built as an AssignPattern already.
        .AssignPattern {
            try self.CheckParamDefault(node.b, is_async_arrow)
            try self.RewriteExprAsBindingPattern(node.a, is_async_arrow, params)
        }
        .ArrayExpr { try self.RewriteArrayBinding(node_idx, node, is_async_arrow, params) }
        .ObjectExpr { try self.RewriteObjectBinding(node_idx, node, is_async_arrow, params) }
        // `([a] = d) =>`: the `=` already made `[a]` an assignment pattern.
        .ArrayPattern | .ObjectPattern { try self.RewritePatternAsBinding(node, is_async_arrow, params) }
        .RestElement | .PropertyPattern { try self.RewriteExprAsBindingPattern(if node.kind == NodeKind.RestElement { node.a } else { node.b }, is_async_arrow, params) }
        _ {
            fail ParseError(kind: ParseErrorKind.InvalidCoverGrammar, pos: node.pos, phase: ErrorPhase.Syntax)
        }
    }
}

// The elements of an assignment pattern a nested `=` made, rewritten as
// binding elements: their targets must be names or patterns (14.3.3).
Parser.RewritePatternAsBinding(mut self, node: AstNode, is_async_arrow: bool, params: mut ArrowParams): ParseResultError!void {
    start := int(node.a)
    for k in 0..int(node.b) {
        elem := self.CurBody().extra.Items()[start + k]
        en := self.CurBody().nodes.Items()[int(elem)]
        if en.kind == NodeKind.Elision {
            continue
        }
        if en.kind == NodeKind.PropertyPattern && (en.flags & NodeFlagComputed) != 0 {
            try self.CheckArrowParamExpr(en.a, is_async_arrow, 0)
        }
        try self.RewriteExprAsBindingPattern(elem, is_async_arrow, params)
    }
}

// A parameter's default stays an expression, with no yield or await in it (15.3.1, 15.9.1).
Parser.CheckParamDefault(mut self, init: u32, is_async_arrow: bool): ParseResultError!void {
    try self.FlushSubtreeCoverErrors(init)
    try self.CheckArrowParamExpr(init, is_async_arrow, 0)
}

// A bound name: `eval`, `arguments` and strict reserved words are errors in
// strict code now, and in a body its directive makes strict later.
Parser.NoteBindingName(mut self, atom: u32, pos: u32, params: mut ArrowParams): ParseResultError!void {
    is_eval_args := atom == self.eval_atom || atom == self.arguments_atom
    if is_eval_args || IsStrictReservedWord(self.out.atoms.Name(atom)) {
        if self.CurBody().strict {
            ek := if is_eval_args { ParseErrorKind.StrictEvalOrArguments } else { ParseErrorKind.StrictReservedWord }
            fail ParseError(kind: ek, pos: pos, phase: ErrorPhase.Syntax)
        }
        params.NoteStrictErr(pos)
    }
    try params.NoteName(atom, pos)
}

// ArrayBindingPattern from an array literal; elements keep their span.
Parser.RewriteArrayBinding(mut self, node_idx: u32, node: AstNode, is_async_arrow: bool, params: mut ArrowParams): ParseResultError!void {
    self.ClearCoverErrorsFor(node_idx)
    start := int(node.a)
    cnt := int(node.b)
    for k in 0..cnt {
        elem_idx := self.CurBody().extra.Items()[start + k]
        elem := self.CurBody().nodes.Items()[int(elem_idx)]
        match elem.kind {
            .Elision {}
            .SpreadExpr {
                // A rest element is last, with no trailing comma and no initializer (14.3.3).
                if k != cnt - 1 || (node.flags & NodeFlagDefault) != 0 || self.CurBody().nodes.Items()[int(elem.a)].kind == NodeKind.AssignExpr {
                    fail ParseError(kind: ParseErrorKind.InvalidCoverGrammar, pos: elem.pos, phase: ErrorPhase.Syntax)
                }
                try self.RewriteExprAsBindingPattern(elem.a, is_async_arrow, params)
                self.CurBodyMut().nodes.ItemsMut()[int(elem_idx)].kind = NodeKind.RestElement
            }
            _ { try self.RewriteExprAsBindingPattern(elem_idx, is_async_arrow, params) }
        }
    }
    self.CurBodyMut().nodes.ItemsMut()[int(node_idx)].kind = NodeKind.ArrayPattern
}

// ObjectBindingPattern from an object literal: a rest element binds a name only.
Parser.RewriteObjectBinding(mut self, node_idx: u32, node: AstNode, is_async_arrow: bool, params: mut ArrowParams): ParseResultError!void {
    self.ClearCoverErrorsFor(node_idx)
    start := int(node.a)
    cnt := int(node.b)
    for k in 0..cnt {
        prop_idx := self.CurBody().extra.Items()[start + k]
        prop := self.CurBody().nodes.Items()[int(prop_idx)]
        match prop.kind {
            .SpreadExpr {
                if k != cnt - 1 || (node.flags & NodeFlagDefault) != 0 || self.CurBody().nodes.Items()[int(prop.a)].kind != NodeKind.IdentRef {
                    fail ParseError(kind: ParseErrorKind.InvalidCoverGrammar, pos: prop.pos, phase: ErrorPhase.Syntax)
                }
                try self.RewriteExprAsBindingPattern(prop.a, is_async_arrow, params)
                self.CurBodyMut().nodes.ItemsMut()[int(prop_idx)].kind = NodeKind.RestElement
            }
            .Property {
                self.ClearCoverErrorsFor(prop_idx)
                if (prop.flags & NodeFlagComputed) != 0 {
                    try self.CheckArrowParamExpr(prop.a, is_async_arrow, 0)
                }
                try self.RewriteExprAsBindingPattern(prop.b, is_async_arrow, params)
                self.CurBodyMut().nodes.ItemsMut()[int(prop_idx)].kind = NodeKind.PropertyPattern
            }
            _ {
                fail ParseError(kind: ParseErrorKind.InvalidCoverGrammar, pos: prop.pos, phase: ErrorPhase.Syntax)
            }
        }
    }
    self.CurBodyMut().nodes.ItemsMut()[int(node_idx)].kind = NodeKind.ObjectPattern
}
