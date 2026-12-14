// Why: Parses ECMAScript expressions from assignment and `yield` down through binary precedence climbing, unary/update, `new`, `import()`, member access, calls, and optional chains.
// What: `BinaryOpInfo`, `IsAssignOp`, `Parser.ParseExpression`, `Parser.ParseAssignmentExpr`, `Parser.ParseBinaryPrec`, `Parser.ParseUnaryExpr`, `Parser.ParseUpdateExpr`, `Parser.ParseLeftHandSideExpr`, `Parser.ParseNewExpr`, `Parser.ParseMemberCallSuffixes`, and `Parser.ParseArguments`.
// How: Uses a single-pass precedence climber with stack checks on recursive entry, handles bare-identifier arrows without rewind, and flushes pending cover errors when a prefix remains an expression.

// The precedence of the relational operators, the only level `#x in o` stands at (13.10).
const RelationalPrec: int = 8

// Operator precedence table for binary/logical operators.
// Returns `(prec, is_right_assoc, is_logical)` where `prec == 0` means not a binary operator.
BinaryOpInfo(kind: TokenKind, allow_in: bool): (prec: int, right_assoc: bool, is_logical: bool) {
    return match kind {
        .QuestionQuestion { (prec: 1, right_assoc: false, is_logical: true) }
        .PipePipe { (prec: 2, right_assoc: false, is_logical: true) }
        .AmpAmp { (prec: 3, right_assoc: false, is_logical: true) }
        .Pipe { (prec: 4, right_assoc: false, is_logical: false) }
        .Caret { (prec: 5, right_assoc: false, is_logical: false) }
        .Amp { (prec: 6, right_assoc: false, is_logical: false) }
        .EqEq | .BangEq | .EqEqEq | .BangEqEq { (prec: 7, right_assoc: false, is_logical: false) }
        .Lt | .LtEq | .Gt | .GtEq | .KwInstanceof { (prec: RelationalPrec, right_assoc: false, is_logical: false) }
        .KwIn {
            if allow_in {
                (prec: RelationalPrec, right_assoc: false, is_logical: false)
            } else {
                (prec: 0, right_assoc: false, is_logical: false)
            }
        }
        .LtLt | .GtGt | .GtGtGt { (prec: 9, right_assoc: false, is_logical: false) }
        .Plus | .Minus { (prec: 10, right_assoc: false, is_logical: false) }
        .Star | .Slash | .Percent { (prec: 11, right_assoc: false, is_logical: false) }
        .StarStar { (prec: 12, right_assoc: true, is_logical: false) }
        _ { (prec: 0, right_assoc: false, is_logical: false) }
    }
}

IsAssignOp(kind: TokenKind): bool {
    return match kind {
        .Eq | .PlusEq | .MinusEq | .StarEq | .SlashEq | .PercentEq | .StarStarEq |
            .LtLtEq | .GtGtEq | .GtGtGtEq | .AmpEq | .CaretEq | .PipeEq |
            .AmpAmpEq | .PipePipeEq | .QuestionQuestionEq { true }
        _ { false }
    }
}

// Parses `Expression` (`AssignmentExpression (',' AssignmentExpression)*`).
Parser.ParseExpression(mut self, allow_in: bool): ParseResultError!u32 {
    first := try self.ParseAssignmentExpr(allow_in)
    if self.cur.kind != TokenKind.Comma {
        return first
    }
    mark := self.scratch.Len()
    try self.ScratchPush(first)
    for self.cur.kind == TokenKind.Comma {
        _ = try self.Advance(LexGoal.RegExp)
        try self.ScratchPush(try self.ParseAssignmentExpr(allow_in))
    }
    return try self.AddSequenceNode(first, mark)
}

// The SequenceExpr of the items pushed since `mark`, the first being `first`.
Parser.AddSequenceNode(mut self, first: u32, mark: int): OutOfMemory!u32 {
    pos := self.CurBody().nodes.Items()[int(first)].pos
    return try self.AddListNode(NodeKind.SequenceExpr, pos, mark)
}

// Parses `AssignmentExpression` (ECMA-262 13.15, including Yield, Arrow, AsyncArrow, Conditional, Assignment).
// Expression whose first AssignmentExpression keeps its cover errors: a `for`
// head that `in` or `of` may make a pattern. A sequence is an expression.
Parser.ParseExpressionCover(mut self, allow_in: bool): ParseResultError!u32 {
    first := try self.ParseAssignmentOrCover(allow_in)
    if self.cur.kind != TokenKind.Comma {
        return first
    }
    try self.FlushSubtreeCoverErrors(first)
    mark := self.scratch.Len()
    try self.ScratchPush(first)
    for self.cur.kind == TokenKind.Comma {
        _ = try self.Advance(LexGoal.RegExp)
        try self.ScratchPush(try self.ParseAssignmentExpr(allow_in))
    }
    return try self.AddSequenceNode(first, mark)
}

// AssignmentExpression (13.15) in a position where it stays an expression:
// cover errors left in it are reported.
Parser.ParseAssignmentExpr(mut self, allow_in: bool): ParseResultError!u32 {
    e := try self.ParseAssignmentOrCover(allow_in)
    try self.FlushSubtreeCoverErrors(e)
    return e
}

// True iff expression `idx` is the lone identifier `head` the expression began with.
Parser.IsBareIdent(&self, idx: u32, head: Token): bool {
    n := self.CurBody().nodes.Items()[int(idx)]
    return n.kind == NodeKind.IdentRef && n.pos == head.start && self.IsIdentTokenAllowed(head)
}

// `x => body` or `async x => body`, whose head was read as an identifier
// expression: JavaScript arrow heads need no rewind, so nothing is parsed again.
Parser.ParseIdentArrow(mut self, head: Token): ParseResultError!?u32 {
    if self.cur.HasNewlineBefore() {
        return none
    }
    if self.cur.kind == TokenKind.Arrow {
        atom := try self.CookContextIdentAtom(head, true, false)
        _ = try self.Advance(LexGoal.RegExp) // '=>'
        return some(try self.ParseArrowAfterParams(head.start, false, atom, head.start))
    }
    // `async` then a name on the same line can only begin an async arrow (15.9).
    if !self.IsContextual(head, "async") || !self.IsIdentTokenAllowed(self.cur) {
        return none
    }
    // The one rewind left, on the rare `async name`: `for (async of ...)` must still be seen.
    cp := self.Mark()
    ptok := try self.Advance(LexGoal.Div)
    if self.cur.kind != TokenKind.Arrow || self.cur.HasNewlineBefore() {
        self.Rewind(cp)
        return none
    }
    atom := try self.CookContextIdentAtom(ptok, true, false)
    if atom == self.await_atom {
        fail ParseError(kind: ParseErrorKind.IllegalAwait, pos: ptok.start, phase: ErrorPhase.Syntax)
    }
    _ = try self.Advance(LexGoal.RegExp) // '=>'
    return some(try self.ParseArrowAfterParams(head.start, true, atom, ptok.start))
}

// AssignmentExpression as an element of a cover: an array or object literal,
// a parenthesized list or `async(...)` arguments, which may yet be
// reinterpreted as a pattern. Its cover errors wait for the enclosing decision.
Parser.ParseAssignmentOrCover(mut self, allow_in: bool): ParseResultError!u32 {
    // Checks stack depth once per recursion: every expression nesting passes here, through
    // ParseUnaryExpr or ParseNewExpr (`!!x`, `new new X`), or a class heritage.
    try self.CheckStack(self.cur.start)
    self.depth += 1
    defer { self.depth -= 1 }

    if self.cur.kind == TokenKind.KwYield {
        // A generator's parameters may not yield (15.5.1); its body yields.
        if self.CurBody().forbid_yield_in_params {
            fail ParseError(kind: ParseErrorKind.IllegalYield, pos: self.cur.start, phase: ErrorPhase.Syntax)
        }
        if self.CurBody().in_generator {
            return try self.ParseYieldExpr(allow_in)
        }
    }
    head := self.cur
    lhs := try self.ParseConditionalOrBinary(allow_in)
    if self.IsBareIdent(lhs, head) {
        if arrow := try self.ParseIdentArrow(head) {
            return arrow
        }
    }
    if IsAssignOp(self.cur.kind) {
        return try self.ParseAssignmentRest(lhs, allow_in)
    }
    return lhs
}

// YieldExpression (15.5): `yield`, `yield AssignmentExpression`, `yield* AssignmentExpression`.
Parser.ParseYieldExpr(mut self, allow_in: bool): ParseResultError!u32 {
    ytok := try self.Advance(LexGoal.RegExp)
    var delegate := false
    var arg: u32 = 0
    if !self.cur.HasNewlineBefore() {
        if self.cur.kind == TokenKind.Star {
            delegate = true
            _ = try self.Advance(LexGoal.RegExp)
            arg = try self.ParseAssignmentExpr(allow_in)
        } else if CanStartExpression(self.cur.kind) {
            arg = try self.ParseAssignmentExpr(allow_in)
        }
    }
    return try self.CurBodyMut().AddNode(AstNode(
        kind: NodeKind.YieldExpr,
        flags: if delegate { NodeFlagGenerator } else { 0 },
        pos: ytok.start,
        a: arg,
        b: 0,
    ))
}

// `= AssignmentExpression` or a compound assignment after the target `lhs`
// (13.15.1): `=` may destructure; the compound forms need a simple target.
Parser.ParseAssignmentRest(mut self, lhs: u32, allow_in: bool): ParseResultError!u32 {
    op_tok := try self.Advance(LexGoal.RegExp)
    if op_tok.kind != TokenKind.Eq {
        match self.CurBody().nodes.Items()[int(lhs)].kind {
            .ArrayExpr | .ObjectExpr | .ArrayPattern | .ObjectPattern {
                fail ParseError(kind: ParseErrorKind.InvalidAssignmentTarget, pos: op_tok.start, phase: ErrorPhase.Syntax)
            }
            _ {}
        }
    }
    logical := op_tok.kind == TokenKind.AmpAmpEq || op_tok.kind == TokenKind.PipePipeEq || op_tok.kind == TokenKind.QuestionQuestionEq
    if logical || !self.LegacyCallTarget(lhs) {
        try self.RewriteExprAsAssignTarget(lhs, true)
    }
    rhs := try self.ParseAssignmentExpr(allow_in)
    b := self.CurBodyMut()
    ex_i := try b.PushExtra(TokenKindToOpCode(op_tok.kind))
    _ = try b.PushExtra(lhs)
    _ = try b.PushExtra(rhs)
    return try b.AddNode(AstNode(kind: NodeKind.AssignExpr, flags: 0, pos: b.nodes.Items()[int(lhs)].pos, a: ex_i, b: 0))
}

// Parses `ConditionalExpression` and `BinaryExpression` via precedence climbing.
Parser.ParseConditionalOrBinary(mut self, allow_in: bool): ParseResultError!u32 {
    expr := try self.ParseBinaryPrec(1, allow_in, false, false)
    if self.cur.kind == TokenKind.Question {
        try self.CheckNotArrow(expr)
        try self.FlushSubtreeCoverErrors(expr)
        _ = try self.Advance(LexGoal.RegExp)
        in_true := self.ts_in_cond_true
        self.ts_in_cond_true = self.ts
        cons := try self.ParseAssignmentExpr(true)
        self.ts_in_cond_true = in_true
        _ = try self.Expect(TokenKind.Colon, LexGoal.RegExp)
        alt := try self.ParseAssignmentExpr(allow_in)
        ex_i := try self.CurBodyMut().PushExtra(cons)
        _ = try self.CurBodyMut().PushExtra(alt)
        return try self.CurBodyMut().AddNode(AstNode(
            kind: NodeKind.ConditionalExpr,
            flags: 0,
            pos: self.CurBody().nodes.Items()[int(expr)].pos,
            a: expr,
            b: ex_i,
        ))
    }
    return expr
}

Parser.ParseBinaryPrec(
    mut self,
    min_prec: int,
    allow_in: bool,
    saw_nullish: bool,
    saw_or_and: bool,
): ParseResultError!u32 {
    // Special ES2022 `PrivateIdentifier in ShiftExpression` (class-fields-private-in).
    var lhs: u32 = 0
    var lhs_was_unary := false
    var cur_saw_nullish := saw_nullish
    var cur_saw_or_and := saw_or_and

    if self.cur.kind == TokenKind.PrivateIdent && allow_in && min_prec <= RelationalPrec {
        ptok := try self.Advance(LexGoal.Div)
        atom := try self.CookIdentNameAtom(ptok)
        cls_idx := self.CurBody().enclosing_class_idx
        try self.CurBodyMut().private_uses.Push(PrivateNameUse(name_atom: atom, pos: ptok.start, class_idx: cls_idx))
        if self.cur.kind != TokenKind.KwIn {
            fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: ptok.start, phase: ErrorPhase.Syntax)
        }
        lhs = try self.CurBodyMut().AddNode(AstNode(
            kind: NodeKind.PrivateIdentRef,
            flags: 0,
            pos: ptok.start,
            a: atom,
            b: 0,
        ))
    } else {
        ur := try self.ParseUnaryExpr()
        lhs = ur.node
        lhs_was_unary = ur.is_unary
    }

    for {
        // TypeScript's `as` and `satisfies` stand at the relational level; erased, the operand stays.
        lhs_pos := self.CurBody().nodes.Items()[int(lhs)].pos
        if self.ts && RelationalPrec >= min_prec && try self.TsSkipAsOrSatisfies(lhs_pos) {
            lhs_was_unary = false
            continue
        }
        info := BinaryOpInfo(self.cur.kind, allow_in)
        if info.prec < min_prec {
            break
        }
        op_tok := self.cur
        // ECMA-262 13.6: ExponentiationExpression LHS cannot be an unparenthesized UnaryExpression.
        if op_tok.kind == TokenKind.StarStar && lhs_was_unary {
            fail ParseError(kind: ParseErrorKind.ExponentiationUnaryLhs, pos: op_tok.start, phase: ErrorPhase.Syntax)
        }
        // ECMA-262 13.13: cannot mix `??` with `&&` or `||` without parentheses.
        if op_tok.kind == TokenKind.QuestionQuestion {
            if cur_saw_or_and {
                fail ParseError(kind: ParseErrorKind.NullishCoalescingMix, pos: op_tok.start, phase: ErrorPhase.Syntax)
            }
            cur_saw_nullish = true
        } else if op_tok.kind == TokenKind.AmpAmp || op_tok.kind == TokenKind.PipePipe {
            if cur_saw_nullish {
                fail ParseError(kind: ParseErrorKind.NullishCoalescingMix, pos: op_tok.start, phase: ErrorPhase.Syntax)
            }
            cur_saw_or_and = true
        }
        try self.CheckNotArrow(lhs)
        try self.FlushSubtreeCoverErrors(lhs)
        _ = try self.Advance(LexGoal.RegExp)
        next_min := if info.right_assoc { info.prec } else { info.prec + 1 }
        rhs := try self.ParseBinaryPrec(next_min, allow_in, cur_saw_nullish, cur_saw_or_and)
        try self.CheckNotArrow(rhs)
        try self.FlushSubtreeCoverErrors(rhs)
        ex_i := try self.CurBodyMut().PushExtra(TokenKindToOpCode(op_tok.kind))
        _ = try self.CurBodyMut().PushExtra(lhs)
        _ = try self.CurBodyMut().PushExtra(rhs)
        nkind := if info.is_logical { NodeKind.LogicalExpr } else { NodeKind.BinaryExpr }
        lhs = try self.CurBodyMut().AddNode(AstNode(
            kind: nkind,
            flags: 0,
            pos: self.CurBody().nodes.Items()[int(lhs)].pos,
            a: ex_i,
            b: 0,
        ))
        lhs_was_unary = false
    }
    return lhs
}

// Parses `UnaryExpression` (`delete`, `void`, `typeof`, `+`, `-`, `~`, `!`, `await`, or `UpdateExpression`).
Parser.ParseUnaryExpr(mut self): ParseResultError!(node: u32, is_unary: bool) {
    try self.CheckStack(self.cur.start)
    self.depth += 1
    defer { self.depth -= 1 }

    k := self.cur.kind
    if k == TokenKind.KwDelete || k == TokenKind.KwVoid || k == TokenKind.KwTypeof ||
        k == TokenKind.Plus || k == TokenKind.Minus || k == TokenKind.Tilde || k == TokenKind.Bang {
        utok := try self.Advance(LexGoal.RegExp)
        arg := try self.ParseUnaryExpr()
        try self.CheckNotArrow(arg.node)
        try self.FlushSubtreeCoverErrors(arg.node)
        if k == TokenKind.KwDelete {
            // Check private identifier deletion (always early error) & bare identifier deletion in strict mode.
            var target := self.CurBody().nodes.Items()[int(self.UnwrapParens(arg.node))]
            if target.kind == NodeKind.OptChainExpr {
                // `this?.#x`: the chain's link names the private member.
                target = self.CurBody().nodes.Items()[int(target.a)]
            }
            tkind := target.kind
            if tkind == NodeKind.PrivateMemberExpr {
                try self.AddDiag(ErrorPhase.BodyAnalysis, ParseErrorKind.IllegalDelete, utok.start, utok.len)
            } else if tkind == NodeKind.IdentRef && self.CurBody().strict {
                try self.AddDiag(ErrorPhase.BodyAnalysis, ParseErrorKind.IllegalDelete, utok.start, utok.len)
            }
        }
        n := try self.CurBodyMut().AddNode(AstNode(
            kind: NodeKind.UnaryExpr,
            flags: 0,
            pos: utok.start,
            a: TokenKindToOpCode(k),
            b: arg.node,
        ))
        return (node: n, is_unary: true)
    }

    if k == TokenKind.KwAwait && (self.AwaitIsExpr() || self.CurBody().forbid_await_in_params) {
        if self.CurBody().forbid_await_in_params {
            fail ParseError(kind: ParseErrorKind.IllegalAwait, pos: self.cur.start, phase: ErrorPhase.Syntax)
        }
        atok := try self.Advance(LexGoal.RegExp)
        arg := try self.ParseUnaryExpr()
        try self.CheckNotArrow(arg.node)
        try self.FlushSubtreeCoverErrors(arg.node)
        n := try self.CurBodyMut().AddNode(AstNode(
            kind: NodeKind.AwaitExpr,
            flags: 0,
            pos: atok.start,
            a: arg.node,
            b: 0,
        ))
        return (node: n, is_unary: true)
    }

    up := try self.ParseUpdateExpr()
    return (node: up, is_unary: false)
}

// Unwraps `ParenExpr` wrappers to inspect underlying target node.
Parser.UnwrapParens(&self, idx: u32): u32 {
    var cur := idx
    for cur != 0 && int(cur) < self.CurBody().nodes.Len() {
        n := self.CurBody().nodes.Items()[int(cur)]
        if n.kind != NodeKind.ParenExpr {
            break
        }
        cur = n.a
    }
    return cur
}

// Parses `UpdateExpression` (prefix `++`/`--` or `LeftHandSideExpression` + postfix `++`/`--`).
Parser.ParseUpdateExpr(mut self): ParseResultError!u32 {
    if self.cur.kind == TokenKind.PlusPlus || self.cur.kind == TokenKind.MinusMinus {
        utok := try self.Advance(LexGoal.RegExp)
        target := try self.ParseUnaryExpr()
        try self.FlushSubtreeCoverErrors(target.node)
        try self.ValidateSimpleUpdateTarget(target.node)
        return try self.CurBodyMut().AddNode(AstNode(
            kind: NodeKind.UpdateExpr,
            flags: 0,
            pos: utok.start,
            a: TokenKindToOpCode(utok.kind),
            b: target.node,
        ))
    }
    lhs := try self.ParseLeftHandSideExpr()
    if !self.cur.HasNewlineBefore() && (self.cur.kind == TokenKind.PlusPlus || self.cur.kind == TokenKind.MinusMinus) {
        try self.FlushSubtreeCoverErrors(lhs)
        try self.ValidateSimpleUpdateTarget(lhs)
        utok := try self.Advance(LexGoal.Div)
        return try self.CurBodyMut().AddNode(AstNode(
            kind: NodeKind.UpdateExpr,
            flags: NodeFlagPostfix,
            pos: self.CurBody().nodes.Items()[int(lhs)].pos,
            a: TokenKindToOpCode(utok.kind),
            b: lhs,
        ))
    }
    return lhs
}

// ECMA-262 AssignmentTargetType (sec-runtime-errors-for-function-call-assignment-targets).
// Only standalone sloppy calls get a runtime error. Logical assignment
// and nested destructuring elements still require simple targets.
Parser.LegacyCallTarget(&self, idx: u32): bool {
    if self.CurBody().strict {
        return false
    }
    call := self.CurBody().nodes.Items()[int(self.UnwrapParens(idx))]
    return call.kind == NodeKind.CallExpr && (call.flags & NodeFlagOptional) == 0 &&
        self.CurBody().nodes.Items()[int(call.a)].kind != NodeKind.SuperExpr
}

Parser.ValidateSimpleUpdateTarget(mut self, idx: u32): ParseResultError!void {
    if self.LegacyCallTarget(idx) {
        return
    }
    inner := self.UnwrapParens(idx)
    n := self.CurBody().nodes.Items()[int(inner)]
    match n.kind {
        .IdentRef {
            if self.CurBody().strict && (n.a == self.eval_atom || n.a == self.arguments_atom) {
                try self.AddDiag(ErrorPhase.BodyAnalysis, ParseErrorKind.StrictEvalOrArguments, n.pos, 0)
            }
        }
        .MemberExpr | .KeyedMemberExpr | .PrivateMemberExpr {}
        _ {
            fail ParseError(kind: ParseErrorKind.InvalidAssignmentTarget, pos: n.pos, phase: ErrorPhase.Syntax)
        }
    }
}

// Parses `LeftHandSideExpression` (`NewExpression`, `CallExpression`, `OptionalExpression`, `MemberExpression`).
Parser.ParseLeftHandSideExpr(mut self): ParseResultError!u32 {
    var base: u32 = 0
    if self.cur.kind == TokenKind.KwNew {
        base = try self.ParseNewExpr()
    } else if self.cur.kind == TokenKind.KwSuper {
        stok := try self.Advance(LexGoal.Div)
        if self.cur.kind == TokenKind.LParen {
            if !self.CurBody().allow_super_call {
                fail ParseError(kind: ParseErrorKind.IllegalSuperCall, pos: stok.start, phase: ErrorPhase.Syntax)
            }
            self.CurBodyMut().uses.super_call = true
            sup := try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.SuperExpr, flags: 0, pos: stok.start, a: 0, b: 0))
            span_idx := try self.ParseArguments()
            base = try self.CurBodyMut().AddNode(AstNode(
                kind: NodeKind.CallExpr,
                flags: 0,
                pos: stok.start,
                a: sup,
                b: span_idx,
            ))
        } else if self.cur.kind == TokenKind.Dot || self.cur.kind == TokenKind.LBracket {
            if !self.CurBody().allow_super_prop {
                fail ParseError(kind: ParseErrorKind.IllegalSuperProperty, pos: stok.start, phase: ErrorPhase.Syntax)
            }
            self.CurBodyMut().uses.super_prop = true
            base = try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.SuperExpr, flags: 0, pos: stok.start, a: 0, b: 0))
        } else {
            fail ParseError(kind: ParseErrorKind.IllegalSuperProperty, pos: stok.start, phase: ErrorPhase.Syntax)
        }
    } else if self.cur.kind == TokenKind.KwImport {
        base = try self.ParseImportExpr()
    } else {
        base = try self.ParsePrimaryExpr()
        // An arrow function is an AssignmentExpression: no suffix applies to it.
        if self.CurBody().nodes.Items()[int(base)].kind == NodeKind.ArrowExpr {
            return base
        }
    }

    return try self.ParseMemberCallSuffixes(base, true, false)
}

// An arrow function is no operand of an operator, heritage or `new` (15.3: it is an AssignmentExpression).
Parser.CheckNotArrow(&self, idx: u32): ParseError!void {
    n := self.CurBody().nodes.Items()[int(idx)]
    if n.kind == NodeKind.ArrowExpr {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: n.pos, phase: ErrorPhase.Syntax)
    }
}

// Parses `new.target` or `new MemberExpression Arguments?`.
Parser.ParseNewExpr(mut self): ParseResultError!u32 {
    try self.CheckStack(self.cur.start)
    self.depth += 1
    defer { self.depth -= 1 }

    ntok := try self.Advance(LexGoal.RegExp)
    if self.cur.kind == TokenKind.Dot {
        _ = try self.Advance(LexGoal.Div)
        if !self.IsContextual(self.cur, "target") {
            fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
        }
        _ = try self.Advance(LexGoal.Div)
        if !self.CurBody().allow_new_target {
            fail ParseError(kind: ParseErrorKind.IllegalNewTarget, pos: ntok.start, phase: ErrorPhase.Syntax)
        }
        self.CurBodyMut().uses.new_target = true
        return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.MetaProperty, flags: 0, pos: ntok.start, a: 0, b: 0))
    }

    var callee: u32 = 0
    if self.cur.kind == TokenKind.KwNew {
        callee = try self.ParseNewExpr()
    } else if self.cur.kind == TokenKind.KwImport {
        // `new import.meta` only: an ImportCall is no MemberExpression (13.3).
        ipos := self.cur.start
        callee = try self.ParseImportExpr()
        if self.CurBody().nodes.Items()[int(callee)].kind != NodeKind.MetaProperty {
            fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: ipos, phase: ErrorPhase.Syntax)
        }
    } else if self.cur.kind == TokenKind.KwSuper {
        fail ParseError(kind: ParseErrorKind.IllegalSuperCall, pos: ntok.start, phase: ErrorPhase.Syntax)
    } else {
        callee = try self.ParsePrimaryExpr()
        try self.CheckNotArrow(callee)
    }

    // Parse MemberExpression suffixes ONLY (no CallExpression `()`, no OptionalChain `?.`!).
    callee = try self.ParseMemberCallSuffixes(callee, false, false)
    try self.FlushSubtreeCoverErrors(callee)
    if self.cur.kind == TokenKind.LParen {
        span_idx := try self.ParseArguments()
        return try self.CurBodyMut().AddNode(AstNode(
            kind: NodeKind.NewExpr,
            flags: 0,
            pos: ntok.start,
            a: callee,
            b: span_idx,
        ))
    }
    empty_span := try self.CurBodyMut().PushExtra(0)
    return try self.CurBodyMut().AddNode(AstNode(
        kind: NodeKind.NewExpr,
        flags: 0,
        pos: ntok.start,
        a: callee,
        b: empty_span,
    ))
}

// Parses `import.meta`, `import(...)`, `import.source(...)`, `import.defer(...)`.
Parser.ParseImportExpr(mut self): ParseResultError!u32 {
    itok := try self.Advance(LexGoal.Div)
    if self.cur.kind != TokenKind.Dot {
        return try self.ParseImportCallArgs(itok.start, 0)
    }
    _ = try self.Advance(LexGoal.Div)
    if self.IsContextual(self.cur, "meta") {
        _ = try self.Advance(LexGoal.Div)
        if !self.CurBody().is_module {
            try self.AddDiag(ErrorPhase.Module, ParseErrorKind.ImportMetaOutsideModule, itok.start, itok.len)
        }
        return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.MetaProperty, flags: 0, pos: itok.start, a: 1, b: 0))
    }
    // The `source` and `defer` phases (flagged, 10a-features).
    var phase_flag: u16 = 0
    if self.IsContextual(self.cur, "source") {
        phase_flag = NodeFlagGetter
    } else if self.IsContextual(self.cur, "defer") {
        phase_flag = NodeFlagSetter
    } else {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
    }
    _ = try self.Advance(LexGoal.Div)
    return try self.ParseImportCallArgs(itok.start, phase_flag)
}

// `( AssignmentExpression [, AssignmentExpression] [,] )` of an ImportCall (13.3.10).
Parser.ParseImportCallArgs(mut self, pos: u32, phase_flag: u16): ParseResultError!u32 {
    _ = try self.Expect(TokenKind.LParen, LexGoal.RegExp)
    spec := try self.ParseAssignmentExpr(true)
    var opts_node: u32 = 0
    if self.cur.kind == TokenKind.Comma {
        _ = try self.Advance(LexGoal.RegExp)
        if self.cur.kind != TokenKind.RParen {
            opts_node = try self.ParseAssignmentExpr(true)
            if self.cur.kind == TokenKind.Comma {
                _ = try self.Advance(LexGoal.Div)
            }
        }
    }
    _ = try self.Expect(TokenKind.RParen, LexGoal.Div)
    return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.DynamicImport, flags: phase_flag, pos: pos, a: spec, b: opts_node))
}

// The suffixes of a LeftHandSideExpression (13.3): `.name`, `[expr]`, `?.`
// links, arguments and tagged templates, left to right. `allow_calls` is false
// in `new`'s callee, where `?.` is an error.
Parser.ParseMemberCallSuffixes(mut self, init_base: u32, allow_calls: bool, in_opt_chain: bool): ParseResultError!u32 {
    var base := init_base
    var opt_active := in_opt_chain
    var vx_cap := EmptyVxCapturedTypeArgs
    for {
        pos := self.CurBody().nodes.Items()[int(base)].pos
        match self.cur.kind {
            .Dot {
                vx_cap = EmptyVxCapturedTypeArgs
                try self.FlushSubtreeCoverErrors(base)
                _ = try self.Advance(LexGoal.Div)
                base = try self.ParseMemberName(base, 0, pos)
            }
            .LBracket {
                vx_cap = EmptyVxCapturedTypeArgs
                try self.FlushSubtreeCoverErrors(base)
                base = try self.ParseKeyedMember(base, 0, pos)
            }
            .QuestionDot {
                vx_cap = EmptyVxCapturedTypeArgs
                if !allow_calls {
                    fail ParseError(kind: ParseErrorKind.InvalidOptionalChain, pos: self.cur.start, phase: ErrorPhase.Syntax)
                }
                try self.FlushSubtreeCoverErrors(base)
                qtok := try self.Advance(LexGoal.Div)
                opt_active = true
                link := try self.ParseOptionalLink(base, qtok.start)
                base = try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.OptChainExpr, flags: 0, pos: pos, a: link, b: 0))
            }
            .LParen {
                if !allow_calls {
                    return base
                }
                // A callee stays an expression (`{a = 1}()` reports its cover error).
                try self.FlushSubtreeCoverErrors(base)
                if vx_cap.kind != VxCallTargetKind.None {
                    saved_cap := vx_cap
                    vx_cap = EmptyVxCapturedTypeArgs
                    r := try self.ApplyVxSchemaCallRewrite(base, opt_active, saved_cap)
                    base = r.node
                } else {
                    r := try self.ParseCallSuffix(base, opt_active)
                    if r.is_arrow {
                        return r.node
                    }
                    base = r.node
                }
            }
            .Bang {
                // TypeScript's non-null assertion `x!`, on the operand's line: erased.
                if !self.ts || self.cur.HasNewlineBefore() {
                    return base
                }
                vx_cap = EmptyVxCapturedTypeArgs
                _ = try self.Advance(LexGoal.Div)
                try self.TsRecordAnnot(TsAnnotKind.NonNullExpr, 0, pos, 0, 0)
            }
            .Lt {
                // TypeScript's type arguments `f<T>(x)`, `f<T>`: erased, or lowered when `velox_schema_lowering` matches `schema<T>` / `route.*<Req, Res>`.
                if !self.ts {
                    return base
                }
                lt_start := self.cur.start
                if self.opts.velox_schema_lowering && allow_calls {
                    tkind := self.ClassifyVxCallTarget(base)
                    if tkind != VxCallTargetKind.None {
                        cap_res := self.TsTryCaptureVxTypeArgs(tkind)
                        if !cap_res.matched {
                            return base
                        }
                        gt_end := self.prev_tok.start +% self.prev_tok.len
                        try self.TsRecordAnnot(TsAnnotKind.CallTypeArgs, 0, pos, lt_start, gt_end)
                        vx_cap = cap_res.captured
                        continue
                    }
                }
                if !self.TsTryTypeArgsInExpr() {
                    return base
                }
                gt_end := self.prev_tok.start +% self.prev_tok.len
                try self.TsRecordAnnot(TsAnnotKind.CallTypeArgs, 0, pos, lt_start, gt_end)
            }
            .TemplateNoSub | .TemplateHead {
                vx_cap = EmptyVxCapturedTypeArgs
                // 13.3.1: a tagged template may not follow an optional chain.
                if opt_active {
                    fail ParseError(kind: ParseErrorKind.InvalidOptionalChain, pos: self.cur.start, phase: ErrorPhase.Syntax)
                }
                try self.FlushSubtreeCoverErrors(base)
                tpl := try self.ParseTemplateLiteral(true)
                base = try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.TaggedTemplateExpr, flags: 0, pos: pos, a: base, b: tpl))
            }
            _ { return base }
        }
    }
}

// `.IdentifierName` or `.#private` after the dot; `flags` marks an optional link.
Parser.ParseMemberName(mut self, base: u32, flags: u16, pos: u32): ParseResultError!u32 {
    if self.cur.kind == TokenKind.PrivateIdent {
        // SuperProperty names no private member (13.3.7).
        if self.CurBody().nodes.Items()[int(base)].kind == NodeKind.SuperExpr {
            fail ParseError(kind: ParseErrorKind.IllegalSuperProperty, pos: self.cur.start, phase: ErrorPhase.Syntax)
        }
        ptok := try self.Advance(LexGoal.Div)
        atom := try self.CookIdentNameAtom(ptok)
        // Checked against the enclosing classes in the resolution pass (AllPrivateIdentifiersValid).
        try self.CurBodyMut().private_uses.Push(PrivateNameUse(name_atom: atom, pos: ptok.start, class_idx: self.CurBody().enclosing_class_idx))
        return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.PrivateMemberExpr, flags: flags, pos: pos, a: base, b: atom))
    }
    if self.cur.kind != TokenKind.Ident && !self.cur.kind.IsKeyword() {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
    }
    ntok := try self.Advance(LexGoal.Div)
    atom := try self.CookIdentNameAtom(ntok)
    if self.ts && self.const_enums.Len() > 0 && flags == 0 {
        if inlined := try self.TryInlineConstEnum(base, atom, pos) {
            return inlined
        }
    }
    return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.MemberExpr, flags: flags, pos: pos, a: base, b: atom))
}

// `[Expression]`, `self.cur` at the `[`.
Parser.ParseKeyedMember(mut self, base: u32, flags: u16, pos: u32): ParseResultError!u32 {
    _ = try self.Advance(LexGoal.RegExp)
    key := try self.ParseExpression(true)
    _ = try self.Expect(TokenKind.RBracket, LexGoal.Div)
    if self.ts && self.const_enums.Len() > 0 && flags == 0 {
        if inlined := try self.TryInlineConstEnumKeyed(base, key, pos) {
            return inlined
        }
    }
    return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.KeyedMemberExpr, flags: flags, pos: pos, a: base, b: key))
}

// The link after `?.` (13.3.9): arguments, `[expr]` or a name; never a template.
Parser.ParseOptionalLink(mut self, base: u32, pos: u32): ParseResultError!u32 {
    match self.cur.kind {
        .LParen {
            span_idx := try self.ParseArguments()
            return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.CallExpr, flags: NodeFlagOptional, pos: pos, a: base, b: span_idx))
        }
        .LBracket { return try self.ParseKeyedMember(base, NodeFlagOptional, pos) }
        .TemplateNoSub | .TemplateHead {
            fail ParseError(kind: ParseErrorKind.InvalidOptionalChain, pos: self.cur.start, phase: ErrorPhase.Syntax)
        }
        _ { return try self.ParseMemberName(base, NodeFlagOptional, pos) }
    }
}

// Arguments after a callee. `async(...)` followed by `=>` is the head of an
// async arrow (CoverCallExpressionAndAsyncArrowHead, 15.9), so its arguments
// keep their cover errors until that is known. `eval(...)` and `(eval)(...)`,
// not after `?.`, are direct evals (19.2.1.1).
Parser.ParseCallSuffix(mut self, base: u32, opt_active: bool): ParseResultError!(node: u32, is_arrow: bool) {
    base_node := self.CurBody().nodes.Items()[int(base)]
    // `async [no LineTerminator here] (`: an async arrow's head (15.9).
    is_async_head := base_node.kind == NodeKind.IdentRef && base_node.a == self.async_atom &&
        !self.cur.HasNewlineBefore() && !self.TokenHasEscapeAt(base_node.pos)
    // Saves the parent's `BodyUses` before parsing call arguments, which may turn out to be an async arrow's parameters.
    parent_uses := self.CurBody().uses
    parent_id := self.CurBody().body_id
    annot_mark := self.ts_annots.Len()
    saved_cover := self.ts_cover_pos
    self.ts_cover_pos = NoTsCover
    mark := try self.ParseArgumentItems(is_async_head)
    if is_async_head && self.ts {
        _ = self.TsArrowReturnType()
    }
    if is_async_head && !self.cur.HasNewlineBefore() && self.cur.kind == TokenKind.Arrow {
        self.ts_cover_pos = saved_cover
        _ = try self.Advance(LexGoal.RegExp) // '=>'
        self.CurBodyMut().uses = parent_uses
        arrow := try self.ParseArrowFromExprItems(base_node.pos, true, mark)
        arrow_id := self.CurBody().nodes.Items()[int(arrow)].a
        self.TsAdoptArrowAnnots(annot_mark, parent_id, arrow_id, base_node.pos)
        return (node: arrow, is_arrow: true)
    }
    if self.ts {
        try self.TsCoverEnd(saved_cover)
    }
    if is_async_head {
        for i in mark..self.scratch.Len() {
            item := self.scratch.Items()[i]
            try self.FlushSubtreeCoverErrors(item)
        }
    }
    span_idx := try self.ScratchToCountedExtra(mark)
    var flags: u16 = 0
    callee := self.CurBody().nodes.Items()[int(self.UnwrapParens(base))]
    if callee.kind == NodeKind.IdentRef && callee.a == self.eval_atom && !opt_active {
        flags = NodeFlagDirectEval
        self.CurBodyMut().uses.direct_eval = true
        if !self.CurBody().strict {
            self.CurBodyMut().uses.sloppy_direct_eval = true
        }
    }
    node := try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.CallExpr, flags: flags, pos: base_node.pos, a: base, b: span_idx))
    return (node: node, is_arrow: false)
}

Parser.TokenHasEscapeAt(&self, pos: u32): bool {
    s := self.src.Slice(pos, pos + 5)
    for b in s {
        if b == 0x5C {
            return true
        }
    }
    return false
}

// Tokens an AssignmentExpression can start with: what a `yield` operand begins with.
CanStartExpression(kind: TokenKind): bool {
    return match kind {
        .Ident | .PrivateIdent | .Number | .BigInt | .String | .TemplateNoSub | .TemplateHead |
            .RegExp | .KwThis | .KwSuper | .KwNull | .KwTrue | .KwFalse |
            .KwFunction | .KwClass | .KwNew | .KwImport | .KwDelete | .KwVoid |
            .KwTypeof | .KwAwait | .KwYield | .LParen | .LBracket | .LBrace |
            .Plus | .Minus | .Tilde | .Bang | .PlusPlus | .MinusMinus { true }
        _ { false }
    }
}

// `Arguments` as a counted span in `extra` (13.3.8).
Parser.ParseArguments(mut self): ParseResultError!u32 {
    mark := try self.ParseArgumentItems(false)
    return try self.ScratchToCountedExtra(mark)
}

// Pushes the arguments of `( ... )` (spreads included) on the scratch stack and
// returns the mark they start at. `allow_cover` keeps their cover errors for an
// async arrow's head (CoverCallExpressionAndAsyncArrowHead).
Parser.ParseArgumentItems(mut self, allow_cover: bool): ParseResultError!int {
    _ = try self.Expect(TokenKind.LParen, LexGoal.RegExp)
    mark := self.scratch.Len()
    for self.cur.kind != TokenKind.RParen {
        var spread_pos: i64 = -1
        if self.cur.kind == TokenKind.DotDotDot {
            spread_pos = i64((try self.Advance(LexGoal.RegExp)).start)
        }
        var arg := if !allow_cover {
            try self.ParseAssignmentExpr(true)
        } else if self.ts {
            try self.TsCoverItem()
        } else {
            try self.ParseAssignmentOrCover(true)
        }
        if spread_pos >= 0 {
            // A comma after it is fine in a call, not after an async arrow's rest parameter.
            flags: u16 = if self.cur.kind == TokenKind.Comma { NodeFlagDefault } else { 0 }
            arg = try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.SpreadExpr, flags: flags, pos: Trunc[u32](spread_pos), a: arg, b: 0))
        }
        try self.ScratchPush(arg)
        if self.cur.kind != TokenKind.Comma {
            break
        }
        _ = try self.Advance(LexGoal.RegExp)
    }
    _ = try self.Expect(TokenKind.RParen, LexGoal.Div)
    return mark
}
