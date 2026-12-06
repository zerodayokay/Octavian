// Why: Implements the single-pass token skimmer that predicts every function/class body's extent, kind, strictness, and eager-IIFE hint ahead of parsing.
// What: `SkimBodyKind`, `BodyRow`, `SkimResult`, `SkimKindOf`, and `SkimSource`.
// How: Tracks bracket nesting, directive prologues, regex-vs-division lexical goals, and IIFE parentheses in one sequential token pass without retaining tokens or blocking correctness.

import std.simd

/// Body kind classified by the Prism skim.
export enum SkimBodyKind {
    /// Top-level Script body.
    Script
    /// Top-level Module body.
    Module
    /// Eval body.
    Eval
    /// `function` declaration or expression.
    Function
    /// `function*` generator.
    Generator
    /// `async function`.
    AsyncFunction
    /// `async function*`.
    AsyncGenerator
    /// Object or class method (including async/generator methods).
    Method
    /// `get` accessor method.
    Getter
    /// `set` accessor method.
    Setter
    /// Class `constructor`.
    Constructor
    /// Class field initializer `x = expr`.
    ClassFieldInit
    /// Class `static { ... }` block.
    StaticBlock
    /// Arrow function `=>`.
    Arrow
    /// Async arrow function `async =>`.
    AsyncArrow
}

/// Predicted function/body extent row emitted by the Prism skim.
export struct BodyRow {
    /// Dense body index (`0` = root).
    export body_id: u32
    /// Parent body row index (`-1` for root).
    export parent_id: i32
    /// Byte offset of the function/element head start.
    export head_start: u32
    /// Byte offset of body start (`{` or first token of concise arrow / field init).
    export body_start: u32
    /// Predicted byte offset immediately after body end (`}` or end of concise arrow / field init).
    export body_end: u32
    /// Predicted body kind.
    export kind: SkimBodyKind
    /// Predicted strictness (from directive prologue `"use strict"`, class/module context, or inherited).
    export strict: bool
    /// True iff this body is flagged for eager bytecode compilation (IIFE heuristic).
    export eager: bool
    /// True iff this body is a concise arrow expression (`=> expr`).
    export is_concise_arrow: bool
}

/// Output of the Prism skim.
export struct SkimResult {
    /// Emitted body rows in pre-order of appearance.
    export rows: []BodyRow
    /// Line table built during the single skim pass.
    export line_table: LineTable
}

/// The skim kind a parsed body of kind `k` has: what the mismatch check of
/// the parser compares against the skim's prediction.
export SkimKindOf(k: FunctionKind): SkimBodyKind {
    return match k {
        .Script { SkimBodyKind.Script }
        .Module { SkimBodyKind.Module }
        .Eval { SkimBodyKind.Eval }
        .Function { SkimBodyKind.Function }
        .Generator { SkimBodyKind.Generator }
        .AsyncFunction { SkimBodyKind.AsyncFunction }
        .AsyncGenerator { SkimBodyKind.AsyncGenerator }
        .Method | .AsyncMethod | .GeneratorMethod | .AsyncGeneratorMethod { SkimBodyKind.Method }
        .Getter { SkimBodyKind.Getter }
        .Setter { SkimBodyKind.Setter }
        .ClassConstructor | .DerivedConstructor { SkimBodyKind.Constructor }
        .ClassFieldInit { SkimBodyKind.ClassFieldInit }
        .StaticBlock { SkimBodyKind.StaticBlock }
        .Arrow { SkimBodyKind.Arrow }
        .AsyncArrow { SkimBodyKind.AsyncArrow }
    }
}

// Bracket stack entry kind.
enum SkimBracketKind {
    Root
    Block
    FunctionBody
    ArrowBody
    ClassBody
    ObjectLiteral
    TemplateExpr
    ParenExpr
    ParenControl
    ParenFuncParams
    Bracket
}

// Summary of the previous significant token, which decides both the
// regex-or-division rule and what a `{` opens.
enum SkimPrevKind {
    None
    StmtBoundary
    ControlHeadKw
    ControlHeadClose
    ExprParenClose
    FuncParamsClose
    ArrowTok
    ClassHeader
    ValueExpr
    OpOrOperandExpect
    ExportPrefix
    LabelColon
}

// Class/object element modifier bits gathered before an element's name.
const ModStatic: u8 = 1
const ModAsync: u8 = 2
const ModGen: u8 = 4
const ModGet: u8 = 8
const ModSet: u8 = 16

// What an element head has seen as its name.
const NameNone: u8 = 0
const NamePlain: u8 = 1
const NameCtor: u8 = 2
const NameComputed: u8 = 3

// The head of the class element or object property being read at the top of a
// class body or object literal: modifiers so far, a modifier word that may yet
// turn out to be the name (`get() {}`), and the name.
struct ElemHead {
    start: u32
    mods: u8
    cand: u8
    name: u8
    in_value: bool
}

// Confirms a pending modifier word as a modifier (another head token followed it).
ElemHead.ConfirmCand(mut self) {
    self.mods = self.mods | self.cand
    self.cand = 0
}

struct SkimBracketEntry {
    open_pos: u32
    // Start of the token before the opening one (an async arrow's head).
    before_start: u32
    // Row whose body this bracket encloses, or -1.
    body_row: i32
    head: ElemHead
    // Unclosed `?` at this depth: tells a ternary `:` from a label or case `:`.
    ternary: u32
    kind: SkimBracketKind
    // True iff the token after the matching closer continues an expression.
    is_expr: bool
    // Kind of the token before the opening one.
    before: TokenKind
    // `(` right after an unescaped `async` on the same line.
    async_head: bool
}

// State of a body the skim has started but not finished.
enum OpenState {
    // `function` or method head, before its `{`.
    FnHead
    // After `=>`, before the first body token.
    ArrowHead
    // After a class field's `=`, before the first initializer token.
    FieldHead
    // A `{ ... }` body.
    Block
    // A concise arrow body or a field initializer: an AssignmentExpression.
    Expr
}

struct OpenBody {
    row: u32
    // Bracket depth the body's own tokens are read at.
    depth: u32
    ternary_base: u32
    state: OpenState
    is_expr: bool
    params_seen: bool
    is_field: bool
}

struct PendingClass {
    depth: u32
    is_expr: bool
}

// The last `(` ... `)` closed, which an arrow's head may be.
struct ClosedParen {
    open_pos: u32
    before_start: u32
    before: TokenKind
    async_head: bool
}

// Directive prologue tracker of the most recently opened body (the skim
// finds directive prologues so a body task knows its strictness).
const ProloguePastEnd: u8 = 0
const PrologueAtStart: u8 = 1
const PrologueSawString: u8 = 2

struct Prologue {
    row: u32
    depth: u32
    state: u8
    use_strict: bool
}

struct Skimmer {
    src: []u8
    lex: Lexer
    rows: mut List[BodyRow]
    stack: List[SkimBracketEntry]
    open: List[OpenBody]
    classes: List[PendingClass]
    // Class headers and bodies being read: their code is strict (ECMA-262 11.2.2).
    class_ctx: u32
    prev: SkimPrevKind
    // `prev` before the previous token (for `async function`).
    prev_before: SkimPrevKind
    tok1: Token
    tok2: Token
    paren: ClosedParen
    first: bool
    // An expression body just closed; `(` or `)(` next marks it for eager compilation.
    iife_row: i32
    iife_paren: bool
    prologue: Prologue
}

/// Runs the Prism skim over `src`: one token
/// pass with a bracket stack and the regex-or-division rule, emitting one
/// `BodyRow` per function body in pre-order.
export SkimSource(a: &Arena, src: &Source): ParseResultError!SkimResult from a {
    var rows := List[BodyRow].New(a)
    var s := try Skimmer.New(a, src, mut rows)
    for {
        tok := try s.lex.NextToken(s.Goal())
        if tok.kind == TokenKind.Eof {
            s.FinishAtEof()
            break
        }
        try s.Step(tok)
    }
    lt := try s.lex.SnapshotLineTable(a)
    return SkimResult(rows: rows.Done()[..], line_table: lt)
}

Skimmer.New(a: &Arena, src: &Source, rows: mut List[BodyRow]): OutOfMemory!Skimmer from a, src, rows {
    is_mod := src.kind.IsModule() || src.goal == ParseGoal.ModuleGoal
    root_kind := match src.goal {
        .ModuleGoal { SkimBodyKind.Module }
        .EvalGoal { SkimBodyKind.Eval }
        _ { if is_mod { SkimBodyKind.Module } else { SkimBodyKind.Script } }
    }
    try rows.Push(BodyRow(
        body_id: 0,
        parent_id: -1,
        head_start: 0,
        body_start: 0,
        body_end: src.Len(),
        kind: root_kind,
        strict: is_mod,
        eager: true, // Script and module bodies are always compiled eagerly.
        is_concise_arrow: false,
    ))
    var stack := List[SkimBracketEntry].New(a)
    try stack.Push(SkimBracketEntry(
        open_pos: 0,
        before_start: 0,
        body_row: 0,
        head: ElemHead.Fresh(),
        ternary: 0,
        kind: SkimBracketKind.Root,
        is_expr: false,
        before: TokenKind.Eof,
        async_head: false,
    ))
    no_tok := Token(kind: TokenKind.Eof, flags: 0, start: 0, len: 0, aux: 0)
    return Skimmer(
        src: src.bytes,
        lex: try Lexer.New(a, src, is_mod),
        rows: rows,
        stack: stack,
        open: List[OpenBody].New(a),
        classes: List[PendingClass].New(a),
        class_ctx: 0,
        prev: SkimPrevKind.None,
        prev_before: SkimPrevKind.None,
        tok1: no_tok,
        tok2: no_tok,
        paren: ClosedParen(open_pos: 0, before_start: 0, before: TokenKind.Eof, async_head: false),
        first: true,
        iife_row: -1,
        iife_paren: false,
        prologue: Prologue(row: 0, depth: 1, state: PrologueAtStart, use_strict: false),
    )
}

// The lexical goal of the next token: the regex-or-division rule, plus
// template resumption when a `}` may close a substitution.
Skimmer.Goal(mut self): LexGoal {
    if self.first {
        self.first = false
        return LexGoal.HashbangOrRegExp
    }
    return SkimNextLexGoal(self.prev, self.Top().kind == SkimBracketKind.TemplateExpr)
}

// `/` is division after a value (identifier, literal, `this`, `]`,
// an expression's `)` or `}`), and starts a regular expression everywhere else.
SkimNextLexGoal(prev: SkimPrevKind, in_template_expr: bool): LexGoal {
    is_div := match prev {
        .ValueExpr | .ExprParenClose { true }
        _ { false }
    }
    if in_template_expr {
        return if is_div { LexGoal.TemplateTail } else { LexGoal.RegExpOrTemplateTail }
    }
    return if is_div { LexGoal.Div } else { LexGoal.RegExp }
}

// Classifies a `{` that opens no function, arrow, or class body: an
// object literal where an operand is expected, else a block.
SkimClassifyOpenBrace(prev: SkimPrevKind): SkimBracketKind {
    return match prev {
        .OpOrOperandExpect | .ExportPrefix { SkimBracketKind.ObjectLiteral }
        _ { SkimBracketKind.Block }
    }
}

// End of source: a concise arrow or field initializer still open ends at the
// last token. Unclosed block bodies keep their start; the parse reports them.
Skimmer.FinishAtEof(mut self) {
    end := self.tok1.start + self.tok1.len
    for ob := self.TopOpen() {
        if ob.state != OpenState.Expr {
            break
        }
        self.CloseBody(end)
    }
}

Skimmer.Step(mut self, tok: Token): OutOfMemory!void {
    self.EndExprBodies(tok)
    self.NoteIife(tok)
    self.StartExprBody(tok)
    self.UpdatePrologue(tok)
    before := self.prev
    if IsMemberName(self.tok1.kind, tok.kind) {
        // `a.class`, `p.catch`, `m.default`: a property name, and a value.
        self.prev = SkimPrevKind.ValueExpr
    } else if !try self.ElemToken(tok) {
        try self.Dispatch(tok)
    }
    self.prev_before = before
    self.tok2 = self.tok1
    self.tok1 = tok
}

Skimmer.Dispatch(mut self, tok: Token): OutOfMemory!void {
    match tok.kind {
        .TemplateHead {
            try self.PushBracket(SkimBracketKind.TemplateExpr, tok, true, -1)
            self.prev = SkimPrevKind.OpOrOperandExpect
        }
        .TemplateMiddle { self.prev = SkimPrevKind.OpOrOperandExpect }
        .TemplateTail {
            if self.Top().kind == SkimBracketKind.TemplateExpr {
                _ = self.PopBracket()
            }
            self.prev = SkimPrevKind.ValueExpr
        }
        .LParen { try self.OnLParen(tok) }
        .RParen { self.OnRParen() }
        .LBracket {
            try self.PushBracket(SkimBracketKind.Bracket, tok, true, -1)
            self.prev = SkimPrevKind.OpOrOperandExpect
        }
        .RBracket { self.OnRBracket() }
        .LBrace { try self.OnLBrace(tok) }
        .RBrace { self.OnRBrace(tok) }
        .Arrow { try self.OnArrow(tok) }
        .KwFunction { try self.OnFunction(tok) }
        .KwClass { try self.OnClass() }
        .Star { self.OnStar() }
        _ { self.OnOther(tok) }
    }
}

Skimmer.Top(&self): SkimBracketEntry {
    return self.stack.Items()[self.stack.Len() - 1]
}

Skimmer.TopMut(mut self): mut SkimBracketEntry from self {
    i := self.stack.Len() - 1
    return mut self.stack.ItemsMut()[i]
}

Skimmer.Depth(&self): u32 {
    return Trunc[u32](self.stack.Len())
}

Skimmer.PushBracket(mut self, kind: SkimBracketKind, tok: Token, is_expr: bool, body_row: i32): OutOfMemory!void {
    try self.stack.Push(SkimBracketEntry(
        open_pos: tok.start,
        before_start: self.tok1.start,
        body_row: body_row,
        head: ElemHead.Fresh(),
        ternary: 0,
        kind: kind,
        is_expr: is_expr,
        before: self.tok1.kind,
        async_head: false,
    ))
}

// Pops one bracket (never the root sentinel) and drops any unfinished body that
// lived inside it, so a malformed source cannot leave the stacks inconsistent.
Skimmer.PopBracket(mut self): SkimBracketEntry {
    // The root sentinel is pushed in `New` and never popped: every caller checks
    // `stack.Len() > 1` or a `TemplateExpr` on top.
    // INVARIANT skim-root: the stack holds at least the root sentinel.
    e := self.stack.Pop().Must()
    if e.kind == SkimBracketKind.ClassBody && self.class_ctx > 0 {
        self.class_ctx -= 1
    }
    depth := self.Depth()
    for self.open.Len() > 0 {
        top := self.open.Items()[self.open.Len() - 1]
        if top.depth <= depth || top.state == OpenState.Block {
            break
        }
        self.CloseBody(self.tok1.start + self.tok1.len)
    }
    return e
}

Skimmer.TopOpen(&self): ?OpenBody {
    n := self.open.Len()
    if n == 0 {
        return none
    }
    return some(self.open.Items()[n - 1])
}

// The open body whose own tokens are read at the current depth, if any.
Skimmer.OpenAtDepth(&self): ?OpenBody {
    if ob := self.TopOpen() {
        if ob.depth == self.Depth() && ob.state != OpenState.Block {
            return some(ob)
        }
    }
    return none
}

Skimmer.CloseBody(mut self, end: u32) {
    // INVARIANT skim-open: callers check `open.Len() > 0` first.
    ob := self.open.Pop().Must()
    self.rows.ItemsMut()[int(ob.row)].body_end = end
}

Skimmer.ParentRow(&self): u32 {
    if ob := self.TopOpen() {
        return ob.row
    }
    return 0
}

// Adds a row under the innermost open body; class code and the bodies of strict
// code are strict (ECMA-262 11.2.2).
Skimmer.AddRow(mut self, kind: SkimBodyKind, head_start: u32, body_start: u32, eager: bool): OutOfMemory!u32 {
    parent := self.ParentRow()
    id := Trunc[u32](self.rows.Len())
    try self.rows.Push(BodyRow(
        body_id: id,
        parent_id: Trunc[i32](parent),
        head_start: head_start,
        body_start: body_start,
        body_end: body_start,
        kind: kind,
        strict: self.rows.Items()[int(parent)].strict || self.class_ctx > 0,
        eager: eager,
        is_concise_arrow: false,
    ))
    return id
}

Skimmer.OpenBody(mut self, row: u32, state: OpenState, is_expr: bool, is_field: bool): OutOfMemory!void {
    try self.open.Push(OpenBody(
        row: row,
        depth: self.Depth(),
        ternary_base: 0,
        state: state,
        is_expr: is_expr,
        params_seen: false,
        is_field: is_field,
    ))
}

// Ends the concise arrow bodies and field initializers that `tok` cannot continue.
Skimmer.EndExprBodies(mut self, tok: Token) {
    for {
        ob := self.OpenAtDepth() else { return }
        if ob.state != OpenState.Expr || !self.ExprEndsAt(tok, ob) {
            return
        }
        self.CloseBody(self.tok1.start + self.tok1.len)
        asi := tok.HasNewlineBefore() && !IsCloser(tok.kind)
        if ob.is_field {
            self.TopMut().head = ElemHead.Fresh()
            self.prev = SkimPrevKind.StmtBoundary
        } else {
            self.iife_row = Trunc[i32](ob.row)
            self.iife_paren = false
            self.prev = if asi { SkimPrevKind.StmtBoundary } else { SkimPrevKind.ValueExpr }
        }
    }
}

// An AssignmentExpression at the body's own depth ends before a closer, a
// separator, a `:` that closes no `?` of its own, or a line break that ASI
// would act on (ECMA-262 12.10).
Skimmer.ExprEndsAt(&self, tok: Token, ob: OpenBody): bool {
    if IsCloser(tok.kind) || tok.kind == TokenKind.Semicolon || tok.kind == TokenKind.Comma {
        return true
    }
    if tok.kind == TokenKind.Colon {
        return self.Top().ternary == ob.ternary_base
    }
    if !tok.HasNewlineBefore() {
        return false
    }
    if tok.kind == TokenKind.PlusPlus || tok.kind == TokenKind.MinusMinus {
        return true
    }
    return !IsInfixOrPostfixCont(tok.kind) && !IsOpExpectingOperand(self.tok1.kind)
}

IsCloser(kind: TokenKind): bool {
    return match kind {
        .RParen | .RBracket | .RBrace | .TemplateMiddle | .TemplateTail { true }
        _ { false }
    }
}

// Starts a concise arrow body or a field initializer at its first token.
Skimmer.StartExprBody(mut self, tok: Token) {
    ob := self.OpenAtDepth() else { return }
    is_arrow := ob.state == OpenState.ArrowHead
    if !is_arrow && ob.state != OpenState.FieldHead {
        return
    }
    if is_arrow && tok.kind == TokenKind.LBrace {
        return
    }
    i := self.open.Len() - 1
    self.open.ItemsMut()[i].state = OpenState.Expr
    self.open.ItemsMut()[i].ternary_base = self.Top().ternary
    r := int(ob.row)
    self.rows.ItemsMut()[r].body_start = tok.start
    self.rows.ItemsMut()[r].is_concise_arrow = is_arrow
}

// An expression body followed by `(` or `)(` is invoked immediately where defined (IIFE).
Skimmer.NoteIife(mut self, tok: Token) {
    if self.iife_row < 0 {
        return
    }
    if tok.kind == TokenKind.LParen {
        self.rows.ItemsMut()[int(self.iife_row)].eager = true
    } else if tok.kind == TokenKind.RParen && !self.iife_paren {
        self.iife_paren = true
        return
    }
    self.iife_row = -1
}

// Reads the directive prologue of the body opened last (ECMA-262 11.2.1): a
// run of string-literal statements; `"use strict"` among them makes it strict.
Skimmer.UpdatePrologue(mut self, tok: Token) {
    p := self.prologue
    if p.state == ProloguePastEnd {
        return
    }
    if self.Depth() != p.depth {
        self.prologue.state = ProloguePastEnd
        return
    }
    if p.state == PrologueAtStart {
        self.StartDirective(tok)
        return
    }
    // A string literal statement ends at `;`, at the body's `}`, or by ASI.
    ends := tok.kind == TokenKind.Semicolon || tok.kind == TokenKind.RBrace ||
        (tok.HasNewlineBefore() && !IsInfixOrPostfixCont(tok.kind))
    if !ends {
        self.prologue.state = ProloguePastEnd
        return
    }
    if p.use_strict {
        self.rows.ItemsMut()[int(p.row)].strict = true
    }
    if tok.kind == TokenKind.Semicolon {
        self.prologue.state = PrologueAtStart
    } else {
        self.StartDirective(tok)
    }
}

Skimmer.StartDirective(mut self, tok: Token) {
    if tok.kind != TokenKind.String {
        self.prologue.state = ProloguePastEnd
        return
    }
    self.prologue.state = PrologueSawString
    self.prologue.use_strict = TokIsUseStrict(self.src, tok)
}

Skimmer.OnLParen(mut self, tok: Token): OutOfMemory!void {
    var kind := SkimBracketKind.ParenExpr
    var async_head := false
    if ob := self.OpenAtDepth() {
        if ob.state == OpenState.FnHead && !ob.params_seen {
            kind = SkimBracketKind.ParenFuncParams
            i := self.open.Len() - 1
            self.open.ItemsMut()[i].params_seen = true
        }
    }
    if kind == SkimBracketKind.ParenExpr {
        if self.prev == SkimPrevKind.ControlHeadKw {
            kind = SkimBracketKind.ParenControl
        } else {
            async_head = !tok.HasNewlineBefore() && TokIsContextual(self.src, self.tok1, "async") &&
                self.tok2.kind != TokenKind.Dot
        }
    }
    try self.PushBracket(kind, tok, false, -1)
    self.TopMut().async_head = async_head
    self.prev = SkimPrevKind.OpOrOperandExpect
}

Skimmer.OnRParen(mut self) {
    if self.stack.Len() <= 1 {
        self.prev = SkimPrevKind.ExprParenClose
        return
    }
    e := self.PopBracket()
    self.paren = ClosedParen(open_pos: e.open_pos, before_start: e.before_start, before: e.before, async_head: e.async_head)
    self.prev = match e.kind {
        .ParenFuncParams { SkimPrevKind.FuncParamsClose }
        .ParenControl { SkimPrevKind.ControlHeadClose }
        _ { SkimPrevKind.ExprParenClose }
    }
}

Skimmer.OnRBracket(mut self) {
    if self.stack.Len() > 1 {
        _ = self.PopBracket()
    }
    // A computed element name `[k]` ends here.
    if self.AtElemTop() && !self.Top().head.in_value {
        self.TopMut().head.name = NameComputed
    }
    self.prev = SkimPrevKind.ValueExpr
}

Skimmer.OnLBrace(mut self, tok: Token): OutOfMemory!void {
    if ob := self.OpenAtDepth() {
        if ob.state == OpenState.FnHead && self.prev == SkimPrevKind.FuncParamsClose {
            try self.OpenBlockBody(tok, SkimBracketKind.FunctionBody, ob.is_expr, true)
            return
        }
        if ob.state == OpenState.ArrowHead {
            try self.OpenBlockBody(tok, SkimBracketKind.ArrowBody, true, true)
            return
        }
    }
    n := self.classes.Len()
    if n > 0 && self.classes.Items()[n - 1].depth == self.Depth() && self.tok1.kind != TokenKind.KwExtends {
        // INVARIANT skim-cls: `classes.Len() > 0` checked above.
        pc := self.classes.Pop().Must()
        try self.PushBracket(SkimBracketKind.ClassBody, tok, pc.is_expr, -1)
        self.prev = SkimPrevKind.StmtBoundary
        return
    }
    kind := SkimClassifyOpenBrace(self.prev)
    is_expr := kind == SkimBracketKind.ObjectLiteral
    try self.PushBracket(kind, tok, is_expr, -1)
    self.prev = if is_expr { SkimPrevKind.OpOrOperandExpect } else { SkimPrevKind.StmtBoundary }
}

// Opens the `{` body of the open body on top, which becomes a block body.
Skimmer.OpenBlockBody(mut self, tok: Token, kind: SkimBracketKind, is_expr: bool, has_prologue: bool): OutOfMemory!void {
    i := self.open.Len() - 1
    row := self.open.Items()[i].row
    self.rows.ItemsMut()[int(row)].body_start = tok.start
    try self.PushBracket(kind, tok, is_expr, Trunc[i32](row))
    self.open.ItemsMut()[i].state = OpenState.Block
    self.open.ItemsMut()[i].depth = self.Depth()
    if has_prologue {
        self.prologue = Prologue(row: row, depth: self.Depth(), state: PrologueAtStart, use_strict: false)
    }
    self.prev = SkimPrevKind.StmtBoundary
}

Skimmer.OnRBrace(mut self, tok: Token) {
    if self.stack.Len() <= 1 {
        self.prev = SkimPrevKind.StmtBoundary
        return
    }
    depth := self.Depth()
    if ob := self.TopOpen() {
        if ob.state == OpenState.Block && ob.depth == depth {
            self.CloseBody(tok.start + tok.len)
            if self.stack.Items()[int(depth) - 1].is_expr {
                self.iife_row = Trunc[i32](ob.row)
                self.iife_paren = false
            }
        }
    }
    e := self.PopBracket()
    self.prev = if e.is_expr { SkimPrevKind.ValueExpr } else { SkimPrevKind.StmtBoundary }
    // A method or static block body ended: its class element is done, and an
    // object property's value is.
    match self.Top().kind {
        .ClassBody { self.TopMut().head = ElemHead.Fresh() }
        .ObjectLiteral { self.TopMut().head.in_value = true }
        _ {}
    }
}

Skimmer.OnArrow(mut self, tok: Token): OutOfMemory!void {
    var head := self.tok1.start
    var is_async := false
    var eager := false
    if self.tok1.kind == TokenKind.RParen {
        is_async = self.paren.async_head
        head = if is_async { self.paren.before_start } else { self.paren.open_pos }
        eager = !is_async && self.paren.before == TokenKind.LParen
    } else {
        is_async = !self.tok1.HasNewlineBefore() && TokIsContextual(self.src, self.tok2, "async")
        if is_async {
            head = self.tok2.start
        }
        eager = !is_async && self.tok2.kind == TokenKind.LParen
    }
    kind := if is_async { SkimBodyKind.AsyncArrow } else { SkimBodyKind.Arrow }
    row := try self.AddRow(kind, head, tok.start + tok.len, eager)
    if self.tok1.kind == TokenKind.RParen {
        self.AdoptParamRows(row, self.paren.open_pos)
    }
    try self.OpenBody(row, OpenState.ArrowHead, true, false)
    self.prev = SkimPrevKind.ArrowTok
}

// Rows made inside an arrow's parameter list belong to the arrow, as the
// parser re-parents them: the run of rows just before it whose heads lie after its `(`.
Skimmer.AdoptParamRows(mut self, row: u32, open_pos: u32) {
    parent := self.rows.Items()[int(row)].parent_id
    var i := int(row) - 1
    for i > 0 && self.rows.Items()[i].head_start >= open_pos {
        if self.rows.Items()[i].parent_id == parent {
            self.rows.ItemsMut()[i].parent_id = Trunc[i32](row)
        }
        i -= 1
    }
}

// A `function` after these previous tokens starts a declaration; elsewhere an expression.
IsDeclPosition(prev: SkimPrevKind): bool {
    return match prev {
        .None | .StmtBoundary | .LabelColon | .ControlHeadClose | .ExportPrefix { true }
        _ { false }
    }
}

Skimmer.OnFunction(mut self, tok: Token): OutOfMemory!void {
    is_async := !tok.HasNewlineBefore() && TokIsContextual(self.src, self.tok1, "async")
    is_expr := !IsDeclPosition(if is_async { self.prev_before } else { self.prev })
    wrapper := if is_async { self.tok2.kind } else { self.tok1.kind }
    eager := is_expr && (wrapper == TokenKind.LParen || wrapper == TokenKind.Bang)
    head := if is_async { self.tok1.start } else { tok.start }
    kind := if is_async { SkimBodyKind.AsyncFunction } else { SkimBodyKind.Function }
    row := try self.AddRow(kind, head, tok.start, eager)
    try self.OpenBody(row, OpenState.FnHead, is_expr, false)
    self.prev = SkimPrevKind.OpOrOperandExpect
}

Skimmer.OnClass(mut self): OutOfMemory!void {
    try self.classes.Push(PendingClass(depth: self.Depth(), is_expr: !IsDeclPosition(self.prev)))
    self.class_ctx += 1
    self.prev = SkimPrevKind.ClassHeader
}

// `function*`: the head's row becomes a generator.
Skimmer.OnStar(mut self) {
    if self.tok1.kind == TokenKind.KwFunction {
        if ob := self.OpenAtDepth() {
            r := int(ob.row)
            self.rows.ItemsMut()[r].kind = if self.rows.Items()[r].kind == SkimBodyKind.AsyncFunction {
                SkimBodyKind.AsyncGenerator
            } else {
                SkimBodyKind.Generator
            }
            return
        }
    }
    self.prev = SkimPrevKind.OpOrOperandExpect
}

// Every other token: update `prev` from its kind.
Skimmer.OnOther(mut self, tok: Token) {
    self.prev = match tok.kind {
        .Question {
            self.TopMut().ternary += 1
            SkimPrevKind.OpOrOperandExpect
        }
        .Colon { self.ColonPrev() }
        .Semicolon | .KwElse | .KwDo | .KwTry | .KwFinally { SkimPrevKind.StmtBoundary }
        .KwIf | .KwWhile | .KwFor | .KwWith | .KwSwitch | .KwCatch { SkimPrevKind.ControlHeadKw }
        .KwExport { SkimPrevKind.ExportPrefix }
        .KwDefault {
            if self.prev == SkimPrevKind.ExportPrefix { SkimPrevKind.ExportPrefix } else { SkimPrevKind.OpOrOperandExpect }
        }
        .KwAwait {
            // `for await (`
            if self.prev == SkimPrevKind.ControlHeadKw { SkimPrevKind.ControlHeadKw } else { SkimPrevKind.OpOrOperandExpect }
        }
        _ {
            if IsValueEndToken(tok.kind) { SkimPrevKind.ValueExpr } else { SkimPrevKind.OpOrOperandExpect }
        }
    }
}

// A `:` closes a `?` at this depth, or else ends a label or a `case`/`default`.
Skimmer.ColonPrev(mut self): SkimPrevKind {
    if self.Top().ternary > 0 {
        self.TopMut().ternary -= 1
        return SkimPrevKind.OpOrOperandExpect
    }
    return SkimPrevKind.LabelColon
}

// True when the next token is read as part of a class element or object
// property head: at the top of a class body, or of an object literal outside a
// property value, with no field initializer or method head open there.
Skimmer.AtElemTop(&self): bool {
    t := self.Top()
    is_elem := t.kind == SkimBracketKind.ClassBody || t.kind == SkimBracketKind.ObjectLiteral
    if !is_elem {
        return false
    }
    return self.OpenAtDepth().IsNone()
}

// True iff `tok` names a property after `.` or `?.` (an IdentifierName, keywords included).
IsMemberName(prev: TokenKind, tok: TokenKind): bool {
    if prev != TokenKind.Dot && prev != TokenKind.QuestionDot {
        return false
    }
    return tok == TokenKind.Ident || tok == TokenKind.PrivateIdent || tok.IsKeyword()
}

// Tokens that continue an expression across a line break, so ASI does not end it there.
IsInfixOrPostfixCont(kind: TokenKind): bool {
    return match kind {
        .Dot | .QuestionDot | .LBracket | .LParen |
            .TemplateNoSub | .TemplateHead |
            .Plus | .Minus | .Star | .Slash | .Percent | .StarStar |
            .Lt | .Gt | .LtEq | .GtEq | .EqEq | .BangEq | .EqEqEq | .BangEqEq |
            .LtLt | .GtGt | .GtGtGt | .Amp | .Pipe | .Caret |
            .AmpAmp | .PipePipe | .QuestionQuestion | .Question |
            .Eq | .PlusEq | .MinusEq | .StarEq | .PercentEq | .StarStarEq |
            .LtLtEq | .GtGtEq | .GtGtGtEq | .AmpEq | .PipeEq | .CaretEq |
            .AmpAmpEq | .PipePipeEq | .QuestionQuestionEq | .SlashEq |
            .KwIn | .KwInstanceof | .Arrow { true }
        _ { false }
    }
}

// Tokens after which an operand must follow, so a line break cannot end the expression.
IsOpExpectingOperand(kind: TokenKind): bool {
    return match kind {
        .LParen | .LBracket | .Comma | .Colon | .Question | .QuestionQuestion |
            .Eq | .PlusEq | .MinusEq | .StarEq | .PercentEq | .StarStarEq |
            .LtLtEq | .GtGtEq | .GtGtGtEq | .AmpEq | .PipeEq | .CaretEq |
            .AmpAmpEq | .PipePipeEq | .QuestionQuestionEq | .SlashEq |
            .Plus | .Minus | .Star | .Slash | .Percent | .StarStar |
            .Lt | .Gt | .LtEq | .GtEq | .EqEq | .BangEq | .EqEqEq | .BangEqEq |
            .LtLt | .GtGt | .GtGtGt | .Amp | .Pipe | .Caret |
            .AmpAmp | .PipePipe | .Bang | .Tilde | .DotDotDot | .Dot | .QuestionDot |
            .KwTypeof | .KwVoid | .KwDelete | .KwNew | .KwReturn | .KwThrow |
            .KwCase | .KwYield | .KwAwait | .KwIn | .KwInstanceof | .KwExtends { true }
        _ { false }
    }
}

// Tokens that end a value, after which `/` is division.
IsValueEndToken(kind: TokenKind): bool {
    return match kind {
        .Ident | .PrivateIdent | .Number | .BigInt | .String |
            .TemplateNoSub | .TemplateTail | .RegExp |
            .KwThis | .KwSuper | .KwNull | .KwTrue | .KwFalse |
            .RBracket | .PlusPlus | .MinusMinus { true }
        _ { false }
    }
}

// True iff `tok` is the unescaped identifier `word`.
TokIsContextual(src: []u8, tok: Token, word: str): bool {
    if tok.kind != TokenKind.Ident || tok.HasEscape() || int(tok.len) != word.Len() {
        return false
    }
    s := int(tok.start)
    return simd.Equal(src[s..s + int(tok.len)], word.AsBytes())
}

// True iff a string literal token is `"use strict"` or `'use strict'` with no escapes.
TokIsUseStrict(src: []u8, tok: Token): bool {
    if tok.kind != TokenKind.String || tok.HasEscape() || tok.len != 12 {
        return false
    }
    s := int(tok.start) + 1
    return simd.Equal(src[s..s + 10], "use strict".AsBytes())
}
