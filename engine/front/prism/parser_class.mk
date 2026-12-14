// Why: Parses ECMAScript classes (heritage, constructors, methods, fields, private `#` names, static blocks) and Stage 2 `shared struct` declarations.
// What: `ElementMods`, `Parser.ParseClassDecl`, `Parser.ParseClassExpr`, `Parser.ParseElementModifiers`, `Parser.ParseClassElement`, `Parser.ParseClassMethod`, `Parser.ParseSharedStructDecl`, and `Parser.ParseSharedStructField`.
// How: Enforces strict mode throughout class bodies, shares modifier parsing between classes and object literals, and validates static/prototype/constructor restrictions.

// The modifiers read before a class element's or object property's name.
struct ElementMods {
    method_start: u32
    is_static: bool
    is_async: bool
    is_gen: bool
    is_get: bool
    is_set: bool
    // A TypeScript `abstract` or `declare` member: it has no run-time existence.
    ts_erase: bool
}

Parser.ParseClassDecl(mut self): ParseResultError!u32 {
    return try self.ParseClassCommon(false, true)
}

Parser.ParseClassExpr(mut self): ParseResultError!u32 {
    return try self.ParseClassCommon(true, false)
}

// ClassDeclaration and ClassExpression (15.7.1): all of a class, its heritage
// included, is strict code (11.2.2).
Parser.ParseClassCommon(mut self, is_expr: bool, require_name: bool): ParseResultError!u32 {
    // Enforces stack depth limit because `class extends class extends ...` nests without passing through expressions.
    try self.CheckStack(self.cur.start)
    self.depth += 1
    defer { self.depth -= 1 }
    ctok := try self.Advance(LexGoal.Div)
    saved_strict := self.CurBody().strict
    self.CurBodyMut().strict = true
    self.lex.SetStrict(true)

    var name_atom: u32 = NoAtom
    if self.cur.kind != TokenKind.KwExtends && self.cur.kind != TokenKind.LBrace && !self.TsClassHeadWord() {
        ntok := try self.Advance(LexGoal.Div)
        name_atom = try self.CookContextIdentAtom(ntok, true, false)
    } else if require_name {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
    }
    if self.ts && self.cur.kind == TokenKind.Lt {
        lt_start := self.cur.start
        try self.TsSkipTypeParams()
        gt_end := self.prev_tok.start +% self.prev_tok.len
        try self.TsRecordAnnot(TsAnnotKind.TypeParams, 0, ctok.start, lt_start, gt_end)
    }
    var super_expr: u32 = 0
    if self.cur.kind == TokenKind.KwExtends {
        _ = try self.Advance(LexGoal.RegExp)
        super_expr = try self.ParseLeftHandSideExpr()
        try self.CheckNotArrow(super_expr)
        try self.FlushSubtreeCoverErrors(super_expr)
    }
    if self.ts {
        try self.TsSkipHeritageRest(ctok.start)
    }

    cls_id := Trunc[u32](self.classes.Len())
    parent_cls := self.CurBody().enclosing_class_idx
    try self.classes.Push(ClassMeta(
        class_id: cls_id, parent_class_id: parent_cls, owner_body_id: self.CurBody().body_id,
        start_pos: ctok.start, end_pos: ctok.start,
    ))
    try self.class_decls.Push(List[PrivateNameDecl].New(self.a))
    self.CurBodyMut().enclosing_class_idx = Trunc[i32](cls_id)

    _ = try self.Expect(TokenKind.LBrace, LexGoal.Div)
    mark := self.scratch.Len()
    var has_ctor := false
    for self.cur.kind != TokenKind.RBrace && self.cur.kind != TokenKind.Eof {
        if self.cur.kind == TokenKind.Semicolon {
            _ = try self.Advance(LexGoal.Div)
            continue
        }
        // An erased TypeScript member leaves no element (0).
        el := try self.ParseClassElement(super_expr != 0, mut has_ctor)
        if el != 0 {
            try self.ScratchPush(el)
        }
    }
    try self.CheckClassDuplicatePrivateNames(cls_id)
    self.CurBodyMut().enclosing_class_idx = parent_cls
    // The token after the class is lexed with the enclosing code's strictness.
    self.CurBodyMut().strict = saved_strict
    self.lex.SetStrict(saved_strict)
    close := try self.Expect(TokenKind.RBrace, if is_expr { LexGoal.Div } else { LexGoal.RegExp })
    self.classes.ItemsMut()[int(cls_id)].end_pos = close.start + close.len

    count := Trunc[u32](self.scratch.Len() - mark)
    ex_i := try self.CurBodyMut().PushExtra(name_atom)
    _ = try self.CurBodyMut().PushExtra(super_expr)
    _ = try self.CurBodyMut().PushExtra(count)
    _ = try self.ScratchToExtra(mark)
    return try self.CurBodyMut().AddNode(AstNode(
        kind: if is_expr { NodeKind.ClassExpr } else { NodeKind.ClassDecl },
        flags: NodeFlagStrict,
        pos: ctok.start,
        a: ex_i,
        b: cls_id,
    ))
}

// The modifiers before an element's name (15.4, 15.7): `static` (classes only),
// `async` (no line break after it), `*`, `get` or `set`. A modifier word that
// no name follows is the name itself (`get() {}`, `static = 1`).
Parser.ParseElementModifiers(mut self, is_class: bool): ParseResultError!ElementMods {
    var m := ElementMods(method_start: 0, is_static: false, is_async: false, is_gen: false, is_get: false, is_set: false, ts_erase: false)
    if is_class && self.ts {
        var is_static := false
        m.ts_erase = try self.TsSkipMemberModifiers(mut is_static)
        m.is_static = is_static
    } else {
        m.is_static = is_class && try self.TakeModifierWord("static", false, true)
    }
    // MethodDefinition begins after the class element's static modifier,
    // before async, *, get or set. A method named static keeps that name.
    m.method_start = self.cur.start
    m.is_async = try self.TakeModifierWord("async", true, true)
    if self.cur.kind == TokenKind.Star {
        m.is_gen = true
        _ = try self.Advance(LexGoal.Div)
    } else if !m.is_async {
        m.is_get = try self.TakeModifierWord("get", false, false)
        m.is_set = !m.is_get && try self.TakeModifierWord("set", false, false)
    }
    return m
}

// Consumes the contextual `word` when an element name (or `*`, when
// `allow_star`) follows it, on the same line when `no_line_break`.
Parser.TakeModifierWord(mut self, word: str, no_line_break: bool, allow_star: bool): ParseResultError!bool {
    if !self.IsContextual(self.cur, word) {
        return false
    }
    cp := self.Mark()
    _ = try self.Advance(LexGoal.Div)
    k := self.cur.kind
    starts_name := match k {
        .Ident | .String | .Number | .BigInt | .LBracket | .PrivateIdent { true }
        .Star { allow_star }
        _ { k.IsKeyword() }
    }
    if starts_name && !(no_line_break && self.cur.HasNewlineBefore()) {
        return true
    }
    self.Rewind(cp)
    return false
}

// ClassElement (15.7.1): a static block, a method, accessor or constructor, or a field.
Parser.ParseClassElement(mut self, has_super: bool, has_ctor: mut bool): ParseResultError!u32 {
    if self.ts && self.cur.kind == TokenKind.At {
        try self.TsSkipDecorators()
    }
    el_start := self.cur.start
    if self.IsContextual(self.cur, "static") && self.PeekToken().kind == TokenKind.LBrace {
        _ = try self.Advance(LexGoal.Div) // 'static'
        sb_id := try self.ParseStaticBlock(el_start)
        return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.ClassStaticBlock, flags: NodeFlagStatic, pos: el_start, a: sb_id, b: 0))
    }
    m := try self.ParseElementModifiers(true)
    if self.ts && try self.TsSkipClassIndexSignature() {
        return 0
    }
    key := try self.ParseClassElementName(m)
    // TypeScript's optional (`x?`) and definitely assigned (`x!`) members.
    var field_annot_flags: u16 = 0
    if self.ts && (self.cur.kind == TokenKind.Question || (self.cur.kind == TokenKind.Bang && !self.cur.HasNewlineBefore())) {
        if self.cur.kind == TokenKind.Question {
            field_annot_flags = TsAnnotFlagOptional
        } else {
            field_annot_flags = TsAnnotFlagDefinite
        }
        _ = try self.Advance(LexGoal.Div)
    }
    // 15.7.1 static semantics: `prototype` may name no static element, `constructor` no field.
    is_plain := !key.is_private && !key.computed
    if m.is_static && is_plain && self.out.atoms.Name(key.atom) == "prototype" {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: key.pos, phase: ErrorPhase.Syntax)
    }
    var flags: u16 = 0
    if m.is_static { flags = flags | NodeFlagStatic }
    if key.computed { flags = flags | NodeFlagComputed }
    if key.is_private { flags = flags | NodeFlagPrivate }
    if m.is_async || m.is_gen || m.is_get || m.is_set || self.cur.kind == TokenKind.LParen || (self.ts && self.cur.kind == TokenKind.Lt) {
        return try self.ParseClassMethod(el_start, m, key, flags, has_super, has_ctor)
    }
    if is_plain && key.atom == self.constructor_atom {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: key.pos, phase: ErrorPhase.Syntax)
    }
    if self.ts {
        if m.ts_erase {
            field_annot_flags = field_annot_flags | TsAnnotFlagErasedMember
        }
        if self.cur.kind == TokenKind.Colon {
            _ = try self.Advance(LexGoal.Div)
            ts := self.cur.start
            try self.TsSkipType()
            te := self.prev_tok.start +% self.prev_tok.len
            try self.TsRecordAnnot(TsAnnotKind.ClassField, field_annot_flags, el_start, ts, te)
        } else if field_annot_flags != 0 {
            try self.TsRecordAnnot(TsAnnotKind.ClassField, field_annot_flags, el_start, 0, 0)
        }
        // `declare x: T;` and `abstract x: T;` exist only as types.
        if m.ts_erase {
            try self.ConsumeSemicolon(LexGoal.Div)
            return 0
        }
    }
    var init_body_id: u32 = 0
    if self.cur.kind == TokenKind.Eq {
        _ = try self.Advance(LexGoal.RegExp)
        display := if key.is_private { try self.PrivateDisplayName(key.atom, "#") } else { key.atom }
        init_body_id = try self.ParseClassFieldInit(el_start, display)
    }
    try self.ConsumeSemicolon(LexGoal.Div)
    // Retain the actual private key separately from a field initializer's
    // display name, including for uninitialized fields and cloned patterns.
    var key_node := key.node
    if key.is_private {
        key_node = try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.IdentRef, flags: NodeFlagPrivate, pos: key.pos, a: key.atom, b: 0))
    }
    return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.ClassField, flags: flags, pos: el_start, a: key_node, b: init_body_id))
}

// ECMA-262 10.2.9 SetFunctionName steps 3 and 5. A PrivateIdentifier
// includes the leading hash even though its binding atom omits it.
Parser.PrivateDisplayName(mut self, atom: u32, prefix: str): OutOfMemory!u32 {
    var bytes := List[u8].New(self.a)
    for b in prefix.AsBytes() { try bytes.Push(b) }
    for b in self.out.atoms.Name(atom).AsBytes() { try bytes.Push(b) }
    name := str.From(bytes.Done()[..]) else { return NoAtom }
    return try self.out.atoms.Intern(name)
}

// ClassElementName: a PropertyName, or a PrivateIdentifier, which is declared in the class.
Parser.ParseClassElementName(mut self, m: ElementMods): ParseResultError!(node: u32, atom: u32, computed: bool, is_private: bool, pos: u32) {
    pos := self.cur.start
    if self.cur.kind != TokenKind.PrivateIdent {
        kr := try self.ParsePropertyName()
        return (node: kr.node, atom: kr.name_atom, computed: kr.computed, is_private: false, pos: pos)
    }
    ptok := try self.Advance(LexGoal.Div)
    atom := try self.CookIdentNameAtom(ptok)
    if atom == self.constructor_atom {
        try self.AddDiag(ErrorPhase.Resolution, ParseErrorKind.PrivateConstructorName, ptok.start, ptok.len)
    }
    cls := int(self.CurBody().enclosing_class_idx)
    try self.class_decls.ItemsMut()[cls].Push(PrivateNameDecl(
        name_atom: atom,
        is_static: m.is_static,
        is_getter: m.is_get,
        is_setter: m.is_set,
        pos: ptok.start,
    ))
    return (node: 0, atom: atom, computed: false, is_private: true, pos: pos)
}

// MethodDefinition in a class (15.4, 15.7): at most one plain `constructor`,
// which is no generator, async function or accessor.
Parser.ParseClassMethod(
    mut self,
    el_start: u32,
    m: ElementMods,
    key: (node: u32, atom: u32, computed: bool, is_private: bool, pos: u32),
    flags: u16,
    has_super: bool,
    has_ctor: mut bool,
): ParseResultError!u32 {
    if (m.is_get || m.is_set) && self.cur.kind != TokenKind.LParen {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
    }
    is_ctor := !m.is_static && !key.is_private && !key.computed && key.atom == self.constructor_atom
    if is_ctor && (m.is_async || m.is_gen || m.is_get || m.is_set || *has_ctor) {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: key.pos, phase: ErrorPhase.Syntax)
    }
    fkind := if is_ctor {
        if has_super { FunctionKind.DerivedConstructor } else { FunctionKind.ClassConstructor }
    } else {
        MethodKindOf(m)
    }
    prefix := if m.is_get { "get #" } else if m.is_set { "set #" } else { "#" }
    // The ClassBlueprint supplies the class name. The method key
    // "constructor" is never the display name of an anonymous class.
    display := if is_ctor { NoAtom } else if key.is_private { try self.PrivateDisplayName(key.atom, prefix) } else { key.atom }
    body_id := try self.ParseMethodBody(m.method_start, fkind, display, m.is_get, m.is_set, true)
    // A TypeScript overload or abstract signature: erased, and no constructor yet; a private
    // name it declared goes with it, so its implementation declares the name once.
    if body_id == TsNoBody {
        if key.is_private {
            cls := int(self.CurBody().enclosing_class_idx)
            _ = self.class_decls.ItemsMut()[cls].Pop()
        }
        return 0
    }
    *has_ctor = *has_ctor || is_ctor
    b := self.CurBodyMut()
    ex := try b.PushExtra(key.node)
    _ = try b.PushExtra(body_id)
    return try b.AddNode(AstNode(kind: NodeKind.ClassMethod, flags: flags | MethodFlagsOf(m), pos: el_start, a: ex, b: key.atom))
}

// The function kind of a method, getter or setter with modifiers `m`.
MethodKindOf(m: ElementMods): FunctionKind {
    if m.is_get {
        return FunctionKind.Getter
    }
    if m.is_set {
        return FunctionKind.Setter
    }
    if m.is_async && m.is_gen {
        return FunctionKind.AsyncGeneratorMethod
    }
    if m.is_async {
        return FunctionKind.AsyncMethod
    }
    return if m.is_gen { FunctionKind.GeneratorMethod } else { FunctionKind.Method }
}

MethodFlagsOf(m: ElementMods): u16 {
    var f: u16 = 0
    if m.is_async { f = f | NodeFlagAsync }
    if m.is_gen { f = f | NodeFlagGenerator }
    if m.is_get { f = f | NodeFlagGetter }
    if m.is_set { f = f | NodeFlagSetter }
    return f
}

// Stage 2 `SharedStructDeclaration`:
// `shared [no LineTerminator here] struct BindingIdentifier [extends LeftHandSideExpr] { StructField* }`
// Only accepted when `opts.experimental_structs` is true; all parts are strict mode code.
Parser.ParseSharedStructDecl(mut self): ParseResultError!u32 {
    try self.CheckStack(self.cur.start)
    self.depth += 1
    defer { self.depth -= 1 }
    stok := try self.Advance(LexGoal.Div) // 'shared'
    if !self.opts.experimental_structs {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
    }
    _ = try self.Advance(LexGoal.Div) // 'struct'

    saved_strict := self.CurBody().strict
    self.CurBodyMut().strict = true
    self.lex.SetStrict(true)

    if self.cur.kind == TokenKind.KwExtends || self.cur.kind == TokenKind.LBrace {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
    }
    ntok := try self.Advance(LexGoal.Div)
    name_atom := try self.CookContextIdentAtom(ntok, true, false)
    if self.ts && self.cur.kind == TokenKind.Lt {
        try self.TsSkipTypeParams()
    }

    var super_expr: u32 = 0
    if self.cur.kind == TokenKind.KwExtends {
        _ = try self.Advance(LexGoal.RegExp)
        super_expr = try self.ParseLeftHandSideExpr()
        try self.CheckNotArrow(super_expr)
        try self.FlushSubtreeCoverErrors(super_expr)
    }
    if self.ts {
        try self.TsSkipHeritageRest(stok.start)
    }

    _ = try self.Expect(TokenKind.LBrace, LexGoal.Div)
    mark := self.scratch.Len()
    for self.cur.kind != TokenKind.RBrace && self.cur.kind != TokenKind.Eof {
        if self.cur.kind == TokenKind.Semicolon {
            _ = try self.Advance(LexGoal.Div)
            continue
        }
        el := try self.ParseSharedStructField()
        try self.ScratchPush(el)
    }
    // The token after the struct is lexed with the enclosing code's strictness.
    self.CurBodyMut().strict = saved_strict
    self.lex.SetStrict(saved_strict)
    _ = try self.Expect(TokenKind.RBrace, LexGoal.RegExp)

    count := Trunc[u32](self.scratch.Len() - mark)
    ex_i := try self.CurBodyMut().PushExtra(name_atom)
    _ = try self.CurBodyMut().PushExtra(super_expr)
    _ = try self.CurBodyMut().PushExtra(count)
    _ = try self.ScratchToExtra(mark)
    return try self.CurBodyMut().AddNode(AstNode(
        kind: NodeKind.SharedStructDecl,
        flags: NodeFlagStrict,
        pos: stok.start,
        a: ex_i,
        b: 0,
    ))
}

// Stage 2 `SharedStructField`: field declarations with optional `= AssignmentExpr` and semicolon/ASI;
// methods, accessors, generators, static blocks/fields and private names are rejected with SyntaxError.
Parser.ParseSharedStructField(mut self): ParseResultError!u32 {
    el_start := self.cur.start
    if self.IsContextual(self.cur, "static") && self.PeekToken().kind == TokenKind.LBrace {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: el_start, phase: ErrorPhase.Syntax)
    }
    m := try self.ParseElementModifiers(true)
    if m.is_static || m.is_async || m.is_gen || m.is_get || m.is_set || m.ts_erase {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: el_start, phase: ErrorPhase.Syntax)
    }
    if self.cur.kind == TokenKind.PrivateIdent {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
    }
    kr := try self.ParsePropertyName()
    if !kr.computed && kr.name_atom == self.constructor_atom {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: el_start, phase: ErrorPhase.Syntax)
    }
    // Intern static string literal field names so Lumen StaticKey resolves them to atoms.
    if !kr.computed {
        kn := self.CurBody().nodes.Items()[int(kr.node)]
        if kn.kind == NodeKind.LiteralStr {
            match str.From(self.out.lits.strings.Items()[int(kn.a)].cooked) {
                ok(s) { _ = try self.out.atoms.Intern(s) }
                err(_) {}
            }
        }
    }
    if self.ts && (self.cur.kind == TokenKind.Question || (self.cur.kind == TokenKind.Bang && !self.cur.HasNewlineBefore())) {
        _ = try self.Advance(LexGoal.Div)
    }
    if self.cur.kind == TokenKind.LParen || (self.ts && self.cur.kind == TokenKind.Lt) {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
    }
    if self.ts {
        try self.TsSkipAnnotation()
    }
    var init_expr: u32 = 0
    if self.cur.kind == TokenKind.Eq {
        _ = try self.Advance(LexGoal.RegExp)
        init_expr = try self.ParseAssignmentExpr(true)
    }
    try self.ConsumeSemicolon(LexGoal.Div)
    flags: u16 = if kr.computed { NodeFlagComputed } else { 0 }
    return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.SharedStructField, flags: flags, pos: el_start, a: kr.node, b: init_expr))
}
