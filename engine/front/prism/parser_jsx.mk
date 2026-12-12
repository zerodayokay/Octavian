// Why: Parses `.tsx` JSX elements and fragments and lowers them directly into standard ECMAScript AST call expressions.
// What: `JsxAttr`, `Parser.ParseJsxExpr`, `Parser.ParseJsxAfterLt`, `Parser.ParseJsxOpenTagName`, `Parser.ParseJsxChildren`, `Parser.BuildJsxElementCall`, `Parser.BuildJsxAutomaticCall`, and `IsJsxIntrinsicTag`.
// How: Supports both `Classic` (`React.createElement`) and `Automatic` (`_jsx`/`_jsxs`/`_Fragment`) transforms with exact source positions and zero overhead when not in `.tsx` mode.

import prism.ts

// JSX grammar and AST lowering for `.tsx` sources (`05-typescript.md` §3, `L-O05A-d`).
// Lowers JSX elements and fragments directly into standard ECMAScript AST call expressions
// (`React.createElement` in `Classic` mode, `_jsx`/`_jsxs`/`_Fragment` in `Automatic` mode)
// with exact source positions (`TS4`) and zero overhead on `.js`/`.ts` files.

const JsxEmptyBytes: [0]u8 = []

struct JsxAttr {
    is_spread: bool
    is_key: bool
    is_static_str: bool
    name: str
    static_str: []u8
    val_node: u32
    pos: u32
}

struct JsxOpening {
    tag_node: u32
    raw_name: str
    is_plain_intrinsic: bool
    tag_pos: u32
    attrs: List[JsxAttr]
    self_closing: bool
}

// Entry point from `TsParseAngleExpr` when `self.tsx == true` and `self.cur.kind == TokenKind.Lt`.
// `self.lex.pos` sits immediately after the `<` byte.
Parser.ParseJsxExpr(mut self): ParseResultError!u32 {
    return try self.ParseJsxAfterLt(self.cur.start, true)
}

// Parses `<tag ...>` (everything after `<` up to and including `>` or `/>`), shared by standard JSX and SSR lowering.
Parser.ParseJsxOpening(mut self): ParseResultError!JsxOpening from self.a {
    tag := try self.ParseJsxOpenTagName()
    try self.lex.SkipJsxTrivia()

    // Optional TypeScript type arguments on JSX opening tag: `<Comp<T, U> ...>`
    if self.lex.PeekByte() == 0x3C {
        try self.SkipJsxTypeArgs()
    }

    var attrs := List[JsxAttr].New(self.a)
    var self_closing := false
    for {
        try self.lex.SkipJsxTrivia()
        b := self.lex.PeekByte()
        if b == 0 {
            fail ParseError(kind: ParseErrorKind.UnexpectedEof, pos: self.lex.Offset(), phase: ErrorPhase.Syntax)
        }
        if b == 0x3E { // '>'
            self.lex.pos += 1
            break
        }
        if b == 0x2F { // '/>'
            self.lex.pos += 1
            if self.lex.PeekByte() != 0x3E {
                fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.lex.Offset(), phase: ErrorPhase.Syntax)
            }
            self.lex.pos += 1
            self_closing = true
            break
        }
        if b == 0x7B { // '{...expr}'
            apos := self.lex.Offset()
            self.lex.pos += 1
            self.cur = try self.lex.NextToken(LexGoal.RegExp)
            _ = try self.Expect(TokenKind.DotDotDot, LexGoal.RegExp)
            arg := try self.ParseAssignmentExpr(true)
            if self.cur.kind != TokenKind.RBrace {
                fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
            }
            try attrs.Push(JsxAttr(
                is_spread: true,
                is_key: false,
                is_static_str: false,
                name: "",
                static_str: &JsxEmptyBytes,
                val_node: arg,
                pos: apos,
            ))
            continue
        }
        // Named attribute `name` or `ns:name` with optional `= value`
        apos := self.lex.Offset()
        attr_name := try self.ParseJsxAttrName()
        try self.lex.SkipJsxTrivia()
        var val_node: u32 = 0
        var is_static_str := false
        var static_bytes: []u8 = &JsxEmptyBytes
        if self.lex.PeekByte() == 0x3D { // '='
            self.lex.pos += 1
            try self.lex.SkipJsxTrivia()
            vb := self.lex.PeekByte()
            if vb == 0x22 || vb == 0x27 {
                cooked := try self.lex.ScanJsxAttrString(self.a, self.lex.pos)
                is_static_str = true
                static_bytes = cooked
                if !self.SsrTemplateLoweringActive() {
                    val_node = try self.TsStrNodeFromBytes(cooked, apos)
                }
            } else if vb == 0x7B {
                self.lex.pos += 1
                self.cur = try self.lex.NextToken(LexGoal.RegExp)
                val_node = try self.ParseAssignmentExpr(true)
                if self.cur.kind != TokenKind.RBrace {
                    fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
                }
            } else if vb == 0x3C {
                el_pos := self.lex.Offset()
                self.lex.pos += 1
                val_node = try self.ParseJsxAfterLt(el_pos, false)
            } else {
                fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.lex.Offset(), phase: ErrorPhase.Syntax)
            }
        } else {
            val_node = try self.TsBoolNode(true, apos)
        }
        try attrs.Push(JsxAttr(
            is_spread: false,
            is_key: attr_name == "key",
            is_static_str: is_static_str,
            name: attr_name,
            static_str: static_bytes,
            val_node: val_node,
            pos: apos,
        ))
    }
    return JsxOpening(
        tag_node: tag.node,
        raw_name: tag.raw_name,
        is_plain_intrinsic: tag.is_plain_intrinsic,
        tag_pos: tag.pos,
        attrs: attrs,
        self_closing: self_closing,
    )
}

// Parses a JSX element or fragment with `self.lex.pos` immediately after `<`.
// When `consume_after` is true (expression position), lexes the following token with `LexGoal.Div`.
// When false (nested child or JSX attribute value), leaves `self.lex.pos` immediately after `>`.
Parser.ParseJsxAfterLt(mut self, start_pos: u32, consume_after: bool): ParseResultError!u32 {
    try self.CheckStack(start_pos)
    self.depth += 1
    defer { self.depth -= 1 }

    try self.lex.SkipJsxTrivia()
    // Fragment: `<> ... </>` (always falls back to `_jsx`/`_jsxs`/`_Fragment`).
    if self.lex.PeekByte() == 0x3E {
        self.lex.pos += 1
        children := try self.ParseJsxChildren(start_pos, "")
        if consume_after {
            self.prev_tok = Token(kind: TokenKind.Gt, flags: 0, start: self.lex.Offset() - 1, len: 1, aux: 0)
            self.cur = try self.lex.NextToken(LexGoal.Div)
        }
        return try self.BuildJsxFragmentCall(start_pos, &children)
    }

    op := try self.ParseJsxOpening()

    // Opt-in compile-time static-template SSR lowering.
    if self.CanLowerJsxSsrElement(op.raw_name, op.is_plain_intrinsic, &op.attrs, op.self_closing) {
        var acc := SsrTplAccum.New(self.a)
        try AppendSsrOpenTag(mut acc.cur, op.raw_name, &op.attrs)
        if !op.self_closing {
            try self.ParseJsxChildrenIntoSsr(start_pos, op.raw_name, mut acc)
        }
        if !IsHtmlVoidTag(op.raw_name) {
            try AppendSsrCloseTag(mut acc.cur, op.raw_name)
        }
        if consume_after {
            self.prev_tok = Token(kind: TokenKind.Gt, flags: 0, start: self.lex.Offset() - 1, len: 1, aux: 0)
            self.cur = try self.lex.NextToken(LexGoal.Div)
        }
        return try self.EmitJsxSsrTplCall(start_pos, mut acc)
    }

    var children := List[u32].New(self.a)
    if !op.self_closing {
        children = try self.ParseJsxChildren(start_pos, op.raw_name)
    }

    if consume_after {
        self.prev_tok = Token(kind: TokenKind.Gt, flags: 0, start: self.lex.Offset() - 1, len: 1, aux: 0)
        self.cur = try self.lex.NextToken(LexGoal.Div)
    }
    tag_node := if op.tag_node != 0 {
        op.tag_node
    } else {
        try self.TsStrNodeFromStr(op.raw_name, op.tag_pos)
    }
    return try self.BuildJsxElementCall(start_pos, tag_node, &op.attrs, &children)
}

// Parses a nested JSX child element or fragment directly into an enclosing `SsrTplAccum`,
// flattening eligible intrinsic children inline and pushing fallback `_jsx`/`_jsxs` calls into `acc.exprs`.
Parser.ParseJsxChildAfterLtIntoSsr(mut self, start_pos: u32, acc: mut SsrTplAccum): ParseResultError!void {
    try self.CheckStack(start_pos)
    self.depth += 1
    defer { self.depth -= 1 }

    try self.lex.SkipJsxTrivia()
    if self.lex.PeekByte() == 0x3E {
        self.lex.pos += 1
        children := try self.ParseJsxChildren(start_pos, "")
        frag_call := try self.BuildJsxFragmentCall(start_pos, &children)
        try acc.PushExpr(frag_call)
        return
    }

    op := try self.ParseJsxOpening()
    if self.CanLowerJsxSsrElement(op.raw_name, op.is_plain_intrinsic, &op.attrs, op.self_closing) {
        try AppendSsrOpenTag(mut acc.cur, op.raw_name, &op.attrs)
        if !op.self_closing {
            try self.ParseJsxChildrenIntoSsr(start_pos, op.raw_name, acc)
        }
        if !IsHtmlVoidTag(op.raw_name) {
            try AppendSsrCloseTag(mut acc.cur, op.raw_name)
        }
        return
    }

    var children := List[u32].New(self.a)
    if !op.self_closing {
        children = try self.ParseJsxChildren(start_pos, op.raw_name)
    }
    tag_node := if op.tag_node != 0 {
        op.tag_node
    } else {
        try self.TsStrNodeFromStr(op.raw_name, op.tag_pos)
    }
    el_call := try self.BuildJsxElementCall(start_pos, tag_node, &op.attrs, &children)
    try acc.PushExpr(el_call)
}

// Skips `< Type, ... >` on a JSX opening element without advancing past the closing `>`.
Parser.SkipJsxTypeArgs(mut self): ParseResultError!void {
    self.cur = try self.lex.NextToken(LexGoal.Div)
    _ = try self.Expect(TokenKind.Lt, LexGoal.Div)
    try self.TsSkipType()
    for self.cur.kind == TokenKind.Comma {
        _ = try self.Advance(LexGoal.Div)
        try self.TsSkipType()
    }
    if !self.TsAtGt() {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
    }
    // Leave lexer directly after this '>' so `>>` (e.g. `<Comp<T>>`) exposes the second '>' to JSX.
    self.lex.pos = int(self.cur.start) + 1
}

// Scans a JSX tag name (`div`, `my-el`, `svg:path`, `Comp`, `A.B.C`) and returns its AST node and raw text.
Parser.ParseJsxOpenTagName(mut self): ParseResultError!(node: u32, raw_name: str, is_plain_intrinsic: bool, pos: u32) from self.a {
    id1 := try self.lex.ScanJsxIdent()
    if id1.len == 0 {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: id1.start, phase: ErrorPhase.Syntax)
    }
    s1 := try self.JsxSliceStr(id1.start, id1.len) else {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: id1.start, phase: ErrorPhase.Syntax)
    }

    try self.lex.SkipJsxTrivia()
    // Namespaced intrinsic tag `ns:name`
    if self.lex.PeekByte() == 0x3A {
        self.lex.pos += 1
        try self.lex.SkipJsxTrivia()
        id2 := try self.lex.ScanJsxIdent()
        if id2.len == 0 {
            fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: id2.start, phase: ErrorPhase.Syntax)
        }
        s2 := try self.JsxSliceStr(id2.start, id2.len) else {
            fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: id2.start, phase: ErrorPhase.Syntax)
        }
        full := try self.JoinJsxParts(s1, 0x3A, s2)
        node := try self.TsStrNodeFromStr(full, id1.start)
        return (node: node, raw_name: full, is_plain_intrinsic: false, pos: id1.start)
    }

    // Member expression tag `A.B.C`
    if self.lex.PeekByte() == 0x2E {
        first_atom := try self.out.atoms.Intern(s1)
        var expr := try self.TsIdentNode(first_atom, id1.start)
        var raw_buf := List[u8].New(self.a)
        for b in s1.AsBytes() { try raw_buf.Push(b) }
        for self.lex.PeekByte() == 0x2E {
            self.lex.pos += 1
            try self.lex.SkipJsxTrivia()
            seg := try self.lex.ScanJsxIdent()
            if seg.len == 0 {
                fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: seg.start, phase: ErrorPhase.Syntax)
            }
            seg_s := try self.JsxSliceStr(seg.start, seg.len) else {
                fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: seg.start, phase: ErrorPhase.Syntax)
            }
            try raw_buf.Push(0x2E)
            for b in seg_s.AsBytes() { try raw_buf.Push(b) }
            seg_atom := try self.out.atoms.Intern(seg_s)
            expr = try self.TsMemberNode(expr, seg_atom, seg.start)
            try self.lex.SkipJsxTrivia()
        }
        raw_s := str.From(raw_buf.Done()[..]) else { s1 }
        return (node: expr, raw_name: raw_s, is_plain_intrinsic: false, pos: id1.start)
    }

    // Plain tag: lowercase ASCII or hyphenated (`div`, `my-el`) -> string literal; else component IdentRef.
    if IsJsxIntrinsicTag(s1) {
        node := if self.SsrTemplateLoweringActive() {
            u32(0)
        } else {
            try self.TsStrNodeFromStr(s1, id1.start)
        }
        return (node: node, raw_name: s1, is_plain_intrinsic: true, pos: id1.start)
    }
    atom := try self.out.atoms.Intern(s1)
    node := try self.TsIdentNode(atom, id1.start)
    return (node: node, raw_name: s1, is_plain_intrinsic: false, pos: id1.start)
}

// Scans a JSX closing tag name (after `</`) and returns its normalized raw text for matching.
Parser.ParseJsxCloseTagName(mut self): ParseResultError!str from self.a {
    id1 := try self.lex.ScanJsxIdent()
    if id1.len == 0 {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: id1.start, phase: ErrorPhase.Syntax)
    }
    s1 := try self.JsxSliceStr(id1.start, id1.len) else {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: id1.start, phase: ErrorPhase.Syntax)
    }
    try self.lex.SkipJsxTrivia()
    if self.lex.PeekByte() == 0x3A {
        self.lex.pos += 1
        try self.lex.SkipJsxTrivia()
        id2 := try self.lex.ScanJsxIdent()
        if id2.len == 0 {
            fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: id2.start, phase: ErrorPhase.Syntax)
        }
        s2 := try self.JsxSliceStr(id2.start, id2.len) else {
            fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: id2.start, phase: ErrorPhase.Syntax)
        }
        return try self.JoinJsxParts(s1, 0x3A, s2)
    }
    if self.lex.PeekByte() == 0x2E {
        var raw_buf := List[u8].New(self.a)
        for b in s1.AsBytes() { try raw_buf.Push(b) }
        for self.lex.PeekByte() == 0x2E {
            self.lex.pos += 1
            try self.lex.SkipJsxTrivia()
            seg := try self.lex.ScanJsxIdent()
            if seg.len == 0 {
                fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: seg.start, phase: ErrorPhase.Syntax)
            }
            seg_s := try self.JsxSliceStr(seg.start, seg.len) else {
                fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: seg.start, phase: ErrorPhase.Syntax)
            }
            try raw_buf.Push(0x2E)
            for b in seg_s.AsBytes() { try raw_buf.Push(b) }
            try self.lex.SkipJsxTrivia()
        }
        return str.From(raw_buf.Done()[..]) else { s1 }
    }
    return s1
}

// Scans a JSX attribute name (`id`, `data-x`, `xml:lang`).
Parser.ParseJsxAttrName(mut self): ParseResultError!str from self.a {
    id1 := try self.lex.ScanJsxIdent()
    if id1.len == 0 {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: id1.start, phase: ErrorPhase.Syntax)
    }
    s1 := try self.JsxSliceStr(id1.start, id1.len) else {
        fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: id1.start, phase: ErrorPhase.Syntax)
    }
    if self.lex.PeekByte() == 0x3A {
        self.lex.pos += 1
        id2 := try self.lex.ScanJsxIdent()
        if id2.len == 0 {
            fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: id2.start, phase: ErrorPhase.Syntax)
        }
        s2 := try self.JsxSliceStr(id2.start, id2.len) else {
            fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: id2.start, phase: ErrorPhase.Syntax)
        }
        return try self.JoinJsxParts(s1, 0x3A, s2)
    }
    return s1
}

// Parses JSX children up to and including the matching closing tag `</expected_tag>` (or `</>` when empty).
Parser.ParseJsxChildren(mut self, open_pos: u32, expected_tag: str): ParseResultError!List[u32] from self.a {
    var children := List[u32].New(self.a)
    for {
        chunk := try self.lex.ScanJsxChildText()
        if chunk.end > chunk.start {
            norm := try NormalizeJsxText(self.a, self.src.bytes[int(chunk.start)..int(chunk.end)])
            if norm.Len() > 0 {
                try children.Push(try self.TsStrNodeFromBytes(norm, chunk.start))
            }
        }
        stop := chunk.stop
        if stop == 0 {
            fail ParseError(kind: ParseErrorKind.UnexpectedEof, pos: open_pos, phase: ErrorPhase.Syntax)
        }
        if stop == 0x7D || stop == 0x3E { // unescaped '}' or '>' in JSX text
            fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.lex.Offset(), phase: ErrorPhase.Syntax)
        }
        if stop == 0x7B { // '{ expr }' or '{/* comment */}'
            self.lex.pos += 1
            self.cur = try self.lex.NextToken(LexGoal.RegExp)
            if self.cur.kind != TokenKind.RBrace {
                var child: u32 = 0
                if self.cur.kind == TokenKind.DotDotDot {
                    spos := (try self.Advance(LexGoal.RegExp)).start
                    arg := try self.ParseAssignmentExpr(true)
                    child = try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.SpreadExpr, flags: 0, pos: spos, a: arg, b: 0))
                } else {
                    child = try self.ParseAssignmentExpr(true)
                }
                if self.cur.kind != TokenKind.RBrace {
                    fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.cur.start, phase: ErrorPhase.Syntax)
                }
                try children.Push(child)
            }
            continue
        }
        // stop == '<' (0x3C)
        lt_pos := self.lex.Offset()
        self.lex.pos += 1
        try self.lex.SkipJsxTrivia()
        if self.lex.PeekByte() == 0x2F { // closing tag '</...>'
            self.lex.pos += 1
            try self.lex.SkipJsxTrivia()
            if expected_tag.Len() == 0 {
                if self.lex.PeekByte() != 0x3E {
                    fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.lex.Offset(), phase: ErrorPhase.Syntax)
                }
                self.lex.pos += 1
                return children
            }
            close_name := try self.ParseJsxCloseTagName()
            try self.lex.SkipJsxTrivia()
            if self.lex.PeekByte() != 0x3E {
                fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: self.lex.Offset(), phase: ErrorPhase.Syntax)
            }
            self.lex.pos += 1
            if close_name != expected_tag {
                fail ParseError(kind: ParseErrorKind.UnexpectedToken, pos: lt_pos, phase: ErrorPhase.Syntax)
            }
            return children
        }
        // Nested JSX child element or fragment
        child := try self.ParseJsxAfterLt(lt_pos, false)
        try children.Push(child)
    }
}

// --- JSX AST lowering (Classic & Automatic modes) ---

// Builds a dotted identifier/member expression from a factory string like `"React.createElement"`.
Parser.BuildJsxFactoryNode(mut self, factory: str, pos: u32): OutOfMemory!u32 {
    bytes := factory.AsBytes()
    var expr: u32 = 0
    var seg_start := 0
    for i in 0..bytes.Len() + 1 {
        if i == bytes.Len() || bytes[i] == 0x2E {
            seg := str.From(bytes[seg_start..i]) else { "" }
            atom := try self.out.atoms.Intern(seg)
            if expr == 0 {
                expr = try self.TsIdentNode(atom, pos)
            } else {
                expr = try self.TsMemberNode(expr, atom, pos)
            }
            seg_start = i + 1
        }
    }
    return expr
}

const JsxAutoKindJsx: u8 = 0
const JsxAutoKindJsxs: u8 = 1
const JsxAutoKindFrag: u8 = 2
const JsxAutoKindSsrTpl: u8 = 3

// Emits an identifier node for an automatic JSX runtime helper (`_jsx`, `_jsxs`, `_Fragment`).
// In `TsxModule` with a non-empty `import_source`, emits a placeholder `NoAtom` node recorded in
// `jsx_auto_refs` so `InjectJsxAutoImport` can assign collision-free hygienic local identifiers
// AFTER all user bindings in the module have been parsed (`B-9`).
Parser.EmitJsxAutoIdent(mut self, kind: u8, fallback: str, pos: u32): OutOfMemory!u32 {
    if self.src.goal == ParseGoal.ModuleGoal && self.opts.jsx.import_source.Len() > 0 {
        nd := try self.TsIdentNode(NoAtom, pos)
        try self.jsx_auto_refs.Push(JsxAutoRef(body_idx: self.cur_body_idx, node_idx: nd, kind: kind))
        return nd
    }
    return try self.TsIdentNode(try self.out.atoms.Intern(fallback), pos)
}

// Lowers a JSX fragment `<>children</>` per `self.opts.jsx.mode`.
Parser.BuildJsxFragmentCall(mut self, pos: u32, children: &List[u32]): OutOfMemory!u32 {
    var empty_attrs := List[JsxAttr].New(self.a)
    if self.opts.jsx.mode == ts.JsxMode.Automatic {
        self.jsx_auto_used_fragment = true
        frag_node := try self.EmitJsxAutoIdent(JsxAutoKindFrag, "_Fragment", pos)
        return try self.BuildJsxElementCall(pos, frag_node, &empty_attrs, children)
    }
    frag_node := try self.BuildJsxFactoryNode(self.opts.jsx.fragment_factory, pos)
    return try self.BuildJsxElementCall(pos, frag_node, &empty_attrs, children)
}

// Lowers a JSX element `<tag attrs...>children</tag>` into a factory call expression.
Parser.BuildJsxElementCall(
    mut self,
    pos: u32,
    tag_node: u32,
    attrs: &List[JsxAttr],
    children: &List[u32],
): OutOfMemory!u32 {
    if self.opts.jsx.mode == ts.JsxMode.Automatic {
        return try self.BuildJsxAutomaticCall(pos, tag_node, attrs, children)
    }
    callee := try self.BuildJsxFactoryNode(self.opts.jsx.factory, pos)
    props_node := if attrs.Len() == 0 {
        try self.TsNullNode(pos)
    } else {
        try self.BuildJsxPropsObject(attrs, -1, 0, pos)
    }
    var args := List[u32].New(self.a)
    try args.Push(tag_node)
    try args.Push(props_node)
    for c in children.Items() {
        try args.Push(c)
    }
    return try self.TsCallNode(callee, args.Items(), pos)
}

// Lowers in `JsxMode.Automatic`: `_jsx(tag, props[, key])` / `_jsxs(tag, props[, key])`.
Parser.BuildJsxAutomaticCall(
    mut self,
    pos: u32,
    tag_node: u32,
    attrs: &List[JsxAttr],
    children: &List[u32],
): OutOfMemory!u32 {
    // Extract static `key` prop when no spread follows it (React automatic runtime rule).
    var key_idx := -1
    for i in 0..attrs.Len() {
        a := attrs.Items()[i]
        if a.is_spread {
            key_idx = -1
        } else if a.is_key {
            key_idx = i
        }
    }
    var children_val: u32 = 0
    if children.Len() == 1 {
        children_val = children.Items()[0]
    } else if children.Len() > 1 {
        ex_start := try self.CurBodyMut().PushExtraSlice(children.Items())
        children_val = try self.CurBodyMut().AddNode(AstNode(
            kind: NodeKind.ArrayExpr,
            flags: 0,
            pos: pos,
            a: ex_start,
            b: Trunc[u32](children.Len()),
        ))
    }
    props_node := try self.BuildJsxPropsObject(attrs, key_idx, children_val, pos)
    callee := if children.Len() > 1 {
        self.jsx_auto_used_jsxs = true
        try self.EmitJsxAutoIdent(JsxAutoKindJsxs, "_jsxs", pos)
    } else {
        self.jsx_auto_used_jsx = true
        try self.EmitJsxAutoIdent(JsxAutoKindJsx, "_jsx", pos)
    }
    if key_idx >= 0 {
        ka := attrs.Items()[key_idx]
        key_val := if ka.val_node != 0 {
            ka.val_node
        } else {
            try self.TsStrNodeFromBytes(ka.static_str, ka.pos)
        }
        return try self.TsCallNode(callee, &[tag_node, props_node, key_val], pos)
    }
    return try self.TsCallNode(callee, &[tag_node, props_node], pos)
}

// Builds `{ prop: val, ...spread [, children: children_val] }`, omitting attribute index `skip_idx`.
Parser.BuildJsxPropsObject(
    mut self,
    attrs: &List[JsxAttr],
    skip_idx: int,
    children_val: u32,
    pos: u32,
): OutOfMemory!u32 {
    mark := self.scratch.Len()
    for i in 0..attrs.Len() {
        if i == skip_idx {
            continue
        }
        at := attrs.Items()[i]
        if at.is_spread {
            sp := try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.SpreadExpr, flags: 0, pos: at.pos, a: at.val_node, b: 0))
            try self.ScratchPush(sp)
        } else {
            key_node := try self.TsStrNodeFromStr(at.name, at.pos)
            _ = try self.out.atoms.Intern(at.name)
            vnode := if at.val_node != 0 {
                at.val_node
            } else {
                try self.TsStrNodeFromBytes(at.static_str, at.pos)
            }
            pn := try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.Property, flags: 0, pos: at.pos, a: key_node, b: vnode))
            try self.ScratchPush(pn)
        }
    }
    if children_val != 0 {
        ckey := try self.TsStrNodeFromStr("children", pos)
        _ = try self.out.atoms.Intern("children")
        cn := try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.Property, flags: 0, pos: pos, a: ckey, b: children_val))
        try self.ScratchPush(cn)
    }
    count := Trunc[u32](self.scratch.Len() - mark)
    ex_start := try self.ScratchToExtra(mark)
    return try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.ObjectExpr, flags: 0, pos: pos, a: ex_start, b: count))
}

Parser.JsxSliceStr(&self, start: u32, len: u32): OutOfMemory!?str from self.a {
    s := str.From(self.src.bytes[int(start)..int(start + len)]) else { return none }
    return some(try self.a.Dup(s))
}

Parser.JoinJsxParts(mut self, a_str: str, sep: u8, b_str: str): OutOfMemory!str from self.a {
    var buf := List[u8].New(self.a)
    for b in a_str.AsBytes() { try buf.Push(b) }
    try buf.Push(sep)
    for b in b_str.AsBytes() { try buf.Push(b) }
    return str.From(buf.Done()[..]) else { try self.a.Dup(a_str) }
}

// Chooses a hygienic local identifier (`base`, `base$1`, `base$2`, ...) absent from the entire
// module's atom table so injected automatic JSX imports never collide with or get shadowed by user code (`B-9`).
Parser.PickHygienicJsxAtom(mut self, base: str): OutOfMemory!u32 {
    if self.out.atoms.Lookup(base) == NoAtom {
        return try self.out.atoms.Intern(base)
    }
    var n: u64 = 1
    for {
        cand := try self.a.Fmt("{b}${k}", (b: base, k: n))
        if self.out.atoms.Lookup(cand) == NoAtom {
            return try self.out.atoms.Intern(cand)
        }
        n = n +% 1
    }
}

// Prepends hygienic `import { jsx as <loc>, jsxs as <loc>, Fragment as <loc>, ssrTpl as <loc>, ssrTplDef as <loc> }
// from "<import_source>/jsx-runtime"` at `mark` of a root `TsxModule` when `JsxMode.Automatic` lowered any JSX expression
//. `ssrTplDef` is imported only with `JsxOptions.ssr_template_defs` and at least
// one hoisted template; its local atom is returned for `InjectJsxSsrTemplates`, else `NoAtom`.
Parser.InjectJsxAutoImport(mut self, mark: int): OutOfMemory!u32 {
    if !self.jsx_auto_used_jsx && !self.jsx_auto_used_jsxs && !self.jsx_auto_used_fragment && !self.jsx_auto_used_ssr_tpl {
        return NoAtom
    }
    if self.opts.jsx.import_source.Len() == 0 {
        return NoAtom
    }
    need_jsx := self.jsx_auto_used_jsx
    need_jsxs := self.jsx_auto_used_jsxs
    need_frag := self.jsx_auto_used_fragment
    need_ssr := self.jsx_auto_used_ssr_tpl
    jsx_loc := if need_jsx { try self.PickHygienicJsxAtom("_jsx") } else { NoAtom }
    jsxs_loc := if need_jsxs { try self.PickHygienicJsxAtom("_jsxs") } else { NoAtom }
    frag_loc := if need_frag { try self.PickHygienicJsxAtom("_Fragment") } else { NoAtom }
    ssr_loc := if need_ssr { try self.PickHygienicJsxAtom("__ssrTpl") } else { NoAtom }
    need_def := need_ssr && self.opts.jsx.ssr_template_defs && self.jsx_ssr_templates.Len() > 0
    def_loc := if need_def { try self.PickHygienicJsxAtom("__ssrTplDef") } else { NoAtom }

    // Patch every deferred JSX helper IdentExpr node across all parsed bodies with its hygienic local atom.
    // `TsDropBody` rewinds the list past every dropped body (`B-2`); a stale reference is skipped, never indexed (G1).
    var bmut := self.bodies.ItemsMut()
    for r in self.jsx_auto_refs.Items() {
        if r.body_idx < 0 || r.body_idx >= bmut.Len() || int(r.node_idx) >= bmut[r.body_idx].nodes.Len() {
            continue
        }
        atom := if r.kind == JsxAutoKindJsxs {
            jsxs_loc
        } else if r.kind == JsxAutoKindFrag {
            frag_loc
        } else if r.kind == JsxAutoKindSsrTpl {
            ssr_loc
        } else {
            jsx_loc
        }
        bmut[r.body_idx].nodes.ItemsMut()[int(r.node_idx)].a = atom
    }

    src_bytes := self.opts.jsx.import_source.AsBytes()
    var base_len := src_bytes.Len()
    if base_len > 0 && src_bytes[base_len - 1] == 0x2F {
        base_len -= 1
    }
    var spec_buf := List[u8].New(self.a)
    for b in src_bytes[0..base_len] {
        try spec_buf.Push(b)
    }
    for b in "/jsx-runtime".AsBytes() {
        try spec_buf.Push(b)
    }
    spec_lit_idx := try self.out.lits.AddString(StringLit(
        cooked: spec_buf.Done()[..],
        has_legacy_octal: false,
        has_escape: false,
    ))

    var specs := List[u32].New(self.a)
    if need_jsx {
        imp_atom := try self.out.atoms.Intern("jsx")
        try self.PushImportEntry(jsx_loc, imp_atom, false, false, 0)
        try specs.Push(try self.CurBodyMut().AddNode(AstNode(
            kind: NodeKind.ImportSpecifier,
            flags: 0,
            pos: 0,
            a: imp_atom,
            b: jsx_loc,
        )))
    }
    if need_jsxs {
        imp_atom := try self.out.atoms.Intern("jsxs")
        try self.PushImportEntry(jsxs_loc, imp_atom, false, false, 0)
        try specs.Push(try self.CurBodyMut().AddNode(AstNode(
            kind: NodeKind.ImportSpecifier,
            flags: 0,
            pos: 0,
            a: imp_atom,
            b: jsxs_loc,
        )))
    }
    if need_frag {
        imp_atom := try self.out.atoms.Intern("Fragment")
        try self.PushImportEntry(frag_loc, imp_atom, false, false, 0)
        try specs.Push(try self.CurBodyMut().AddNode(AstNode(
            kind: NodeKind.ImportSpecifier,
            flags: 0,
            pos: 0,
            a: imp_atom,
            b: frag_loc,
        )))
    }
    if need_ssr {
        imp_atom := try self.out.atoms.Intern("ssrTpl")
        try self.PushImportEntry(ssr_loc, imp_atom, false, false, 0)
        try specs.Push(try self.CurBodyMut().AddNode(AstNode(
            kind: NodeKind.ImportSpecifier,
            flags: 0,
            pos: 0,
            a: imp_atom,
            b: ssr_loc,
        )))
    }
    if need_def {
        imp_atom := try self.out.atoms.Intern("ssrTplDef")
        try self.PushImportEntry(def_loc, imp_atom, false, false, 0)
        try specs.Push(try self.CurBodyMut().AddNode(AstNode(
            kind: NodeKind.ImportSpecifier,
            flags: 0,
            pos: 0,
            a: imp_atom,
            b: def_loc,
        )))
    }

    ex := try self.CurBodyMut().PushExtra(NoAtom)
    _ = try self.CurBodyMut().PushExtra(NoAtom)
    _ = try self.CurBodyMut().PushExtra(spec_lit_idx)
    _ = try self.CurBodyMut().PushExtra(Trunc[u32](specs.Len()))
    _ = try self.CurBodyMut().PushExtraSlice(specs.Items())
    _ = try self.CurBodyMut().PushExtra(0)
    decl_node := try self.CurBodyMut().AddNode(AstNode(
        kind: NodeKind.ImportDecl,
        flags: 0,
        pos: 0,
        a: ex,
        b: 0,
    ))

    // Insert after the leading directive prologue, so a `"use strict"` directive stays statement 0 (`NB-5`).
    total := self.scratch.Len()
    var insert_at := mark
    for insert_at < total && (self.CurBody().nodes.Items()[int(self.scratch.Items()[insert_at])].flags & NodeFlagDirective) != 0 {
        insert_at += 1
    }
    try self.scratch.Push(0)
    items := self.scratch.ItemsMut()
    var i := total
    for i > insert_at {
        items[i] = items[i - 1]
        i -= 1
    }
    items[insert_at] = decl_node
    return def_loc
}

// True when a plain JSX tag name lowers to an intrinsic string literal (`div`, `my-element`)
// rather than a component identifier (`Comp`, `_El`, `$Btn`).
IsJsxIntrinsicTag(name: str): bool {
    bytes := name.AsBytes()
    if bytes.Len() == 0 {
        return false
    }
    b0 := bytes[0]
    if b0 >= 0x61 && b0 <= 0x7A {
        return true
    }
    for c in bytes {
        if c == 0x2D {
            return true
        }
    }
    return false
}
