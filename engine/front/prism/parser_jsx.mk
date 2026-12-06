// Why: Parses `.tsx` JSX elements and fragments and lowers them directly into standard ECMAScript AST call expressions.
// What: `JsxAttr`, `Parser.ParseJsxExpr`, `Parser.ParseJsxAfterLt`, `Parser.ParseJsxOpenTagName`, `Parser.ParseJsxChildren`, `Parser.BuildJsxElementCall`, `Parser.BuildJsxAutomaticCall`, and `IsJsxIntrinsicTag`.
// How: Supports both `Classic` (`React.createElement`) and `Automatic` (`_jsx`/`_jsxs`/`_Fragment`) transforms with exact source positions and zero overhead when not in `.tsx` mode.

import prism.ts

struct JsxAttr {
    is_spread: bool
    is_key: bool
    name: str
    val_node: u32
    pos: u32
}

// Entry point from `TsParseAngleExpr` when `self.tsx == true` and `self.cur.kind == TokenKind.Lt`.
// `self.lex.pos` sits immediately after the `<` byte.
Parser.ParseJsxExpr(mut self): ParseResultError!u32 {
    return try self.ParseJsxAfterLt(self.cur.start, true)
}

// Parses a JSX element or fragment with `self.lex.pos` immediately after `<`.
// When `consume_after` is true (expression position), lexes the following token with `LexGoal.Div`.
// When false (nested child or JSX attribute value), leaves `self.lex.pos` immediately after `>`.
Parser.ParseJsxAfterLt(mut self, start_pos: u32, consume_after: bool): ParseResultError!u32 {
    try self.CheckStack(start_pos)
    self.depth += 1
    defer { self.depth -= 1 }

    try self.lex.SkipJsxTrivia()
    // Fragment: `<> ... </>`
    if self.lex.PeekByte() == 0x3E {
        self.lex.pos += 1
        children := try self.ParseJsxChildren(start_pos, "")
        if consume_after {
            self.prev_tok = Token(kind: TokenKind.Gt, flags: 0, start: self.lex.Offset() - 1, len: 1, aux: 0)
            self.cur = try self.lex.NextToken(LexGoal.Div)
        }
        return try self.BuildJsxFragmentCall(start_pos, &children)
    }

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
            try attrs.Push(JsxAttr(is_spread: true, is_key: false, name: "", val_node: arg, pos: apos))
            continue
        }
        // Named attribute `name` or `ns:name` with optional `= value`
        apos := self.lex.Offset()
        attr_name := try self.ParseJsxAttrName()
        try self.lex.SkipJsxTrivia()
        var val_node: u32 = 0
        if self.lex.PeekByte() == 0x3D { // '='
            self.lex.pos += 1
            try self.lex.SkipJsxTrivia()
            vb := self.lex.PeekByte()
            if vb == 0x22 || vb == 0x27 {
                cooked := try self.lex.ScanJsxAttrString(self.a, self.lex.pos)
                val_node = try self.TsStrNodeFromBytes(cooked, apos)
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
        try attrs.Push(JsxAttr(is_spread: false, is_key: attr_name == "key", name: attr_name, val_node: val_node, pos: apos))
    }

    var children := List[u32].New(self.a)
    if !self_closing {
        children = try self.ParseJsxChildren(start_pos, tag.raw_name)
    }

    if consume_after {
        self.prev_tok = Token(kind: TokenKind.Gt, flags: 0, start: self.lex.Offset() - 1, len: 1, aux: 0)
        self.cur = try self.lex.NextToken(LexGoal.Div)
    }
    return try self.BuildJsxElementCall(start_pos, tag.node, &attrs, &children)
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
Parser.ParseJsxOpenTagName(mut self): ParseResultError!(node: u32, raw_name: str) from self.a {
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
        return (node: node, raw_name: full)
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
        return (node: expr, raw_name: raw_s)
    }

    // Plain tag: lowercase ASCII or hyphenated (`div`, `my-el`) -> string literal; else component IdentRef.
    if IsJsxIntrinsicTag(s1) {
        node := try self.TsStrNodeFromStr(s1, id1.start)
        return (node: node, raw_name: s1)
    }
    atom := try self.out.atoms.Intern(s1)
    node := try self.TsIdentNode(atom, id1.start)
    return (node: node, raw_name: s1)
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

// Lowers a JSX fragment `<>children</>` per `self.opts.jsx.mode`.
Parser.BuildJsxFragmentCall(mut self, pos: u32, children: &List[u32]): OutOfMemory!u32 {
    var empty_attrs := List[JsxAttr].New(self.a)
    if self.opts.jsx.mode == ts.JsxMode.Automatic {
        frag_atom := try self.out.atoms.Intern("_Fragment")
        frag_node := try self.TsIdentNode(frag_atom, pos)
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
    callee_name := if children.Len() > 1 { "_jsxs" } else { "_jsx" }
    callee := try self.TsIdentNode(try self.out.atoms.Intern(callee_name), pos)
    if key_idx >= 0 {
        return try self.TsCallNode(callee, [tag_node, props_node, attrs.Items()[key_idx].val_node][..], pos)
    }
    return try self.TsCallNode(callee, [tag_node, props_node][..], pos)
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
            pn := try self.CurBodyMut().AddNode(AstNode(kind: NodeKind.Property, flags: 0, pos: at.pos, a: key_node, b: at.val_node))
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
