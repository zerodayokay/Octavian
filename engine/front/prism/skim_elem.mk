// Why: Handles class-element and object-property head recognition inside the Prism skimmer.
// What: `Skimmer.ElemToken`, `ElemHead`, `ModWordOf`, and `IsCtorName`.
// How: Tracks modifier words (`static`, `async`, `get`, `set`, `*`) and property names at class/object top level to distinguish methods, constructors, field initializers, and static blocks.

import std.simd

// Reads `tok` as part of an element head. Returns true when the token is fully
// handled here and the general dispatch must not see it.
Skimmer.ElemToken(mut self, tok: Token): OutOfMemory!bool {
    if !self.AtElemTop() {
        return false
    }
    is_class := self.Top().kind == SkimBracketKind.ClassBody
    h := self.Top().head
    if h.in_value {
        // Inside an object property's value; a `,` at this depth ends it.
        if tok.kind == TokenKind.Comma {
            self.TopMut().head = ElemHead.Fresh()
        }
        return false
    }
    match tok.kind {
        .Comma {
            self.TopMut().head = ElemHead.Fresh()
            return false
        }
        .Semicolon {
            if !is_class {
                return false
            }
            self.TopMut().head = ElemHead.Fresh()
            self.prev = SkimPrevKind.StmtBoundary
            return true
        }
        .Colon {
            if is_class {
                return false
            }
            self.TopMut().head.in_value = true
            self.prev = SkimPrevKind.OpOrOperandExpect
            return true
        }
        .Eq {
            if is_class {
                try self.StartField(h, tok)
                return true
            }
            // `{ a = 1 }`: a cover initializer, read as a value.
            self.TopMut().head.in_value = true
            return false
        }
        .DotDotDot {
            self.TopMut().head.in_value = true
            return false
        }
        .LParen {
            try self.StartMethod(h, is_class)
            return false
        }
        .LBrace {
            if is_class && h.cand == ModStatic && h.mods == 0 && h.name == NameNone {
                try self.StartStaticBlock(h, tok)
                return true
            }
            return false
        }
        _ { return self.FeedElemName(tok, is_class) }
    }
}

ElemHead.Fresh(): ElemHead {
    return ElemHead(start: 0, mods: 0, cand: 0, name: NameNone, in_value: false)
}

ElemHead.IsEmpty(&self): bool {
    return self.mods == 0 && self.cand == 0 && self.name == NameNone
}

// Feeds a modifier, `*`, `[` or name token to the head on top. Names are
// consumed here so that `function` or `class` used as an element name opens no
// body; `[` and `*` go on to the general dispatch.
Skimmer.FeedElemName(mut self, tok: Token, is_class: bool): bool {
    if !IsElemNameStart(tok.kind) {
        return false
    }
    var h := self.Top().head
    // A class field without initializer ended by ASI (`x\n y() {}`), a field
    // named `async` (no line break may follow the `async` modifier), or one
    // named `get` or `set` before a generator (`get\n *a() {}`: no `*` follows them).
    pending_name := (h.cand == ModAsync && tok.HasNewlineBefore()) ||
        (tok.kind == TokenKind.Star && (h.cand == ModGet || h.cand == ModSet))
    if is_class && (h.name != NameNone || pending_name) {
        h = ElemHead.Fresh()
    }
    if h.IsEmpty() {
        h.start = tok.start
    }
    mod := ModWordOf(self.src, tok)
    var consumed := true
    if tok.kind == TokenKind.Star {
        h.ConfirmCand()
        h.mods = h.mods | ModGen
        consumed = false
    } else if tok.kind == TokenKind.LBracket {
        h.ConfirmCand()
        consumed = false
    } else if mod != 0 && h.name == NameNone && (is_class || mod != ModStatic) {
        h.ConfirmCand()
        h.cand = mod
    } else {
        h.ConfirmCand()
        h.name = if IsCtorName(self.src, tok) { NameCtor } else { NamePlain }
    }
    self.TopMut().head = h
    if consumed {
        self.prev = SkimPrevKind.ValueExpr
    }
    return consumed
}

// The method whose parameter list the current `(` opens.
Skimmer.StartMethod(mut self, h: ElemHead, is_class: bool): OutOfMemory!void {
    // A modifier word still pending is the method's name (`get() {}`).
    kind := if is_class && h.name == NameCtor && (h.mods & ModStatic) == 0 {
        SkimBodyKind.Constructor
    } else if (h.mods & ModGet) != 0 {
        SkimBodyKind.Getter
    } else if (h.mods & ModSet) != 0 {
        SkimBodyKind.Setter
    } else {
        SkimBodyKind.Method
    }
    row := try self.AddRow(kind, h.start, h.start, false)
    try self.OpenBody(row, OpenState.FnHead, !is_class, false)
}

Skimmer.StartField(mut self, h: ElemHead, tok: Token): OutOfMemory!void {
    row := try self.AddRow(SkimBodyKind.ClassFieldInit, h.start, tok.start + tok.len, false)
    try self.OpenBody(row, OpenState.FieldHead, false, true)
    self.prev = SkimPrevKind.OpOrOperandExpect
}

Skimmer.StartStaticBlock(mut self, h: ElemHead, tok: Token): OutOfMemory!void {
    row := try self.AddRow(SkimBodyKind.StaticBlock, h.start, tok.start, false)
    try self.OpenBody(row, OpenState.FnHead, false, false)
    // A static block has no directive prologue; class code is strict anyway.
    try self.OpenBlockBody(tok, SkimBracketKind.FunctionBody, false, false)
}

IsElemNameStart(kind: TokenKind): bool {
    return match kind {
        .Ident | .PrivateIdent | .String | .Number | .BigInt | .LBracket | .Star { true }
        _ { kind.IsKeyword() }
    }
}

// The modifier bit an unescaped `static`, `async`, `get` or `set` stands for, else 0.
ModWordOf(src: []u8, tok: Token): u8 {
    if tok.kind != TokenKind.Ident || tok.HasEscape() {
        return 0
    }
    return match tok.len {
        3 {
            if TokIsContextual(src, tok, "get") {
                ModGet
            } else if TokIsContextual(src, tok, "set") {
                ModSet
            } else {
                0
            }
        }
        5 { if TokIsContextual(src, tok, "async") { ModAsync } else { 0 } }
        6 { if TokIsContextual(src, tok, "static") { ModStatic } else { 0 } }
        _ { 0 }
    }
}

// A class element named `constructor`, as an identifier or a plain string (ECMA-262 15.7.1).
IsCtorName(src: []u8, tok: Token): bool {
    if tok.kind == TokenKind.String {
        return !tok.HasEscape() && tok.len == 13 && simd.Equal(src[int(tok.start) + 1..int(tok.start) + 12], "constructor".AsBytes())
    }
    return TokIsContextual(src, tok, "constructor")
}
