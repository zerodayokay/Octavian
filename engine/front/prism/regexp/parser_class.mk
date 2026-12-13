// Why: Parses RegExp character classes across legacy/Annex B, `u`, and `v` (`unicodeSets`) modes, including set operators and `\q{...}` string disjunctions.
// What: `RegexParser.ParseClassStringDisjunction`, `RegexParser.ParseClassSetCharV`, `RegexParser.ParseClassSetOperandV`, `RegexParser.ParseClassBodyV`, `RegexParser.ParseClassAtomLegacyOrU`, and `RegexParser.ParseCharacterClass`.
// How: Tracks `may_contain_strings` on `v`-mode operands to reject negated/complemented string-containing classes per ECMA-262 22.2.1.

import oct_base.unicode

// Parses `\q{...}` string disjunction in `v`-mode character class (`\q` already consumed), recording its
// alternatives in `class_strings` and pushing its Strings item to `items`.
// Returns `may_contain_strings = true` iff any alternative has code-point length != 1.
RegexParser.ParseClassStringDisjunction(mut self, esc_pos: u32, items: mut List[ClassItem]): ParseError!bool {
    lb := self.cur.PeekByte()
    if !lb.ok || lb.b != 0x7B {
        // '{'
        fail RegexParseError(kind: RegexErrorKind.InvalidStringDisjunction, pos: esc_pos)
    }
    _ = self.cur.Next()
    var may_contain_strings := false
    var alt_len := 0
    first := Trunc[u32](self.class_strings.Len())
    var alts: u32 = 1
    var len_at := self.class_strings.Len()
    try self.class_strings.Push(0)
    for {
        pk := self.cur.Peek()
        if !pk.ok {
            fail RegexParseError(kind: RegexErrorKind.InvalidStringDisjunction, pos: esc_pos)
        }
        if pk.unit == 0x7D {
            // '}'
            _ = self.cur.Next()
            if alt_len != 1 {
                may_contain_strings = true
            }
            self.class_strings.ItemsMut()[len_at] = Trunc[u32](alt_len)
            try items.Push(ClassItem(kind: ClassItemKind.Strings, lo: first, hi: alts, flags: 0))
            return may_contain_strings
        }
        if pk.unit == 0x7C {
            // '|'
            _ = self.cur.Next()
            if alt_len != 1 {
                may_contain_strings = true
            }
            self.class_strings.ItemsMut()[len_at] = Trunc[u32](alt_len)
            len_at = self.class_strings.Len()
            try self.class_strings.Push(0)
            alts += 1
            alt_len = 0
            continue
        }
        try self.class_strings.Push(try self.ParseClassSetCharV(true))
        alt_len += 1
    }
}

// Parses one `ClassSetCharacter` (or `ClassStringCharacter` inside `\q{...}`) in `v` mode.
RegexParser.ParseClassSetCharV(mut self, in_string_disj: bool): ParseError!u32 {
    pos := self.cur.Pos()
    pk := self.cur.Peek()
    if !pk.ok {
        fail RegexParseError(kind: if in_string_disj { RegexErrorKind.InvalidStringDisjunction } else { RegexErrorKind.UnterminatedClass }, pos: pos)
    }
    ch := pk.unit
    if ch == 0x5C {
        // '\'
        _ = self.cur.Next()
        epk := self.cur.Peek()
        if !epk.ok {
            fail RegexParseError(kind: RegexErrorKind.TrailingBackslash, pos: pos)
        }
        ec := epk.unit
        if ec == 0x62 {
            // \b
            _ = self.cur.Next()
            return 0x08
        }
        if ec == 0x74 {
            _ = self.cur.Next()
            return 0x09
        }
        if ec == 0x6E {
            _ = self.cur.Next()
            return 0x0A
        }
        if ec == 0x76 {
            _ = self.cur.Next()
            return 0x0B
        }
        if ec == 0x66 {
            _ = self.cur.Next()
            return 0x0C
        }
        if ec == 0x72 {
            _ = self.cur.Next()
            return 0x0D
        }
        if ec == 0x30 {
            _ = self.cur.Next()
            nxt := self.cur.PeekByte()
            if nxt.ok && nxt.b >= 0x30 && nxt.b <= 0x39 {
                fail RegexParseError(kind: RegexErrorKind.InvalidEscape, pos: pos)
            }
            return 0
        }
        if ec == 0x63 {
            // \c[A-Za-z]
            _ = self.cur.Next()
            cpk := self.cur.Peek()
            if !cpk.ok || !IsAsciiLetter(cpk.unit) {
                fail RegexParseError(kind: RegexErrorKind.InvalidEscape, pos: pos)
            }
            _ = self.cur.Next()
            return cpk.unit % 32
        }
        if ec == 0x78 {
            // \xHH
            _ = self.cur.Next()
            hv := self.TryHex2() else {
                fail RegexParseError(kind: RegexErrorKind.InvalidEscape, pos: pos)
            }
            return hv
        }
        if ec == 0x75 {
            // \uHHHH or \u{H+}
            _ = self.cur.Next()
            uv := try self.ParseUnicodeEscape(true, true, pos)
            if v := uv {
                return v
            }
            fail RegexParseError(kind: RegexErrorKind.InvalidEscape, pos: pos)
        }
        if IsClassEscapeExtraV(ec) {
            _ = self.cur.Next()
            return ec
        }
        fail RegexParseError(kind: RegexErrorKind.InvalidEscape, pos: pos)
    }
    if IsClassSetSyntaxChar(ch) {
        fail RegexParseError(kind: RegexErrorKind.UnescapedSyntaxCharInClass, pos: pos)
    }
    _ = self.cur.Next()
    if IsClassSetReservedDoubleChar(ch) {
        nxt := self.cur.Peek()
        if nxt.ok && nxt.unit == ch {
            fail RegexParseError(kind: RegexErrorKind.DoublePunctuatorInClass, pos: pos)
        }
    }
    return ch
}

// Parses one `ClassSetOperand` in `v` mode, pushing its item to `items`; returns `may_contain_strings`.
RegexParser.ParseClassSetOperandV(mut self, items: mut List[ClassItem]): ParseError!bool {
    pos := self.cur.Pos()
    pk := self.cur.Peek()
    if !pk.ok {
        fail RegexParseError(kind: RegexErrorKind.UnterminatedClass, pos: pos)
    }
    if pk.unit == 0x5B {
        // Nested '['
        _ = self.cur.Next()
        nested := try self.ParseClassBodyV(pos)
        try items.Push(nested.item)
        return nested.strings
    }
    if pk.unit == 0x5C {
        saved := self.cur.Save()
        _ = self.cur.Next()
        epk := self.cur.Peek()
        if !epk.ok {
            fail RegexParseError(kind: RegexErrorKind.TrailingBackslash, pos: pos)
        }
        ec := epk.unit
        if ec == 0x64 || ec == 0x44 || ec == 0x73 || ec == 0x53 || ec == 0x77 || ec == 0x57 {
            _ = self.cur.Next()
            try items.Push(EscapeItem(ec))
            return false
        }
        if ec == 0x70 || ec == 0x50 {
            _ = self.cur.Next()
            prop := try self.ParseUnicodeProperty(ec == 0x50, pos)
            try items.Push(PropItem(prop, ec == 0x50))
            return unicode.IsStringProperty(prop)
        }
        if ec == 0x71 {
            // \q{...}
            _ = self.cur.Next()
            return try self.ParseClassStringDisjunction(pos, items)
        }
        self.cur.Restore(saved)
    }
    // Single ClassSetCharacter or ClassSetRange (c1 - c2).
    c1 := try self.ParseClassSetCharV(false)
    pk_dash := self.cur.PeekByteAt(0)
    if pk_dash.ok && pk_dash.b == 0x2D {
        // '-'
        pk_dash2 := self.cur.PeekByteAt(1)
        if pk_dash2.ok && pk_dash2.b == 0x2D {
            // '--' belongs to ClassSubtraction, not a range.
            try items.Push(RangeItem(c1, c1))
            return false
        }
        dash_pos := self.cur.Pos()
        _ = self.cur.Next()
        // Right endpoint of range must be a ClassSetCharacter (not ']', '[', or class escape).
        rpk := self.cur.Peek()
        if !rpk.ok {
            fail RegexParseError(kind: RegexErrorKind.UnterminatedClass, pos: dash_pos)
        }
        if rpk.unit == 0x5D || rpk.unit == 0x5B {
            fail RegexParseError(kind: RegexErrorKind.InvalidClassRange, pos: dash_pos)
        }
        c2 := try self.ParseClassSetCharV(false)
        if c1 > c2 {
            fail RegexParseError(kind: RegexErrorKind.InvalidClassRange, pos: dash_pos)
        }
        try items.Push(RangeItem(c1, c2))
        return false
    }
    try items.Push(RangeItem(c1, c1))
    return false
}

// Parses `[^? ...]` body in `v` mode (`[` already consumed), recording its items; returns `strings`, its
// `may_contain_strings` (always false if negated), and the Nested item naming its members and operator.
RegexParser.ParseClassBodyV(mut self, open_pos: u32): ParseError!(strings: bool, item: ClassItem) {
    if self.depth >= MaxRegexDepth {
        fail RegexParseError(kind: RegexErrorKind.PatternTooDeep, pos: open_pos)
    }
    self.depth += 1
    defer { self.depth -= 1 }

    var items := List[ClassItem].New(self.a)
    var negated := false
    pk0 := self.cur.PeekByte()
    if pk0.ok && pk0.b == 0x5E {
        // '^'
        _ = self.cur.Next()
        negated = true
    }
    neg_flag: u8 = if negated { ClassNegated } else { 0 }
    pk1 := self.cur.PeekByte()
    if pk1.ok && pk1.b == 0x5D {
        // ']' -> empty class
        _ = self.cur.Next()
        return (strings: false, item: try self.FlushClass(items.Items(), neg_flag))
    }
    // Reject leading '&&' or '--'.
    b0 := self.cur.PeekByteAt(0)
    b1 := self.cur.PeekByteAt(1)
    if b0.ok && b1.ok && ((b0.b == 0x26 && b1.b == 0x26) || (b0.b == 0x2D && b1.b == 0x2D)) {
        fail RegexParseError(kind: RegexErrorKind.InvalidClassSetOperand, pos: self.cur.Pos())
    }

    var may_contain_strings := try self.ParseClassSetOperandV(mut items)
    // Operator kind: 0 = undecided, 1 = union, 2 = intersection (&&), 3 = subtraction (--).
    var op_kind := 0
    for {
        pk := self.cur.PeekByte()
        if !pk.ok {
            fail RegexParseError(kind: RegexErrorKind.UnterminatedClass, pos: open_pos)
        }
        if pk.b == 0x5D {
            // ']'
            _ = self.cur.Next()
            break
        }
        c0 := self.cur.PeekByteAt(0)
        c1 := self.cur.PeekByteAt(1)
        is_and := c0.ok && c1.ok && c0.b == 0x26 && c1.b == 0x26
        is_sub := c0.ok && c1.ok && c0.b == 0x2D && c1.b == 0x2D
        if is_and {
            opos := self.cur.Pos()
            if op_kind == 0 {
                op_kind = 2
            } else if op_kind != 2 {
                fail RegexParseError(kind: RegexErrorKind.MixedClassOperators, pos: opos)
            }
            _ = self.cur.Next()
            _ = self.cur.Next()
            n0 := self.cur.PeekByteAt(0)
            if !n0.ok || n0.b == 0x5D {
                fail RegexParseError(kind: RegexErrorKind.InvalidClassSetOperand, pos: opos)
            }
            // ECMA-262 22.2.1 ClassIntersection :: ClassSetOperand && [lookahead != &] ClassSetOperand
            if n0.b == 0x26 {
                fail RegexParseError(kind: RegexErrorKind.InvalidClassSetOperand, pos: self.cur.Pos())
            }
            n1 := self.cur.PeekByteAt(1)
            if n1.ok && n0.b == 0x2D && n1.b == 0x2D {
                fail RegexParseError(kind: RegexErrorKind.InvalidClassSetOperand, pos: self.cur.Pos())
            }
            rhs := try self.ParseClassSetOperandV(mut items)
            may_contain_strings = may_contain_strings && rhs
            continue
        }
        if is_sub {
            opos := self.cur.Pos()
            if op_kind == 0 {
                op_kind = 3
            } else if op_kind != 3 {
                fail RegexParseError(kind: RegexErrorKind.MixedClassOperators, pos: opos)
            }
            _ = self.cur.Next()
            _ = self.cur.Next()
            n0 := self.cur.PeekByteAt(0)
            if !n0.ok || n0.b == 0x5D {
                fail RegexParseError(kind: RegexErrorKind.InvalidClassSetOperand, pos: opos)
            }
            n1 := self.cur.PeekByteAt(1)
            if n1.ok && ((n0.b == 0x26 && n1.b == 0x26) || (n0.b == 0x2D && n1.b == 0x2D)) {
                fail RegexParseError(kind: RegexErrorKind.InvalidClassSetOperand, pos: self.cur.Pos())
            }
            _ = try self.ParseClassSetOperandV(mut items)
            continue
        }
        if op_kind == 0 {
            op_kind = 1
        } else if op_kind != 1 {
            fail RegexParseError(kind: RegexErrorKind.MixedClassOperators, pos: self.cur.Pos())
        }
        rhs := try self.ParseClassSetOperandV(mut items)
        if rhs {
            may_contain_strings = true
        }
    }
    if negated && may_contain_strings {
        fail RegexParseError(kind: RegexErrorKind.NegatedStringProp, pos: open_pos)
    }
    op_flag: u8 = if op_kind == 2 { ClassIntersection } else if op_kind == 3 { ClassSubtraction } else { ClassUnion }
    item := try self.FlushClass(items.Items(), neg_flag | op_flag)
    return (strings: if negated { false } else { may_contain_strings }, item: item)
}

// Parses one atom inside a non-`v` character class `[...]`, returning `(is_char, ch)`.
RegexParser.ParseClassAtomLegacyOrU(mut self): ParseError!(is_char: bool, ch: u32) {
    pos := self.cur.Pos()
    item := self.cur.Next()
    if !item.ok {
        fail RegexParseError(kind: RegexErrorKind.UnterminatedClass, pos: pos)
    }
    if item.unit != 0x5C {
        // Not '\'
        return (is_char: true, ch: item.unit)
    }
    epk := self.cur.Peek()
    if !epk.ok {
        fail RegexParseError(kind: RegexErrorKind.TrailingBackslash, pos: pos)
    }
    ec := epk.unit
    if ec == NamedReferenceLetter && self.NamedReferences() {
        fail RegexParseError(kind: RegexErrorKind.InvalidEscape, pos: pos)
    }
    if ec == 0x62 {
        // \b -> BS (U+0008)
        _ = self.cur.Next()
        return (is_char: true, ch: 0x08)
    }
    if ec == 0x2D {
        // \-
        _ = self.cur.Next()
        return (is_char: true, ch: 0x2D)
    }
    if ec == 0x74 {
        _ = self.cur.Next()
        return (is_char: true, ch: 0x09)
    }
    if ec == 0x6E {
        _ = self.cur.Next()
        return (is_char: true, ch: 0x0A)
    }
    if ec == 0x76 {
        _ = self.cur.Next()
        return (is_char: true, ch: 0x0B)
    }
    if ec == 0x66 {
        _ = self.cur.Next()
        return (is_char: true, ch: 0x0C)
    }
    if ec == 0x72 {
        _ = self.cur.Next()
        return (is_char: true, ch: 0x0D)
    }
    if ec == 0x64 || ec == 0x44 || ec == 0x73 || ec == 0x53 || ec == 0x77 || ec == 0x57 {
        _ = self.cur.Next()
        self.atom = EscapeItem(ec)
        return (is_char: false, ch: 0)
    }
    if self.flags.unicode {
        if ec == 0x70 || ec == 0x50 {
            _ = self.cur.Next()
            prop := try self.ParseUnicodeProperty(ec == 0x50, pos)
            self.atom = PropItem(prop, ec == 0x50)
            return (is_char: false, ch: 0)
        }
        if ec == 0x30 {
            _ = self.cur.Next()
            nxt := self.cur.PeekByte()
            if nxt.ok && nxt.b >= 0x30 && nxt.b <= 0x39 {
                fail RegexParseError(kind: RegexErrorKind.InvalidEscape, pos: pos)
            }
            return (is_char: true, ch: 0)
        }
        if ec == 0x63 {
            _ = self.cur.Next()
            cpk := self.cur.Peek()
            if !cpk.ok || !IsAsciiLetter(cpk.unit) {
                fail RegexParseError(kind: RegexErrorKind.InvalidEscape, pos: pos)
            }
            _ = self.cur.Next()
            return (is_char: true, ch: cpk.unit % 32)
        }
        if ec == 0x78 {
            _ = self.cur.Next()
            hv := self.TryHex2() else {
                fail RegexParseError(kind: RegexErrorKind.InvalidEscape, pos: pos)
            }
            return (is_char: true, ch: hv)
        }
        if ec == 0x75 {
            _ = self.cur.Next()
            uv := try self.ParseUnicodeEscape(true, true, pos)
            if v := uv {
                return (is_char: true, ch: v)
            }
            fail RegexParseError(kind: RegexErrorKind.InvalidEscape, pos: pos)
        }
        if IsSyntaxChar(ec) || ec == 0x2F {
            _ = self.cur.Next()
            return (is_char: true, ch: ec)
        }
        fail RegexParseError(kind: RegexErrorKind.InvalidEscape, pos: pos)
    }
    // Annex B class escape.
    if ec >= 0x30 && ec <= 0x37 {
        // LegacyOctalEscapeSequence in character class
        _ = self.cur.Next()
        var val := ec - 0x30
        d1 := self.cur.PeekByte()
        if d1.ok && d1.b >= 0x30 && d1.b <= 0x37 {
            _ = self.cur.Next()
            val = val * 8 + u32(d1.b - 0x30)
            if val <= 31 {
                d2 := self.cur.PeekByte()
                if d2.ok && d2.b >= 0x30 && d2.b <= 0x37 {
                    _ = self.cur.Next()
                    val = val * 8 + u32(d2.b - 0x30)
                }
            }
        }
        return (is_char: true, ch: val)
    }
    if ec == 0x63 {
        // Annex B ClassControlLetter: 0-9, A-Z, a-z, _ ; else literal '\' followed by 'c'
        saved_c := self.cur.Save()
        _ = self.cur.Next()
        cpk := self.cur.Peek()
        if cpk.ok && (IsAsciiLetter(cpk.unit) || IsAsciiDigit(cpk.unit) || cpk.unit == 0x5F) {
            _ = self.cur.Next()
            return (is_char: true, ch: cpk.unit % 32)
        }
        self.cur.Restore(saved_c)
        return (is_char: true, ch: 0x5C)
    }
    if ec == 0x78 {
        _ = self.cur.Next()
        if hv := self.TryHex2() {
            return (is_char: true, ch: hv)
        }
        return (is_char: true, ch: 0x78)
    }
    if ec == 0x75 {
        _ = self.cur.Next()
        uv := try self.ParseUnicodeEscape(false, false, pos)
        if v := uv {
            return (is_char: true, ch: v)
        }
        return (is_char: true, ch: 0x75)
    }
    _ = self.cur.Next()
    return (is_char: true, ch: ec)
}

// Parses `[...]` in Annex B or `u` mode (`[` already consumed), recording its members (classes.mk).
RegexParser.ParseClassLegacyOrU(mut self, open_pos: u32): ParseError!ClassItem {
    var items := List[ClassItem].New(self.a)
    var flags: u8 = 0
    pk0 := self.cur.PeekByte()
    if pk0.ok && pk0.b == 0x5E {
        _ = self.cur.Next()
        flags = ClassNegated
    }
    for {
        pk := self.cur.Peek()
        if !pk.ok {
            fail RegexParseError(kind: RegexErrorKind.UnterminatedClass, pos: open_pos)
        }
        if pk.unit == 0x5D {
            // ']'
            _ = self.cur.Next()
            return try self.FlushClass(items.Items(), flags)
        }
        lhs := try self.ParseClassAtomLegacyOrU()
        lhs_item := self.AtomItem(lhs.is_char, lhs.ch)
        dash_pk := self.cur.Peek()
        if dash_pk.ok && dash_pk.unit == 0x2D {
            // '-'
            dash_pos := self.cur.Pos()
            saved := self.cur.Save()
            _ = self.cur.Next()
            rhs_pk := self.cur.Peek()
            if !rhs_pk.ok {
                fail RegexParseError(kind: RegexErrorKind.UnterminatedClass, pos: open_pos)
            }
            if rhs_pk.unit == 0x5D {
                // Trailing '-' before ']' is a literal dash.
                try items.Push(lhs_item)
                try items.Push(RangeItem(0x2D, 0x2D))
                continue
            }
            rhs := try self.ParseClassAtomLegacyOrU()
            if !lhs.is_char || !rhs.is_char {
                if self.flags.unicode {
                    fail RegexParseError(kind: RegexErrorKind.InvalidClassRange, pos: dash_pos)
                }
                // Annex B: '-' between a class escape and an atom is literal '-'; the atom after it is read again.
                self.cur.Restore(saved)
                _ = self.cur.Next()
                try items.Push(lhs_item)
                try items.Push(RangeItem(0x2D, 0x2D))
                continue
            }
            if lhs.ch > rhs.ch {
                fail RegexParseError(kind: RegexErrorKind.InvalidClassRange, pos: dash_pos)
            }
            try items.Push(RangeItem(lhs.ch, rhs.ch))
            continue
        }
        try items.Push(lhs_item)
    }
}

// Parses a character class `[...]` (`[` already consumed).
RegexParser.ParseCharacterClass(mut self, open_pos: u32): ParseError!u32 {
    var item := RangeItem(0, 0)
    if self.flags.unicode_sets {
        item = (try self.ParseClassBodyV(open_pos)).item
    } else {
        item = try self.ParseClassLegacyOrU(open_pos)
    }
    return try self.AddNode(RegNode(
        kind: RegNodeKind.CharClass,
        val: open_pos,
        aux_a: item.lo,
        aux_b: item.hi,
        flags: item.flags,
        prop_kind: 0,
    ))
}
