// Why: Parses RegExp atoms, atom escapes, backreferences, lookarounds, groups, modifier flags, quantifiers, and sequence alternatives.
// What: `RegexParser.TryBracedQuantifier`, `RegexParser.TryParseQuantifier`, `RegexParser.ParseModifierFlags`, `RegexParser.ParseAtomEscape`, `RegexParser.ParseGroup`, and `RegexParser.ParseAlternative`.
// How: Handles Annex B quantifier/backreference fallbacks vs strict `u`/`v` syntax errors and validates duplicate or forward-referenced named capture groups.

// Parses `RegExp` braced quantifier `{min}`, `{min,}`, or `{min,max}` if well-formed.
// Returns `(matched, valid_range, min, max, err)`. If not well-formed syntax, restores cursor and returns `matched = false`.
RegexParser.TryBracedQuantifier(mut self): (matched: bool, valid_range: bool, min: u32, max: u32, unbounded: bool, pos: u32) {
    saved := self.cur.Save()
    qpos := self.cur.Pos()
    lb := self.cur.PeekByte()
    if !lb.ok || lb.b != 0x7B {
        return (matched: false, valid_range: false, min: 0, max: 0, unbounded: false, pos: qpos)
    }
    _ = self.cur.Next()
    s1 := self.cur.byte_pos
    for {
        pk := self.cur.PeekByte()
        if !pk.ok || pk.b < 0x30 || pk.b > 0x39 {
            break
        }
        _ = self.cur.Next()
    }
    e1 := self.cur.byte_pos
    if e1 == s1 {
        self.cur.Restore(saved)
        return (matched: false, valid_range: false, min: 0, max: 0, unbounded: false, pos: qpos)
    }
    nxt := self.cur.PeekByte()
    if !nxt.ok {
        self.cur.Restore(saved)
        return (matched: false, valid_range: false, min: 0, max: 0, unbounded: false, pos: qpos)
    }
    min_val := SpanToClampedU32(self.cur.b, s1, e1)
    if nxt.b == 0x7D {
        // '{d+}'
        _ = self.cur.Next()
        return (matched: true, valid_range: true, min: min_val, max: min_val, unbounded: false, pos: qpos)
    }
    if nxt.b != 0x2C {
        // ','
        self.cur.Restore(saved)
        return (matched: false, valid_range: false, min: 0, max: 0, unbounded: false, pos: qpos)
    }
    _ = self.cur.Next()
    nxt2 := self.cur.PeekByte()
    if !nxt2.ok {
        self.cur.Restore(saved)
        return (matched: false, valid_range: false, min: 0, max: 0, unbounded: false, pos: qpos)
    }
    if nxt2.b == 0x7D {
        // '{d+,}'
        _ = self.cur.Next()
        return (matched: true, valid_range: true, min: min_val, max: 0, unbounded: true, pos: qpos)
    }
    s2 := self.cur.byte_pos
    for {
        pk := self.cur.PeekByte()
        if !pk.ok || pk.b < 0x30 || pk.b > 0x39 {
            break
        }
        _ = self.cur.Next()
    }
    e2 := self.cur.byte_pos
    if e2 == s2 {
        self.cur.Restore(saved)
        return (matched: false, valid_range: false, min: 0, max: 0, unbounded: false, pos: qpos)
    }
    end_b := self.cur.PeekByte()
    if !end_b.ok || end_b.b != 0x7D {
        self.cur.Restore(saved)
        return (matched: false, valid_range: false, min: 0, max: 0, unbounded: false, pos: qpos)
    }
    _ = self.cur.Next()
    if CompareDecimalSpans(self.cur.b, s1, e1, s2, e2) > 0 {
        return (matched: true, valid_range: false, min: min_val, max: 0, unbounded: false, pos: qpos)
    }
    max_val := SpanToClampedU32(self.cur.b, s2, e2)
    return (matched: true, valid_range: true, min: min_val, max: max_val, unbounded: false, pos: qpos)
}

// Consumes optional lazy `?` after a quantifier, returning true iff greedy.
RegexParser.ConsumeGreedy(mut self): bool {
    pk := self.cur.PeekByte()
    if pk.ok && pk.b == 0x3F {
        // '?'
        _ = self.cur.Next()
        return false
    }
    return true
}

// Tries to parse a Quantifier at the current cursor.
RegexParser.TryParseQuantifier(mut self): ParseError!(found: bool, min: u32, max: u32, unbounded: bool, greedy: bool, pos: u32) {
    pk := self.cur.PeekByte()
    if !pk.ok {
        return (found: false, min: 0, max: 0, unbounded: false, greedy: true, pos: self.cur.Pos())
    }
    qpos := self.cur.Pos()
    if pk.b == 0x2A {
        // '*'
        _ = self.cur.Next()
        return (found: true, min: 0, max: 0, unbounded: true, greedy: self.ConsumeGreedy(), pos: qpos)
    }
    if pk.b == 0x2B {
        // '+'
        _ = self.cur.Next()
        return (found: true, min: 1, max: 0, unbounded: true, greedy: self.ConsumeGreedy(), pos: qpos)
    }
    if pk.b == 0x3F {
        // '?'
        _ = self.cur.Next()
        return (found: true, min: 0, max: 1, unbounded: false, greedy: self.ConsumeGreedy(), pos: qpos)
    }
    if pk.b == 0x7B {
        // '{'
        bq := self.TryBracedQuantifier()
        if !bq.matched {
            if self.flags.IsUnicode() {
                fail RegexParseError(kind: RegexErrorKind.LoneQuantifierBracket, pos: qpos)
            }
            return (found: false, min: 0, max: 0, unbounded: false, greedy: true, pos: qpos)
        }
        if !bq.valid_range {
            fail RegexParseError(kind: RegexErrorKind.InvalidQuantifierRange, pos: bq.pos)
        }
        return (found: true, min: bq.min, max: bq.max, unbounded: bq.unbounded, greedy: self.ConsumeGreedy(), pos: qpos)
    }
    return (found: false, min: 0, max: 0, unbounded: false, greedy: true, pos: qpos)
}

// Parses `(?ims-ims:...)` modifier flags (`(?` already consumed, `:` not yet consumed).
RegexParser.ParseModifierFlags(mut self, mod_pos: u32): ParseError!(add: u8, sub: u8) {
    var add: u8 = 0
    var sub: u8 = 0
    var seen_dash := false
    for {
        pk := self.cur.PeekByte()
        if !pk.ok {
            fail RegexParseError(kind: RegexErrorKind.UnterminatedGroup, pos: mod_pos)
        }
        if pk.b == 0x3A {
            // ':'
            _ = self.cur.Next()
            if add == 0 && sub == 0 {
                fail RegexParseError(kind: RegexErrorKind.InvalidModifierFlags, pos: mod_pos)
            }
            return (add: add, sub: sub)
        }
        if pk.b == 0x2D {
            // '-'
            if seen_dash {
                fail RegexParseError(kind: RegexErrorKind.InvalidModifierFlags, pos: self.cur.Pos())
            }
            seen_dash = true
            _ = self.cur.Next()
            continue
        }
        var bit: u8 = 0
        if pk.b == 0x69 {
            bit = 1
        } else if pk.b == 0x6D {
            bit = 2
        } else if pk.b == 0x73 {
            bit = 4
        } else {
            fail RegexParseError(kind: RegexErrorKind.InvalidModifierFlags, pos: self.cur.Pos())
        }
        _ = self.cur.Next()
        if !seen_dash {
            if (add & bit) != 0 {
                fail RegexParseError(kind: RegexErrorKind.InvalidModifierFlags, pos: mod_pos)
            }
            add = add | bit
        } else {
            if (sub & bit) != 0 || (add & bit) != 0 {
                fail RegexParseError(kind: RegexErrorKind.InvalidModifierFlags, pos: mod_pos)
            }
            sub = sub | bit
        }
    }
}

// Parses `\...` atom escape (`\` already consumed) and returns `(node_idx, is_assertion)`.
RegexParser.ParseAtomEscape(mut self, esc_pos: u32): ParseError!(node: u32, is_assertion: bool) {
    pk := self.cur.Peek()
    if !pk.ok {
        fail RegexParseError(kind: RegexErrorKind.TrailingBackslash, pos: esc_pos)
    }
    ec := pk.unit
    if ec == 0x62 || ec == 0x42 {
        // \b / \B
        _ = self.cur.Next()
        k := if ec == 0x62 { RegNodeKind.WordBoundary } else { RegNodeKind.NonWordBoundary }
        n := try self.AddNode(RegNode(kind: k, val: 0, aux_a: 0, aux_b: 0, flags: 0, prop_kind: 0))
        return (node: n, is_assertion: true)
    }
    if ec == 0x64 || ec == 0x44 || ec == 0x73 || ec == 0x53 || ec == 0x77 || ec == 0x57 {
        _ = self.cur.Next()
        var ck: u32 = 0
        if ec == 0x44 {
            ck = 1
        } else if ec == 0x73 {
            ck = 2
        } else if ec == 0x53 {
            ck = 3
        } else if ec == 0x77 {
            ck = 4
        } else if ec == 0x57 {
            ck = 5
        }
        n := try self.AddNode(RegNode(kind: RegNodeKind.BuiltinClass, val: ck, aux_a: 0, aux_b: 0, flags: 0, prop_kind: 0))
        return (node: n, is_assertion: false)
    }
    if ec == 0x74 || ec == 0x6E || ec == 0x76 || ec == 0x66 || ec == 0x72 {
        _ = self.cur.Next()
        var ch: u32 = 0x09
        if ec == 0x6E {
            ch = 0x0A
        } else if ec == 0x76 {
            ch = 0x0B
        } else if ec == 0x66 {
            ch = 0x0C
        } else if ec == 0x72 {
            ch = 0x0D
        }
        n := try self.AddNode(RegNode(kind: RegNodeKind.Literal, val: ch, aux_a: 0, aux_b: 0, flags: 0, prop_kind: 0))
        return (node: n, is_assertion: false)
    }
    if ec >= 0x30 && ec <= 0x39 {
        if ec == 0x30 {
            _ = self.cur.Next()
            nxt := self.cur.PeekByte()
            if nxt.ok && nxt.b >= 0x30 && nxt.b <= 0x39 {
                if self.flags.IsUnicode() {
                    fail RegexParseError(kind: RegexErrorKind.InvalidEscape, pos: esc_pos)
                }
                // Annex B legacy octal \0...
                var val: u32 = 0
                d1 := self.cur.PeekByte()
                if d1.ok && d1.b >= 0x30 && d1.b <= 0x37 {
                    _ = self.cur.Next()
                    val = u32(d1.b - 0x30)
                    d2 := self.cur.PeekByte()
                    if d2.ok && d2.b >= 0x30 && d2.b <= 0x37 {
                        _ = self.cur.Next()
                        val = val * 8 + u32(d2.b - 0x30)
                    }
                }
                n := try self.AddNode(RegNode(kind: RegNodeKind.Literal, val: val, aux_a: 0, aux_b: 0, flags: 0, prop_kind: 0))
                return (node: n, is_assertion: false)
            }
            n := try self.AddNode(RegNode(kind: RegNodeKind.Literal, val: 0, aux_a: 0, aux_b: 0, flags: 0, prop_kind: 0))
            return (node: n, is_assertion: false)
        }
        // \1..
        var val: u64 = 0
        var ov := false
        for {
            dp := self.cur.PeekByte()
            if !dp.ok || dp.b < 0x30 || dp.b > 0x39 {
                break
            }
            _ = self.cur.Next()
            if val <= 0xFFFF_FFFF {
                val = val * 10 + u64(dp.b - 0x30)
            } else {
                ov = true
            }
        }
        if self.flags.IsUnicode() {
            try self.pending_num_refs.Push(PendingNumRef(pos: esc_pos, val: val, overflow: ov))
        }
        n := try self.AddNode(RegNode(kind: RegNodeKind.Backref, val: if ov { 0xFFFF_FFFF } else { Trunc[u32](val) }, aux_a: 0, aux_b: 0, flags: 0, prop_kind: 0))
        return (node: n, is_assertion: false)
    }
    if ec == 0x6B {
        // \k<name>
        _ = self.cur.Next()
        lt := self.cur.PeekByte()
        if !lt.ok || lt.b != 0x3C {
            // '<'
            if self.flags.IsUnicode() {
                fail RegexParseError(kind: RegexErrorKind.InvalidEscape, pos: esc_pos)
            }
            try self.bare_k_positions.Push(esc_pos)
            n := try self.AddNode(RegNode(kind: RegNodeKind.Literal, val: 0x6B, aux_a: 0, aux_b: 0, flags: 0, prop_kind: 0))
            return (node: n, is_assertion: false)
        }
        if self.flags.IsUnicode() {
            _ = self.cur.Next()
            gspan := try self.ParseGroupName(esc_pos)
            n := try self.AddNode(RegNode(kind: RegNodeKind.NamedBackref, val: 0, aux_a: 0, aux_b: 0, flags: 0, prop_kind: 0))
            try self.pending_named_refs.Push(PendingNamedRef(pos: esc_pos, span: gspan, node_idx: n))
            return (node: n, is_assertion: false)
        }
        // In Annex B, `\k<name>` is only a named backreference if the pattern contains at least one named capturing group.
        saved_k := self.cur.Save()
        _ = self.cur.Next()
        gspan := self.ParseGroupName(esc_pos) else {
            self.cur.Restore(saved_k)
            try self.bare_k_positions.Push(esc_pos)
            n := try self.AddNode(RegNode(kind: RegNodeKind.Literal, val: 0x6B, aux_a: 0, aux_b: 0, flags: 0, prop_kind: 0))
            return (node: n, is_assertion: false)
        }
        n := try self.AddNode(RegNode(kind: RegNodeKind.NamedBackref, val: 0, aux_a: 0, aux_b: 0, flags: 0, prop_kind: 0))
        try self.pending_named_refs.Push(PendingNamedRef(pos: esc_pos, span: gspan, node_idx: n))
        return (node: n, is_assertion: false)
    }
    if (ec == 0x70 || ec == 0x50) && self.flags.IsUnicode() {
        _ = self.cur.Next()
        neg := ec == 0x50
        prop := try self.ParseUnicodeProperty(neg, esc_pos)
        pk_ord: u8 = match prop.kind {
            .GeneralCategory { 0 }
            .Script { 1 }
            .ScriptExtensions { 2 }
            .Binary { 3 }
            .StringProp { 4 }
        }
        n := try self.AddNode(RegNode(
            kind: RegNodeKind.UnicodeProp,
            val: u32(prop.id),
            aux_a: 0,
            aux_b: 0,
            flags: if neg { 1 } else { 0 },
            prop_kind: pk_ord,
        ))
        return (node: n, is_assertion: false)
    }
    if ec == 0x63 {
        // \cX
        if self.flags.IsUnicode() {
            _ = self.cur.Next()
            cpk := self.cur.Peek()
            if !cpk.ok || !IsAsciiLetter(cpk.unit) {
                fail RegexParseError(kind: RegexErrorKind.InvalidEscape, pos: esc_pos)
            }
            _ = self.cur.Next()
            n := try self.AddNode(RegNode(kind: RegNodeKind.Literal, val: cpk.unit % 32, aux_a: 0, aux_b: 0, flags: 0, prop_kind: 0))
            return (node: n, is_assertion: false)
        }
        saved_c := self.cur.Save()
        _ = self.cur.Next()
        cpk := self.cur.Peek()
        if cpk.ok && IsAsciiLetter(cpk.unit) {
            _ = self.cur.Next()
            n := try self.AddNode(RegNode(kind: RegNodeKind.Literal, val: cpk.unit % 32, aux_a: 0, aux_b: 0, flags: 0, prop_kind: 0))
            return (node: n, is_assertion: false)
        }
        // Annex B fallback: literal '\\' followed by 'c'
        self.cur.Restore(saved_c)
        n := try self.AddNode(RegNode(kind: RegNodeKind.Literal, val: 0x5C, aux_a: 0, aux_b: 0, flags: 0, prop_kind: 0))
        return (node: n, is_assertion: false)
    }
    if ec == 0x78 {
        // \xHH
        _ = self.cur.Next()
        if hv := self.TryHex2() {
            n := try self.AddNode(RegNode(kind: RegNodeKind.Literal, val: hv, aux_a: 0, aux_b: 0, flags: 0, prop_kind: 0))
            return (node: n, is_assertion: false)
        }
        if self.flags.IsUnicode() {
            fail RegexParseError(kind: RegexErrorKind.InvalidEscape, pos: esc_pos)
        }
        n := try self.AddNode(RegNode(kind: RegNodeKind.Literal, val: 0x78, aux_a: 0, aux_b: 0, flags: 0, prop_kind: 0))
        return (node: n, is_assertion: false)
    }
    if ec == 0x75 {
        // \uHHHH or \u{H+}
        _ = self.cur.Next()
        is_u := self.flags.IsUnicode()
        uv := try self.ParseUnicodeEscape(is_u, is_u, esc_pos)
        if v := uv {
            n := try self.AddNode(RegNode(kind: RegNodeKind.Literal, val: v, aux_a: 0, aux_b: 0, flags: 0, prop_kind: 0))
            return (node: n, is_assertion: false)
        }
        if is_u {
            fail RegexParseError(kind: RegexErrorKind.InvalidEscape, pos: esc_pos)
        }
        n := try self.AddNode(RegNode(kind: RegNodeKind.Literal, val: 0x75, aux_a: 0, aux_b: 0, flags: 0, prop_kind: 0))
        return (node: n, is_assertion: false)
    }
    if self.flags.IsUnicode() {
        if IsSyntaxChar(ec) || ec == 0x2F {
            _ = self.cur.Next()
            n := try self.AddNode(RegNode(kind: RegNodeKind.Literal, val: ec, aux_a: 0, aux_b: 0, flags: 0, prop_kind: 0))
            return (node: n, is_assertion: false)
        }
        fail RegexParseError(kind: RegexErrorKind.InvalidEscape, pos: esc_pos)
    }
    // Annex B IdentityEscape (any SourceCharacter except 'c' which was handled above).
    _ = self.cur.Next()
    n := try self.AddNode(RegNode(kind: RegNodeKind.Literal, val: ec, aux_a: 0, aux_b: 0, flags: 0, prop_kind: 0))
    return (node: n, is_assertion: false)
}

// Parses a group `(...)` (`(` already consumed) and returns `(node_idx, is_assertion, is_lookahead)`.
RegexParser.ParseGroup(mut self, open_pos: u32): ParseError!(node: u32, is_assertion: bool, is_lookahead: bool) {
    pk := self.cur.PeekByte()
    if !pk.ok {
        fail RegexParseError(kind: RegexErrorKind.UnterminatedGroup, pos: open_pos)
    }
    if pk.b != 0x3F {
        // Unnamed capturing group '(' Disjunction ')'
        self.capture_count += 1
        cap_idx := self.capture_count
        body := try self.ParseDisjunction()
        end_pk := self.cur.PeekByte()
        if !end_pk.ok || end_pk.b != 0x29 {
            fail RegexParseError(kind: RegexErrorKind.UnterminatedGroup, pos: open_pos)
        }
        _ = self.cur.Next()
        n := try self.AddNode(RegNode(kind: RegNodeKind.CaptureGroup, val: cap_idx, aux_a: body, aux_b: 0, flags: 0, prop_kind: 0))
        return (node: n, is_assertion: false, is_lookahead: false)
    }
    _ = self.cur.Next()
    pk2 := self.cur.PeekByte()
    if !pk2.ok {
        fail RegexParseError(kind: RegexErrorKind.UnterminatedGroup, pos: open_pos)
    }
    if pk2.b == 0x3A {
        // '(?:' non-capturing group
        _ = self.cur.Next()
        body := try self.ParseDisjunction()
        end_pk := self.cur.PeekByte()
        if !end_pk.ok || end_pk.b != 0x29 {
            fail RegexParseError(kind: RegexErrorKind.UnterminatedGroup, pos: open_pos)
        }
        _ = self.cur.Next()
        n := try self.AddNode(RegNode(kind: RegNodeKind.NonCaptureGroup, val: body, aux_a: 0, aux_b: 0, flags: 0, prop_kind: 0))
        return (node: n, is_assertion: false, is_lookahead: false)
    }
    if pk2.b == 0x3D || pk2.b == 0x21 {
        // '(?=' or '(?!' lookahead
        is_pos := pk2.b == 0x3D
        _ = self.cur.Next()
        body := try self.ParseDisjunction()
        end_pk := self.cur.PeekByte()
        if !end_pk.ok || end_pk.b != 0x29 {
            fail RegexParseError(kind: RegexErrorKind.UnterminatedGroup, pos: open_pos)
        }
        _ = self.cur.Next()
        n := try self.AddNode(RegNode(
            kind: RegNodeKind.Lookaround,
            val: body,
            aux_a: 0,
            aux_b: 0,
            flags: if is_pos { 1 } else { 0 },
            prop_kind: 0,
        ))
        return (node: n, is_assertion: true, is_lookahead: true)
    }
    if pk2.b == 0x3C {
        // '(?<=' / '(?<!' lookbehind OR '(?<name>' named capturing group
        _ = self.cur.Next()
        pk3 := self.cur.PeekByte()
        if !pk3.ok {
            fail RegexParseError(kind: RegexErrorKind.UnterminatedGroup, pos: open_pos)
        }
        if pk3.b == 0x3D || pk3.b == 0x21 {
            is_pos := pk3.b == 0x3D
            _ = self.cur.Next()
            body := try self.ParseDisjunction()
            end_pk := self.cur.PeekByte()
            if !end_pk.ok || end_pk.b != 0x29 {
                fail RegexParseError(kind: RegexErrorKind.UnterminatedGroup, pos: open_pos)
            }
            _ = self.cur.Next()
            lb_flags: u8 = if is_pos { 3 } else { 2 }
            n := try self.AddNode(RegNode(
                kind: RegNodeKind.Lookaround,
                val: body,
                aux_a: 0,
                aux_b: 0,
                flags: lb_flags,
                prop_kind: 0,
            ))
            return (node: n, is_assertion: true, is_lookahead: false)
        }
        // Named capturing group (?<name>...)
        gspan := try self.ParseGroupName(open_pos)
        if self.NameInActive(gspan) {
            fail RegexParseError(kind: RegexErrorKind.DuplicateGroupName, pos: open_pos)
        }
        try self.AddActiveName(gspan)
        self.capture_count += 1
        cap_idx := self.capture_count
        try self.named_groups.Push(NamedGroupSpan(span: gspan, index: cap_idx))
        body := try self.ParseDisjunction()
        end_pk := self.cur.PeekByte()
        if !end_pk.ok || end_pk.b != 0x29 {
            fail RegexParseError(kind: RegexErrorKind.UnterminatedGroup, pos: open_pos)
        }
        _ = self.cur.Next()
        n := try self.AddNode(RegNode(kind: RegNodeKind.CaptureGroup, val: cap_idx, aux_a: body, aux_b: 1, flags: 0, prop_kind: 0))
        return (node: n, is_assertion: false, is_lookahead: false)
    }
    if pk2.b == 0x69 || pk2.b == 0x6D || pk2.b == 0x73 || pk2.b == 0x2D {
        // Modifier group (?ims-ims:...)
        mods := try self.ParseModifierFlags(open_pos)
        body := try self.ParseDisjunction()
        end_pk := self.cur.PeekByte()
        if !end_pk.ok || end_pk.b != 0x29 {
            fail RegexParseError(kind: RegexErrorKind.UnterminatedGroup, pos: open_pos)
        }
        _ = self.cur.Next()
        n := try self.AddNode(RegNode(
            kind: RegNodeKind.NonCaptureGroup,
            val: body,
            aux_a: u32(mods.add),
            aux_b: u32(mods.sub),
            flags: 1,
            prop_kind: 0,
        ))
        return (node: n, is_assertion: false, is_lookahead: false)
    }
    fail RegexParseError(kind: RegexErrorKind.InvalidModifierFlags, pos: open_pos)
}

QuantFlags(unbounded: bool, greedy: bool): u8 {
    var f: u8 = 0
    if unbounded {
        f = f | 1
    }
    if greedy {
        f = f | 2
    }
    return f
}

// Parses one `Alternative` up to `|`, `)`, or EOF.
RegexParser.ParseAlternative(mut self): ParseError!u32 {
    var terms := List[u32].New(self.a)
    for {
        pk := self.cur.Peek()
        if !pk.ok || pk.unit == 0x7C || pk.unit == 0x29 {
            // EOF, '|', or ')'
            break
        }
        tpos := self.cur.Pos()
        ch := pk.unit
        if ch == 0x2A || ch == 0x2B || ch == 0x3F {
            // '*', '+', '?' without atom
            fail RegexParseError(kind: RegexErrorKind.QuantifierWithoutAtom, pos: tpos)
        }
        if ch == 0x7D {
            // '}'
            if self.flags.IsUnicode() {
                fail RegexParseError(kind: RegexErrorKind.LoneQuantifierBracket, pos: tpos)
            }
            _ = self.cur.Next()
            n := try self.AddNode(RegNode(kind: RegNodeKind.Literal, val: ch, aux_a: 0, aux_b: 0, flags: 0, prop_kind: 0))
            q := try self.TryParseQuantifier()
            if q.found {
                qn := try self.AddNode(RegNode(kind: RegNodeKind.Quantifier, val: n, aux_a: q.min, aux_b: q.max, flags: QuantFlags(q.unbounded, q.greedy), prop_kind: 0))
                try terms.Push(qn)
            } else {
                try terms.Push(n)
            }
            continue
        }
        if ch == 0x5D {
            // ']'
            if self.flags.IsUnicode() {
                fail RegexParseError(kind: RegexErrorKind.LoneCloseBracket, pos: tpos)
            }
            _ = self.cur.Next()
            n := try self.AddNode(RegNode(kind: RegNodeKind.Literal, val: ch, aux_a: 0, aux_b: 0, flags: 0, prop_kind: 0))
            q := try self.TryParseQuantifier()
            if q.found {
                qn := try self.AddNode(RegNode(kind: RegNodeKind.Quantifier, val: n, aux_a: q.min, aux_b: q.max, flags: QuantFlags(q.unbounded, q.greedy), prop_kind: 0))
                try terms.Push(qn)
            } else {
                try terms.Push(n)
            }
            continue
        }
        if ch == 0x7B {
            // '{' in Term position: check braced quantifier / InvalidBracedQuantifier.
            bq := self.TryBracedQuantifier()
            if bq.matched {
                if !bq.valid_range {
                    fail RegexParseError(kind: RegexErrorKind.InvalidQuantifierRange, pos: bq.pos)
                }
                fail RegexParseError(kind: RegexErrorKind.QuantifierWithoutAtom, pos: bq.pos)
            }
            if self.flags.IsUnicode() {
                fail RegexParseError(kind: RegexErrorKind.LoneQuantifierBracket, pos: tpos)
            }
            _ = self.cur.Next()
            n := try self.AddNode(RegNode(kind: RegNodeKind.Literal, val: ch, aux_a: 0, aux_b: 0, flags: 0, prop_kind: 0))
            q := try self.TryParseQuantifier()
            if q.found {
                qn := try self.AddNode(RegNode(kind: RegNodeKind.Quantifier, val: n, aux_a: q.min, aux_b: q.max, flags: QuantFlags(q.unbounded, q.greedy), prop_kind: 0))
                try terms.Push(qn)
            } else {
                try terms.Push(n)
            }
            continue
        }
        var node_idx: u32 = 0
        var is_assertion := false
        var is_lookahead := false
        if ch == 0x5E || ch == 0x24 {
            // '^' or '$'
            _ = self.cur.Next()
            node_idx = try self.AddNode(RegNode(
                kind: if ch == 0x5E { RegNodeKind.AnchorStart } else { RegNodeKind.AnchorEnd },
                val: 0, aux_a: 0, aux_b: 0, flags: 0, prop_kind: 0,
            ))
            is_assertion = true
        } else if ch == 0x2E {
            // '.'
            _ = self.cur.Next()
            node_idx = try self.AddNode(RegNode(kind: RegNodeKind.Dot, val: 0, aux_a: 0, aux_b: 0, flags: 0, prop_kind: 0))
        } else if ch == 0x5C {
            // '\'
            _ = self.cur.Next()
            esc := try self.ParseAtomEscape(tpos)
            node_idx = esc.node
            is_assertion = esc.is_assertion
        } else if ch == 0x5B {
            // '['
            _ = self.cur.Next()
            node_idx = try self.ParseCharacterClass(tpos)
        } else if ch == 0x28 {
            // '('
            _ = self.cur.Next()
            grp := try self.ParseGroup(tpos)
            node_idx = grp.node
            is_assertion = grp.is_assertion
            is_lookahead = grp.is_lookahead
        } else {
            _ = self.cur.Next()
            node_idx = try self.AddNode(RegNode(kind: RegNodeKind.Literal, val: ch, aux_a: 0, aux_b: 0, flags: 0, prop_kind: 0))
        }
        q := try self.TryParseQuantifier()
        if q.found {
            if is_assertion {
                if self.flags.IsUnicode() || !is_lookahead {
                    fail RegexParseError(kind: RegexErrorKind.UnquantifiableAssertion, pos: q.pos)
                }
            }
            qn := try self.AddNode(RegNode(
                kind: RegNodeKind.Quantifier,
                val: node_idx,
                aux_a: q.min,
                aux_b: q.max,
                flags: QuantFlags(q.unbounded, q.greedy),
                prop_kind: 0,
            ))
            try terms.Push(qn)
            // Immediately check for a nested/double quantifier (e.g. `a**`, `a+?+`, `a{1}{2}`).
            q2 := self.cur.PeekByte()
            if q2.ok {
                if q2.b == 0x2A || q2.b == 0x2B || q2.b == 0x3F {
                    fail RegexParseError(kind: RegexErrorKind.NestedQuantifier, pos: self.cur.Pos())
                }
                if q2.b == 0x7B {
                    bq2 := self.TryBracedQuantifier()
                    if bq2.matched {
                        fail RegexParseError(kind: RegexErrorKind.NestedQuantifier, pos: bq2.pos)
                    }
                }
            }
        } else {
            try terms.Push(node_idx)
        }
    }
    if terms.Len() == 0 {
        return try self.AddNode(RegNode(kind: RegNodeKind.Empty, val: 0, aux_a: 0, aux_b: 0, flags: 0, prop_kind: 0))
    }
    if terms.Len() == 1 {
        return terms.Items()[0]
    }
    cstart := Trunc[u32](self.children.Len())
    for idx in terms.Items() {
        try self.children.Push(idx)
    }
    return try self.AddNode(RegNode(
        kind: RegNodeKind.Sequence,
        val: 0,
        aux_a: cstart,
        aux_b: Trunc[u32](terms.Len()),
        flags: 0,
        prop_kind: 0,
    ))
}
