// Why: Implements the RegExp pattern cursor, WTF-8 decoding, Unicode/hex/property escape parsing, disjunction parsing, and top-level parse entry points.
// What: `PatternCursor`, `RegexParser`, `ParseBytesWithFlags`, and `ParseWithFlags`.
// How: Switches between Unicode code-point iteration (`u`/`v` modes) and Annex B UTF-16 code-unit iteration, enforces `MaxRegexDepth`, and builds a flat `RegNode` arena.

import oct_base.unicode

const MaxRegexDepth: int = 1024

// Cursor over WTF-8 pattern bytes, yielding Unicode code points in u/v mode
// or UTF-16 code units in Annex B mode.
struct PatternCursor {
    b: []u8
    unicode_mode: bool
    byte_pos: int
    pending_trail: u32
    pending_pos: int
}

PatternCursor.NewBytes(b: []u8, unicode_mode: bool): PatternCursor {
    return PatternCursor(
        b: b,
        unicode_mode: unicode_mode,
        byte_pos: 0,
        pending_trail: 0,
        pending_pos: 0,
    )
}

PatternCursor.New(pattern: str, unicode_mode: bool): PatternCursor {
    return PatternCursor.NewBytes(pattern.AsBytes(), unicode_mode)
}

PatternCursor.Pos(&self): u32 {
    if self.pending_trail != 0 {
        return Trunc[u32](self.pending_pos)
    }
    return Trunc[u32](self.byte_pos)
}

PatternCursor.AtEnd(&self): bool {
    return self.pending_trail == 0 && self.byte_pos >= self.b.Len()
}

// Decodes one WTF-8 scalar at b[i] without panicking (G1).
DecodeWtf8Scalar(b: []u8, i: int): (cp: u32, n: int) {
    len := b.Len()
    if i >= len {
        return (cp: 0, n: 0)
    }
    c0 := u32(b[i])
    if c0 < 0x80 {
        return (cp: c0, n: 1)
    }
    if c0 >= 0xC2 && c0 <= 0xDF && i + 1 < len {
        c1 := u32(b[i + 1])
        if (c1 & 0xC0) == 0x80 {
            return (cp: ((c0 & 0x1F) << 6) | (c1 & 0x3F), n: 2)
        }
    }
    if c0 >= 0xE0 && c0 <= 0xEF && i + 2 < len {
        c1 := u32(b[i + 1])
        c2 := u32(b[i + 2])
        if (c1 & 0xC0) == 0x80 && (c2 & 0xC0) == 0x80 {
            cp := ((c0 & 0x0F) << 12) | ((c1 & 0x3F) << 6) | (c2 & 0x3F)
            if cp >= 0x800 {
                return (cp: cp, n: 3)
            }
        }
    }
    if c0 >= 0xF0 && c0 <= 0xF4 && i + 3 < len {
        c1 := u32(b[i + 1])
        c2 := u32(b[i + 2])
        c3 := u32(b[i + 3])
        if (c1 & 0xC0) == 0x80 && (c2 & 0xC0) == 0x80 && (c3 & 0xC0) == 0x80 {
            cp := ((c0 & 0x07) << 18) | ((c1 & 0x3F) << 12) | ((c2 & 0x3F) << 6) | (c3 & 0x3F)
            if cp >= 0x10000 && cp <= 0x10FFFF {
                return (cp: cp, n: 4)
            }
        }
    }
    return (cp: c0, n: 1)
}

PatternCursor.Peek(&self): (unit: u32, ok: bool) {
    if self.pending_trail != 0 {
        return (unit: self.pending_trail, ok: true)
    }
    if self.byte_pos >= self.b.Len() {
        return (unit: 0, ok: false)
    }
    dec := DecodeWtf8Scalar(self.b, self.byte_pos)
    if !self.unicode_mode && dec.cp >= 0x10000 {
        lead := 0xD800 + ((dec.cp - 0x10000) >> 10)
        return (unit: lead, ok: true)
    }
    return (unit: dec.cp, ok: true)
}

PatternCursor.Next(mut self): (unit: u32, ok: bool) {
    if self.pending_trail != 0 {
        t := self.pending_trail
        self.pending_trail = 0
        return (unit: t, ok: true)
    }
    if self.byte_pos >= self.b.Len() {
        return (unit: 0, ok: false)
    }
    dec := DecodeWtf8Scalar(self.b, self.byte_pos)
    if !self.unicode_mode && dec.cp >= 0x10000 {
        lead := 0xD800 + ((dec.cp - 0x10000) >> 10)
        trail := 0xDC00 + ((dec.cp - 0x10000) & 0x3FF)
        self.pending_pos = self.byte_pos
        self.byte_pos += dec.n
        self.pending_trail = trail
        return (unit: lead, ok: true)
    }
    self.byte_pos += dec.n
    return (unit: dec.cp, ok: true)
}

// Peeks the ASCII byte at current byte_pos (only valid when not in middle of a split astral char).
PatternCursor.PeekByte(&self): (b: u8, ok: bool) {
    if self.pending_trail != 0 || self.byte_pos >= self.b.Len() {
        return (b: 0, ok: false)
    }
    return (b: self.b[self.byte_pos], ok: true)
}

PatternCursor.PeekByteAt(&self, delta: int): (b: u8, ok: bool) {
    if self.pending_trail != 0 || self.byte_pos + delta >= self.b.Len() {
        return (b: 0, ok: false)
    }
    return (b: self.b[self.byte_pos + delta], ok: true)
}

PatternCursor.Save(&self): PatternCursor {
    return *self
}

PatternCursor.Restore(mut self, saved: PatternCursor) {
    self.byte_pos = saved.byte_pos
    self.pending_trail = saved.pending_trail
    self.pending_pos = saved.pending_pos
}

struct NameSpan {
    off: u32
    len: u32
}

struct PendingNumRef {
    pos: u32
    val: u64
    overflow: bool
}

struct PendingNamedRef {
    pos: u32
    span: NameSpan
    node_idx: u32
}

struct NamedGroupSpan {
    span: NameSpan
    index: u32
}

struct RegexParser {
    a: &Arena
    cur: PatternCursor
    flags: RegexFlags
    depth: int
    capture_count: u32
    name_bytes: mut List[u8]
    named_groups: mut List[NamedGroupSpan]
    // Active group names in the current disjunction branch (ECMA-262 22.2.1 duplicate name check).
    active_names: mut List[NameSpan]
    pending_num_refs: mut List[PendingNumRef]
    pending_named_refs: mut List[PendingNamedRef]
    bare_k_positions: mut List[u32]
    nodes: mut List[RegNode]
    children: mut List[u32]
    // Character class members (classes.mk).
    class_items: mut List[ClassItem]
    class_strings: mut List[u32]
    // The escape or property the last ClassAtom read, when it was not a unit.
    atom: ClassItem
}

IsHexDigitByte(c: u8): bool {
    return (c >= 0x30 && c <= 0x39) || (c >= 0x41 && c <= 0x46) || (c >= 0x61 && c <= 0x66)
}

HexDigitVal(c: u8): u32 {
    if c >= 0x30 && c <= 0x39 {
        return u32(c - 0x30)
    }
    if c >= 0x41 && c <= 0x46 {
        return u32(c - 0x41 + 10)
    }
    return u32(c - 0x61 + 10)
}

IsAsciiLetter(c: u32): bool {
    return (c >= 0x41 && c <= 0x5A) || (c >= 0x61 && c <= 0x7A)
}

IsAsciiDigit(c: u32): bool {
    return c >= 0x30 && c <= 0x39
}

IsSyntaxChar(c: u32): bool {
    return c == 0x5E || c == 0x24 || c == 0x5C || c == 0x2E || c == 0x2A ||
        c == 0x2B || c == 0x3F || c == 0x28 || c == 0x29 || c == 0x5B ||
        c == 0x5D || c == 0x7B || c == 0x7D || c == 0x7C
}

IsClassSetSyntaxChar(c: u32): bool {
    return c == 0x28 || c == 0x29 || c == 0x5B || c == 0x5D || c == 0x7B ||
        c == 0x7D || c == 0x2F || c == 0x2D || c == 0x5C || c == 0x7C
}

IsClassSetReservedDoubleChar(c: u32): bool {
    return c == 0x26 || c == 0x21 || c == 0x23 || c == 0x24 || c == 0x25 ||
        c == 0x2A || c == 0x2B || c == 0x2C || c == 0x2E || c == 0x3A ||
        c == 0x3B || c == 0x3C || c == 0x3D || c == 0x3E || c == 0x3F ||
        c == 0x40 || c == 0x5E || c == 0x60 || c == 0x7E
}

IsClassEscapeExtraV(c: u32): bool {
    return IsClassSetSyntaxChar(c) || IsClassSetReservedDoubleChar(c) || c == 0x5F
}

RegexParser.PushUtf8Cp(mut self, cp: u32): OutOfMemory!void {
    if cp < 0x80 {
        try self.name_bytes.Push(Trunc[u8](cp))
    } else if cp < 0x800 {
        try self.name_bytes.Push(Trunc[u8](0xC0 | (cp >> 6)))
        try self.name_bytes.Push(Trunc[u8](0x80 | (cp & 0x3F)))
    } else if cp < 0x10000 {
        try self.name_bytes.Push(Trunc[u8](0xE0 | (cp >> 12)))
        try self.name_bytes.Push(Trunc[u8](0x80 | ((cp >> 6) & 0x3F)))
        try self.name_bytes.Push(Trunc[u8](0x80 | (cp & 0x3F)))
    } else {
        try self.name_bytes.Push(Trunc[u8](0xF0 | (cp >> 18)))
        try self.name_bytes.Push(Trunc[u8](0x80 | ((cp >> 12) & 0x3F)))
        try self.name_bytes.Push(Trunc[u8](0x80 | ((cp >> 6) & 0x3F)))
        try self.name_bytes.Push(Trunc[u8](0x80 | (cp & 0x3F)))
    }
}

// Appends code point `cp` to `self.name_bytes` as WTF-8, merging adjacent surrogate pairs into 4-byte UTF-8.
RegexParser.PushWtf8Cp(mut self, prev_lead: mut u32, cp: u32): OutOfMemory!void {
    if *prev_lead != 0 {
        if cp >= 0xDC00 && cp <= 0xDFFF {
            combined := 0x10000 + ((*prev_lead - 0xD800) << 10) + (cp - 0xDC00)
            *prev_lead = 0
            try self.PushUtf8Cp(combined)
            return
        }
        old := *prev_lead
        *prev_lead = 0
        try self.PushUtf8Cp(old)
    }
    if cp >= 0xD800 && cp <= 0xDBFF {
        *prev_lead = cp
        return
    }
    try self.PushUtf8Cp(cp)
}

RegexParser.FlushWtf8Cp(mut self, prev_lead: mut u32): OutOfMemory!void {
    if *prev_lead != 0 {
        old := *prev_lead
        *prev_lead = 0
        try self.PushUtf8Cp(old)
    }
}

CompareDecimalSpans(b: []u8, s1: int, e1: int, s2: int, e2: int): int {
    var a1 := s1
    for a1 < e1 && b[a1] == 0x30 {
        a1 += 1
    }
    var a2 := s2
    for a2 < e2 && b[a2] == 0x30 {
        a2 += 1
    }
    l1 := e1 - a1
    l2 := e2 - a2
    if l1 < l2 {
        return -1
    }
    if l1 > l2 {
        return 1
    }
    for k in 0..l1 {
        if b[a1 + k] < b[a2 + k] {
            return -1
        }
        if b[a1 + k] > b[a2 + k] {
            return 1
        }
    }
    return 0
}

SpanToClampedU32(b: []u8, s: int, e: int): u32 {
    var v: u64 = 0
    for i in s..e {
        v = v * 10 + u64(b[i] - 0x30)
        if v >= 0xFFFF_FFFF {
            return 0xFFFF_FFFF
        }
    }
    return Trunc[u32](v)
}

RegexParser.AddNode(mut self, node: RegNode): OutOfMemory!u32 {
    idx := Trunc[u32](self.nodes.Len())
    try self.nodes.Push(node)
    return idx
}

RegexParser.SpanEqual(&self, a_span: NameSpan, b_span: NameSpan): bool {
    if a_span.len != b_span.len {
        return false
    }
    bs := self.name_bytes.Items()
    ao := int(a_span.off)
    bo := int(b_span.off)
    n := int(a_span.len)
    for i in 0..n {
        if bs[ao + i] != bs[bo + i] {
            return false
        }
    }
    return true
}

RegexParser.NameInActive(&self, span: NameSpan): bool {
    for item in self.active_names.Items() {
        if self.SpanEqual(item, span) {
            return true
        }
    }
    return false
}

RegexParser.AddActiveName(mut self, span: NameSpan): OutOfMemory!void {
    if !self.NameInActive(span) {
        try self.active_names.Push(span)
    }
}

RegexParser.HasNamedGroup(&self, span: NameSpan): ?u32 {
    for g in self.named_groups.Items() {
        if self.SpanEqual(g.span, span) {
            return some(g.index)
        }
    }
    return none
}

// Parses a 4-hex-digit escape after `\u` has been consumed, or `none` if invalid.
RegexParser.TryHex4(mut self): ?u32 {
    saved := self.cur.Save()
    var val: u32 = 0
    for _ in 0..4 {
        pk := self.cur.PeekByte()
        if !pk.ok || !IsHexDigitByte(pk.b) {
            self.cur.Restore(saved)
            return none
        }
        _ = self.cur.Next()
        val = (val << 4) | HexDigitVal(pk.b)
    }
    return some(val)
}

// Parses `\uHHHH` or `\u{H...}` (after `\u` consumed) when `allow_braced` is true.
// In Unicode mode (`combine_surrogate == true`), merges `\uD800..\uDBFF` followed by `\uDC00..\uDFFF`.
RegexParser.ParseUnicodeEscape(mut self, allow_braced: bool, combine_surrogate: bool, esc_pos: u32): ParseError!?u32 {
    pk := self.cur.PeekByte()
    if allow_braced && pk.ok && pk.b == 0x7B {
        // '{'
        _ = self.cur.Next()
        var val: u32 = 0
        var digits := 0
        for {
            c := self.cur.PeekByte()
            if !c.ok {
                fail RegexParseError(kind: RegexErrorKind.InvalidEscape, pos: esc_pos)
            }
            if c.b == 0x7D {
                // '}'
                _ = self.cur.Next()
                if digits == 0 {
                    fail RegexParseError(kind: RegexErrorKind.InvalidEscape, pos: esc_pos)
                }
                return some(val)
            }
            if !IsHexDigitByte(c.b) {
                fail RegexParseError(kind: RegexErrorKind.InvalidEscape, pos: esc_pos)
            }
            _ = self.cur.Next()
            digits += 1
            val = (val << 4) | HexDigitVal(c.b)
            if val > 0x10FFFF {
                fail RegexParseError(kind: RegexErrorKind.InvalidEscape, pos: esc_pos)
            }
        }
    }
    h4 := self.TryHex4() else {
        return none
    }
    if combine_surrogate && h4 >= 0xD800 && h4 <= 0xDBFF {
        saved := self.cur.Save()
        b0 := self.cur.PeekByteAt(0)
        b1 := self.cur.PeekByteAt(1)
        if b0.ok && b0.b == 0x5C && b1.ok && b1.b == 0x75 {
            // `\u`
            _ = self.cur.Next()
            _ = self.cur.Next()
            if trail := self.TryHex4() {
                if trail >= 0xDC00 && trail <= 0xDFFF {
                    cp := 0x10000 + ((h4 - 0xD800) << 10) + (trail - 0xDC00)
                    return some(cp)
                }
            }
            self.cur.Restore(saved)
        }
    }
    return some(h4)
}

// Parses 2 hex digits after `\x` has been consumed, or `none` if invalid.
RegexParser.TryHex2(mut self): ?u32 {
    saved := self.cur.Save()
    b0 := self.cur.PeekByte()
    if !b0.ok || !IsHexDigitByte(b0.b) {
        self.cur.Restore(saved)
        return none
    }
    _ = self.cur.Next()
    b1 := self.cur.PeekByte()
    if !b1.ok || !IsHexDigitByte(b1.b) {
        self.cur.Restore(saved)
        return none
    }
    _ = self.cur.Next()
    return some((HexDigitVal(b0.b) << 4) | HexDigitVal(b1.b))
}

// Parses `RegExpIdentifierName` ending at `>` (consumes `>`), appending cooked UTF-8 bytes to `self.name_bytes`.
RegexParser.ParseGroupName(mut self, start_pos: u32): ParseError!NameSpan {
    off := Trunc[u32](self.name_bytes.Len())
    var prev_lead: u32 = 0
    var first := true
    for {
        pk := self.cur.Peek()
        if !pk.ok {
            fail RegexParseError(kind: RegexErrorKind.InvalidGroupName, pos: start_pos)
        }
        if pk.unit == 0x3E {
            // '>'
            _ = self.cur.Next()
            if first {
                fail RegexParseError(kind: RegexErrorKind.EmptyGroupName, pos: start_pos)
            }
            try self.FlushWtf8Cp(mut prev_lead)
            end := Trunc[u32](self.name_bytes.Len())
            return NameSpan(off: off, len: end - off)
        }
        var cp := pk.unit
        epos := self.cur.Pos()
        if cp == 0x5C {
            // '\' -> must be RegExpUnicodeEscapeSequence (\uHHHH or \u{H+})
            _ = self.cur.Next()
            ub := self.cur.PeekByte()
            if !ub.ok || ub.b != 0x75 {
                fail RegexParseError(kind: RegexErrorKind.InvalidGroupName, pos: epos)
            }
            _ = self.cur.Next()
            uval := try self.ParseUnicodeEscape(true, true, epos)
            if v := uval {
                cp = v
            } else {
                fail RegexParseError(kind: RegexErrorKind.InvalidGroupName, pos: epos)
            }
        } else {
            _ = self.cur.Next()
            // In non-Unicode mode, an astral UTF-8 character was split into lead+trail by PatternCursor;
            // recombine surrogate pairs if written directly or via escapes.
            if !self.flags.IsUnicode() && cp >= 0xD800 && cp <= 0xDBFF {
                pk2 := self.cur.Peek()
                if pk2.ok && pk2.unit >= 0xDC00 && pk2.unit <= 0xDFFF {
                    _ = self.cur.Next()
                    cp = 0x10000 + ((cp - 0xD800) << 10) + (pk2.unit - 0xDC00)
                }
            }
        }
        ok := if first {
            cp == 0x24 || cp == 0x5F || unicode.IsIdStart(cp)
        } else {
            cp == 0x24 || unicode.IsIdContinue(cp)
        }
        if !ok {
            fail RegexParseError(kind: RegexErrorKind.InvalidGroupName, pos: epos)
        }
        try self.PushWtf8Cp(mut prev_lead, cp)
        first = false
    }
}

// Parses `\p{...}` or `\P{...}` after `p`/`P` has been consumed.
RegexParser.ParseUnicodeProperty(mut self, negated: bool, esc_pos: u32): ParseError!unicode.UnicodeProperty {
    lb := self.cur.PeekByte()
    if !lb.ok || lb.b != 0x7B {
        // '{'
        fail RegexParseError(kind: RegexErrorKind.InvalidEscape, pos: esc_pos)
    }
    _ = self.cur.Next()
    name_start := self.cur.byte_pos
    var eq_pos := -1
    for {
        pk := self.cur.PeekByte()
        if !pk.ok {
            fail RegexParseError(kind: RegexErrorKind.InvalidUnicodeProperty, pos: esc_pos)
        }
        if pk.b == 0x7D {
            // '}'
            end_pos := self.cur.byte_pos
            _ = self.cur.Next()
            if end_pos == name_start {
                fail RegexParseError(kind: RegexErrorKind.InvalidUnicodeProperty, pos: esc_pos)
            }
            var prop_opt: ?unicode.UnicodeProperty = none
            if eq_pos >= 0 {
                if eq_pos == name_start || eq_pos + 1 >= end_pos {
                    fail RegexParseError(kind: RegexErrorKind.InvalidUnicodeProperty, pos: esc_pos)
                }
                pname := str.From(self.cur.b[name_start..eq_pos]) else {
                    fail RegexParseError(kind: RegexErrorKind.InvalidUnicodeProperty, pos: esc_pos)
                }
                pval := str.From(self.cur.b[eq_pos + 1..end_pos]) else {
                    fail RegexParseError(kind: RegexErrorKind.InvalidUnicodeProperty, pos: esc_pos)
                }
                prop_opt = unicode.LookupProperty(pname, pval)
            } else {
                pname := str.From(self.cur.b[name_start..end_pos]) else {
                    fail RegexParseError(kind: RegexErrorKind.InvalidUnicodeProperty, pos: esc_pos)
                }
                prop_opt = unicode.LookupLoneProperty(pname)
            }
            prop := prop_opt else {
                fail RegexParseError(kind: RegexErrorKind.InvalidUnicodeProperty, pos: esc_pos)
            }
            if unicode.IsStringProperty(prop) {
                if !self.flags.unicode_sets {
                    fail RegexParseError(kind: RegexErrorKind.StringPropInUnicodeMode, pos: esc_pos)
                }
                if negated {
                    fail RegexParseError(kind: RegexErrorKind.NegatedStringProp, pos: esc_pos)
                }
            }
            return prop
        }
        if pk.b == 0x3D {
            // '='
            if eq_pos >= 0 {
                fail RegexParseError(kind: RegexErrorKind.InvalidUnicodeProperty, pos: esc_pos)
            }
            eq_pos = self.cur.byte_pos
            _ = self.cur.Next()
            continue
        }
        // Only ASCII letters, digits, and '_' are valid in UnicodePropertyValueExpression.
        valid_ch := (pk.b >= 0x41 && pk.b <= 0x5A) || (pk.b >= 0x61 && pk.b <= 0x7A) ||
            (pk.b >= 0x30 && pk.b <= 0x39) || pk.b == 0x5F
        if !valid_ch {
            fail RegexParseError(kind: RegexErrorKind.InvalidUnicodeProperty, pos: esc_pos)
        }
        _ = self.cur.Next()
    }
}

// Parses `Disjunction :: Alternative ('|' Alternative)*`.
// Tracks per-alternative active group names so duplicate names in disjoint alternatives are allowed
// while duplicate names reachable together are rejected (ECMA-262 22.2.1).
RegexParser.ParseDisjunction(mut self): ParseError!u32 {
    if self.depth >= MaxRegexDepth {
        fail RegexParseError(kind: RegexErrorKind.PatternTooDeep, pos: self.cur.Pos())
    }
    self.depth += 1
    defer { self.depth -= 1 }

    base_count := self.active_names.Len()
    var alts := List[u32].New(self.a)
    var union_names := List[NameSpan].New(self.a)

    for {
        // Restore active names to `base_count` at the start of each alternative.
        for self.active_names.Len() > base_count {
            _ = self.active_names.Pop()
        }
        alt := try self.ParseAlternative()
        try alts.Push(alt)
        // Record newly declared names in this alternative into `union_names`.
        for i in base_count..self.active_names.Len() {
            nm := self.active_names.Items()[i]
            var seen := false
            for u in union_names.Items() {
                if self.SpanEqual(u, nm) {
                    seen = true
                    break
                }
            }
            if !seen {
                try union_names.Push(nm)
            }
        }
        pk := self.cur.PeekByte()
        if !pk.ok || pk.b != 0x7C {
            // '|'
            break
        }
        _ = self.cur.Next()
    }

    // Merge all alternative names into `active_names` for subsequent sequential terms.
    for self.active_names.Len() > base_count {
        _ = self.active_names.Pop()
    }
    for nm in union_names.Items() {
        try self.AddActiveName(nm)
    }

    if alts.Len() == 1 {
        return alts.Items()[0]
    }
    cstart := Trunc[u32](self.children.Len())
    for idx in alts.Items() {
        try self.children.Push(idx)
    }
    return try self.AddNode(RegNode(
        kind: RegNodeKind.Disjunction,
        val: 0,
        aux_a: cstart,
        aux_b: Trunc[u32](alts.Len()),
        flags: 0,
        prop_kind: 0,
    ))
}

/// Parses and validates an ECMAScript RegExp `pattern` (raw WTF-8 bytes) using pre-parsed `flags`.
// ECMA-262 22.2.1 Patterns & Early Errors (sec-patterns)
export ParseBytesWithFlags(a: &Arena, pattern: []u8, flags: RegexFlags): ParseError!ParsedPattern from a {
    var name_bytes := List[u8].New(a)
    var named_groups := List[NamedGroupSpan].New(a)
    var active_names := List[NameSpan].New(a)
    var pending_num_refs := List[PendingNumRef].New(a)
    var pending_named_refs := List[PendingNamedRef].New(a)
    var bare_k_positions := List[u32].New(a)
    var nodes := List[RegNode].New(a)
    var children := List[u32].New(a)
    var class_items := List[ClassItem].New(a)
    var class_strings := List[u32].New(a)
    var p := RegexParser(
        a: a,
        cur: PatternCursor.NewBytes(pattern, flags.IsUnicode()),
        flags: flags,
        depth: 0,
        capture_count: 0,
        name_bytes: mut name_bytes,
        named_groups: mut named_groups,
        active_names: mut active_names,
        pending_num_refs: mut pending_num_refs,
        pending_named_refs: mut pending_named_refs,
        bare_k_positions: mut bare_k_positions,
        nodes: mut nodes,
        children: mut children,
        class_items: mut class_items,
        class_strings: mut class_strings,
        atom: RangeItem(0, 0),
    )

    root := try p.ParseDisjunction()
    if !p.cur.AtEnd() {
        pk := p.cur.Peek()
        if pk.ok && pk.unit == 0x29 {
            fail RegexParseError(kind: RegexErrorKind.UnmatchedCloseParen, pos: p.cur.Pos())
        }
        fail RegexParseError(kind: RegexErrorKind.UnmatchedCloseParen, pos: p.cur.Pos())
    }

    // Validate numeric backreferences in u/v mode (ECMA-262 22.2.1).
    for r in p.pending_num_refs.Items() {
        if r.overflow || r.val > u64(p.capture_count) {
            fail RegexParseError(kind: RegexErrorKind.InvalidBackreference, pos: r.pos)
        }
    }

    // Validate `\k` without `<GroupName>` in Annex B when named capturing groups exist.
    has_named := p.named_groups.Len() > 0
    if has_named && p.bare_k_positions.Len() > 0 {
        fail RegexParseError(kind: RegexErrorKind.InvalidEscape, pos: p.bare_k_positions.Items()[0])
    }

    // Validate `\k<name>` references.
    for nr in p.pending_named_refs.Items() {
        if has_named || flags.IsUnicode() {
            if idx := p.HasNamedGroup(nr.span) {
                p.nodes.ItemsMut()[nr.node_idx].val = idx
            } else {
                fail RegexParseError(kind: RegexErrorKind.InvalidBackreference, pos: nr.pos)
            }
        }
    }

    cap_count := p.capture_count
    name_buf := name_bytes.Done()[..]
    var out_groups := List[NamedGroup].New(a)
    for g in named_groups.Done() {
        s := int(g.span.off)
        e := s + int(g.span.len)
        nm := str.From(name_buf[s..e]) else {
            fail RegexParseError(kind: RegexErrorKind.InvalidGroupName, pos: 0)
        }
        try out_groups.Push(NamedGroup(name: nm, index: g.index))
    }

    return ParsedPattern(
        flags: flags,
        capture_count: cap_count,
        named_groups: out_groups.Done()[..],
        nodes: nodes.Done()[..],
        children: children.Done()[..],
        root: root,
        class_items: class_items.Done()[..],
        class_strings: class_strings.Done()[..],
    )
}

/// Parses and validates an ECMAScript RegExp `pattern` using pre-parsed `flags`.
// ECMA-262 22.2.1 Patterns & Early Errors (sec-patterns)
export ParseWithFlags(a: &Arena, pattern: str, flags: RegexFlags): ParseError!ParsedPattern from a {
    return try ParseBytesWithFlags(a, pattern.AsBytes(), flags)
}
