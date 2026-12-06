// Why: Builds flat arena-stored `ClassItem` slices for parsed RegExp character classes and nested `v`-mode class set operations.
// What: `EscapeOrdinal`, `PropOrdinal`, `RangeItem`, `EscapeItem`, `PropItem`, `RegexParser.AtomItem`, and `RegexParser.FlushClass`.
// How: Appends each closed class's items contiguously to `ParsedPattern.class_items` (inner nested classes before outer parents) so execution never re-parses the pattern.

import oct_base.unicode

/// The `ClassEscapeKind` ordinal of class escape letter `ec` (`d`, `D`, `s`, `S`, `w` or `W`).
EscapeOrdinal(ec: u32): u32 {
    return match ec {
        0x44 { 1 }
        0x73 { 2 }
        0x53 { 3 }
        0x77 { 4 }
        0x57 { 5 }
        _ { 0 }
    }
}

/// The `RegNode.prop_kind` ordinal of property `prop`.
PropOrdinal(prop: unicode.UnicodeProperty): u8 {
    return match prop.kind {
        .GeneralCategory { 0 }
        .Script { 1 }
        .ScriptExtensions { 2 }
        .Binary { 3 }
        .StringProp { 4 }
    }
}

/// The item of units `lo` to `hi`.
RangeItem(lo: u32, hi: u32): ClassItem {
    return ClassItem(kind: ClassItemKind.Range, lo: lo, hi: hi, flags: 0)
}

/// The item of class escape letter `ec`.
EscapeItem(ec: u32): ClassItem {
    return ClassItem(kind: ClassItemKind.Escape, lo: EscapeOrdinal(ec), hi: 0, flags: 0)
}

/// The item of `\p{...}` (or `\P{...}` when `negated`).
PropItem(prop: unicode.UnicodeProperty, negated: bool): ClassItem {
    return ClassItem(kind: ClassItemKind.Property, lo: u32(prop.id), hi: u32(PropOrdinal(prop)), flags: if negated { 1 } else { 0 })
}

/// The item a ClassAtom gave: its unit, or the escape or property `ParseClassAtomLegacyOrU` left in `self.atom`.
RegexParser.AtomItem(&self, is_char: bool, ch: u32): ClassItem {
    return if is_char { RangeItem(ch, ch) } else { self.atom }
}

/// Appends a closed class's `items` to the pool; returns the Nested item naming them with `flags`.
RegexParser.FlushClass(mut self, items: []ClassItem, flags: u8): OutOfMemory!ClassItem {
    first := Trunc[u32](self.class_items.Len())
    for it in items {
        try self.class_items.Push(it)
    }
    return ClassItem(kind: ClassItemKind.Nested, lo: first, hi: Trunc[u32](items.Len()), flags: flags)
}
