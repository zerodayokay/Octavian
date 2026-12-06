// Why: Defines the `oct_base.num` layer witness, formatting error types, and ECMA-262 whitespace helpers shared by numeric parsing and formatting.
// What: `Layer`, `NumRangeError`, `NumError`, `JsWhitespaceLenAt`, `JsWhitespaceLenBefore`, `SkipLeadingJsSpace`, and `SkipTrailingJsSpace`.
// How: Decodes UTF-8 byte sequences directly for ECMA-262 `WhiteSpace` and `LineTerminator` code points (ASCII, NBSP, Ogham, U+2000..U+200A, U+2028, U+2029, U+202F, U+205F, U+3000, and BOM).

import bits

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + bits.Layer()
}

/// Range error returned by formatting functions when radix or precision/fractionDigits is out of range.
export error NumRangeError

/// Error set for number formatting functions: out-of-memory from arena allocation or out-of-range arguments.
export type NumError = OutOfMemory | NumRangeError

// Returns the byte length (1, 2, or 3) of an ECMA-262 WhiteSpace or LineTerminator starting at b[i], or 0 if none.
JsWhitespaceLenAt(b: []u8, i: int): int {
    n := b.Len()
    if i < 0 || i >= n {
        return 0
    }
    c0 := b[i]
    // WhiteSpace / LineTerminator ASCII: \t (0x09), \n (0x0A), \v (0x0B), \f (0x0C), \r (0x0D), space (0x20)
    if (c0 >= 0x09 && c0 <= 0x0D) || c0 == 0x20 {
        return 1
    }
    // U+00A0 (NBSP): C2 A0
    if c0 == 0xC2 && i + 1 < n && b[i + 1] == 0xA0 {
        return 2
    }
    if i + 2 >= n {
        return 0
    }
    c1 := b[i + 1]
    c2 := b[i + 2]
    // U+1680 (Ogham Space Mark): E1 9A 80
    if c0 == 0xE1 && c1 == 0x9A && c2 == 0x80 {
        return 3
    }
    // E2 80 ... : U+2000..U+200A (80..8A), U+2028 (A8), U+2029 (A9), U+202F (AF)
    if c0 == 0xE2 && c1 == 0x80 {
        if (c2 >= 0x80 && c2 <= 0x8A) || c2 == 0xA8 || c2 == 0xA9 || c2 == 0xAF {
            return 3
        }
        return 0
    }
    // U+205F (Medium Mathematical Space): E2 81 9F
    if c0 == 0xE2 && c1 == 0x81 && c2 == 0x9F {
        return 3
    }
    // U+3000 (Ideographic Space): E3 80 80
    if c0 == 0xE3 && c1 == 0x80 && c2 == 0x80 {
        return 3
    }
    // U+FEFF (ZWNBSP / BOM): EF BB BF
    if c0 == 0xEF && c1 == 0xBB && c2 == 0xBF {
        return 3
    }
    return 0
}

// Returns the byte length (1, 2, or 3) of an ECMA-262 WhiteSpace or LineTerminator ending at b[end], or 0 if none.
JsWhitespaceLenBefore(b: []u8, end: int): int {
    if end <= 0 || end > b.Len() {
        return 0
    }
    c_last := b[end - 1]
    if (c_last >= 0x09 && c_last <= 0x0D) || c_last == 0x20 {
        return 1
    }
    if end >= 2 && b[end - 2] == 0xC2 && c_last == 0xA0 {
        return 2
    }
    if end >= 3 {
        if JsWhitespaceLenAt(b, end - 3) == 3 {
            return 3
        }
    }
    return 0
}

// Advances start past all leading JS WhiteSpace and LineTerminator code points.
SkipLeadingJsSpace(b: []u8): int {
    var i := 0
    n := b.Len()
    for i < n {
        step := JsWhitespaceLenAt(b, i)
        if step == 0 {
            break
        }
        i += step
    }
    return i
}

// Retreats end past all trailing JS WhiteSpace and LineTerminator code points down to start.
SkipTrailingJsSpace(b: []u8, start: int): int {
    var end := b.Len()
    for end > start {
        step := JsWhitespaceLenBefore(b, end)
        if step == 0 {
            break
        }
        end -= step
    }
    return end
}
