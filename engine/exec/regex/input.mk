// Why: Decodes UTF-16 code units and Unicode code points directly in place over canonical WTF-8 subject bytes.
// What: `NoUnit`, `Cursor`, `UnitAt`, `UnitBefore`, `IsLineTerminator`, `IsWordUnit`, `IsWordFold`, and `NoLoc`.
// How: Uses `(byte, odd)` positions (`string.Pos` encoding) so non-Unicode mode steps through the two halves of a 4-byte supplementary sequence as separate UTF-16 units with zero transcoding.

/// No unit: past the end, or before the start.
export const NoUnit: u32 = 0xFFFF_FFFF

/// A position in the subject: the byte of the sequence holding the next unit, the odd bit, and the UTF-16 index.
export struct Cursor {
    export byte: u64
    export unit: u64
    export odd: bool
}

/// The unit at `c` (a code point when `unicode`) and the cursor after it; `NoUnit` and `c` at the end, or where a
/// sequence runs past `b` (never in a canonical string).
export UnitAt(b: []u8, c: Cursor, unicode: bool): (u: u32, next: Cursor) {
    len := Cast[u64](b.Len())
    if c.byte >= len {
        return (u: NoUnit, next: c)
    }
    i := Cast[int](c.byte)
    lead := u32(b[i])
    if lead < 0x80 {
        return (u: lead, next: Cursor(byte: c.byte + 1, unit: c.unit + 1, odd: false))
    }
    if lead < 0xE0 {
        if c.byte + 2 > len {
            return (u: NoUnit, next: c)
        }
        cp := ((lead & 0x1F) << 6) | (u32(b[i + 1]) & 0x3F)
        return (u: cp, next: Cursor(byte: c.byte + 2, unit: c.unit + 1, odd: false))
    }
    if lead < 0xF0 {
        if c.byte + 3 > len {
            return (u: NoUnit, next: c)
        }
        cp := ((lead & 0x0F) << 12) | ((u32(b[i + 1]) & 0x3F) << 6) | (u32(b[i + 2]) & 0x3F)
        return (u: cp, next: Cursor(byte: c.byte + 3, unit: c.unit + 1, odd: false))
    }
    if c.byte + 4 > len {
        return (u: NoUnit, next: c)
    }
    cp := Decode4(b, i)
    if unicode {
        return (u: cp, next: Cursor(byte: c.byte + 4, unit: c.unit + 2, odd: false))
    }
    v := cp -% 0x10000
    if c.odd {
        return (u: 0xDC00 | (v & 0x3FF), next: Cursor(byte: c.byte + 4, unit: c.unit + 1, odd: false))
    }
    return (u: 0xD800 | (v >> 10), next: Cursor(byte: c.byte, unit: c.unit + 1, odd: true))
}

/// The unit before `c` (the character at e - 1 of 22.2.2.9's IsWordChar and the line assertions), or `NoUnit` at
/// the start.
export UnitBefore(b: []u8, c: Cursor, unicode: bool): u32 {
    if c.odd {
        if c.byte + 4 > Cast[u64](b.Len()) {
            return NoUnit
        }
        // The high half of the pair whose low half is at c.
        return 0xD800 | ((Decode4(b, Cast[int](c.byte)) -% 0x10000) >> 10)
    }
    if c.byte == 0 || c.byte > Cast[u64](b.Len()) {
        return NoUnit
    }
    // Back over at most three continuation bytes to the sequence's lead.
    var j := Cast[int](c.byte) - 1
    for j > 0 && Cast[int](c.byte) - j < 4 && (b[j] & 0xC0) == 0x80 {
        j -= 1
    }
    at := Cursor(byte: Cast[u64](j), unit: 0, odd: false)
    first := UnitAt(b, at, unicode)
    if unicode || b[j] < 0xF0 {
        return first.u
    }
    // Without `u`, a pair's unit before the next sequence is its low half.
    return UnitAt(b, first.next, false).u
}

/// The scalar of the four-byte sequence at `b[i]` (the caller checked that it fits).
Decode4(b: []u8, i: int): u32 {
    return ((u32(b[i]) & 0x07) << 18) | ((u32(b[i + 1]) & 0x3F) << 12) | ((u32(b[i + 2]) & 0x3F) << 6) | (u32(b[i + 3]) & 0x3F)
}

/// True for ECMA-262 12.3's LineTerminator code points.
export IsLineTerminator(c: u32): bool {
    return c == 0x0A || c == 0x0D || c == 0x2028 || c == 0x2029
}

/// True for 22.2.2.9.4's basic word characters, WordCharacters(rer) unless `i` is beside `u` or `v`.
export IsWordUnit(c: u32): bool {
    return (c >= 0x30 && c <= 0x39) || (c >= 0x41 && c <= 0x5A) || (c >= 0x61 && c <= 0x7A) || c == 0x5F
}

/// True for WordCharacters(rer) with `i` beside `u` or `v` (22.2.2.9.4): the basic word characters and the code points
/// whose simple case folding is one, U+017F (to `s`) and U+212A (to `k`); `tests_unicode.mk` checks the pair against
/// the case folding table.
export IsWordFold(c: u32): bool {
    return IsWordUnit(c) || c == 0x17F || c == 0x212A
}
/// No position (an unset capture slot of the backtracker).
export const NoLoc: u64 = 0xFFFF_FFFF_FFFF_FFFF

/// The backtracker's position of cursor `c`: its byte shifted left, its odd bit low (the unit index is not kept: a
/// match converts its captures once, `backtrack.mk`).
LocOf(c: Cursor): u64 {
    var odd: u64 = 0
    if c.odd {
        odd = 1
    }
    return (c.byte << 1) | odd
}

/// The cursor of position `loc`, its unit index unknown (0).
CursorOf(loc: u64): Cursor {
    return Cursor(byte: loc >> 1, unit: 0, odd: loc & 1 != 0)
}

/// The unit before position `loc` and the position before that unit (a backward step, 22.2.2's `direction`
/// backward); `NoUnit` and `loc` at the start.
UnitBack(b: []u8, loc: u64, unicode: bool): (u: u32, prev: u64) {
    byte := Cast[int](loc >> 1)
    if loc & 1 != 0 {
        // The pair's high half, at the same byte.
        if byte + 4 > b.Len() {
            return (u: NoUnit, prev: loc)
        }
        return (u: 0xD800 | ((Decode4(b, byte) -% 0x10000) >> 10), prev: loc - 1)
    }
    if byte == 0 || byte > b.Len() {
        return (u: NoUnit, prev: loc)
    }
    var j := byte - 1
    for j > 0 && byte - j < 4 && (b[j] & 0xC0) == 0x80 {
        j -= 1
    }
    r := UnitAt(b, Cursor(byte: Cast[u64](j), unit: 0, odd: false), true)
    if r.u == NoUnit {
        return (u: NoUnit, prev: loc)
    }
    if b[j] >= 0xF0 && !unicode {
        // Without `u`, the unit before a pair's end is its low half, at the pair's byte with the odd bit set.
        return (u: 0xDC00 | ((r.u -% 0x10000) & 0x3FF), prev: (Cast[u64](j) << 1) | 1)
    }
    return (u: r.u, prev: Cast[u64](j) << 1)
}
