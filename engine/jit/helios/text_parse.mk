// Why: Tokenizing and numeric parsing for `helios_ir` text graphs must never panic on arbitrary or malformed input and must report exact failing line numbers.
// What: `TextError`, `TextFailure`, `TextCursor`, `TextWordByte`, `TextNumberValue`, and `TextCursor` methods (`Ws`, `Peek`, `Peek2`, `Eat`, `Expect`, `Token`, `Num`, `Name`, `AtEnd`).
// How: Scans lines with bounds-checked byte cursors and translates every syntax or integer-range failure into `TextError(line)`.

import layout

/// A text-form line the parser cannot read (1-based).
export error TextError(line: u32)

/// What parsing can fail with: a bad line, or an exhausted arena.
export type TextFailure = TextError | layout.CompileError

// A line cursor.
struct TextCursor {
    s: str
    i: int
    line: u32
}

TextCursor.Ws(mut self) {
    for self.i < self.s.Len() && (self.s.Byte(self.i) == 0x20 || self.s.Byte(self.i) == 0x09) {
        self.i += 1
    }
}

// The next byte after spaces, or 0 at the end.
TextCursor.Peek(mut self): u8 {
    self.Ws()
    return if self.i < self.s.Len() { self.s.Byte(self.i) } else { 0 }
}

// The byte after the next one, or 0.
TextCursor.Peek2(&self): u8 {
    return if self.i + 1 < self.s.Len() { self.s.Byte(self.i + 1) } else { 0 }
}

// Takes `lit` after spaces when it comes next.
TextCursor.Eat(mut self, lit: str): bool {
    self.Ws()
    if self.i + lit.Len() <= self.s.Len() && self.s[self.i..self.i + lit.Len()] == lit {
        self.i += lit.Len()
        return true
    }
    return false
}

// Takes `lit`, or fails with this line.
TextCursor.Expect(mut self, lit: str): TextError!void {
    if !self.Eat(lit) {
        fail TextError(line: self.line)
    }
}

// True for a byte of a word: a letter, a digit or `_`.
TextWordByte(b: u8): bool {
    return (b >= 0x30 && b < 0x3A) || (b >= 0x41 && b < 0x5B) || (b >= 0x61 && b < 0x7B) || b == 0x5F
}

// The next word after spaces, maybe empty.
TextCursor.Token(mut self): str from self {
    self.Ws()
    start := self.i
    for self.i < self.s.Len() && TextWordByte(self.s.Byte(self.i)) {
        self.i += 1
    }
    return self.s[start..self.i]
}

// The value of decimal or `0x` hex `w`, or none when it is not a number or does not fit 64 bits.
TextNumberValue(w: str): ?u64 {
    if w.Len() == 0 {
        return none
    }
    hex := w.Len() > 2 && w.Byte(0) == 0x30 && (w.Byte(1) == 0x78 || w.Byte(1) == 0x58)
    var v: u64 = 0
    for k in (if hex { 2 } else { 0 })..w.Len() {
        c := w.Byte(k)
        // `_` separates digit groups.
        if c == 0x5F {
            continue
        }
        d: u64 = if c >= 0x30 && c < 0x3A {
            u64(c - 0x30)
        } else if hex && c >= 0x61 && c < 0x67 {
            u64(c - 0x61 + 10)
        } else if hex && c >= 0x41 && c < 0x47 {
            u64(c - 0x41 + 10)
        } else {
            return none
        }
        if hex {
            if (v >> 60) != 0 {
                return none
            }
            v = (v << 4) | d
        } else {
            if v > (0xFFFF_FFFF_FFFF_FFFF - d) / 10 {
                return none
            }
            v = v * 10 + d
        }
    }
    return some(v)
}

// The next number, or fails with this line.
TextCursor.Num(mut self): TextError!u64 {
    return TextNumberValue(self.Token()) else { fail TextError(line: self.line) }
}

// The next name `<prefix><number>`, or `TextNoName` for `-`; fails with this line on anything else.
TextCursor.Name(mut self, prefix: str): TextError!u32 {
    if self.Peek() == 0x2D && self.Peek2() != 0x3E {
        self.i += 1
        return TextNoName
    }
    w := self.Token()
    if w.Len() <= prefix.Len() || !w.StartsWith(prefix) {
        fail TextError(line: self.line)
    }
    v := TextNumberValue(w[prefix.Len()..]) else { fail TextError(line: self.line) }
    if v >= u64(TextNoName) {
        fail TextError(line: self.line)
    }
    return Trunc[u32](v)
}

// True at the end of the line (spaces aside).
TextCursor.AtEnd(mut self): bool {
    return self.Peek() == 0
}
