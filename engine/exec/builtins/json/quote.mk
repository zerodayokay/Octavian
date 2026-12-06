// Why: Implements well-formed `QuoteJSONString` formatting into `array.Builder`.
// What: `Quote`.
// How: Implements ECMA-262 25.5.4.3 and 25.5.4.4, copying unescaped runs in bulk, escaping controls and lone WTF-8 surrogates as `\udXXX`, and rejoining surrogate pairs split across leaf pieces.

import builtins.array
import oct_heap.word
import oct_object.string
import runtime

/// Bytes read from a leaf at a time (on the stack).
const PieceBytes: int = 512

/// Lowercase hexadecimal digits (UnicodeEscape step 3: lowercase).
const Hex: str = "0123456789abcdef"

/// The quoting state across pieces: a lone high surrogate that ended the last piece, held back in case the next piece
/// starts with its low half.
struct Quoter {
    carry: [3]u8
    has_carry: bool
}

// ECMA-262 25.5.4.4 UnicodeEscape (sec-unicodeescape)
/// Writes `\u` and the four lowercase hex digits of code unit `c`.
Escape(b: mut array.Builder, env: mut runtime.Env, c: u32): word.Value {
    // 1. Let n be the numeric value of C. 2. Assert: n <= 0xFFFF. 3. Let hex be the String representation of n,
    // formatted as a lowercase hexadecimal number. 4. Return "\u" and hex padded to four digits with "0".
    digits := Hex.AsBytes()
    out := [u8(0x5C), 0x75, digits[Cast[int]((c >> 12) & 15)], digits[Cast[int]((c >> 8) & 15)], digits[Cast[int]((c >> 4) & 15)], digits[Cast[int](c & 15)]]
    return b.Bytes(env, out[0..6])
}

/// The surrogate code unit of a three-byte surrogate sequence.
Surrogate(b0: u8, b1: u8, b2: u8): u32 {
    _ = b0
    return 0xD000 | ((u32(b1) & 0x3F) << 6) | (u32(b2) & 0x3F)
}

/// The escape of byte `c` below 0x20 or `"` or `\` (25.5.4.3 step 2.a's table), or none for the `\u00XX` form.
ShortEscape(c: u8): ?u8 {
    return match c {
        0x08 { some(u8(0x62)) }
        0x09 { some(u8(0x74)) }
        0x0A { some(u8(0x6E)) }
        0x0C { some(u8(0x66)) }
        0x0D { some(u8(0x72)) }
        0x22 { some(u8(0x22)) }
        0x5C { some(u8(0x5C)) }
        _ { none }
    }
}

/// Quotes the whole piece `p` (whole byte sequences), less a lone high surrogate at its end, which it holds in `q`.
Quoter.Piece(mut self, b: mut array.Builder, env: mut runtime.Env, p: []u8): word.Value {
    var start := 0
    var end := p.Len()
    if self.has_carry {
        self.has_carry = false
        if string.StartsWithLow(p) {
            // A pair split across two leaves: its four bytes, unescaped.
            var four: [4]u8 = [0; 4]
            string.JoinPair(self.carry[0..3], p[0..3], mut four[0..4])
            r := b.Bytes(env, four[0..4])
            if word.IsSentinel(r) {
                return r
            }
            start = 3
        } else {
            r := Escape(b, env, Surrogate(self.carry[0], self.carry[1], self.carry[2]))
            if word.IsSentinel(r) {
                return r
            }
        }
    }
    if end - start >= 3 && string.EndsWithHigh(p[start..end]) {
        self.carry = [p[end - 3], p[end - 2], p[end - 1]]
        self.has_carry = true
        end -= 3
    }
    return QuoteRun(b, env, p[start..end])
}

// ECMA-262 25.5.4.3 QuoteJSONString (sec-quotejsonstring), step 2 over a run of whole byte sequences
/// Writes `p`'s code points, each escaped as the step's table says: bulk copies between escapes.
QuoteRun(b: mut array.Builder, env: mut runtime.Env, p: []u8): word.Value {
    var run := 0
    var i := 0
    for i < p.Len() {
        c := p[i]
        // a. If C is in the first column of Table 79 (backspace, tab, newline, form feed, carriage return, `"`, `\`):
        // its escape. b. Else if C < 0x0020 or C is a leading or trailing surrogate: UnicodeEscape(C).
        lone := c == 0xED && i + 2 < p.Len() && p[i + 1] >= 0xA0
        if c >= 0x20 && c != 0x22 && c != 0x5C && !lone {
            // c. Else: the code point's own code units, copied with the run.
            i += Cast[int](string.SeqLen(c))
            continue
        }
        r := b.Bytes(env, p[run..i])
        if word.IsSentinel(r) {
            return r
        }
        var e := word.True
        if lone {
            e = Escape(b, env, Surrogate(c, p[i + 1], p[i + 2]))
            i += 3
        } else {
            if s := ShortEscape(c) {
                pair := [u8(0x5C), s]
                e = b.Bytes(env, pair[0..2])
            } else {
                e = Escape(b, env, u32(c))
            }
            i += 1
        }
        if word.IsSentinel(e) {
            return e
        }
        run = i
    }
    return b.Bytes(env, p[run..p.Len()])
}

/// QuoteJSONString(value) for the String in temporary `cell` of `t`, written to `b`. The String is flattened in place
/// (its temporary then holds the flat String) and its span read again for each piece: the builder's flushes allocate,
/// which may move it.
export Quote(b: mut array.Builder, env: mut runtime.Env, t: &runtime.Temps, cell: u64): word.Value {
    // 1. Let product be the String value consisting solely of the code unit 0x0022 (QUOTATION MARK).
    open := b.Ascii(env, "\"")
    if word.IsSentinel(open) {
        return open
    }
    flat := env.s.Flatten(word.RefIndex(t.Load(&*env.vs, cell))) else {
        return runtime.InternalIn(env)
    }
    t.Store(mut *env.vs, cell, word.EncodeStringUnchecked(flat))
    // 2. For each code point C of StringToCodePoints(value): its bytes in pieces cut at sequence starts.
    var q := Quoter(carry: [0; 3], has_carry: false)
    var tmp: [PieceBytes]u8 = [0; PieceBytes]
    var at: u64 = 0
    for {
        span := env.s.Cells().SpanOf(word.RefIndex(t.Load(&*env.vs, cell))) else {
            return runtime.InternalIn(env)
        }
        if at >= span.len {
            break
        }
        var n := if span.len - at < u64(PieceBytes) { Cast[int](span.len - at) } else { PieceBytes }
        env.s.Cells().ReadBytes(span.idx, span.size, span.off +% at, mut tmp[0..n])
        n = WholeSequences(tmp[0..n], at +% Trunc[u64](n) < span.len)
        r := q.Piece(b, env, tmp[0..n])
        if word.IsSentinel(r) {
            return r
        }
        at += Trunc[u64](n)
    }
    if q.has_carry {
        r := Escape(b, env, Surrogate(q.carry[0], q.carry[1], q.carry[2]))
        if word.IsSentinel(r) {
            return r
        }
    }
    // 3. Set product to the string-concatenation of product and the code unit 0x0022. 4. Return product.
    return b.Ascii(env, "\"")
}

/// The length of `p`'s prefix of whole byte sequences: all of `p` when `more` is false (the leaf ends there), else
/// up to the start of a sequence the read cut.
WholeSequences(p: []u8, more: bool): int {
    if !more {
        return p.Len()
    }
    var start := p.Len()
    for start > 0 && start > p.Len() - 4 {
        start -= 1
        if (p[start] & 0xC0) != 0x80 {
            if start + Cast[int](string.SeqLen(p[start])) > p.Len() {
                return start
            }
            return p.Len()
        }
    }
    return p.Len()
}
