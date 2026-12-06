// Why: Panic-free S-expression lexer for the Helios IR rewrite rule language.
// What: `RuleTokKind`, `RuleTok`, `RuleSymByte`, `RuleSymStart`, `RuleNumberValue`, and `RuleLex`.
// How: Tokenizes parentheses, symbols, decimal/hex numbers, and `;` line comments while reporting invalid bytes as `RuleError` with line numbers.

/// What a token is.
enum RuleTokKind: u8 {
    Open
    Close
    Sym
    Num
}

/// One token: a symbol's bytes in the source, a number's value, and the token's 1-based line.
struct RuleTok {
    kind: RuleTokKind
    text: RuleSpan
    value: u64
    line: u32
}

// True for a byte that may continue a symbol: a letter, a digit, `_`, `-` or `.`.
RuleSymByte(b: u8): bool {
    return (b >= 0x30 && b < 0x3A) || (b >= 0x41 && b < 0x5B) || (b >= 0x61 && b < 0x7B) || b == 0x5F || b == 0x2D || b == 0x2E
}

// True for a byte that may start a symbol: a letter or `_`.
RuleSymStart(b: u8): bool {
    return (b >= 0x41 && b < 0x5B) || (b >= 0x61 && b < 0x7B) || b == 0x5F
}

// The value of a decimal or `0x` hex number with `_` digit separators, or none when `w` is not one or does not fit
// 64 bits.
RuleNumberValue(w: str): ?u64 {
    hex := w.Len() > 2 && w.Byte(0) == 0x30 && (w.Byte(1) == 0x78 || w.Byte(1) == 0x58)
    start := if hex { 2 } else { 0 }
    var v: u64 = 0
    var digits := 0
    for k in start..w.Len() {
        c := w.Byte(k)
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
        digits += 1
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
    if digits == 0 {
        return none
    }
    return some(v)
}

/// The tokens of `src`, in `a`.
RuleLex(a: &Arena, src: str): RuleFailure!List[RuleTok] from a {
    if src.Len() > 0x7FFF_FFFF {
        fail RuleError(line: 0, code: RuleErrorCode.Syntax)
    }
    var out := List[RuleTok].New(a)
    var line: u32 = 1
    var i := 0
    n := src.Len()
    for i < n {
        b := src.Byte(i)
        if b == 0x0A {
            line +%= 1
            i += 1
        } else if b == 0x20 || b == 0x09 || b == 0x0D {
            i += 1
        } else if b == 0x3B {
            // `;` to the end of the line.
            for i < n && src.Byte(i) != 0x0A {
                i += 1
            }
        } else if b == 0x28 || b == 0x29 {
            kind := if b == 0x28 { RuleTokKind.Open } else { RuleTokKind.Close }
            try out.Push(RuleTok(kind: kind, text: RuleSpan(at: 0, end: 0), value: 0, line: line))
            i += 1
        } else if RuleSymByte(b) {
            start := i
            for i < n && RuleSymByte(src.Byte(i)) {
                i += 1
            }
            w := src[start..i]
            sp := RuleSpan(at: Trunc[u32](start), end: Trunc[u32](i))
            if RuleSymStart(b) {
                try out.Push(RuleTok(kind: RuleTokKind.Sym, text: sp, value: 0, line: line))
            } else {
                v := RuleNumberValue(w) else { fail RuleError(line: line, code: RuleErrorCode.Syntax) }
                try out.Push(RuleTok(kind: RuleTokKind.Num, text: sp, value: v, line: line))
            }
        } else {
            fail RuleError(line: line, code: RuleErrorCode.Syntax)
        }
    }
    return out
}
