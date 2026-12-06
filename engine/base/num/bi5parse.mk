// Why: Models ECMA-262 `StringToNumber`, `parseFloat`, and `parseInt` grammars independently for `FuzzNumconv`.
// What: `ModelCheckStringToNumber`, `ModelCheckParseFloat`, `ModelCheckParseInt`, and independent UTF-8 whitespace/exponent/prefix scanners.
// How: Decodes UTF-8 scalars directly, scans `StrNumericLiteral` / `StrDecimalLiteral` / radix-`r` prefixes, and checks returned `f64` values against `bi5model.mk`.

// The code point at b[i] and its length in bytes; b is valid UTF-8.
ModelScalarAt(b: []u8, i: int): (cp: u32, len: int) {
    c0 := u32(b[i])
    n := b.Len()
    if c0 < 0x80 {
        return (cp: c0, len: 1)
    }
    if c0 < 0xE0 && i + 1 < n {
        return (cp: ((c0 & 0x1F) << 6) | (u32(b[i + 1]) & 0x3F), len: 2)
    }
    if c0 < 0xF0 && i + 2 < n {
        return (cp: ((c0 & 0x0F) << 12) | ((u32(b[i + 1]) & 0x3F) << 6) | (u32(b[i + 2]) & 0x3F), len: 3)
    }
    if i + 3 < n {
        cp := ((c0 & 0x07) << 18) | ((u32(b[i + 1]) & 0x3F) << 12) | ((u32(b[i + 2]) & 0x3F) << 6) | (u32(b[i + 3]) & 0x3F)
        return (cp: cp, len: 4)
    }
    return (cp: 0xFFFD, len: 1)
}

// StrWhiteSpaceChar (ECMA-262 7.1.4.1): WhiteSpace (12.2: TAB, VT, FF, ZWNBSP, Zs) or LineTerminator (12.3).
ModelIsStrWhiteSpace(cp: u32): bool {
    if cp == 0x09 || cp == 0x0A || cp == 0x0B || cp == 0x0C || cp == 0x0D || cp == 0x20 {
        return true
    }
    if cp == 0xA0 || cp == 0x1680 || cp == 0x2028 || cp == 0x2029 || cp == 0x202F || cp == 0x205F {
        return true
    }
    return (cp >= 0x2000 && cp <= 0x200A) || cp == 0x3000 || cp == 0xFEFF
}

// The offset of the first code point of b that is not StrWhiteSpaceChar.
ModelTrimStart(b: []u8): int {
    var i := 0
    for i < b.Len() {
        c := ModelScalarAt(b, i)
        if !ModelIsStrWhiteSpace(c.cp) {
            break
        }
        i += c.len
    }
    return i
}

// The end of b[start..] without its trailing StrWhiteSpaceChar code points.
ModelTrimEnd(b: []u8, start: int): int {
    var end := b.Len()
    for end > start {
        var j := end - 1
        for j > start && (b[j] & 0xC0) == 0x80 {
            j -= 1
        }
        if !ModelIsStrWhiteSpace(ModelScalarAt(b, j).cp) {
            break
        }
        end = j
    }
    return end
}

// Whether b[i..] starts with the ASCII text lit.
ModelHasAt(b: []u8, i: int, lit: str): bool {
    if b.Len() - i < lit.Len() {
        return false
    }
    for k in 0..lit.Len() {
        if b[i + k] != lit.Byte(k) {
            return false
        }
    }
    return true
}

// The digits of b[int_lo..int_hi] then b[frac_lo..frac_hi] without leading zeros, in a.
ModelSigDigits(a: &Arena, b: []u8, int_lo: int, int_hi: int, frac_lo: int, frac_hi: int): OutOfMemory!str from a {
    var buf := try a.Slice[u8](int_hi - int_lo + frac_hi - frac_lo)
    var n := 0
    for k in int_lo..int_hi {
        if n > 0 || b[k] != 0x30 {
            buf[n] = b[k]
            n += 1
        }
    }
    for k in frac_lo..frac_hi {
        if n > 0 || b[k] != 0x30 {
            buf[n] = b[k]
            n += 1
        }
    }
    return str.From(buf[0..n]) else { "" }
}

// The signed exponent of ExponentPart's digits at b[i..] (saturating at ModelExpCap) and its end;
// end == i when b[i..] holds no ExponentPart.
ModelScanExponent(b: []u8, i: int): (exp: int, end: int) {
    n := b.Len()
    if i >= n || (b[i] != 0x65 && b[i] != 0x45) {
        return (exp: 0, end: i)
    }
    var j := i + 1
    var neg := false
    if j < n && (b[j] == 0x2B || b[j] == 0x2D) {
        neg = b[j] == 0x2D
        j += 1
    }
    lo := j
    var exp := 0
    for j < n && ModelIsDec(b[j]) {
        if exp < ModelExpCap {
            exp = exp * 10 + int(b[j]) - 0x30
        }
        j += 1
    }
    if j == lo {
        return (exp: 0, end: i)
    }
    return (exp: if neg { -exp } else { exp }, end: j)
}

// Scans StrDecimalLiteral (ECMA-262 7.1.4.1) at s[i0..]: its longest prefix when prefix is true,
// else all of s[i0..]; none when there is none.
ModelScanDecimal(a: &Arena, s: str, i0: int, prefix: bool): OutOfMemory!?ModelDec from a {
    b := s.AsBytes()
    n := b.Len()
    var i := i0
    // StrDecimalLiteral ::: + StrUnsignedDecimalLiteral | - StrUnsignedDecimalLiteral
    var neg := false
    if i < n && (b[i] == 0x2B || b[i] == 0x2D) {
        neg = b[i] == 0x2D
        i += 1
    }
    // StrUnsignedDecimalLiteral ::: Infinity
    if ModelHasAt(b, i, "Infinity") {
        if prefix || i + 8 == n {
            return some(ModelDec(neg: neg, inf: true, digits: "", q: 0))
        }
        return none
    }
    // DecimalDigits . DecimalDigits_opt ExponentPart_opt | . DecimalDigits ExponentPart_opt | DecimalDigits ExponentPart_opt
    int_lo := i
    for i < n && ModelIsDec(b[i]) {
        i += 1
    }
    int_hi := i
    var frac_lo := i
    var frac_hi := i
    if i < n && b[i] == 0x2E {
        var j := i + 1
        for j < n && ModelIsDec(b[j]) {
            j += 1
        }
        if int_hi > int_lo || j > i + 1 {
            frac_lo = i + 1
            frac_hi = j
            i = j
        }
    }
    if int_hi == int_lo && frac_hi == frac_lo {
        return none
    }
    e := ModelScanExponent(b, i)
    i = e.end
    if !prefix && i != n {
        return none
    }
    digits := try ModelSigDigits(a, b, int_lo, int_hi, frac_lo, frac_hi)
    return some(ModelDec(neg: neg, inf: false, digits: digits, q: e.exp - (frac_hi - frac_lo)))
}

// The radix of a NonDecimalIntegerLiteral prefix (0x, 0o, 0b in either case) at the start of b.
ModelNonDecimalRadix(b: []u8): ?int {
    if b.Len() < 2 || b[0] != 0x30 {
        return none
    }
    p := b[1] | 0x20
    if p == 0x78 {
        return some(16)
    }
    if p == 0x6F {
        return some(8)
    }
    if p == 0x62 {
        return some(2)
    }
    return none
}

// ECMA-262 7.1.4.1.1 StringToNumber (sec-stringtonumber): whether got is its result for s.
ModelCheckStringToNumber(a: &Arena, s: str, got: f64): OutOfMemory!bool {
    var sc := try a.Sub()
    defer sc.Free()
    b := s.AsBytes()
    // 1. Parse s as StringNumericLiteral ::: StrWhiteSpace_opt | StrWhiteSpace_opt StrNumericLiteral StrWhiteSpace_opt.
    lo := ModelTrimStart(b)
    hi := ModelTrimEnd(b, lo)
    // 7.1.4.1.2: an empty or all-white-space StringNumericLiteral is +0.
    if lo == hi {
        return got.Bits() == 0
    }
    body := s[lo..hi]
    // StrNumericLiteral ::: NonDecimalIntegerLiteral, unsigned and without separators.
    if r := ModelNonDecimalRadix(body.AsBytes()) {
        digits := body[2..body.Len()]
        if !ModelAllDigits(digits, r) {
            return got != got
        }
        n := try ModelParseBig(&sc, digits, r)
        return try ModelCheckSigned(&sc, &n, r, 0, false, got)
    }
    // StrNumericLiteral ::: StrDecimalLiteral; 2. a parse failure is NaN; 3. otherwise its StringNumericValue.
    dec_opt := try ModelScanDecimal(&sc, body, 0, false)
    dec := dec_opt else { return got != got }
    return try ModelCheckDec(&sc, &dec, got)
}

// ECMA-262 19.2.4 parseFloat (sec-parsefloat-string): whether got is its result for s.
ModelCheckParseFloat(a: &Arena, s: str, got: f64): OutOfMemory!bool {
    var sc := try a.Sub()
    defer sc.Free()
    // 2. Let trimmedString be TrimString(inputString, start).
    lo := ModelTrimStart(s.AsBytes())
    // 3-4. The longest prefix of trimmedString that satisfies StrDecimalLiteral; none is NaN.
    dec_opt := try ModelScanDecimal(&sc, s, lo, true)
    dec := dec_opt else { return got != got }
    // 5-7. Its StringNumericValue (the Number value for its MV, -0 for a negative zero).
    return try ModelCheckDec(&sc, &dec, got)
}

// ECMA-262 19.2.5 parseInt (sec-parseint-string-radix) for radixMV = ToInt32(radix):
// whether got is its result for s.
ModelCheckParseInt(a: &Arena, s: str, radix: i32, got: f64): OutOfMemory!bool {
    // 2-3. radix is ToInt32(radix) already; one that is neither 0 nor in 2..36 gives NaN.
    var r := Cast[int](radix)
    if r != 0 && (r < 2 || r > 36) {
        return got != got
    }
    var sc := try a.Sub()
    defer sc.Free()
    b := s.AsBytes()
    n := b.Len()
    // 4. TrimString(inputString, start).
    var i := ModelTrimStart(b)
    // 6-8. sign is -1 after a leading "-"; a leading "+" or "-" is removed.
    var neg := false
    if i < n && (b[i] == 0x2B || b[i] == 0x2D) {
        neg = b[i] == 0x2D
        i += 1
    }
    // 9. With radixMV 0 or 16, a leading "0x" or "0X" is removed and radixMV is 16.
    if (r == 0 || r == 16) && i + 1 < n && b[i] == 0x30 && (b[i + 1] | 0x20) == 0x78 {
        i += 2
        r = 16
    }
    // 10. radixMV 0 is 10.
    if r == 0 {
        r = 10
    }
    // 5, 11-13. numberString is the longest prefix of radix-radixMV digits; an empty one is NaN.
    var end := i
    for end < n && ModelDigit(b[end]) < r {
        end += 1
    }
    if end == i {
        return got != got
    }
    // 14-16. The Number value for sign * mathInt, and -0 for a zero with sign -1.
    // OCT: mathInt is exact in every radix and for every length (unlike step 14, which allows
    // an approximation past 20 significant digits in radix 10
    // and in a radix other than 2, 4, 8, 10, 16 and 32.
    v := try ModelParseBig(&sc, s[i..end], r)
    return try ModelCheckSigned(&sc, &v, r, 0, neg, got)
}
