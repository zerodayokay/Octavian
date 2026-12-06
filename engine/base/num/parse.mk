// Why: Implements ECMA-262 numeric string parsing (`StringToNumber`, `parseFloat`, `parseInt`, and `NumericLiteral` evaluation) with exact rounding and zero heap allocation on literals.
// What: `StringToNumber`, `ParseFloatPrefix`, `ParseInt`, and `NumericLiteralValue`.
// How: Parses power-of-two radices and large multi-limb radix integers into exact IEEE-754 round-to-nearest-even `f64` values (`BigLimbsToF64`), and evaluates `_`-separated decimal literals into a fixed stack buffer before `ParseFloat`.

import std.math

// Checks if b[i..end] starts with exact ASCII string lit.
BytesStartWith(b: []u8, i: int, end: int, lit: str): bool {
    if end - i < lit.Len() {
        return false
    }
    for k in 0..lit.Len() {
        if b[i + k] != lit.Byte(k) {
            return false
        }
    }
    return true
}

// Decodes a single digit in base radix (2..36), or returns -1 if invalid.
DigitValue(c: u8, radix: i32): i32 {
    var d: i32 = -1
    if c >= 0x30 && c <= 0x39 {
        d = Trunc[i32](c - 0x30)
    } else if c >= 0x41 && c <= 0x5A {
        d = Trunc[i32](c - 0x41) + 10
    } else if c >= 0x61 && c <= 0x7A {
        d = Trunc[i32](c - 0x61) + 10
    }
    if d < 0 || d >= radix {
        return -1
    }
    return d
}

// Counts leading zeros of a non-zero u32 value in [1..31].
BitLenU32(v: u32): int {
    return 32 - math.LeadingZeros32(v)
}

// Converts an arbitrary-length power-of-two radix integer (bits_per_digit in 1..5, i.e. radix 2,4,8,16,32)
// over b[start..end] (skipping '_' if allow_sep is true and pre-validated) to exact nearest-even f64.
// Caller must ensure b[start..end] contains at least one valid digit and no invalid characters.
ParsePow2IntExact(b: []u8, start: int, end: int, bits_per_digit: int, allow_sep: bool, neg: bool): f64 {
    var i := start
    var first_nz := -1
    var total_digits := 0
    radix := Trunc[i32](1 << bits_per_digit)
    for i < end {
        c := b[i]
        if allow_sep && c == 0x5F {
            i += 1
            continue
        }
        d := DigitValue(c, radix)
        if first_nz < 0 {
            if d != 0 {
                first_nz = i
                total_digits = 1
            }
        } else {
            total_digits += 1
        }
        i += 1
    }
    if first_nz < 0 {
        return if neg { -0.0 } else { 0.0 }
    }
    first_d := Trunc[u32](DigitValue(b[first_nz], radix))
    lead_bits := BitLenU32(first_d)
    // Total bit length = lead_bits + (total_digits - 1) * bits_per_digit.
    // Any integer >= 2^1024 (bit_len > 1024) overflows finite f64 to +/-Infinity.
    if total_digits - 1 > (1024 - lead_bits) / bits_per_digit {
        return if neg { -math.Inf } else { math.Inf }
    }
    bit_len := lead_bits + (total_digits - 1) * bits_per_digit
    sign_bit: u64 = if neg { 0x8000_0000_0000_0000 } else { 0 }
    if bit_len <= 53 {
        var val: u64 = 0
        var j := first_nz
        for j < end {
            c := b[j]
            if allow_sep && c == 0x5F {
                j += 1
                continue
            }
            d := DigitValue(c, radix)
            val = (val << bits_per_digit) | Trunc[u64](d)
            j += 1
        }
        f := Cast[f64](val)
        return if neg { -f } else { f }
    }
    // Extract top 53 bits into mant, bit 54 (round bit) and sticky bit.
    var acc: u64 = u64(first_d)
    var bits_have := lead_bits
    var j := first_nz + 1
    for j < end && bits_have < 54 {
        c := b[j]
        if allow_sep && c == 0x5F {
            j += 1
            continue
        }
        d := Trunc[u64](DigitValue(c, radix))
        acc = (acc << bits_per_digit) | d
        bits_have += bits_per_digit
        j += 1
    }
    // Now bits_have >= 54. Shift acc so top 54 bits are in [53..0], recording any dropped bits in sticky.
    extra := bits_have - 54
    var sticky: u64 = if extra > 0 && (acc & ((u64(1) << extra) - 1)) != 0 { 1 } else { 0 }
    top54 := acc >> extra
    for j < end {
        c := b[j]
        if allow_sep && c == 0x5F {
            j += 1
            continue
        }
        if c != 0x30 {
            sticky = 1
            break
        }
        j += 1
    }
    var mant := top54 >> 1
    round_bit := top54 & 1
    var exp := bit_len - 1
    if round_bit == 1 && (sticky == 1 || (mant & 1) == 1) {
        mant += 1
        if mant == (u64(1) << 53) {
            mant = mant >> 1
            exp += 1
        }
    }
    if exp > 1023 {
        return f64.FromBits(sign_bit | 0x7FF0_0000_0000_0000)
    }
    return f64.FromBits(sign_bit | (Trunc[u64](exp + 1023) << 52) | (mant & 0x000F_FFFF_FFFF_FFFF))
}

// Converts a non-zero multi-limb integer (limbs[0..nlimbs], least significant first, < 2^1024) to nearest-even f64.
BigLimbsToF64(limbs: []u64, nlimbs: int, neg: bool): f64 {
    sign_bit: u64 = if neg { 0x8000_0000_0000_0000 } else { 0 }
    top := nlimbs - 1
    top_bits := 64 - math.LeadingZeros64(limbs[top])
    bit_len := top * 64 + top_bits
    if bit_len <= 53 {
        f := Cast[f64](limbs[0])
        return if neg { -f } else { f }
    }
    // Gather top 54 bits across at most two top limbs (top and top-1).
    var top54: u64 = 0
    var sticky: u64 = 0
    var low_limb_end := 0
    if top_bits >= 54 {
        drop := top_bits - 54
        top54 = limbs[top] >> drop
        if drop > 0 && (limbs[top] & ((u64(1) << drop) - 1)) != 0 {
            sticky = 1
        }
        low_limb_end = top
    } else {
        need_from_prev := 54 - top_bits
        rem_in_prev := 64 - need_from_prev
        top54 = (limbs[top] << need_from_prev) | (limbs[top - 1] >> rem_in_prev)
        if rem_in_prev > 0 && (limbs[top - 1] & ((u64(1) << rem_in_prev) - 1)) != 0 {
            sticky = 1
        }
        low_limb_end = top - 1
    }
    for k in 0..low_limb_end {
        if limbs[k] != 0 {
            sticky = 1
            break
        }
    }
    var mant := top54 >> 1
    round_bit := top54 & 1
    var exp := bit_len - 1
    if round_bit == 1 && (sticky == 1 || (mant & 1) == 1) {
        mant += 1
        if mant == (u64(1) << 53) {
            mant = mant >> 1
            exp += 1
        }
    }
    if exp > 1023 {
        return f64.FromBits(sign_bit | 0x7FF0_0000_0000_0000)
    }
    return f64.FromBits(sign_bit | (Trunc[u64](exp + 1023) << 52) | (mant & 0x000F_FFFF_FFFF_FFFF))
}

// Parses an arbitrary-length integer in radix 2..36 over b[start..end] to exact nearest-even f64.
// Caller must ensure b[start..end] contains at least one valid digit and only valid digits for radix.
ParseRadixIntExact(b: []u8, start: int, end: int, radix: i32, neg: bool): f64 {
    if radix == 2 {
        return ParsePow2IntExact(b, start, end, 1, false, neg)
    }
    if radix == 4 {
        return ParsePow2IntExact(b, start, end, 2, false, neg)
    }
    if radix == 8 {
        return ParsePow2IntExact(b, start, end, 3, false, neg)
    }
    if radix == 16 {
        return ParsePow2IntExact(b, start, end, 4, false, neg)
    }
    if radix == 32 {
        return ParsePow2IntExact(b, start, end, 5, false, neg)
    }
    // Skip leading zeros.
    var i := start
    for i < end && b[i] == 0x30 {
        i += 1
    }
    if i == end {
        return if neg { -0.0 } else { 0.0 }
    }
    // Fast path: <= 10 digits in any radix <= 36 fits in u64 (36^10 = 3.65e15 < 2^53).
    rem := end - i
    r64 := Trunc[u64](radix)
    if rem <= 10 {
        var v: u64 = 0
        for i < end {
            v = v * r64 + Trunc[u64](DigitValue(b[i], radix))
            i += 1
        }
        f := Cast[f64](v)
        return if neg { -f } else { f }
    }
    // Exact big-integer accumulation in 17 limbs (1088 bits > 1024; limb 16 overflow => +/-Infinity).
    var limbs: [18]u64 = [0; 18]
    var nlimbs := 0
    for i < end {
        var chunk_val: u64 = 0
        var chunk_mul: u64 = 1
        // Batch up to 10 digits per big-limb multiply-add (36^10 < 2^52 < 2^64).
        var count := 0
        for i < end && count < 10 {
            chunk_val = chunk_val * r64 + Trunc[u64](DigitValue(b[i], radix))
            chunk_mul = chunk_mul * r64
            i += 1
            count += 1
        }
        var carry := chunk_val
        for k in 0..nlimbs {
            prod := math.MulWide(limbs[k], chunk_mul)
            add1 := math.AddCarry(prod.lo, carry, 0)
            limbs[k] = add1.sum
            carry = prod.hi + add1.carry
        }
        if carry != 0 {
            if nlimbs >= 16 {
                return if neg { -math.Inf } else { math.Inf }
            }
            limbs[nlimbs] = carry
            nlimbs += 1
        }
        // Any value >= 2^1024 (16 limbs = 1024 bits, so limb[16] != 0) overflows f64.
        if nlimbs > 16 {
            return if neg { -math.Inf } else { math.Inf }
        }
    }
    return BigLimbsToF64(limbs[0..nlimbs], nlimbs, neg)
}

// Validates that b[start..end] is a valid StrDecimalLiteral:
// [+-]? ([0-9]+ ('.' [0-9]*)? | '.' [0-9]+) ([eE] [+-]? [0-9]+)?
IsValidStrDecimalLiteral(b: []u8, start: int, end: int): bool {
    var i := start
    if i >= end {
        return false
    }
    if b[i] == 0x2B || b[i] == 0x2D {
        i += 1
    }
    dstart := i
    for i < end && b[i] >= 0x30 && b[i] <= 0x39 {
        i += 1
    }
    has_whole := i > dstart
    var has_frac := false
    if i < end && b[i] == 0x2E {
        i += 1
        fstart := i
        for i < end && b[i] >= 0x30 && b[i] <= 0x39 {
            i += 1
        }
        has_frac = i > fstart
    }
    if !has_whole && !has_frac {
        return false
    }
    if i < end && (b[i] == 0x65 || b[i] == 0x45) {
        i += 1
        if i < end && (b[i] == 0x2B || b[i] == 0x2D) {
            i += 1
        }
        estart := i
        for i < end && b[i] >= 0x30 && b[i] <= 0x39 {
            i += 1
        }
        if i == estart {
            return false
        }
    }
    return i == end
}

/// Converts a string to a Number according to ECMA-262 StringToNumber (StringNumericLiteral).
/// Trims all ECMA-262 WhiteSpace and LineTerminator code points; handles "", "Infinity", "+Infinity",
/// "-Infinity", 0x/0o/0b non-decimal integers, and decimal literals with exponent over str.ParseFloat.
// ECMA-262 7.1.4.1.1 StringToNumber (sec-stringtonumber)
export StringToNumber(s: str): f64 {
    b := s.AsBytes()
    // 1. Trim leading and trailing StrWhiteSpace.
    start := SkipLeadingJsSpace(b)
    end := SkipTrailingJsSpace(b, start)
    if start == end {
        return 0.0
    }
    len := end - start
    // 2. Infinity literals (exact case).
    if len == 8 && BytesStartWith(b, start, end, "Infinity") {
        return math.Inf
    }
    if len == 9 && BytesStartWith(b, start, end, "+Infinity") {
        return math.Inf
    }
    if len == 9 && BytesStartWith(b, start, end, "-Infinity") {
        return -math.Inf
    }
    // 3. NonDecimalIntegerLiteral: 0b / 0o / 0x (no leading sign permitted).
    if len >= 3 && b[start] == 0x30 {
        p := b[start + 1]
        if p == 0x78 || p == 0x58 {
            for k in start + 2..end {
                if DigitValue(b[k], 16) < 0 {
                    return math.Nan
                }
            }
            return ParsePow2IntExact(b, start + 2, end, 4, false, false)
        }
        if p == 0x6F || p == 0x4F {
            for k in start + 2..end {
                if DigitValue(b[k], 8) < 0 {
                    return math.Nan
                }
            }
            return ParsePow2IntExact(b, start + 2, end, 3, false, false)
        }
        if p == 0x62 || p == 0x42 {
            for k in start + 2..end {
                if DigitValue(b[k], 2) < 0 {
                    return math.Nan
                }
            }
            return ParsePow2IntExact(b, start + 2, end, 1, false, false)
        }
    }
    // 4. StrDecimalLiteral: validate grammar before calling str.ParseFloat (which accepts "nan"/"inf").
    if !IsValidStrDecimalLiteral(b, start, end) {
        return math.Nan
    }
    neg := b[start] == 0x2D
    span := s[start..end]
    v := span.ParseFloat() else {
        // ParseFloat fails only on overflow for a validated decimal literal.
        return if neg { -math.Inf } else { math.Inf }
    }
    return v
}

/// Parses the longest prefix of s (after skipping leading JS whitespace) that forms a
/// StrDecimalLiteral, per ECMA-262 parseFloat (19.2.4).
// ECMA-262 19.2.4 parseFloat (sec-parsefloat-string)
export ParseFloatPrefix(s: str): f64 {
    b := s.AsBytes()
    n := b.Len()
    // 1-2. Trim leading StrWhiteSpace.
    start := SkipLeadingJsSpace(b)
    if start >= n {
        return math.Nan
    }
    var i := start
    var neg := false
    if b[i] == 0x2B || b[i] == 0x2D {
        neg = b[i] == 0x2D
        i += 1
    }
    if i >= n {
        return math.Nan
    }
    // 3. Check exact-case "Infinity" prefix.
    if BytesStartWith(b, i, n, "Infinity") {
        return if neg { -math.Inf } else { math.Inf }
    }
    // 4. Scan longest StrUnsignedDecimalLiteral prefix.
    dstart := i
    for i < n && b[i] >= 0x30 && b[i] <= 0x39 {
        i += 1
    }
    has_whole := i > dstart
    var has_frac := false
    if i < n && b[i] == 0x2E {
        i += 1
        fstart := i
        for i < n && b[i] >= 0x30 && b[i] <= 0x39 {
            i += 1
        }
        has_frac = i > fstart
    }
    if !has_whole && !has_frac {
        return math.Nan
    }
    // Consume exponent only if followed by optional sign and at least one digit.
    if i < n && (b[i] == 0x65 || b[i] == 0x45) {
        var k := i + 1
        if k < n && (b[k] == 0x2B || b[k] == 0x2D) {
            k += 1
        }
        if k < n && b[k] >= 0x30 && b[k] <= 0x39 {
            for k < n && b[k] >= 0x30 && b[k] <= 0x39 {
                k += 1
            }
            i = k
        }
    }
    // 5. Convert validated prefix via str.ParseFloat (overflow => +/-Infinity).
    span := s[start..i]
    v := span.ParseFloat() else {
        return if neg { -math.Inf } else { math.Inf }
    }
    return v
}

/// Parses an integer prefix of s in the given radix (or auto-detected 10/16 when radix == 0),
/// exact for arbitrary digit lengths above 2^53, per ECMA-262 parseInt (19.2.5).
// ECMA-262 19.2.5 parseInt (sec-parseint-string-radix)
export ParseInt(s: str, radix: i32): f64 {
    b := s.AsBytes()
    n := b.Len()
    // 1-2. Let S be TrimString(inputString, start).
    var i := SkipLeadingJsSpace(b)
    // 3-4. Determine sign.
    var neg := false
    if i < n && (b[i] == 0x2D || b[i] == 0x2B) {
        neg = b[i] == 0x2D
        i += 1
    }
    // 5-7. Determine radix R and stripPrefix.
    var r := radix
    var strip_prefix := true
    if r != 0 {
        if r < 2 || r > 36 {
            return math.Nan
        }
        if r != 16 {
            strip_prefix = false
        }
    } else {
        r = 10
    }
    // 8. Strip optional "0x" / "0X" prefix when stripPrefix is true.
    if strip_prefix && i + 1 < n && b[i] == 0x30 && (b[i + 1] == 0x78 || b[i + 1] == 0x58) {
        i += 2
        r = 16
    }
    // 9-10. Find longest prefix of valid radix-R digits.
    dstart := i
    for i < n && DigitValue(b[i], r) >= 0 {
        i += 1
    }
    if i == dstart {
        return math.Nan
    }
    // 11-14. Convert exact mathematical value in base R to Number (signed -0.0 when 0 and neg).
    return ParseRadixIntExact(b, dstart, i, r, neg)
}

// Validates a digit group with optional '_' numeric separators (never leading, trailing, or consecutive).
ScanSepDigits(b: []u8, start: int, end: int, radix: i32): (ok: bool, next: int, digits: int) {
    if start >= end || DigitValue(b[start], radix) < 0 {
        return (ok: false, next: start, digits: 0)
    }
    var i := start
    var prev_sep := false
    var digits := 0
    for i < end {
        c := b[i]
        if c == 0x5F {
            if prev_sep {
                return (ok: false, next: i, digits: digits)
            }
            prev_sep = true
            i += 1
            continue
        }
        if DigitValue(c, radix) < 0 {
            break
        }
        prev_sep = false
        digits += 1
        i += 1
    }
    if prev_sep {
        return (ok: false, next: i, digits: digits)
    }
    return (ok: true, next: i, digits: digits)
}

// Scans a decimal literal with optional '_' separators into a fixed stack buffer without allocating.
EvalDecimalLiteralNoAlloc(b: []u8): f64 {
    n := b.Len()
    var i := 0
    var has_whole := false
    var has_frac := false
    // Validate whole part.
    if i < n && b[i] >= 0x30 && b[i] <= 0x39 {
        // ECMA-262 12.9.3: DecimalIntegerLiteral starting with '0' followed by '_' is invalid (0_1).
        if b[i] == 0x30 && i + 1 < n && (b[i + 1] == 0x5F || (b[i + 1] >= 0x30 && b[i + 1] <= 0x39)) {
            return math.Nan
        }
        w := ScanSepDigits(b, i, n, 10)
        if !w.ok {
            return math.Nan
        }
        has_whole = true
        i = w.next
    }
    // Validate fractional part.
    if i < n && b[i] == 0x2E {
        i += 1
        if i < n && (b[i] == 0x5F || (b[i] >= 0x30 && b[i] <= 0x39)) {
            f := ScanSepDigits(b, i, n, 10)
            if !f.ok {
                return math.Nan
            }
            has_frac = true
            i = f.next
        }
    }
    if !has_whole && !has_frac {
        return math.Nan
    }
    // Validate exponent part.
    exp_idx := i
    if i < n && (b[i] == 0x65 || b[i] == 0x45) {
        i += 1
        if i < n && (b[i] == 0x2B || b[i] == 0x2D) {
            i += 1
        }
        e := ScanSepDigits(b, i, n, 10)
        if !e.ok {
            return math.Nan
        }
        i = e.next
    }
    if i != n {
        return math.Nan
    }
    // Fast stack copy when stripped length fits in 1024 bytes.
    var buf: [1024]u8 = [0; 1024]
    var stripped_len := 0
    for k in 0..n {
        if b[k] != 0x5F {
            stripped_len += 1
        }
    }
    if stripped_len <= 1024 {
        var out := 0
        for k in 0..n {
            if b[k] != 0x5F {
                buf[out] = b[k]
                out += 1
            }
        }
        s_clean := str.From(buf[0..out]) else { return math.Nan }
        v := s_clean.ParseFloat() else { return math.Inf }
        return v
    }
    // Compact arbitrary-length decimal literal into stack buffer (up to 800 significant digits + exponent).
    var out := 0
    var seen_nz := false
    var seen_dot := false
    var sig := 0
    var exp_adj := 0
    var sticky_nz := false
    for k in 0..exp_idx {
        c := b[k]
        if c == 0x5F {
            continue
        }
        if c == 0x2E {
            seen_dot = true
            continue
        }
        if !seen_nz {
            if c == 0x30 {
                if seen_dot {
                    exp_adj -= 1
                }
                continue
            }
            seen_nz = true
        }
        if sig < 800 {
            if seen_dot && sig == 0 {
                // First significant digit came after the decimal point.
            }
            buf[out] = c
            out += 1
            sig += 1
            if !seen_dot {
                // We place no '.' in compacted buffer; digits before '.' shift exponent up after 800.
            } else {
                exp_adj -= 1
            }
        } else {
            if c != 0x30 {
                sticky_nz = true
            }
            if !seen_dot {
                exp_adj += 1
            }
        }
    }
    if !seen_nz {
        return 0.0
    }
    if sticky_nz {
        buf[out] = 0x31
        out += 1
        exp_adj -= 1
    }
    // Parse explicit exponent clamped like core_parse.mk.
    var exp_val := 0
    if exp_idx < n {
        var ek := exp_idx + 1
        var esign := 1
        if b[ek] == 0x2B || b[ek] == 0x2D {
            if b[ek] == 0x2D {
                esign = -1
            }
            ek += 1
        }
        for ek < n {
            if b[ek] != 0x5F {
                if exp_val < 0x1000_0000_0000 {
                    exp_val = exp_val * 10 + Trunc[int](b[ek] - 0x30)
                }
            }
            ek += 1
        }
        exp_val = exp_val * esign
    }
    total_exp := exp_val + exp_adj
    if total_exp > 400 {
        return math.Inf
    }
    if total_exp < -1200 {
        return 0.0
    }
    buf[out] = 0x65 // 'e'
    out += 1
    var abs_e := total_exp
    if abs_e < 0 {
        buf[out] = 0x2D
        out += 1
        abs_e = -abs_e
    }
    var ebuf: [16]u8 = [0; 16]
    var en := 0
    if abs_e == 0 {
        ebuf[0] = 0x30
        en = 1
    } else {
        for abs_e > 0 {
            ebuf[en] = Trunc[u8](abs_e % 10) + 0x30
            en += 1
            abs_e = abs_e / 10
        }
    }
    for ek in 0..en {
        buf[out] = ebuf[en - 1 - ek]
        out += 1
    }
    s_comp := str.From(buf[0..out]) else { return math.Nan }
    v := s_comp.ParseFloat() else { return math.Inf }
    return v
}

// ECMA-262 12.9.3 & B.1.1 NumericLiteral MV
/// Evaluates an ECMAScript NumericLiteral source span (with optional '_' separators)
/// into an f64 without heap or arena allocation. Supports decimal, hex (0x),
/// octal (0o), binary (0b), and Annex B.1.1 legacy octal (077) / non-octal decimal (08).
export NumericLiteralValue(raw: str): f64 {
    b := raw.AsBytes()
    n := b.Len()
    if n == 0 {
        return math.Nan
    }
    // Non-decimal prefixes 0x / 0o / 0b.
    if n >= 2 && b[0] == 0x30 {
        p := b[1]
        if p == 0x78 || p == 0x58 {
            r := ScanSepDigits(b, 2, n, 16)
            if !r.ok || r.next != n {
                return math.Nan
            }
            return ParsePow2IntExact(b, 2, n, 4, true, false)
        }
        if p == 0x6F || p == 0x4F {
            r := ScanSepDigits(b, 2, n, 8)
            if !r.ok || r.next != n {
                return math.Nan
            }
            return ParsePow2IntExact(b, 2, n, 3, true, false)
        }
        if p == 0x62 || p == 0x42 {
            r := ScanSepDigits(b, 2, n, 2)
            if !r.ok || r.next != n {
                return math.Nan
            }
            return ParsePow2IntExact(b, 2, n, 1, true, false)
        }
        // Annex B.1.1: LegacyOctalIntegerLiteral (077) vs NonOctalDecimalIntegerLiteral (08).
        if p >= 0x30 && p <= 0x39 {
            return LeadingZeroLiteralValue(b)
        }
    }
    return EvalDecimalLiteralNoAlloc(b)
}

// ECMA-262 B.1.1 LegacyOctalIntegerLiteral and 12.9.3 NonOctalDecimalIntegerLiteral
// (esid sec-additional-syntax-numeric-literals, sec-literals-numeric-literals): the MV of a
// literal that starts with `0` and a decimal digit. Neither form takes a separator.
LeadingZeroLiteralValue(b: []u8): f64 {
    n := b.Len()
    // 1. Scan the integer digits; a digit 8 or 9 makes it a NonOctalDecimalIntegerLiteral.
    var k := 0
    var all_octal := true
    for k < n && b[k] >= 0x30 && b[k] <= 0x39 {
        if b[k] > 0x37 {
            all_octal = false
        }
        k += 1
    }
    // 2. A LegacyOctalIntegerLiteral is the whole literal, read in base 8.
    if all_octal {
        if k != n {
            return math.Nan
        }
        return ParsePow2IntExact(b, 0, n, 3, false, false)
    }
    // 3. A NonOctalDecimalIntegerLiteral is a DecimalIntegerLiteral (12.9.3), so a DecimalLiteral
    //    may continue it with a fraction or an exponent (`08.5` is 8.5, `08e1` is 80). Its MV is
    //    the decimal MV of its digits; past the leading zeros, which change nothing, the rest is
    //    an ordinary DecimalLiteral starting with a non-zero digit.
    if k == n {
        return ParseRadixIntExact(b, 0, n, 10, false)
    }
    if b[k] != 0x2E && b[k] != 0x65 && b[k] != 0x45 {
        return math.Nan
    }
    var z := 0
    for z < k && b[z] == 0x30 {
        z += 1
    }
    return EvalDecimalLiteralNoAlloc(b[z..])
}
