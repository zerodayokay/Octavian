// Why: Implements ECMA-262 `Number::toString`, radix formatting, `toFixed`, `toExponential`, and `toPrecision` without panicking on range errors.
// What: `NumberStringCap`, `NumberToString`, `NumberToStringInto`, `NumberToRadixString`, `ToFixed`, `ToExponential`, and `ToPrecision`.
// How: Uses `std.math.ShortestDigitsInto` and `std.math.ExactDigits` for decimal formatting, and fixed stack-allocated multi-limb arithmetic (`DivModLimbs`, `MulLimbs`, `CmpLimbs18`) for exact base 2..36 output.

import std.math

// Writes ASCII exponent digits (e.g. "e+21", "e-7") into buf at pos and returns new pos.
WriteExponent(buf: mut []u8, start_pos: int, exp: int): int {
    var pos := start_pos
    buf[pos] = 0x65 // 'e'
    pos += 1
    var e := exp
    if e < 0 {
        buf[pos] = 0x2D // '-'
        e = -e
    } else {
        buf[pos] = 0x2B // '+'
    }
    pos += 1
    if e == 0 {
        buf[pos] = 0x30
        return pos + 1
    }
    var rev: [12]u8 = [0; 12]
    var rn := 0
    for e > 0 {
        rev[rn] = Trunc[u8](e % 10) + 0x30
        rn += 1
        e = e / 10
    }
    for i in 0..rn {
        buf[pos] = rev[rn - 1 - i]
        pos += 1
    }
    return pos
}

// Duplicates ASCII bytes buf[0..len] into arena a as a str.
DupAscii(a: &Arena, buf: []u8, len: int): OutOfMemory!str from a {
    s_view := str.From(buf[0..len]) else { return "" }
    return try a.Dup(s_view)
}

/// Formats an f64 as a base-10 string according to ECMA-262 6.1.6.1.20 Number::toString, into arena `a`.
/// Returns "0" for -0.0, "NaN" for NaN, and "Infinity"/"-Infinity" for infinities.
export NumberToString(a: &Arena, x: f64): OutOfMemory!str from a {
    var buf: [NumberStringCap]u8 = [0; NumberStringCap]
    n := NumberToStringInto(mut buf, x)
    return try DupAscii(a, buf[0..NumberStringCap], n)
}

/// Bytes Number::toString's longest output needs, rounded up: a sign, 17 significant digits and either a point and
/// an exponent ("-1.2345678901234567e-308", 24 bytes) or "0." and five zeros ("-0.0000012345678901234567", 25).
export const NumberStringCap: int = 32

/// Copies ASCII `s` into `out` at 0 and returns its length.
PutAscii(out: mut []u8, s: str): int {
    b := s.AsBytes()
    for i in 0..b.Len() {
        out[i] = b[i]
    }
    return b.Len()
}

/// 2^53: every integer below it is exactly a double, with neighbours at most 1 apart.
const NumExactIntLimit: f64 = 9007199254740992.0
const NumAsciiMinus: u8 = 0x2D

/// Writes `-` when `neg`, then the decimal digits of `v`, into `out` at 0 and returns the byte count (Number::toString
/// step 6 for an integral value below 2^53, so at most 17 bytes), two digits per read of the compile-time pair table
/// (decimal.mk).
PutIntegral(out: mut []u8, neg: bool, v: u64): int {
    var pos := 0
    if neg {
        out[0] = NumAsciiMinus
        pos = 1
    }
    end := pos + DecimalLen64(v)
    WriteDecimalDigits(mut out[0..NumberStringCap], end, v)
    return end
}

/// Number::toString(x, 10) written into caller's slice `out[0..NumberStringCap]` with no allocation; returns byte count.
export NumberToStringSlice(out: mut []u8, x: f64): int {
    if out.Len() < NumberStringCap {
        return 0
    }
    return NumberToStringInner(mut out[0..NumberStringCap], x)
}

/// Number::toString(x, 10) written into the caller's buffer `out`, with no allocation; returns the byte count.
// ECMA-262 6.1.6.1.20 Number::toString ( x, 10 ) (sec-numeric-types-number-tostring)
export NumberToStringInto(out: mut [NumberStringCap]u8, x: f64): int {
    return NumberToStringInner(mut out[0..NumberStringCap], x)
}

NumberToStringInner(buf: mut []u8, x: f64): int {
    // 1. If x is NaN, return "NaN".
    if x != x {
        return PutAscii(buf, "NaN")
    }
    // 2. If x is +0 or -0, return "0".
    if x == 0.0 {
        return PutAscii(buf, "0")
    }
    // 3-4. Handle negative values and infinities.
    var mag := x
    var neg := false
    if mag < 0.0 {
        neg = true
        mag = -mag
    }
    if math.IsInf(mag) {
        return PutAscii(buf, if neg { "-Infinity" } else { "Infinity" })
    }
    // an integral magnitude below 2^53 is its own shortest digits (neighbouring doubles are at most 1
    // apart, so no decimal with fewer significant digits rounds to it), and below 10^21 step 6 prints it whole:
    // its plain decimal digits, with no shortest-digits search.
    if mag < NumExactIntLimit {
        iv := math.CastSat[i64](mag)
        if Cast[f64](iv) == mag {
            return PutIntegral(buf, neg, Cast[u64](iv))
        }
    }
    // 5. Shortest decimal digits via std.math.ShortestDigitsInto, into the 17 bytes an f64's shortest digits need at most
    // (f64 shortest decimal digits never exceed 17 bytes).
    var digits: [17]u8 = [0; 17]
    d := math.ShortestDigitsInto(mut digits, mag)
    k := d.len
    n := d.exp + 1

    var pos := 0
    if neg {
        buf[pos] = 0x2D
        pos += 1
    }
    // 6. k <= n <= 21: digits followed by n - k zeros.
    if k <= n && n <= 21 {
        for i in 0..k {
            buf[pos] = digits[i]
            pos += 1
        }
        for _ in k..n {
            buf[pos] = 0x30
            pos += 1
        }
    } else if 0 < n && n <= 21 {
        // 7. 0 < n <= 21: first n digits, '.', remaining k - n digits.
        for i in 0..n {
            buf[pos] = digits[i]
            pos += 1
        }
        buf[pos] = 0x2E
        pos += 1
        for i in n..k {
            buf[pos] = digits[i]
            pos += 1
        }
    } else if -6 < n && n <= 0 {
        // 8. -6 < n <= 0: "0." + (-n zeros) + digits.
        buf[pos] = 0x30
        buf[pos + 1] = 0x2E
        pos += 2
        for _ in n..0 {
            buf[pos] = 0x30
            pos += 1
        }
        for i in 0..k {
            buf[pos] = digits[i]
            pos += 1
        }
    } else if k == 1 {
        // 9. Otherwise, k == 1: d[0] + "e" + sign + |n - 1|.
        buf[pos] = digits[0]
        pos += 1
        pos = WriteExponent(buf, pos, n - 1)
    } else {
        // 10. Otherwise, k > 1: d[0] + "." + d[1..k] + "e" + sign + |n - 1|.
        buf[pos] = digits[0]
        buf[pos + 1] = 0x2E
        pos += 2
        for i in 1..k {
            buf[pos] = digits[i]
            pos += 1
        }
        pos = WriteExponent(buf, pos, n - 1)
    }
    return pos
}

// Digit character for digit value 0..35 ('0'..'9', 'a'..'z').
RadixDigitChar(d: u64): u8 {
    if d < 10 {
        return Trunc[u8](d) + 0x30
    }
    return Trunc[u8](d - 10) + 0x61
}

// Divides limbs[0..nlimbs] in place by d (2..36), returning the remainder.
DivModLimbs(limbs: mut []u64, nlimbs: int, d: u64): u64 {
    var rem: u64 = 0
    var i := nlimbs - 1
    for i >= 0 {
        qr := math.DivWide(rem, limbs[i], d)
        limbs[i] = qr.q
        rem = qr.r
        i -= 1
    }
    return rem
}

// Multiplies limbs[0..18] in place by m (2..36) using 64x64->128 MulWide + AddCarry.
MulLimbs(limbs: mut []u64, m: u64) {
    var carry: u64 = 0
    for i in 0..18 {
        prod := math.MulWide(limbs[i], m)
        add1 := math.AddCarry(prod.lo, carry, 0)
        limbs[i] = add1.sum
        carry = prod.hi + add1.carry
    }
}

// Adds a small integer delta (0..36) to limbs[0..18].
AddSmallLimbs(limbs: mut []u64, delta: u64) {
    var carry := delta
    for i in 0..18 {
        if carry == 0 {
            break
        }
        add1 := math.AddCarry(limbs[i], carry, 0)
        limbs[i] = add1.sum
        carry = add1.carry
    }
}

// Compares two 18-limb little-endian unsigned integers: -1 if a < b, 0 if a == b, 1 if a > b.
CmpLimbs18(a: []u64, b: []u64): int {
    var i := 17
    for i >= 0 {
        if a[i] < b[i] {
            return -1
        }
        if a[i] > b[i] {
            return 1
        }
        i -= 1
    }
    return 0
}

// Extracts bit at position bit_idx (0..1151) from 18-limb integer.
TestLimbBit(a: []u64, bit_idx: int): bool {
    limb := bit_idx / 64
    bit := bit_idx % 64
    return ((a[limb] >> bit) & 1) != 0
}

// Extracts quotient digit (v >> shift) and zeros bits >= shift in v[0..18].
// Note: shift is in [3..1076], and v >> shift fits in [0..35] (< 64).
ExtractAndMaskShift(v: mut []u64, shift: int): u64 {
    limb := shift / 64
    bit := shift % 64
    var q: u64 = v[limb] >> bit
    if bit > 0 && limb + 1 < 18 {
        q = q | (v[limb + 1] << (64 - bit))
    }
    if bit == 0 {
        v[limb] = 0
    } else {
        v[limb] = v[limb] & ((u64(1) << bit) - 1)
    }
    for k in limb + 1..18 {
        v[k] = 0
    }
    return q
}

/// Formats an f64 in the given radix (2..36) according to ECMA-262 6.1.6.1.20.
/// Returns NumRangeError if radix is outside [2, 36].
// ECMA-262 6.1.6.1.20 Number::toString ( x, radix ) (sec-numeric-types-number-tostring)
export NumberToRadixString(a: &Arena, x: f64, radix: i32): NumError!str from a {
    if radix < 2 || radix > 36 {
        fail NumRangeError
    }
    if radix == 10 {
        return try NumberToString(a, x)
    }
    if x != x {
        return "NaN"
    }
    if x == 0.0 {
        return "0"
    }
    var mag := x
    var neg := false
    if mag < 0.0 {
        neg = true
        mag = -mag
    }
    if math.IsInf(mag) {
        return if neg { "-Infinity" } else { "Infinity" }
    }
    // Extract exact IEEE-754 mantissa and binary exponent: mag = mant * 2^exp.
    bits64 := mag.Bits()
    raw_exp := Trunc[int]((bits64 >> 52) & 0x7FF)
    var mant := bits64 & 0x000F_FFFF_FFFF_FFFF
    var exp := 0
    if raw_exp == 0 {
        exp = -1074
    } else {
        mant = mant | (u64(1) << 52)
        exp = raw_exp - 1075
    }
    r64 := Trunc[u64](radix)

    // 1. Format integer part floor(mag) into stack buffer.
    var int_rev: [1040]u8 = [0; 1040]
    var int_len := 0
    var frac_mant: u64 = 0
    if exp >= 0 {
        var int_limbs: [17]u64 = [0; 17]
        limb_off := exp / 64
        bit_off := exp % 64
        int_limbs[limb_off] = mant << bit_off
        if bit_off > 0 {
            int_limbs[limb_off + 1] = mant >> (64 - bit_off)
        }
        var nlimbs := 17
        for nlimbs > 0 && int_limbs[nlimbs - 1] == 0 {
            nlimbs -= 1
        }
        for nlimbs > 0 {
            rem := DivModLimbs(mut int_limbs[0..17], nlimbs, r64)
            int_rev[int_len] = RadixDigitChar(rem)
            int_len += 1
            for nlimbs > 0 && int_limbs[nlimbs - 1] == 0 {
                nlimbs -= 1
            }
        }
    } else {
        s := -exp
        var int_val: u64 = 0
        if s < 53 {
            int_val = mant >> s
            frac_mant = mant & ((u64(1) << s) - 1)
        } else {
            frac_mant = mant
        }
        if int_val == 0 {
            int_rev[0] = 0x30
            int_len = 1
        } else {
            for int_val > 0 {
                rem := int_val % r64
                int_rev[int_len] = RadixDigitChar(rem)
                int_len += 1
                int_val = int_val / r64
            }
        }
    }

    // 2. Format shortest exact fractional digits using exact [v - lo_delta, v + hi_delta] interval in 2^shift.
    var frac_buf: [1200]u8 = [0; 1200]
    var frac_len := 0
    if exp < 0 && frac_mant != 0 {
        shift := (-exp) + 2
        var v: [18]u64 = [0; 18]
        var lo_delta: [18]u64 = [0; 18]
        var hi_delta: [18]u64 = [0; 18]
        var two_shift: [18]u64 = [0; 18]
        v[0] = frac_mant << 2
        lo_delta[0] = if mant == (u64(1) << 52) && exp > -1074 { 1 } else { 2 }
        hi_delta[0] = 2
        two_shift[shift / 64] = u64(1) << (shift % 64)
        even := (mant & 1) == 0

        for frac_len < 1200 {
            MulLimbs(mut v[0..18], r64)
            MulLimbs(mut lo_delta[0..18], r64)
            MulLimbs(mut hi_delta[0..18], r64)
            var digit := ExtractAndMaskShift(mut v[0..18], shift)

            // Check if current digit is within lower bound: v < lo_delta (or <= if even).
            lo_cmp := CmpLimbs18(v[0..18], lo_delta[0..18])
            lo_ok := if even { lo_cmp <= 0 } else { lo_cmp < 0 }

            // Compute v_plus_hi = v + hi_delta to check upper bound against 2^shift.
            var v_hi: [18]u64 = [0; 18]
            var carry: u64 = 0
            for k in 0..18 {
                add1 := math.AddCarry(v[k], hi_delta[k], carry)
                v_hi[k] = add1.sum
                carry = add1.carry
            }
            hi_cmp := CmpLimbs18(v_hi[0..18], two_shift[0..18])
            hi_ok := if even { hi_cmp >= 0 } else { hi_cmp > 0 }

            if lo_ok || hi_ok {
                if lo_ok && hi_ok {
                    // Pick whichever of digit vs digit + 1 is closer to midpoint 2^(shift - 1).
                    var two_v: [18]u64 = [0; 18]
                    for k in 0..18 {
                        two_v[k] = v[k] << 1
                        if k > 0 {
                            two_v[k] = two_v[k] | (v[k - 1] >> 63)
                        }
                    }
                    mid_cmp := CmpLimbs18(two_v[0..18], two_shift[0..18])
                    if mid_cmp > 0 || (mid_cmp == 0 && (digit & 1) != 0) {
                        digit += 1
                    }
                } else if hi_ok {
                    digit += 1
                }
                frac_buf[frac_len] = RadixDigitChar(digit)
                frac_len += 1
                break
            }
            frac_buf[frac_len] = RadixDigitChar(digit)
            frac_len += 1
        }
        // Trim any trailing '0's just in case.
        for frac_len > 0 && frac_buf[frac_len - 1] == 0x30 {
            frac_len -= 1
        }
    }

    // 3. Combine sign, integer digits, and optional '.' + fractional digits into arena string.
    sign_len := if neg { 1 } else { 0 }
    frac_part_len := if frac_len > 0 { 1 + frac_len } else { 0 }
    total := sign_len + int_len + frac_part_len
    var out := try a.Slice[u8](total)
    var p := 0
    if neg {
        out[p] = 0x2D
        p += 1
    }
    for i in 0..int_len {
        out[p] = int_rev[int_len - 1 - i]
        p += 1
    }
    if frac_len > 0 {
        out[p] = 0x2E
        p += 1
        for i in 0..frac_len {
            out[p] = frac_buf[i]
            p += 1
        }
    }
    s_res := str.From(out[0..total]) else { return "" }
    return s_res
}

/// Formats an f64 in fixed-point notation with `fraction_digits` (0..100) digits after the decimal point,
/// per ECMA-262 21.1.3.3 Number.prototype.toFixed. Returns NumRangeError if out of [0, 100].
// ECMA-262 21.1.3.3 Number.prototype.toFixed ( fractionDigits ) (sec-number.prototype.tofixed)
export ToFixed(a: &Arena, x: f64, fraction_digits: i32): NumError!str from a {
    // 3. Range check [0, 100] before finiteness check per ECMA-262 21.1.3.3.
    if fraction_digits < 0 || fraction_digits > 100 {
        fail NumRangeError
    }
    f := Cast[int](fraction_digits)
    // 4. Non-finite values return Number::toString.
    if !math.IsFinite(x) {
        return try NumberToString(a, x)
    }
    // 5-7. Sign handling: -0.0 is NOT < 0, so (-0.0).toFixed(0) == "0".
    var mag := x
    var neg := false
    if mag < 0.0 {
        neg = true
        mag = -mag
    }
    // 8. Values >= 10^21 delegate to Number::toString.
    if mag >= 1e21 {
        return try NumberToString(a, x)
    }
    // 9. Exact decimal rounding away from zero on half at f fraction digits.
    d := math.ExactDigits(mag, f, math.DigitMode.FractionHalfUp)
    var buf: [160]u8 = [0; 160]
    var pos := 0
    if neg {
        buf[pos] = 0x2D
        pos += 1
    }
    if d.len == 0 {
        buf[pos] = 0x30
        pos += 1
        if f > 0 {
            buf[pos] = 0x2E
            pos += 1
            for _ in 0..f {
                buf[pos] = 0x30
                pos += 1
            }
        }
        return try DupAscii(a, buf[0..160], pos)
    }
    dp := d.exp + 1
    if dp > 0 {
        m := if d.len < dp { d.len } else { dp }
        for i in 0..m {
            buf[pos] = d.digits[i]
            pos += 1
        }
        for _ in m..dp {
            buf[pos] = 0x30
            pos += 1
        }
        if f > 0 {
            buf[pos] = 0x2E
            pos += 1
            var written := 0
            if d.len > dp {
                rem := d.len - dp
                take := if rem < f { rem } else { f }
                for i in 0..take {
                    buf[pos] = d.digits[dp + i]
                    pos += 1
                }
                written = take
            }
            for _ in written..f {
                buf[pos] = 0x30
                pos += 1
            }
        }
    } else {
        buf[pos] = 0x30
        pos += 1
        if f > 0 {
            buf[pos] = 0x2E
            pos += 1
            lz := if -dp < f { -dp } else { f }
            for _ in 0..lz {
                buf[pos] = 0x30
                pos += 1
            }
            rem_f := f - lz
            take := if d.len < rem_f { d.len } else { rem_f }
            for i in 0..take {
                buf[pos] = d.digits[i]
                pos += 1
            }
            for _ in take..rem_f {
                buf[pos] = 0x30
                pos += 1
            }
        }
    }
    return try DupAscii(a, buf[0..160], pos)
}

/// Formats an f64 in exponential notation, per ECMA-262 21.1.3.2 Number.prototype.toExponential.
/// When `has_arg` is false (corresponding to `undefined`), uses shortest digits; otherwise requires
/// `fraction_digits` in [0, 100] (after checking finiteness) and returns NumRangeError otherwise.
// ECMA-262 21.1.3.2 Number.prototype.toExponential ( fractionDigits ) (sec-number.prototype.toexponential)
export ToExponential(a: &Arena, x: f64, fraction_digits: i32, has_arg: bool): NumError!str from a {
    // 4. Non-finite check comes before range check per ECMA-262 21.1.3.2.
    if !math.IsFinite(x) {
        return try NumberToString(a, x)
    }
    // 5. Range check when fractionDigits is provided.
    if has_arg && (fraction_digits < 0 || fraction_digits > 100) {
        fail NumRangeError
    }
    var mag := x
    var neg := false
    if mag < 0.0 {
        neg = true
        mag = -mag
    }
    var buf: [160]u8 = [0; 160]
    var pos := 0
    if neg {
        buf[pos] = 0x2D
        pos += 1
    }
    if mag == 0.0 {
        buf[pos] = 0x30
        pos += 1
        if has_arg && fraction_digits > 0 {
            buf[pos] = 0x2E
            pos += 1
            for _ in 0..Cast[int](fraction_digits) {
                buf[pos] = 0x30
                pos += 1
            }
        }
        buf[pos] = 0x65
        buf[pos + 1] = 0x2B
        buf[pos + 2] = 0x30
        return try DupAscii(a, buf[0..160], pos + 3)
    }
    if !has_arg {
        var digits: [17]u8 = [0; 17]
        d := math.ShortestDigitsInto(mut digits, mag)
        buf[pos] = digits[0]
        pos += 1
        if d.len > 1 {
            buf[pos] = 0x2E
            pos += 1
            for i in 1..d.len {
                buf[pos] = digits[i]
                pos += 1
            }
        }
        pos = WriteExponent(mut buf[0..160], pos, d.exp)
        return try DupAscii(a, buf[0..160], pos)
    }
    f := Cast[int](fraction_digits)
    d := math.ExactDigits(mag, f + 1, math.DigitMode.SignificantHalfUp)
    buf[pos] = d.digits[0]
    pos += 1
    if f > 0 {
        buf[pos] = 0x2E
        pos += 1
        take := if d.len - 1 < f { d.len - 1 } else { f }
        for i in 0..take {
            buf[pos] = d.digits[1 + i]
            pos += 1
        }
        for _ in take..f {
            buf[pos] = 0x30
            pos += 1
        }
    }
    pos = WriteExponent(mut buf[0..160], pos, d.exp)
    return try DupAscii(a, buf[0..160], pos)
}

/// Formats an f64 with `precision` significant digits (1..100), per ECMA-262 21.1.3.5
/// Number.prototype.toPrecision. When `has_arg` is false (`undefined`), delegates to NumberToString.
/// Returns NumRangeError if `has_arg` and `precision` is outside [1, 100] after checking finiteness.
// ECMA-262 21.1.3.5 Number.prototype.toPrecision ( precision ) (sec-number.prototype.toprecision)
export ToPrecision(a: &Arena, x: f64, precision: i32, has_arg: bool): NumError!str from a {
    // 2. If precision is undefined, return ToString(x).
    if !has_arg {
        return try NumberToString(a, x)
    }
    // 4. Non-finite check comes before range check per ECMA-262 21.1.3.5.
    if !math.IsFinite(x) {
        return try NumberToString(a, x)
    }
    // 5. Range check [1, 100].
    if precision < 1 || precision > 100 {
        fail NumRangeError
    }
    p := Cast[int](precision)
    var mag := x
    var neg := false
    if mag < 0.0 {
        neg = true
        mag = -mag
    }
    var buf: [160]u8 = [0; 160]
    var pos := 0
    if neg {
        buf[pos] = 0x2D
        pos += 1
    }
    if mag == 0.0 {
        buf[pos] = 0x30
        pos += 1
        if p > 1 {
            buf[pos] = 0x2E
            pos += 1
            for _ in 1..p {
                buf[pos] = 0x30
                pos += 1
            }
        }
        return try DupAscii(a, buf[0..160], pos)
    }
    d := math.ExactDigits(mag, p, math.DigitMode.SignificantHalfUp)
    e := d.exp
    // Build p-digit mantissa m (ExactDigits strips trailing zeros).
    var m: [100]u8 = [0x30; 100]
    copy_n := if d.len < p { d.len } else { p }
    for i in 0..copy_n {
        m[i] = d.digits[i]
    }
    // 10.c. Scientific notation when e < -6 or e >= p.
    if e < -6 || e >= p {
        buf[pos] = m[0]
        pos += 1
        if p > 1 {
            buf[pos] = 0x2E
            pos += 1
            for i in 1..p {
                buf[pos] = m[i]
                pos += 1
            }
        }
        pos = WriteExponent(mut buf[0..160], pos, e)
        return try DupAscii(a, buf[0..160], pos)
    }
    // 10.d. Fixed-point notation: e == p - 1 has no decimal point.
    if e == p - 1 {
        for i in 0..p {
            buf[pos] = m[i]
            pos += 1
        }
    } else if e >= 0 {
        for i in 0..e + 1 {
            buf[pos] = m[i]
            pos += 1
        }
        buf[pos] = 0x2E
        pos += 1
        for i in e + 1..p {
            buf[pos] = m[i]
            pos += 1
        }
    } else {
        // -6 <= e < 0: "0." + (-e - 1 zeros) + m[0..p].
        buf[pos] = 0x30
        buf[pos + 1] = 0x2E
        pos += 2
        for _ in 0..-e - 1 {
            buf[pos] = 0x30
            pos += 1
        }
        for i in 0..p {
            buf[pos] = m[i]
            pos += 1
        }
    }
    return try DupAscii(a, buf[0..160], pos)
}
