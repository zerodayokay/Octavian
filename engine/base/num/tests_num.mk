// Why: Verifies `oct_base.num` whitespace handling, parsing, formatting, round-trips, and range-error paths.
// What: Unit tests for `Layer`, `StringToNumber`, `ParseFloatPrefix`, `ParseInt`, `NumericLiteralValue`, `NumberToString`, `NumberToStringInto`, `NumberToRadixString`, `ToFixed`, `ToExponential`, and `ToPrecision`.
// How: Covers ECMA-262 grammar edge cases, subnormals, random round-trips, large digit strings, and out-of-range error values.

import std.math

SameFloatBits(a: f64, b: f64): bool {
    if a != a && b != b {
        return true
    }
    return a.Bits() == b.Bits()
}

// Builds prefix + count copies of ch + suffix in arena a.
MakeRepeatedStr(a: &Arena, prefix: str, ch: u8, count: int, suffix: str): OutOfMemory!str from a {
    total := prefix.Len() + count + suffix.Len()
    var buf := try a.Slice[u8](total)
    var pos := 0
    for i in 0..prefix.Len() {
        buf[pos] = prefix.Byte(i)
        pos += 1
    }
    for _ in 0..count {
        buf[pos] = ch
        pos += 1
    }
    for i in 0..suffix.Len() {
        buf[pos] = suffix.Byte(i)
        pos += 1
    }
    return str.From(buf[0..total]) else { "" }
}

// Deterministic xorshift64* PRNG for round-trip tests.
NextRng(state: mut u64): u64 {
    var x := *state
    x = x ^ (x >> 12)
    x = x ^ (x << 25)
    x = x ^ (x >> 27)
    *state = x
    return x *% 0x2545_F491_4F6C_DD1D
}

test "num layer and StringToNumber whitespace and grammar forms" (sys: &System) {
    Assert(Layer() == 2)

    // Empty and all ECMA-262 WhiteSpace / LineTerminator code points -> +0.0
    Assert(SameFloatBits(StringToNumber(""), 0.0))
    Assert(SameFloatBits(StringToNumber(" \t\n\r\x0B\x0C "), 0.0))
    Assert(SameFloatBits(StringToNumber("\u{00A0}\u{1680}\u{2000}\u{200A}\u{2028}\u{2029}\u{202F}\u{205F}\u{3000}\u{FEFF}"), 0.0))
    Assert(StringToNumber("\u{00A0}  42.5 \u{2028}\u{FEFF}") == 42.5)

    // Infinity (exact case only)
    Assert(SameFloatBits(StringToNumber("Infinity"), math.Inf))
    Assert(SameFloatBits(StringToNumber("+Infinity"), math.Inf))
    Assert(SameFloatBits(StringToNumber("-Infinity"), -math.Inf))
    Assert(math.IsNan(StringToNumber("infinity")))
    Assert(math.IsNan(StringToNumber("inf")))
    Assert(math.IsNan(StringToNumber("NaN")))
    Assert(math.IsNan(StringToNumber("nan")))

    // Non-decimal integer literals (no signs, no '_')
    Assert(StringToNumber("0xFF") == 255.0)
    Assert(StringToNumber("0X10") == 16.0)
    Assert(StringToNumber("0o77") == 63.0)
    Assert(StringToNumber("0O10") == 8.0)
    Assert(StringToNumber("0b1010") == 10.0)
    Assert(StringToNumber("0B1111") == 15.0)
    Assert(math.IsNan(StringToNumber("+0x10")))
    Assert(math.IsNan(StringToNumber("-0x10")))
    Assert(math.IsNan(StringToNumber("0x")))
    Assert(math.IsNan(StringToNumber("0x1_0")))
    Assert(math.IsNan(StringToNumber("0o8")))
    Assert(math.IsNan(StringToNumber("0b2")))

    // Decimal, signed zeros, subnormals, overflow, invalid syntax
    Assert(SameFloatBits(StringToNumber("-0"), -0.0))
    Assert(SameFloatBits(StringToNumber("-0.0"), -0.0))
    Assert(SameFloatBits(StringToNumber("+0"), 0.0))
    Assert(SameFloatBits(StringToNumber("-1e-400"), -0.0))
    Assert(SameFloatBits(StringToNumber("1e-1000"), 0.0))
    Assert(SameFloatBits(StringToNumber("-1e-1000"), -0.0))
    Assert(SameFloatBits(StringToNumber("1e400"), math.Inf))
    Assert(SameFloatBits(StringToNumber("-1e400"), -math.Inf))
    Assert(StringToNumber("077") == 77.0)
    Assert(StringToNumber(".5") == 0.5)
    Assert(StringToNumber("5.") == 5.0)
    Assert(StringToNumber("5e-1") == 0.5)
    Assert(math.IsNan(StringToNumber("1_000")))
    Assert(math.IsNan(StringToNumber("1e")))
    Assert(math.IsNan(StringToNumber(".")))
    Assert(math.IsNan(StringToNumber("+")))
    Assert(math.IsNan(StringToNumber("12px")))

    // Hex rounding boundary above 2^53: 2^53 + 1 rounds to 2^53 (even), 2^53 + 3 rounds to 2^53 + 4
    Assert(StringToNumber("0x20000000000001") == 9007199254740992.0)
    Assert(StringToNumber("0x20000000000003") == 9007199254740996.0)
    huge_hex := try MakeRepeatedStr(sys.arena, "0x1", 0x30, 256, "")
    Assert(SameFloatBits(StringToNumber(huge_hex), math.Inf))
}

test "num ParseFloatPrefix" {
    Assert(ParseFloatPrefix("  \u{2003}3.14159abc") == 3.14159)
    Assert(ParseFloatPrefix("1.5e") == 1.5)
    Assert(ParseFloatPrefix("1.5e+") == 1.5)
    Assert(ParseFloatPrefix("1.5e-2x") == 0.015)
    Assert(ParseFloatPrefix(".25px") == 0.25)
    Assert(ParseFloatPrefix("5.px") == 5.0)
    Assert(SameFloatBits(ParseFloatPrefix("-0.0abc"), -0.0))
    Assert(SameFloatBits(ParseFloatPrefix("-1e-400x"), -0.0))
    Assert(SameFloatBits(ParseFloatPrefix("1e400x"), math.Inf))
    Assert(SameFloatBits(ParseFloatPrefix("-1e400x"), -math.Inf))
    Assert(SameFloatBits(ParseFloatPrefix("InfinityAndBeyond"), math.Inf))
    Assert(SameFloatBits(ParseFloatPrefix("+Infinity1"), math.Inf))
    Assert(SameFloatBits(ParseFloatPrefix("-Infinity1"), -math.Inf))
    Assert(math.IsNan(ParseFloatPrefix("Inf")))
    Assert(math.IsNan(ParseFloatPrefix("infinity")))
    Assert(math.IsNan(ParseFloatPrefix("NaN")))
    Assert(math.IsNan(ParseFloatPrefix("")))
    Assert(math.IsNan(ParseFloatPrefix("  +")))
    Assert(math.IsNan(ParseFloatPrefix("  .")))
    Assert(ParseFloatPrefix("0x10") == 0.0)
}

test "num ParseInt across radices and arbitrary precision above 2^53" (sys: &System) {
    Assert(ParseInt("  \u{FEFF}42", 0) == 42.0)
    Assert(ParseInt("0xFF", 0) == 255.0)
    Assert(ParseInt("0X1a", 16) == 26.0)
    Assert(ParseInt("-0x10", 0) == -16.0)
    Assert(ParseInt("0x10", 10) == 0.0)
    Assert(ParseInt("010", 0) == 10.0)
    Assert(SameFloatBits(ParseInt("-0", 10), -0.0))
    Assert(SameFloatBits(ParseInt("-0a", 10), -0.0))
    Assert(SameFloatBits(ParseInt("-0x10", 10), -0.0))
    Assert(math.IsNan(ParseInt("", 10)))
    Assert(math.IsNan(ParseInt("  ", 10)))
    Assert(math.IsNan(ParseInt("0x", 16)))
    Assert(math.IsNan(ParseInt("0x", 0)))
    Assert(math.IsNan(ParseInt("abc", 10)))
    Assert(math.IsNan(ParseInt("10", 1)))
    Assert(math.IsNan(ParseInt("10", 37)))
    Assert(math.IsNan(ParseInt("+", 10)))

    // Radix 2..36 boundary
    for r in 2..37 {
        Assert(ParseInt("10", Cast[i32](r)) == Cast[f64](r))
    }
    Assert(ParseInt("z", 36) == 35.0)
    Assert(ParseInt("ZZ", 36) == 1295.0)

    // Exact rounding above 2^53 in decimal (2^53 + 1 -> 2^53, 2^53 + 3 -> 2^53 + 4)
    Assert(ParseInt("9007199254740992", 10) == 9007199254740992.0)
    Assert(ParseInt("9007199254740993", 10) == 9007199254740992.0)
    Assert(ParseInt("9007199254740995", 10) == 9007199254740996.0)

    // Arbitrary-length decimal matching StringToNumber past 100 digits
    Assert(ParseInt("100000000000000000000000000000000000000000", 10) == 1e41)
    Assert(ParseInt("-100000000000000000000000000000000000000000", 10) == -1e41)
    big_dec_pos := try MakeRepeatedStr(sys.arena, "1", 0x30, 310, "")
    big_dec_neg := try MakeRepeatedStr(sys.arena, "-1", 0x30, 310, "")
    big_b36 := try MakeRepeatedStr(sys.arena, "", 0x7A, 200, "")
    Assert(SameFloatBits(ParseInt(big_dec_pos, 10), math.Inf))
    Assert(SameFloatBits(ParseInt(big_dec_neg, 10), -math.Inf))
    Assert(SameFloatBits(ParseInt(big_b36, 36), math.Inf))
}

test "num NumericLiteralValue separators and Annex B octals" (sys: &System) {
    Assert(NumericLiteralValue("0") == 0.0)
    Assert(NumericLiteralValue("1_000_000") == 1000000.0)
    Assert(NumericLiteralValue("1_2.3_4e1_0") == 12.34e10)
    Assert(NumericLiteralValue(".5_0") == 0.5)
    Assert(NumericLiteralValue("5_0.") == 50.0)
    Assert(NumericLiteralValue("0xFF_FF") == 65535.0)
    Assert(NumericLiteralValue("0o7_7") == 63.0)
    Assert(NumericLiteralValue("0b1010_0101") == 165.0)

    // Annex B.1.1 legacy octal and non-octal decimal
    Assert(NumericLiteralValue("077") == 63.0)
    Assert(NumericLiteralValue("00") == 0.0)
    Assert(NumericLiteralValue("08") == 8.0)
    Assert(NumericLiteralValue("078") == 78.0)

    // Invalid separator placements
    Assert(math.IsNan(NumericLiteralValue("1__0")))
    Assert(math.IsNan(NumericLiteralValue("10_")))
    Assert(math.IsNan(NumericLiteralValue("_10")))
    Assert(math.IsNan(NumericLiteralValue("0_1")))
    Assert(math.IsNan(NumericLiteralValue("0x_1")))
    Assert(math.IsNan(NumericLiteralValue("0x1_")))
    Assert(math.IsNan(NumericLiteralValue("1._0")))
    Assert(math.IsNan(NumericLiteralValue("1_.0")))
    Assert(math.IsNan(NumericLiteralValue("1e_2")))

    // Long (>1024 char) literal without allocating
    long_lit := try MakeRepeatedStr(sys.arena, "0.", 0x30, 1200, "1e1201")
    Assert(NumericLiteralValue(long_lit) == 1.0)
    long_int := try MakeRepeatedStr(sys.arena, "1", 0x30, 1200, "e-1200")
    Assert(NumericLiteralValue(long_int) == 1.0)
    long_frac := try MakeRepeatedStr(sys.arena, "1.", 0x30, 1100, "5")
    Assert(NumericLiteralValue(long_frac) == 1.0)

    // Additional ECMA-262 NumericLiteral edge cases
    Assert(NumericLiteralValue("008") == 8.0)
    Assert(NumericLiteralValue("1.e1") == 10.0)
    Assert(NumericLiteralValue("1.2e+3_4") == 1.2e34)
    Assert(math.IsNan(NumericLiteralValue("")))
    Assert(math.IsNan(NumericLiteralValue(".")))
    Assert(math.IsNan(NumericLiteralValue("00.5")))
    Assert(math.IsNan(NumericLiteralValue("01e2")))
    // A NonOctalDecimalIntegerLiteral is a DecimalIntegerLiteral (12.9.3): it takes a fraction and
    // an exponent; a LegacyOctalIntegerLiteral takes neither, and neither takes a separator.
    Assert(NumericLiteralValue("08.5") == 8.5)
    Assert(NumericLiteralValue("08e1") == 80.0)
    Assert(NumericLiteralValue("08.") == 8.0)
    Assert(NumericLiteralValue("0009.5e1") == 95.0)
    Assert(NumericLiteralValue("09.2_5E-1") == 0.925)
    Assert(NumericLiteralValue("080.5") == 80.5)
    Assert(math.IsNan(NumericLiteralValue("07.5")))
    Assert(math.IsNan(NumericLiteralValue("07e1")))
    Assert(math.IsNan(NumericLiteralValue("08.5_")))
    Assert(math.IsNan(NumericLiteralValue("08e")))
    Assert(math.IsNan(NumericLiteralValue("07_7")))
    Assert(math.IsNan(NumericLiteralValue("08_9")))
    Assert(math.IsNan(NumericLiteralValue("1._2")))
    Assert(math.IsNan(NumericLiteralValue("1_.2")))
    Assert(math.IsNan(NumericLiteralValue("._1")))
    Assert(math.IsNan(NumericLiteralValue(".e1")))
    Assert(math.IsNan(NumericLiteralValue("1.2e+")))
    Assert(math.IsNan(NumericLiteralValue("1.2e+_3")))
}

test "num NumberToString ECMA-262 6.1.6.1.20" (sys: &System) {
    a := sys.arena
    Assert((try NumberToString(a, 0.0 / 0.0)) == "NaN")
    Assert((try NumberToString(a, 0.0)) == "0")
    Assert((try NumberToString(a, -0.0)) == "0")
    Assert((try NumberToString(a, math.Inf)) == "Infinity")
    Assert((try NumberToString(a, -math.Inf)) == "-Infinity")
    Assert((try NumberToString(a, 42.0)) == "42")
    Assert((try NumberToString(a, -42.5)) == "-42.5")
    Assert((try NumberToString(a, 1e20)) == "100000000000000000000")
    Assert((try NumberToString(a, 1e21)) == "1e+21")
    Assert((try NumberToString(a, 1.23e21)) == "1.23e+21")
    Assert((try NumberToString(a, 0.000001)) == "0.000001")
    Assert((try NumberToString(a, 0.0000001)) == "1e-7")
    Assert((try NumberToString(a, 1.23e-7)) == "1.23e-7")
    Assert((try NumberToString(a, f64.FromBits(1))) == "5e-324")
    Assert((try NumberToString(a, f64.FromBits(0x7FEF_FFFF_FFFF_FFFF))) == "1.7976931348623157e+308")
}

/// The longest Number::toString output: a sign, "0.", five zeros and 17 significant digits.
const NumberStringMax: int = 25

/// True when NumberToStringInto writes exactly `want` for `x` into the caller's buffer.
IntoIs(x: f64, want: str): bool {
    var buf: [NumberStringCap]u8 = [0; NumberStringCap]
    n := NumberToStringInto(mut buf, x)
    got := str.From(buf[0..n]) else {
        return false
    }
    return got == want
}

/// True when NumberToStringInto writes `x` in at most NumberStringMax bytes that StringToNumber, an independent
/// parser, reads back as `x` (NaN as "NaN").
IntoRoundTrips(x: f64): bool {
    var buf: [NumberStringCap]u8 = [0; NumberStringCap]
    n := NumberToStringInto(mut buf, x)
    s := str.From(buf[0..n]) else {
        return false
    }
    if x != x {
        return s == "NaN"
    }
    return n <= NumberStringMax && StringToNumber(s) == x
}

test "num NumberToStringInto writes Number::toString into the caller's buffer for every number class" {
    // NaN, both zeros, both infinities (steps 1 to 4).
    Assert(IntoIs(0.0 / 0.0, "NaN") && IntoIs(f64.FromBits(0xFFF8_0000_0000_0001), "NaN"))
    Assert(IntoIs(0.0, "0") && IntoIs(-0.0, "0") && IntoIs(math.Inf, "Infinity") && IntoIs(-math.Inf, "-Infinity"))
    // Integers (step 6): past 2^32, to 2^53 and past it, where digits run out and zeros pad to 21 places.
    Assert(IntoIs(4294967295.0, "4294967295") && IntoIs(4294967296.0, "4294967296") && IntoIs(-7.0, "-7"))
    Assert(IntoIs(9007199254740991.0, "9007199254740991") && IntoIs(9007199254740992.0, "9007199254740992"))
    Assert(IntoIs(-9007199254740992.0, "-9007199254740992") && IntoIs(18446744073709551616.0, "18446744073709552000"))
    Assert(IntoIs(1e20, "100000000000000000000") && IntoIs(123456789012345680000.0, "123456789012345680000"))
    // Fractions (steps 7 and 8), down to 1e-6.
    Assert(IntoIs(1.5, "1.5") && IntoIs(-123.456, "-123.456") && IntoIs(0.1 + 0.2, "0.30000000000000004"))
    Assert(IntoIs(1.0 / 3.0, "0.3333333333333333") && IntoIs(0.000001, "0.000001") && IntoIs(0.000001234, "0.000001234"))
    // Exponents of both signs (steps 9 and 10), one digit and many, to both ends of the doubles.
    Assert(IntoIs(1e21, "1e+21") && IntoIs(1.23e21, "1.23e+21") && IntoIs(1e-7, "1e-7") && IntoIs(-1.5e-7, "-1.5e-7"))
    Assert(IntoIs(f64.FromBits(1), "5e-324") && IntoIs(f64.FromBits(0x0010_0000_0000_0000), "2.2250738585072014e-308"))
    Assert(IntoIs(-f64.FromBits(0x7FEF_FFFF_FFFF_FFFF), "-1.7976931348623157e+308"))
    // The two longest forms: a negative 17-digit exponential (24 bytes) and a negative 17-digit "0.00000ddd" (25).
    var buf: [NumberStringCap]u8 = [0; NumberStringCap]
    Assert(NumberToStringInto(mut buf, -f64.FromBits(0x7FEF_FFFF_FFFF_FFFF)) == 24)
    Assert(NumberToStringInto(mut buf, -0.0000012345678901234567) == NumberStringMax)
    // 20,000 doubles from a fixed sequence over every exponent and both signs, NaNs and infinities among them.
    var s: u64 = 0x9E37_79B9_7F4A_7C15
    for _ in 0..20_000 {
        s = s *% 6364136223846793005 +% 1442695040888963407
        Assert(IntoRoundTrips(f64.FromBits(s)))
    }
}

test "num BI5 round trips over random doubles subnormals and powers of two" (sys: &System) {
    a := sys.arena

    // Every power of two from 2^-1074 to 2^1023
    for e in -1074..1024 {
        x := math.LdExp(1.0, e)
        s := try NumberToString(a, x)
        rt := StringToNumber(s)
        Assert(rt.Bits() == x.Bits())

        nx := -x
        ns := try NumberToString(a, nx)
        nrt := StringToNumber(ns)
        Assert(nrt.Bits() == nx.Bits())
    }

    // Subnormal boundaries
    subnormals: [8]u64 = [
        1,
        2,
        3,
        0x0007_FFFF_FFFF_FFFF,
        0x000F_FFFF_FFFF_FFFE,
        0x000F_FFFF_FFFF_FFFF,
        0x0010_0000_0000_0000,
        0x0010_0000_0000_0001,
    ]
    for bits in subnormals {
        x := f64.FromBits(bits)
        s := try NumberToString(a, x)
        Assert(StringToNumber(s).Bits() == bits)
    }

    // 2000 random finite doubles
    var rng: u64 = 0x1234_5678_9ABC_DEF1
    for _ in 0..2000 {
        w := NextRng(mut rng)
        x := f64.FromBits(w)
        if !math.IsFinite(x) || x == 0.0 {
            continue
        }
        s := try NumberToString(a, x)
        rt := StringToNumber(s)
        Assert(rt.Bits() == x.Bits())
    }
}

test "num NumberToRadixString 2..36" (sys: &System) {
    a := sys.arena
    Assert((try NumberToRadixString(a, 255.0, 16)) == "ff")
    Assert((try NumberToRadixString(a, -255.0, 16)) == "-ff")
    Assert((try NumberToRadixString(a, -0.0, 2)) == "0")
    Assert((try NumberToRadixString(a, 0.5, 2)) == "0.1")
    Assert((try NumberToRadixString(a, 10.25, 2)) == "1010.01")
    Assert((try NumberToRadixString(a, 1295.0, 36)) == "zz")
    Assert((try NumberToRadixString(a, 0.0 / 0.0, 16)) == "NaN")
    Assert((try NumberToRadixString(a, math.Inf, 2)) == "Infinity")
    Assert((try NumberToRadixString(a, -math.Inf, 36)) == "-Infinity")

    // Range errors return NumRangeError without panicking.
    var err_low := false
    _ = NumberToRadixString(a, 1.0, 1) else e {
        match e {
            NumRangeError { err_low = true }
            _ {}
        }
        ""
    }
    Assert(err_low)
    var err_high := false
    _ = NumberToRadixString(a, 1.0, 37) else e {
        match e {
            NumRangeError { err_high = true }
            _ {}
        }
        ""
    }
    Assert(err_high)

    // Every radix 2..36 round-trips integers cleanly via ParseInt
    for r in 2..37 {
        ri := Cast[i32](r)
        s := try NumberToRadixString(a, 123456.0, ri)
        Assert(ParseInt(s, ri) == 123456.0)
    }

    // Smallest subnormal in binary has 1074 fractional digits
    min_sub := f64.FromBits(1)
    bin_sub := try NumberToRadixString(a, min_sub, 2)
    Assert(bin_sub.Len() == 1076)

    // Boundary values across radices (1 - 2^-53, max finite f64, subnormal in radix 3/36)
    near_one := f64.FromBits(0x3FEF_FFFF_FFFF_FFFF)
    Assert((try NumberToRadixString(a, near_one, 2)).Len() == 55)
    Assert((try NumberToRadixString(a, near_one, 16)) == "0.fffffffffffff8")
    Assert((try NumberToRadixString(a, near_one, 36)).Len() > 2)
    max_f64 := f64.FromBits(0x7FEF_FFFF_FFFF_FFFF)
    Assert((try NumberToRadixString(a, max_f64, 16)).Len() == 256)
    Assert((try NumberToRadixString(a, min_sub, 3)).Len() > 2)
}

test "num ToFixed ToExponential ToPrecision boundaries" (sys: &System) {
    a := sys.arena

    // ToFixed
    Assert((try ToFixed(a, 123.456, 0)) == "123")
    Assert((try ToFixed(a, 123.456, 2)) == "123.46")
    Assert((try ToFixed(a, 0.5, 0)) == "1")
    Assert((try ToFixed(a, 2.5, 0)) == "3")
    Assert((try ToFixed(a, -2.5, 0)) == "-3")
    Assert((try ToFixed(a, 1.25, 1)) == "1.3")
    Assert((try ToFixed(a, 1.005, 2)) == "1.00")
    Assert((try ToFixed(a, 1e20, 100)).Len() == 122)
    Assert((try ToFixed(a, -0.0, 2)) == "0.00")
    Assert((try ToFixed(a, -0.1, 0)) == "-0")
    Assert((try ToFixed(a, 0.0001, 2)) == "0.00")
    Assert((try ToFixed(a, 1e21, 2)) == "1e+21")
    Assert((try ToFixed(a, math.Inf, 0)) == "Infinity")
    Assert((try ToFixed(a, 0.0 / 0.0, 0)) == "NaN")
    var tf_neg := false
    _ = ToFixed(a, 1.0, -1) else e {
        match e {
            NumRangeError { tf_neg = true }
            _ {}
        }
        ""
    }
    Assert(tf_neg)
    var tf_hi := false
    _ = ToFixed(a, 1.0, 101) else e {
        match e {
            NumRangeError { tf_hi = true }
            _ {}
        }
        ""
    }
    Assert(tf_hi)
    var tf_nan := false
    _ = ToFixed(a, 0.0 / 0.0, -1) else e {
        match e {
            NumRangeError { tf_nan = true }
            _ {}
        }
        ""
    }
    Assert(tf_nan)

    // ToExponential
    Assert((try ToExponential(a, 0.0, 0, false)) == "0e+0")
    Assert((try ToExponential(a, -0.0, 2, true)) == "0.00e+0")
    Assert((try ToExponential(a, 77.1234, 0, false)) == "7.71234e+1")
    Assert((try ToExponential(a, 77.1234, 2, true)) == "7.71e+1")
    Assert((try ToExponential(a, -0.00456, 1, true)) == "-4.6e-3")
    Assert((try ToExponential(a, 9.95, 1, true)) == "9.9e+0")
    Assert((try ToExponential(a, 9.96, 1, true)) == "1.0e+1")
    Assert((try ToExponential(a, 1.25, 1, true)) == "1.3e+0")
    Assert((try ToExponential(a, 0.0 / 0.0, -1, true)) == "NaN")
    Assert((try ToExponential(a, -math.Inf, 200, true)) == "-Infinity")
    var te_neg := false
    _ = ToExponential(a, 1.0, -1, true) else e {
        match e {
            NumRangeError { te_neg = true }
            _ {}
        }
        ""
    }
    Assert(te_neg)
    var te_hi := false
    _ = ToExponential(a, 1.0, 101, true) else e {
        match e {
            NumRangeError { te_hi = true }
            _ {}
        }
        ""
    }
    Assert(te_hi)

    // ToPrecision
    Assert((try ToPrecision(a, 123.456, 0, false)) == "123.456")
    Assert((try ToPrecision(a, 123.456, 2, true)) == "1.2e+2")
    Assert((try ToPrecision(a, 123.456, 4, true)) == "123.5")
    Assert((try ToPrecision(a, 123.456, 8, true)) == "123.45600")
    Assert((try ToPrecision(a, 0.0, 3, true)) == "0.00")
    Assert((try ToPrecision(a, -0.0, 1, true)) == "0")
    Assert((try ToPrecision(a, 0.00000123, 2, true)) == "0.0000012")
    Assert((try ToPrecision(a, 0.000000123, 2, true)) == "1.2e-7")
    Assert((try ToPrecision(a, 2.5, 1, true)) == "3")
    Assert((try ToPrecision(a, 0.0000009999, 3, true)) == "0.00000100")
    Assert((try ToPrecision(a, 0.0 / 0.0, 0, true)) == "NaN")
    Assert((try ToPrecision(a, math.Inf, 101, true)) == "Infinity")
    var tp_lo := false
    _ = ToPrecision(a, 1.0, 0, true) else e {
        match e {
            NumRangeError { tp_lo = true }
            _ {}
        }
        ""
    }
    Assert(tp_lo)
    var tp_hi := false
    _ = ToPrecision(a, 1.0, 101, true) else e {
        match e {
            NumRangeError { tp_hi = true }
            _ {}
        }
        ""
    }
    Assert(tp_hi)
}

/// 2^53 - 1, the largest integer the integral fast path formats.
const IntFastMax: i64 = 9007199254740991

test "num OCT-VX-27 integral fast path writes exactly the integer's decimal digits below 2^53" (sys: &System) {
    // Signs, zeros and the 2^53 boundary on both sides (2^53 itself takes the shortest-digits path).
    Assert(IntoIs(0.0, "0") && IntoIs(-0.0, "0") && IntoIs(1.0, "1") && IntoIs(-1.0, "-1") && IntoIs(10.0, "10"))
    Assert(IntoIs(100.0, "100") && IntoIs(-2147483648.0, "-2147483648") && IntoIs(2147483648.0, "2147483648"))
    Assert(IntoIs(9007199254740991.0, "9007199254740991") && IntoIs(-9007199254740991.0, "-9007199254740991"))
    Assert(IntoIs(9007199254740992.0, "9007199254740992") && IntoIs(9007199254740994.0, "9007199254740994"))
    // Non-integral values next to integers keep their fraction (the largest half-integer, and 2^52 + 0.5).
    Assert(IntoIs(4503599627370495.5, "4503599627370495.5") && IntoIs(-0.5, "-0.5") && IntoIs(2.5, "2.5"))
    // 20,000 integers of every magnitude below 2^53 against the integer formatter, an independent path.
    var s: u64 = 0x2545_F491_4F6C_DD1D
    for k in 0..20_000 {
        s = s *% 6364136223846793005 +% 1442695040888963407
        // Spread the magnitudes: shift by 0..53 bits so small and large integers are both common.
        mag := Cast[i64]((s >> 11) >> (s % 54)) % (IntFastMax + 1)
        v := if (k & 1) == 0 { mag } else { -mag }
        want := sys.arena.Fmt("{v}", (v: v)).Must()
        Assert(IntoIs(Cast[f64](v), if v == 0 { "0" } else { want }))
    }
}
