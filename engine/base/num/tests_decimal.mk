// Tests of the compile-time decimal tables and integer formatting (decimal.mk, I4), against a naive
// one-digit-per-division reference written here.

/// The reference: the decimal digits of `v`, `-` first when negative, into `out`; returns the byte count.
DecRef(out: mut [DecimalWordsCap]u8, v: i64): int {
    var rev: [DecimalWordsCap]u8 = [0; DecimalWordsCap]
    var n := 0
    var x := if v < 0 { Cast[u64](-v) } else { Cast[u64](v) }
    for {
        rev[n] = 0x30 + Trunc[u8](x % 10)
        n += 1
        x = x / 10
        if x == 0 {
            break
        }
    }
    var pos := 0
    if v < 0 {
        out[0] = 0x2D
        pos = 1
    }
    for i in 0..n {
        out[pos] = rev[n - 1 - i]
        pos += 1
    }
    return pos
}

/// True when the packed words `d` hold exactly the reference digits of `v`, with zero bytes after them.
DecMatches(d: DecimalWords, v: i64): bool {
    var want: [DecimalWordsCap]u8 = [0; DecimalWordsCap]
    n := DecRef(mut want, v)
    if d.len != n {
        return false
    }
    for i in 0..DecimalWordsCap {
        w := if i < 8 { d.lo } else { d.hi }
        got := Trunc[u8](w >> (Cast[u64](i % 8) * 8))
        if got != want[i] {
            return false
        }
    }
    return true
}

test "I4 SmallIntDigits holds the digits of every integer 0..1023, built at compile time" {
    Assert(SmallIntDigits.Len() == Cast[int](SmallIntCount))
    for v in 0..Cast[int](SmallIntCount) {
        d := DecimalWords(lo: u64(SmallIntDigits[v]), hi: 0, len: SmallIntLen(Cast[u32](v)))
        Assert(DecMatches(d, Cast[i64](v)))
    }
    Assert(SmallIntDigits[0] == 0x30)
    // "1023" little-endian: '1' in the low byte.
    Assert(SmallIntDigits[1023] == 0x3332_3031)
}

test "I4 Int32Decimal at the table edge, the powers of ten and the int32 limits" {
    // The negatives of eight and more digits put the sign and the digits across both words.
    edges: [32]i32 = [
        0, 1, 9, 10, 99, 100, 999, 1000, 1022, 1023, 1024, 1025, 9999, 10000, 99999999, 100000000, 999999999,
        1000000000, 2147483647, -1, -9, -10, -1023, -1024, -9999999, -10000000, -99999999, -100000000, -999999999,
        -1000000000, -2147483647, -2147483648,
    ]
    for v in edges {
        Assert(DecMatches(Int32Decimal(v), i64(v)))
    }
}

test "I4 Int32Decimal agrees with the reference on 20,000 pseudo-random int32 values" {
    var s: u64 = 0x9E37_79B9_7F4A_7C15
    for _ in 0..20_000 {
        s = s ^ (s << 13)
        s = s ^ (s >> 7)
        s = s ^ (s << 17)
        v := Cast[i32](Cast[i64](Trunc[u32](s)) - 2147483648)
        Assert(DecMatches(Int32Decimal(v), i64(v)))
        // Small magnitudes too, where the table path and the pair path meet.
        small := Cast[i32](Cast[i64](s % 4096) - 2048)
        Assert(DecMatches(Int32Decimal(small), i64(small)))
    }
}

test "I4 DecimalLen64 and WriteDecimalDigits up to 2^64 - 1" {
    Assert(DecimalLen64(0) == 1)
    Assert(DecimalLen64(999_999_999) == 9)
    Assert(DecimalLen64(1_000_000_000) == 10)
    Assert(DecimalLen64(9_007_199_254_740_991) == 16)
    Assert(DecimalLen64(18_446_744_073_709_551_615) == 20)
    var buf: [24]u8 = [0; 24]
    WriteDecimalDigits(mut buf[0..24], 20, 18_446_744_073_709_551_615)
    want := "18446744073709551615".AsBytes()
    for i in 0..20 {
        Assert(buf[i] == want[i])
    }
}
