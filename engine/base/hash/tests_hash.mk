// Why: Verifies `Secret` construction, SipHash-1-3 truncation, secret independence, float normalization, and identity hash invariants.
// What: Unit tests for `Layer`, `Secret`, `Sip13Bytes`, `MixF64`, and `NextIdentityHash`.
// How: Checks `Sip13Bytes` against `std.hash.Sip13`, verifies unrelated outputs across distinct secrets, and checks non-zero low-16-bit draws across `IdentityHashState`.

import bits
import std.hash

test "hash layer and Secret constructors" {
    Assert(Layer() == 2)

    s1 := Secret.New(0x0706_0504_0302_0100, 0x0F0E_0D0C_0B0A_0908)
    Assert(s1.k0 == 0x0706_0504_0302_0100)
    Assert(s1.k1 == 0x0F0E_0D0C_0B0A_0908)

    key_bytes: [16]u8 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
    s3 := Secret.FromBytes(key_bytes[0..16]).Must()
    Assert(s3.k0 == s1.k0 && s3.k1 == s1.k1)
    Assert(Secret.FromBytes(key_bytes[0..15]).IsNone())

    hk := HashKey.Of(0x0706_0504_0302_0100, 0x0F0E_0D0C_0B0A_0908)
    Assert(Sip13WithHashKey(b"abc", hk) == Sip13Bytes(b"abc", s1))
}

test "hash Sip13 truncation matches low 32 bits of std.hash.Sip13" {
    s := Secret.New(0x0706_0504_0302_0100, 0x0F0E_0D0C_0B0A_0908)
    msg := b"hello, octavian!"
    full := hash.Sip13(msg, s.AsHashKey())
    trunc := Sip13Bytes(msg, s)
    Assert(trunc == bits.Low32(full))
    Assert(Sip13Bytes64(msg, s) == full)
    Assert(Sip13Str("hello, octavian!", s) == trunc)

    // Empty input
    full_empty := hash.Sip13(b"", s.AsHashKey())
    Assert(Sip13Bytes(b"", s) == bits.Low32(full_empty))
}

test "hash two different secrets give unrelated hashes (HS1, HS2)" {
    s1 := Secret.New(0x1111_2222_3333_4444, 0x5555_6666_7777_8888)
    s2 := Secret.New(0x9999_AAAA_BBBB_CCCC, 0xDDDD_EEEE_FFFF_0001)

    keys := ["alpha", "beta", "gamma", "length", "__proto__", "0", "4294967295"]
    var same_count := 0
    for k in keys {
        h1 := Sip13Str(k, s1)
        h2 := Sip13Str(k, s2)
        if h1 == h2 {
            same_count += 1
        }
    }
    Assert(same_count == 0)

    var int_same := 0
    for i in 0..64 {
        u := Cast[u64](i)
        if MixU64(u, s1) == MixU64(u, s2) {
            int_same += 1
        }
        if MixI32(Cast[i32](i - 32), s1) == MixI32(Cast[i32](i - 32), s2) {
            int_same += 1
        }
    }
    Assert(int_same == 0)
}

test "hash MixF64 normalizes -0.0 and NaNs (HS2)" {
    s := Secret.New(0x1234_5678_9ABC_DEF0, 0x0FED_CBA9_8765_4321)

    pos_zero := 0.0
    neg_zero := -0.0
    Assert(pos_zero.Bits() != neg_zero.Bits())
    Assert(MixF64(pos_zero, s) == MixF64(neg_zero, s))
    Assert(MixF64(pos_zero, s) == MixU64(0, s))

    nan1 := f64.FromBits(0x7FF8_0000_0000_0001)
    nan2 := f64.FromBits(0xFFF8_1234_5678_9ABC)
    nan3 := f64.FromBits(0x7FF0_0000_0000_0001)
    h_nan := MixF64(nan1, s)
    Assert(MixF64(nan2, s) == h_nan)
    Assert(MixF64(nan3, s) == h_nan)

    Assert(MixF64(1.0, s) != MixF64(-1.0, s))
    Assert(MixU32(42, s) == MixU64(42, s))
    Assert(MixI32(-1, s) == MixU64(0xFFFF_FFFF, s))
}

test "hash HS3 identity hash generator non-zero low-16 and distinctness" {
    s1 := Secret.New(0xAAAA_BBBB_CCCC_DDDD, 0x1111_2222_3333_4444)
    s2 := Secret.New(0x5555_6666_7777_8888, 0x9999_0000_AAAA_BBBB)

    var st_a := IdentityHashState.New(0, s1)
    var st_b := IdentityHashState.New(1, s1)
    var st_other := IdentityHashState.New(0, s2)

    // Draw 100,000 hashes (expected ~1.5 hits where raw SipHash low 16 bits == 0)
    // and assert invariant (h & 0xFFFF) != 0 on every single draw.
    for i in 0..100000 {
        h := NextIdentityHash(mut st_a, s1)
        Assert(h != 0)
        Assert((h & 0xFFFF) != 0)
        if i < 100 {
            hb := NextIdentityHash(mut st_b, s1)
            ho := NextIdentityHash(mut st_other, s2)
            Assert((hb & 0xFFFF) != 0)
            Assert((ho & 0xFFFF) != 0)
            Assert(h != hb)
            Assert(h != ho)
        }
    }
    Assert(st_a.counter == 100000)

    // Determinism for same seed & secret
    var st_rep1 := IdentityHashState.FromSeed(42)
    var st_rep2 := IdentityHashState.FromSeed(42)
    for _ in 0..16 {
        Assert(NextIdentityHash(mut st_rep1, s1) == NextIdentityHash(mut st_rep2, s1))
    }
}
