// Why: DataView, JS property stores and bulk typed-array operations must agree on rounding.
// What: The scalar encoders for clamped bytes, binary16 and binary32 and the binary16 decoder.
// How: Round once from the binary64 input. Keep signed zeros and canonicalize NaNs.

import std.math

// ECMA-262 7.1.14 ToUint8Clamp (sec-touint8clamp)
/// Converts JS Number `n` to clamped unsigned 8-bit integer.
export ToUint8Clamp(n: f64): u8 {
    // 2. If number is NaN, return +0. 3. If number <= 0, return +0. 4. If number >= 255, return 255.
    if math.IsNan(n) || n <= 0.0 {
        return 0
    }
    if n >= 255.0 {
        return 255
    }
    // 5-9. Round half to even.
    f := math.Floor(n)
    b := Cast[u8](f)
    if f + 0.5 < n {
        return b +% 1
    }
    if n < f + 0.5 {
        return b
    }
    if (b & 1) != 0 {
        return b +% 1
    }
    return b
}

/// Decodes IEEE 754 binary16 `h` to `f64` (exact for every value; NaNs preserve NaN-ness for `word.Box`).
export Float16ToF64(h: u16): f64 {
    sign := u64((h >> 15) & 1) << 63
    exp := u64((h >> 10) & 0x1F)
    mant := u64(h & 0x3FF)
    if exp == 0 {
        if mant == 0 {
            return f64.FromBits(sign)
        }
        var m := mant
        var e: u64 = 1009
        for (m & 0x400) == 0 {
            m = m << 1
            e = e -% 1
        }
        return f64.FromBits(sign | (e << 52) | ((m & 0x3FF) << 42))
    }
    if exp == 31 {
        if mant == 0 {
            return f64.FromBits(sign | 0x7FF0_0000_0000_0000)
        }
        return math.Nan
    }
    return f64.FromBits(sign | ((exp +% 1008) << 52) | (mant << 42))
}

/// Encodes `f64` `x` to IEEE 754 binary16 with roundTiesToEven directly from binary64 bits (no double-rounding).
export F64ToFloat16(x: f64): u16 {
    b := x.Bits()
    sign := Trunc[u16]((b >> 48) & 0x8000)
    exp := Cast[int]((b >> 52) & 0x7FF)
    mant := b & 0x000F_FFFF_FFFF_FFFF
    if exp == 0x7FF {
        if mant != 0 {
            return 0x7E00
        }
        return sign | 0x7C00
    }
    if exp == 0 {
        return sign
    }
    unbiased := exp - 1023
    if unbiased < -25 {
        return sign
    }
    if unbiased > 15 {
        return sign | 0x7C00
    }
    sig53 := (u64(1) << 52) | mant
    if unbiased >= -14 {
        half_bit := u64(1) << 41
        rem := sig53 & ((u64(1) << 42) -% 1)
        var q := sig53 >> 42
        if rem > half_bit || (rem == half_bit && (q & 1) != 0) {
            q = q +% 1
        }
        var out_exp := unbiased + 15
        if q == 2048 {
            q = 1024
            out_exp += 1
        }
        if out_exp >= 31 {
            return sign | 0x7C00
        }
        return sign | (Trunc[u16](out_exp) << 10) | Trunc[u16](q & 0x3FF)
    }
    // Subnormal or underflow range: unbiased in [-25, -15].
    shift := 28 - unbiased
    q_sub := sig53 >> shift
    mask := (u64(1) << shift) -% 1
    rem_sub := sig53 & mask
    half_sub := u64(1) << (shift - 1)
    var rounded := q_sub
    if rem_sub > half_sub || (rem_sub == half_sub && (rounded & 1) != 0) {
        rounded = rounded +% 1
    }
    return sign | Trunc[u16](rounded)
}

/// Encodes `f64` `x` to IEEE 754 binary32 bits with canonical quiet NaN and overflow-to-infinity (no Cast panic).
export F64ToF32Bits(x: f64): u32 {
    if math.IsNan(x) {
        return 0x7FC0_0000
    }
    sign_bit := Trunc[u32]((x.Bits() >> 32) & 0x8000_0000)
    if x == 0.0 {
        return sign_bit
    }
    if math.IsInf(x) || math.Abs(x) >= f64.FromBits(0x47EF_FFFF_F000_0000) {
        return sign_bit | 0x7F80_0000
    }
    return Cast[f32](x).Bits()
}
