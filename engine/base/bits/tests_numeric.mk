// Why: Every half-precision payload can reach the runtime through a DataView.
// What: Check all encodings, including both zeros, subnormals and infinities.
// How: Decode to binary64 and round back once. Only NaN payloads may change.

const HalfExponent: u16 = 0x7c00
const HalfFraction: u16 = 0x03ff
const CanonicalHalfNaN: u16 = 0x7e00
const HalfPatterns: u32 = 1 << 16

test "binary16 round trips every bit pattern and normalizes NaN" {
    for i in 0..HalfPatterns {
        b := Trunc[u16](i)
        is_nan := (b & HalfExponent) == HalfExponent && (b & HalfFraction) != 0
        Assert(F64ToFloat16(Float16ToF64(b)) == if is_nan { CanonicalHalfNaN } else { b })
    }
}
