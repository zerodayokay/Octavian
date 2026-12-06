// Why: Implements the `BigInt(value)` call-only constructor and static bit-truncation helpers `BigInt.asIntN` and `BigInt.asUintN`.
// What: `BigIntNative`, `AsIntNNative`, `AsUintNNative`.
// How: Rejects `new BigInt(...)` with `TypeError`, coerces arguments via `ToPrimitive`/`ToIndex`/`ToBigInt`, reloads frame arguments across potential collections, and computes signed/unsigned N-bit wrapping via scratch-arena limb buffers.

import oct_heap.word
import oct_object.bigint
import oct_object.string
import oct_object.tuning
import oct_object.value
import runtime
import std.math

// ECMA-262 21.2.1.1 BigInt (sec-bigint-constructor-number-value)
/// The native of BigInt: `BigInt(value)` over the frame at `fp`; refuses `new BigInt(...)` with TypeError.
export BigIntNative(env: mut runtime.Env, fp: u64): word.Value {
    // 1. If NewTarget is not undefined, throw a TypeError exception.
    if !word.IsUndefined(runtime.NewTargetArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "BigInt is not a constructor")
    }
    // 2. Let prim be ? ToPrimitive(value, number).
    prim := runtime.ToPrimitive(env, runtime.Arg(&*env, fp, 0), runtime.Hint.Number)
    if word.IsSentinel(prim) {
        return prim
    }
    // 3. If prim is a Number, return ? NumberToBigInt(prim).
    if word.IsNumber(prim) {
        return FromNumberWord(env, prim)
    }
    // 4. Otherwise, return ? ToBigInt(prim).
    return ToBigIntFromPrim(env, prim)
}

/// Reads limb count, sign, low limb, and top limb of BigInt `idx`.
ReadAsNMeta(s: &string.StrHeap, idx: u32): (n: u64, neg: bool, low_limb: u64, top_limb: u64) {
    cl := bigint.Cells(c: s.c, bt: &*s.bt)
    n := cl.LimbCount(idx)
    neg := cl.IsNegative(idx)
    if n == 0 {
        return (n: 0, neg: false, low_limb: 0, top_limb: 0)
    }
    return (n: n, neg: neg, low_limb: cl.Limb(idx, n, 0), top_limb: cl.Limb(idx, n, n -% 1))
}

/// Core implementation of BigInt.asIntN (`signed = true`) and BigInt.asUintN (`signed = false`).
AsNBits(env: mut runtime.Env, bits: u64, bi: word.Value, signed: bool): word.Value {
    idx := word.RefIndex(bi)
    meta := ReadAsNMeta(&*env.s, idx)
    n := meta.n
    neg := meta.neg
    low_limb := meta.low_limb
    top_limb := meta.top_limb
    if bits == 0 || n == 0 {
        return ZeroBigInt(env)
    }
    top_bits := Trunc[u64](64 - math.LeadingZeros64(top_limb))
    bit_len := (n -% 1) *% 64 +% top_bits
    if !neg {
        if (signed && bit_len < bits) || (!signed && bit_len <= bits) {
            return bi
        }
    } else if signed && bit_len < bits {
        return bi
    }
    // Past maximum limb bit limit: negative asUintN always exceeds BigIntMaxLimbs; signed already returned above.
    if bits > tuning.BigIntMaxLimbs *% 64 {
        if signed {
            return bi
        }
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Maximum BigInt size exceeded")
    }
    total_limbs := (bits +% 63) / 64
    rem := Cast[int](bits % 64)
    top_mask := if rem == 0 { 0xFFFF_FFFF_FFFF_FFFF } else { (u64(1) << rem) - 1 }
    sign_bit_pos := Cast[int]((bits -% 1) % 64)
    // Single-limb width (`1 <= bits <= 64`): computed without scratch allocation.
    if total_limbs == 1 {
        m := low_limb & top_mask
        if neg {
            if m == 0 {
                return ZeroBigInt(env)
            }
            mod := (0 -% m) & top_mask
            if signed && ((mod >> sign_bit_pos) & 1) != 0 {
                mag: [1]u64 = [m]
                return NewBigIntWord(env, true, mag[..])
            }
            mag: [1]u64 = [mod]
            return NewBigIntWord(env, false, mag[..])
        }
        if signed && ((m >> sign_bit_pos) & 1) != 0 {
            neg_mag: [1]u64 = [(0 -% m) & top_mask]
            return NewBigIntWord(env, true, neg_mag[..])
        }
        mag: [1]u64 = [m]
        return NewBigIntWord(env, false, mag[..])
    }
    // Use a call-scoped scratch sub-arena so temporary limb buffers are released on return.
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    tl := Cast[int](total_limbs)
    m_buf := sc.Slice[u64](tl) else {
        return runtime.InternalIn(env)
    }
    m_buf.Fill(0)
    copy_n := if n < total_limbs { n } else { total_limbs }
    if !LoadBigIntLimbs(&*env.s, idx, copy_n, m_buf) {
        return runtime.InternalIn(env)
    }
    m_buf[tl - 1] = m_buf[tl - 1] & top_mask
    if bigint.NormLen(m_buf[..]) == 0 {
        return ZeroBigInt(env)
    }
    if !neg {
        if !signed || ((m_buf[tl - 1] >> sign_bit_pos) & 1) == 0 {
            return NewBigIntWord(env, false, m_buf[..])
        }
        for i in 0..tl {
            m_buf[i] = ~m_buf[i]
        }
        m_buf[tl - 1] = m_buf[tl - 1] & top_mask
        _ = bigint.AddLimb(m_buf, 1)
        return NewBigIntWord(env, true, m_buf[..])
    }
    mod_buf := sc.Slice[u64](tl) else {
        return runtime.InternalIn(env)
    }
    for i in 0..tl {
        mod_buf[i] = ~m_buf[i]
    }
    mod_buf[tl - 1] = mod_buf[tl - 1] & top_mask
    _ = bigint.AddLimb(mod_buf, 1)
    if signed && ((mod_buf[tl - 1] >> sign_bit_pos) & 1) != 0 {
        return NewBigIntWord(env, true, m_buf[..])
    }
    return NewBigIntWord(env, false, mod_buf[..])
}

/// Converts a `ToIndex` result word (`Int32` or integral `Double` in `[0, 2^53 - 1]`) to `u64`.
IndexBits(w: word.Value): u64 {
    if word.IsInt32(w) {
        return Cast[u64](word.UnboxInt32(w))
    }
    return Cast[u64](value.NumberValue(w))
}

// ECMA-262 21.2.2.1 BigInt.asIntN (sec-bigint.asintn)
/// The native of `BigInt.asIntN(bits, bigint)`: 2's-complement wrap to `bits` bits, signed.
export AsIntNNative(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Set bits to ? ToIndex(bits).
    bits_w := runtime.ToIndex(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(bits_w) {
        return bits_w
    }
    bits := IndexBits(bits_w)
    // 2. Set bigint to ? ToBigInt(bigint) (re-read from frame after ToIndex).
    bi := ToBigInt(env, runtime.Arg(&*env, fp, 1))
    if word.IsSentinel(bi) {
        return bi
    }
    // 3-4. Modulo 2^bits signed.
    return AsNBits(env, bits, bi, true)
}

// ECMA-262 21.2.2.2 BigInt.asUintN (sec-bigint.asuintn)
/// The native of `BigInt.asUintN(bits, bigint)`: 2's-complement wrap to `bits` bits, unsigned.
export AsUintNNative(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Set bits to ? ToIndex(bits).
    bits_w := runtime.ToIndex(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(bits_w) {
        return bits_w
    }
    bits := IndexBits(bits_w)
    // 2. Set bigint to ? ToBigInt(bigint) (re-read from frame after ToIndex).
    bi := ToBigInt(env, runtime.Arg(&*env, fp, 1))
    if word.IsSentinel(bi) {
        return bi
    }
    // 3. Return ℤ(ℝ(bigint) modulo 2^bits).
    return AsNBits(env, bits, bi, false)
}
