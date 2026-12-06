// Why: BigInt literals, string-to-BigInt coercion, exact Number comparisons, and all
// unary/binary BigInt operators require runtime execution with limb-limit and poll checks.
// What: ParseBigIntLiteral, StringToBigIntOpt, BigIntUnary, BigIntBinary,
// BigIntSignedCmp, and BigIntCompareF64.
// How: enforces BigIntMaxLimbs as RangeError, polls TermPending on long loops, and keeps
// all BigInt heap operands rooted across allocations.

import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.word
import oct_object.bigint
import oct_object.tuning
import oct_platform.wide
import stdmath = std.math

const BiPollMask: int = 4095
const BiDecChunkBase: u64 = 10_000_000_000_000_000_000
const BiDecDigitsPerChunk: int = 19
const BiMaxDecDigits: int = 323_228_497
const BiEmptyLimbs: [0]u64 = []

error BiInterrupted
error BiTooBig
error BiSyntax
type BiParseError = OutOfMemory | BiInterrupted | BiTooBig | BiSyntax

/// Maps an `oct_object.bigint.BigIntError` to a JS error sentinel (never a panic, G1).
BigIntErrToJs(env: mut Env, err: bigint.BigIntError): word.Value {
    return match err {
        bigint.BigIntTooBig { ThrowIn(env, ErrorKind.RangeError, "Maximum BigInt size exceeded") }
        bigint.BigIntDivideByZero { ThrowIn(env, ErrorKind.RangeError, "Division by zero") }
        OutOfMemory { Fault(env, OutOfMemory) }
    }
}

/// Allocates a small signed single-limb BigInt (`-1`, `0`, `1`, etc.).
MakeSmallBigInt(env: mut Env, neg: bool, mag_val: u64): word.Value {
    var h := HeapOf(mut *env.s)
    if mag_val == 0 {
        idx := bigint.NewBigInt(mut h, false, BiEmptyLimbs[..]) else err {
            return BigIntErrToJs(env, err)
        }
        return word.EncodeBigIntUnchecked(idx)
    }
    limbs: [1]u64 = [mag_val]
    idx := bigint.NewBigInt(mut h, neg, limbs[..]) else err {
        return BigIntErrToJs(env, err)
    }
    return word.EncodeBigIntUnchecked(idx)
}

/// Materializes constant pool entry `k` for `Op.LdConst` when `RayRt.Const` returned `Fallback` (e.g. `ConstTag.BigInt`).
LoadConstAt(env: mut Env, fp: u64, k: u32): word.Value {
    var sc := env.scratch.Sub() else {
        return Fault(env, OutOfMemory)
    }
    defer sc.Free()
    raw := CopyBigIntConstBlob(&*env, fp, k, &sc) else {
        return InternalIn(env)
    }
    return ParseBigIntLiteral(env, raw)
}

CopyBigIntConstBlob(env: &Env, fp: u64, k: u32, sc: &Arena): ?[]u8 from sc {
    img := FrameImage(&*env.code, &*env.vs, fp) else {
        return none
    }
    bytes := img.Bytes()
    consts := RayRt.Consts(bytes)
    at := lumen.ImageConstBytes * Cast[int](k)
    tag := consts.Get(at + ConstTagAt) else {
        return none
    }
    if !IsTag(*tag, lumen.ConstTag.BigInt) {
        return none
    }
    blob := ConstBlob(bytes, k) else {
        return none
    }
    out := sc.Slice[u8](blob.Len()) else {
        return none
    }
    (mut out[..]).CopyFrom(blob)
    return some(out[..])
}

/// Parses a `ConstTag.BigInt` literal payload (`raw`, trailing `n` already stripped, `'_'` allowed, `0x`/`0o`/`0b`/dec).
export ParseBigIntLiteral(env: mut Env, raw: []u8): word.Value {
    var sc := env.scratch.Sub() else {
        return Fault(env, OutOfMemory)
    }
    defer sc.Free()
    // Strip numeric separators `_` into a clean slice before parsing.
    clean := sc.Slice[u8](raw.Len()) else {
        return Fault(env, OutOfMemory)
    }
    var n := 0
    for i in 0..raw.Len() {
        b := raw[i]
        if b != 0x5F {
            clean[n] = b
            n += 1
        }
    }
    parsed := ParseBigIntScratch(&*env, &sc, clean[0..n], false) else err {
        return match err {
            BiInterrupted { word.Term }
            BiTooBig { ThrowIn(env, ErrorKind.RangeError, "Maximum BigInt size exceeded") }
            BiSyntax { ThrowIn(env, ErrorKind.SyntaxError, "Invalid BigInt literal") }
            OutOfMemory { Fault(env, OutOfMemory) }
        }
    }
    var h := HeapOf(mut *env.s)
    idx := bigint.NewBigInt(mut h, parsed.neg, parsed.mag) else err {
        return BigIntErrToJs(env, err)
    }
    return word.EncodeBigIntUnchecked(idx)
}

/// ECMA-262 7.1.14 StringToBigInt for `==` and `<`: returns `some(BigInt word)`, `none` on syntax error,
/// or `some(sentinel)` on RangeError / Term / OOM.
export StringToBigIntOpt(env: mut Env, s_word: word.Value): ?word.Value {
    flat := env.s.Flatten(word.RefIndex(s_word)) else {
        return some(Fault(env, OutOfMemory))
    }
    var sc := env.scratch.Sub() else {
        return some(Fault(env, OutOfMemory))
    }
    defer sc.Free()
    cl := env.s.Cells()
    span := cl.SpanOf(flat) else {
        return none
    }
    raw := sc.Slice[u8](Cast[int](span.len)) else {
        return some(Fault(env, OutOfMemory))
    }
    cl.ReadBytes(span.idx, span.size, span.off, mut raw[..])
    parsed := ParseBigIntScratch(&*env, &sc, raw[..], true) else err {
        return match err {
            BiSyntax { none }
            BiInterrupted { some(word.Term) }
            BiTooBig { some(ThrowIn(env, ErrorKind.RangeError, "Maximum BigInt size exceeded")) }
            OutOfMemory { some(Fault(env, OutOfMemory)) }
        }
    }
    var h := HeapOf(mut *env.s)
    idx := bigint.NewBigInt(mut h, parsed.neg, parsed.mag) else err {
        return some(BigIntErrToJs(env, err))
    }
    return some(word.EncodeBigIntUnchecked(idx))
}

BiDigitVal(c: u8, radix: i32): i32 {
    var d: i32 = -1
    if c >= 0x30 && c <= 0x39 {
        d = Trunc[i32](c - 0x30)
    } else if c >= 0x41 && c <= 0x5A {
        d = Trunc[i32](c - 0x41) + 10
    } else if c >= 0x61 && c <= 0x7A {
        d = Trunc[i32](c - 0x61) + 10
    }
    return if d < 0 || d >= radix { -1 } else { d }
}

BiWsLenAt(b: []u8, i: int): int {
    n := b.Len()
    if i < 0 || i >= n {
        return 0
    }
    c0 := b[i]
    if (c0 >= 0x09 && c0 <= 0x0D) || c0 == 0x20 {
        return 1
    }
    if c0 == 0xC2 && i + 1 < n && b[i + 1] == 0xA0 {
        return 2
    }
    if i + 2 >= n {
        return 0
    }
    c1 := b[i + 1]
    c2 := b[i + 2]
    if c0 == 0xE1 && c1 == 0x9A && c2 == 0x80 {
        return 3
    }
    if c0 == 0xE2 && c1 == 0x80 && ((c2 >= 0x80 && c2 <= 0x8A) || c2 == 0xA8 || c2 == 0xA9 || c2 == 0xAF) {
        return 3
    }
    if c0 == 0xE2 && c1 == 0x81 && c2 == 0x9F {
        return 3
    }
    if c0 == 0xE3 && c1 == 0x80 && c2 == 0x80 {
        return 3
    }
    if c0 == 0xEF && c1 == 0xBB && c2 == 0xBF {
        return 3
    }
    return 0
}

BiWsLenBefore(b: []u8, end: int): int {
    if end <= 0 || end > b.Len() {
        return 0
    }
    c_last := b[end - 1]
    if (c_last >= 0x09 && c_last <= 0x0D) || c_last == 0x20 {
        return 1
    }
    if end >= 2 && b[end - 2] == 0xC2 && c_last == 0xA0 {
        return 2
    }
    if end >= 3 && BiWsLenAt(b, end - 3) == 3 {
        return 3
    }
    return 0
}

BiMul1InPlace(x: mut []u64, k: u64): u64 {
    var c: u64 = 0
    for i in 0..x.Len() {
        p := wide.MulWide(x[i], k)
        t := stdmath.AddCarry(p.lo, c, 0)
        x[i] = t.sum
        c = p.hi +% t.carry
    }
    return c
}

ParseBigIntScratch(env: &Env, sc: &Arena, bytes: []u8, allow_ws_sign: bool): BiParseError!(neg: bool, mag: []u64) from sc {
    var start := 0
    var end := bytes.Len()
    if allow_ws_sign {
        for start < end {
            step := BiWsLenAt(bytes, start)
            if step == 0 {
                break
            }
            start += step
        }
        for end > start {
            step := BiWsLenBefore(bytes, end)
            if step == 0 {
                break
            }
            end -= step
        }
        if start == end {
            empty := try sc.Slice[u64](0)
            return (neg: false, mag: empty[..])
        }
    } else if start == end {
        fail BiSyntax
    }
    // Non-decimal integer literal: 0b/0B, 0o/0O, 0x/0X (unsigned only).
    if end - start >= 2 && bytes[start] == 0x30 {
        p := bytes[start + 1]
        var bpd := 0
        if p == 0x62 || p == 0x42 {
            bpd = 1
        } else if p == 0x6F || p == 0x4F {
            bpd = 3
        } else if p == 0x78 || p == 0x58 {
            bpd = 4
        }
        if bpd > 0 {
            dstart := start + 2
            if dstart >= end {
                fail BiSyntax
            }
            radix := Trunc[i32](1 << bpd)
            for i in dstart..end {
                if (i & BiPollMask) == BiPollMask && TermPending(env) {
                    fail BiInterrupted
                }
                if BiDigitVal(bytes[i], radix) < 0 {
                    fail BiSyntax
                }
            }
            var nz := dstart
            for nz < end && bytes[nz] == 0x30 {
                nz += 1
            }
            if nz == end {
                empty := try sc.Slice[u64](0)
                return (neg: false, mag: empty[..])
            }
            first_d := Trunc[u32](BiDigitVal(bytes[nz], radix))
            top_bits := 32 - stdmath.LeadingZeros32(first_d)
            total_bits := Trunc[u64](end - nz - 1) *% Trunc[u64](bpd) +% Trunc[u64](top_bits)
            nlimbs := (total_bits +% 63) / 64
            if nlimbs > tuning.BigIntMaxLimbs {
                fail BiTooBig
            }
            mag := try sc.Slice[u64](Cast[int](nlimbs))
            mag.Fill(0)
            var limb_idx := 0
            var bit_pos := 0
            var acc: u64 = 0
            var pos := end
            var count := 0
            for pos > nz {
                pos -= 1
                if (count & BiPollMask) == BiPollMask && TermPending(env) {
                    fail BiInterrupted
                }
                d := Trunc[u64](BiDigitVal(bytes[pos], radix))
                acc = acc | (d << bit_pos)
                bit_pos += bpd
                if bit_pos >= 64 {
                    mag[limb_idx] = acc
                    limb_idx += 1
                    bit_pos -= 64
                    acc = if bit_pos > 0 { d >> (bpd - bit_pos) } else { 0 }
                }
                count += 1
            }
            if acc != 0 && limb_idx < mag.Len() {
                mag[limb_idx] = acc
            }
            return (neg: false, mag: mag[..])
        }
    }
    var neg := false
    var dstart := start
    if allow_ws_sign {
        if bytes[start] == 0x2B {
            dstart += 1
        } else if bytes[start] == 0x2D {
            neg = true
            dstart += 1
        }
    }
    if dstart >= end {
        fail BiSyntax
    }
    for i in dstart..end {
        if (i & BiPollMask) == BiPollMask && TermPending(env) {
            fail BiInterrupted
        }
        if bytes[i] < 0x30 || bytes[i] > 0x39 {
            fail BiSyntax
        }
    }
    var nz := dstart
    for nz < end && bytes[nz] == 0x30 {
        nz += 1
    }
    if nz == end {
        empty := try sc.Slice[u64](0)
        return (neg: false, mag: empty[..])
    }
    ndigits := end - nz
    if ndigits > BiMaxDecDigits {
        fail BiTooBig
    }
    nchunks := (ndigits + BiDecDigitsPerChunk - 1) / BiDecDigitsPerChunk
    max_limbs := nchunks + 1
    out := try sc.Slice[u64](max_limbs)
    out.Fill(0)
    var mlen := 0
    var pos := nz
    var step_c := 0
    for pos < end {
        if (step_c & BiPollMask) == BiPollMask && TermPending(env) {
            fail BiInterrupted
        }
        rem := end - pos
        take := if rem >= BiDecDigitsPerChunk { BiDecDigitsPerChunk } else { rem }
        var chunk: u64 = 0
        var mult: u64 = 1
        for k in 0..take {
            chunk = chunk *% 10 +% u64(bytes[pos + k] - 0x30)
            mult = mult *% 10
        }
        c1 := BiMul1InPlace(mut out[0..mlen], mult)
        c2 := bigint.AddLimb(mut out[0..mlen], chunk)
        carry := c1 +% c2
        if carry != 0 {
            if Trunc[u64](mlen + 1) > tuning.BigIntMaxLimbs {
                fail BiTooBig
            }
            out[mlen] = carry
            mlen += 1
        }
        pos += take
        step_c += 1
    }
    norm := bigint.NormLen(out[0..mlen])
    if Trunc[u64](norm) > tuning.BigIntMaxLimbs {
        fail BiTooBig
    }
    return (neg: neg && norm > 0, mag: out[0..norm])
}

/// Unary BigInt operators (`Neg`, `BitNot`, `Inc`, `Dec`) per ECMA-262 6.1.6.2.1..2.
export BigIntUnary(env: mut Env, op: ops.Op, x_word: word.Value): word.Value {
    x_idx := word.RefIndex(x_word)
    var h0 := HeapOf(mut *env.s)
    cl := bigint.CellsOf(&h0)
    nx := cl.LimbCount(x_idx)
    xneg := cl.IsNegative(x_idx)
    if op == ops.Op.Neg {
        if nx == 0 {
            return word.EncodeBigIntUnchecked(x_idx)
        }
        var sc := env.scratch.Sub() else {
            return Fault(env, OutOfMemory)
        }
        defer sc.Free()
        xs := sc.Slice[u64](Cast[int](nx)) else {
            return Fault(env, OutOfMemory)
        }
        if !cl.LoadLimbs(x_idx, nx, xs) {
            return InternalIn(env)
        }
        var h := HeapOf(mut *env.s)
        idx := bigint.NewBigInt(mut h, !xneg, xs[..]) else err {
            return BigIntErrToJs(env, err)
        }
        return word.EncodeBigIntUnchecked(idx)
    }
    // BitNot (~x = -(x + 1n)), Inc (x + 1n), Dec (x - 1n): adjust magnitude by 1 with sign.
    var add_one := false
    var res_neg := xneg
    if op == ops.Op.BitNot {
        // ~x = -(x + 1): if x >= 0 -> -(|x| + 1); if x < 0 -> +(|x| - 1)
        if !xneg {
            add_one = true
            res_neg = true
        } else {
            add_one = false
            res_neg = false
        }
    } else if op == ops.Op.Inc {
        if !xneg {
            add_one = true
            res_neg = false
        } else {
            add_one = false
            res_neg = true
        }
    } else {
        // Dec: x - 1
        if nx == 0 {
            return MakeSmallBigInt(env, true, 1)
        }
        if xneg {
            add_one = true
            res_neg = true
        } else {
            add_one = false
            res_neg = false
        }
    }
    var sc := env.scratch.Sub() else {
        return Fault(env, OutOfMemory)
    }
    defer sc.Free()
    lx := Cast[int](nx)
    out := sc.Slice[u64](lx + 1) else {
        return Fault(env, OutOfMemory)
    }
    out.Fill(0)
    if lx > 0 && !cl.LoadLimbs(x_idx, nx, mut out[0..lx]) {
        return InternalIn(env)
    }
    if add_one {
        if lx == 0 {
            out[0] = 1
        } else {
            c := bigint.AddLimb(mut out[0..lx], 1)
            out[lx] = c
        }
    } else if lx > 0 {
        _ = bigint.SubLimb(mut out[0..lx], 1)
    }
    var h := HeapOf(mut *env.s)
    idx := bigint.NewBigInt(mut h, res_neg, out[..]) else err {
        return BigIntErrToJs(env, err)
    }
    return word.EncodeBigIntUnchecked(idx)
}

/// Binary BigInt operators (`Add`, `Sub`, `Mul`, `Div`, `Mod`, `Exp`, `BitAnd`, `BitOr`, `BitXor`, `Shl`, `Sar`, `Shr`).
export BigIntBinary(env: mut Env, op: ops.Op, a_word: word.Value, b_word: word.Value): word.Value {
    if op == ops.Op.Shr {
        return ThrowIn(env, ErrorKind.TypeError, "BigInts have no unsigned right shift, use >> instead")
    }
    a := word.RefIndex(a_word)
    b := word.RefIndex(b_word)
    if op == ops.Op.Add || op == ops.Op.Sub || op == ops.Op.Mul || op == ops.Op.Div || op == ops.Op.Mod {
        var h := HeapOf(mut *env.s)
        res := match op {
            ops.Op.Add { bigint.Add(mut h, env.scratch, a, b) }
            ops.Op.Sub { bigint.Subtract(mut h, env.scratch, a, b) }
            ops.Op.Mul { bigint.Multiply(mut h, env.scratch, a, b) }
            ops.Op.Div { bigint.Divide(mut h, env.scratch, a, b) }
            _ { bigint.Remainder(mut h, env.scratch, a, b) }
        } else err {
            return BigIntErrToJs(env, err)
        }
        return word.EncodeBigIntUnchecked(res)
    }
    if op == ops.Op.Exp {
        return BigIntExp(env, a, b)
    }
    if op == ops.Op.Shl || op == ops.Op.Sar {
        return BigIntShift(env, op == ops.Op.Shl, a, b)
    }
    return BigIntBitwise(env, op, a, b)
}

// ECMA-262 6.1.6.2.3 BigInt::exponentiate (sec-numeric-types-bigint-exponentiate)
BigIntExp(env: mut Env, a: u32, b: u32): word.Value {
    var h0 := HeapOf(mut *env.s)
    cl := bigint.CellsOf(&h0)
    na := cl.LimbCount(a)
    nb := cl.LimbCount(b)
    aneg := cl.IsNegative(a)
    bneg := cl.IsNegative(b)
    // 1. If exponent < 0n, throw a RangeError exception.
    if bneg {
        return ThrowIn(env, ErrorKind.RangeError, "Exponent must be positive")
    }
    // 2. If exponent == 0n, return 1n (including 0n ** 0n === 1n).
    if nb == 0 {
        return MakeSmallBigInt(env, false, 1)
    }
    // Base 0n -> 0n.
    if na == 0 {
        return MakeSmallBigInt(env, false, 0)
    }
    // Base +1n or -1n -> +/-1n.
    if na == 1 && cl.Limb(a, 1, 0) == 1 {
        odd := (cl.Limb(b, nb, 0) & 1) != 0
        return MakeSmallBigInt(env, aneg && odd, 1)
    }
    // |a| >= 2 and b >= 1: exponent must fit in <= 64 * BigIntMaxLimbs bits.
    max_bits := tuning.BigIntMaxLimbs *% 64
    if nb > 1 {
        return ThrowIn(env, ErrorKind.RangeError, "Maximum BigInt size exceeded")
    }
    exp := cl.Limb(b, 1, 0)
    if exp > max_bits {
        return ThrowIn(env, ErrorKind.RangeError, "Maximum BigInt size exceeded")
    }
    res_neg := aneg && ((exp & 1) != 0)
    var sc := env.scratch.Sub() else {
        return Fault(env, OutOfMemory)
    }
    defer sc.Free()
    // Estimate bit length of base to reject guaranteed BG2 overflow upfront.
    top_a := cl.Limb(a, na, na -% 1)
    base_bits := (na -% 1) *% 64 +% Cast[u64](64 - stdmath.LeadingZeros64(top_a))
    if base_bits > 1 && (base_bits -% 1) > max_bits / exp {
        return ThrowIn(env, ErrorKind.RangeError, "Maximum BigInt size exceeded")
    }
    var base := sc.Slice[u64](Cast[int](na)) else {
        return Fault(env, OutOfMemory)
    }
    if !cl.LoadLimbs(a, na, base) {
        return InternalIn(env)
    }
    var base_len := Cast[int](na)
    var acc := sc.Slice[u64](1) else {
        return Fault(env, OutOfMemory)
    }
    acc[0] = 1
    var acc_len := 1
    var e := exp
    for e > 0 {
        if TermPending(&*env) {
            return word.Term
        }
        if (e & 1) != 0 {
            if bigint.ProductTooBig(Cast[u64](acc_len), Cast[u64](base_len)) {
                return ThrowIn(env, ErrorKind.RangeError, "Maximum BigInt size exceeded")
            }
            prod_n := acc_len + base_len
            prod := sc.Slice[u64](prod_n) else {
                return Fault(env, OutOfMemory)
            }
            mul_sc := sc.Slice[u64](bigint.MulScratchLimbs(acc_len, base_len)) else {
                return Fault(env, OutOfMemory)
            }
            bigint.Mul(prod, acc[0..acc_len], base[0..base_len], mul_sc)
            acc_len = bigint.NormLen(prod[..])
            acc = prod
            if Cast[u64](acc_len) > tuning.BigIntMaxLimbs {
                return ThrowIn(env, ErrorKind.RangeError, "Maximum BigInt size exceeded")
            }
        }
        e = e >> 1
        if e > 0 {
            if bigint.ProductTooBig(Cast[u64](base_len), Cast[u64](base_len)) {
                return ThrowIn(env, ErrorKind.RangeError, "Maximum BigInt size exceeded")
            }
            sq_n := base_len + base_len
            sq := sc.Slice[u64](sq_n) else {
                return Fault(env, OutOfMemory)
            }
            mul_sc := sc.Slice[u64](bigint.MulScratchLimbs(base_len, base_len)) else {
                return Fault(env, OutOfMemory)
            }
            bigint.Mul(sq, base[0..base_len], base[0..base_len], mul_sc)
            base_len = bigint.NormLen(sq[..])
            base = sq
            if Cast[u64](base_len) > tuning.BigIntMaxLimbs {
                return ThrowIn(env, ErrorKind.RangeError, "Maximum BigInt size exceeded")
            }
        }
    }
    var h := HeapOf(mut *env.s)
    idx := bigint.NewBigInt(mut h, res_neg, acc[0..acc_len]) else err {
        return BigIntErrToJs(env, err)
    }
    return word.EncodeBigIntUnchecked(idx)
}

// ECMA-262 6.1.6.2.9 BigInt::leftShift & 6.1.6.2.10 BigInt::signedRightShift
BigIntShift(env: mut Env, is_shl: bool, a: u32, b: u32): word.Value {
    var h0 := HeapOf(mut *env.s)
    cl := bigint.CellsOf(&h0)
    na := cl.LimbCount(a)
    nb := cl.LimbCount(b)
    aneg := cl.IsNegative(a)
    bneg := cl.IsNegative(b)
    if nb == 0 || na == 0 {
        return word.EncodeBigIntUnchecked(a)
    }
    shift_left := is_shl != bneg
    max_bits := tuning.BigIntMaxLimbs *% 64
    if shift_left {
        if nb > 1 {
            return ThrowIn(env, ErrorKind.RangeError, "Maximum BigInt size exceeded")
        }
        shift := cl.Limb(b, 1, 0)
        if shift > max_bits {
            return ThrowIn(env, ErrorKind.RangeError, "Maximum BigInt size exceeded")
        }
        top_a := cl.Limb(a, na, na -% 1)
        a_bits := (na -% 1) *% 64 +% Cast[u64](64 - stdmath.LeadingZeros64(top_a))
        if a_bits +% shift > max_bits {
            return ThrowIn(env, ErrorKind.RangeError, "Maximum BigInt size exceeded")
        }
        word_s := Cast[int](shift >> 6)
        bit_s := Cast[int](shift & 63)
        out_n := Cast[int](na) + word_s + (if bit_s > 0 { 1 } else { 0 })
        var sc := env.scratch.Sub() else {
            return Fault(env, OutOfMemory)
        }
        defer sc.Free()
        xs := sc.Slice[u64](Cast[int](na)) else {
            return Fault(env, OutOfMemory)
        }
        if !cl.LoadLimbs(a, na, xs) {
            return InternalIn(env)
        }
        out := sc.Slice[u64](out_n) else {
            return Fault(env, OutOfMemory)
        }
        out.Fill(0)
        if bit_s == 0 {
            for i in 0..Cast[int](na) {
                out[word_s + i] = xs[i]
            }
        } else {
            carry := bigint.ShlInto(mut out[word_s..word_s + Cast[int](na)], xs[..], bit_s)
            out[word_s + Cast[int](na)] = carry
        }
        var h := HeapOf(mut *env.s)
        idx := bigint.NewBigInt(mut h, aneg, out[..]) else err {
            return BigIntErrToJs(env, err)
        }
        return word.EncodeBigIntUnchecked(idx)
    }
    // Arithmetic right shift (floor toward -infinity).
    a_total_bits := na *% 64
    if nb > 1 || cl.Limb(b, 1, 0) >= a_total_bits {
        return if aneg { MakeSmallBigInt(env, true, 1) } else { MakeSmallBigInt(env, false, 0) }
    }
    shift := cl.Limb(b, 1, 0)
    word_s := Cast[int](shift >> 6)
    bit_s := Cast[int](shift & 63)
    var sc := env.scratch.Sub() else {
        return Fault(env, OutOfMemory)
    }
    defer sc.Free()
    xs := sc.Slice[u64](Cast[int](na)) else {
        return Fault(env, OutOfMemory)
    }
    if !cl.LoadLimbs(a, na, xs) {
        return InternalIn(env)
    }
    var lost_nonzero := false
    for i in 0..word_s {
        if xs[i] != 0 {
            lost_nonzero = true
            break
        }
    }
    rem_len := Cast[int](na) - word_s
    out := sc.Slice[u64](rem_len + 1) else {
        return Fault(env, OutOfMemory)
    }
    out.Fill(0)
    for i in 0..rem_len {
        out[i] = xs[word_s + i]
    }
    if bit_s > 0 {
        mask := (u64(1) << bit_s) -% 1
        if (out[0] & mask) != 0 {
            lost_nonzero = true
        }
        bigint.ShrInPlace(mut out[0..rem_len], bit_s)
    }
    if aneg && lost_nonzero {
        c := bigint.AddLimb(mut out[0..rem_len], 1)
        out[rem_len] = c
    }
    var h := HeapOf(mut *env.s)
    idx := bigint.NewBigInt(mut h, aneg, out[..]) else err {
        return BigIntErrToJs(env, err)
    }
    return word.EncodeBigIntUnchecked(idx)
}

// ECMA-262 6.1.6.2.20-22 BigInt::bitwiseAND / bitwiseXOR / bitwiseOR via 2's-complement limb streaming.
BigIntBitwise(env: mut Env, op: ops.Op, a: u32, b: u32): word.Value {
    var h0 := HeapOf(mut *env.s)
    cl := bigint.CellsOf(&h0)
    na := cl.LimbCount(a)
    nb := cl.LimbCount(b)
    aneg := cl.IsNegative(a)
    bneg := cl.IsNegative(b)
    var sc := env.scratch.Sub() else {
        return Fault(env, OutOfMemory)
    }
    defer sc.Free()
    la := Cast[int](na)
    lb := Cast[int](nb)
    max_n := if la >= lb { la } else { lb }
    xs := sc.Slice[u64](la) else {
        return Fault(env, OutOfMemory)
    }
    ys := sc.Slice[u64](lb) else {
        return Fault(env, OutOfMemory)
    }
    if la > 0 && !cl.LoadLimbs(a, na, xs) {
        return InternalIn(env)
    }
    if lb > 0 && !cl.LoadLimbs(b, nb, ys) {
        return InternalIn(env)
    }
    out := sc.Slice[u64](max_n + 1) else {
        return Fault(env, OutOfMemory)
    }
    out.Fill(0)
    rneg := match op {
        ops.Op.BitAnd { aneg && bneg }
        ops.Op.BitOr { aneg || bneg }
        _ { aneg != bneg }
    }
    var ca: u64 = if aneg { 1 } else { 0 }
    var cb: u64 = if bneg { 1 } else { 0 }
    var cr: u64 = if rneg { 1 } else { 0 }
    for i in 0..max_n {
        if (i & BiPollMask) == BiPollMask && TermPending(&*env) {
            return word.Term
        }
        ma: u64 = if i < la { xs[i] } else { 0 }
        mb: u64 = if i < lb { ys[i] } else { 0 }
        var ta := ma
        if aneg {
            ta = (~ma) +% ca
            ca = if ma == 0 && ca == 1 { 1 } else { 0 }
        }
        var tb := mb
        if bneg {
            tb = (~mb) +% cb
            cb = if mb == 0 && cb == 1 { 1 } else { 0 }
        }
        tr := match op {
            ops.Op.BitAnd { ta & tb }
            ops.Op.BitOr { ta | tb }
            _ { ta ^ tb }
        }
        if rneg {
            out[i] = (~tr) +% cr
            cr = if tr == 0 && cr == 1 { 1 } else { 0 }
        } else {
            out[i] = tr
        }
    }
    if rneg && cr != 0 {
        out[max_n] = cr
    }
    var h := HeapOf(mut *env.s)
    idx := bigint.NewBigInt(mut h, rneg, out[..]) else err {
        return BigIntErrToJs(env, err)
    }
    return word.EncodeBigIntUnchecked(idx)
}

/// Signed comparison of two BigInt cells: `-1` if `a < b`, `0` if `a == b`, `+1` if `a > b`.
export BigIntSignedCmp(env: &Env, a_word: word.Value, b_word: word.Value): i32 {
    a := word.RefIndex(a_word)
    b := word.RefIndex(b_word)
    if a == b {
        return 0
    }
    cl := bigint.Cells(c: env.s.c, bt: &*env.s.bt)
    na := cl.LimbCount(a)
    nb := cl.LimbCount(b)
    if na == 0 && nb == 0 {
        return 0
    }
    aneg := cl.IsNegative(a)
    bneg := cl.IsNegative(b)
    if aneg != bneg {
        return if aneg { -1 } else { 1 }
    }
    // Same sign (and at least one non-zero).
    var mag_cmp: i32 = 0
    if na != nb {
        mag_cmp = if na < nb { -1 } else { 1 }
    } else {
        var i := na
        for i > 0 {
            i = i -% 1
            la := cl.Limb(a, na, i)
            lb := cl.Limb(b, nb, i)
            if la != lb {
                mag_cmp = if la < lb { -1 } else { 1 }
                break
            }
        }
    }
    return if aneg { -mag_cmp } else { mag_cmp }
}

/// Exact mathematical comparison of BigInt `bi_word` vs IEEE-754 `f64` `d`:
/// returns `none` if `d` is NaN, else `some(-1)` (`bi < d`), `some(0)` (`bi == d`), or `some(1)` (`bi > d`).
export BigIntCompareF64(env: &Env, bi_word: word.Value, d: f64): ?i32 {
    if d != d {
        return none
    }
    if d == stdmath.Inf {
        return some(-1)
    }
    if d == -stdmath.Inf {
        return some(1)
    }
    bi := word.RefIndex(bi_word)
    cl := bigint.Cells(c: env.s.c, bt: &*env.s.bt)
    n := cl.LimbCount(bi)
    neg := cl.IsNegative(bi)
    if d == 0.0 {
        if n == 0 {
            return some(0)
        }
        return some(if neg { -1 } else { 1 })
    }
    dneg := d < 0.0
    if n == 0 {
        return some(if dneg { 1 } else { -1 })
    }
    if neg != dneg {
        return some(if neg { -1 } else { 1 })
    }
    // Both non-zero with identical sign: compare magnitudes |bi| vs |d|.
    abs_d := if dneg { -d } else { d }
    bits := abs_d.Bits()
    raw_exp := Cast[i32]((bits >> 52) & 0x7FF)
    exp := raw_exp - 1023
    // |d| < 1.0 (subnormal or negative exponent) while |bi| >= 1 -> |bi| > |d|.
    if raw_exp == 0 || exp < 0 {
        return some(if neg { -1 } else { 1 })
    }
    top := cl.Limb(bi, n, n -% 1)
    bi_bitlen := (n -% 1) *% 64 +% Cast[u64](64 - stdmath.LeadingZeros64(top))
    d_bitlen := Cast[u64](exp + 1)
    if bi_bitlen != d_bitlen {
        mag_cmp: i32 = if bi_bitlen < d_bitlen { -1 } else { 1 }
        return some(if neg { -mag_cmp } else { mag_cmp })
    }
    // Same bit length >= 1: compare top 53 bits (or all `exp+1` bits when exp < 52).
    // Note: mant has bit 52 set; exact value of |d| is `mant * 2^(exp - 52)`.
    mant: u64 = (bits & ((u64(1) << 52) -% 1)) | (u64(1) << 52)
    if exp < 52 {
        // |bi| has `exp + 1 <= 52` bits, so it fits inside limb 0 (`n == 1`)!
        // Compare `top << (52 - exp)` against `mant` (exact integer vs fractional part in low bits of mant!).
        bi_scaled := top << (52 - exp)
        var mag_cmp: i32 = 0
        if bi_scaled < mant {
            mag_cmp = -1
        } else if bi_scaled > mant {
            mag_cmp = 1
        }
        return some(if neg { -mag_cmp } else { mag_cmp })
    }
    // exp >= 52: |d| is an exact integer `mant << (exp - 52)`. Extract top 53 bits of |bi| at bit position `exp - 52`.
    low_bit := Cast[u64](exp - 52)
    lo_word := low_bit >> 6
    lo_shift := Cast[int](low_bit & 63)
    var bi_top53: u64 = 0
    if lo_shift == 0 {
        bi_top53 = cl.Limb(bi, n, lo_word)
    } else {
        part_lo := cl.Limb(bi, n, lo_word) >> lo_shift
        part_hi: u64 = if lo_word +% 1 < n { cl.Limb(bi, n, lo_word +% 1) << (64 - lo_shift) } else { 0 }
        bi_top53 = part_lo | part_hi
    }
    if bi_top53 != mant {
        mag_cmp: i32 = if bi_top53 < mant { -1 } else { 1 }
        return some(if neg { -mag_cmp } else { mag_cmp })
    }
    // Top 53 bits match; check if any bit below `low_bit` in |bi| is non-zero.
    var has_low := false
    if lo_shift > 0 {
        low_mask := (u64(1) << lo_shift) -% 1
        if (cl.Limb(bi, n, lo_word) & low_mask) != 0 {
            has_low = true
        }
    }
    if !has_low {
        var wi: u64 = 0
        for wi < lo_word {
            if cl.Limb(bi, n, wi) != 0 {
                has_low = true
                break
            }
            wi = wi +% 1
        }
    }
    if !has_low {
        return some(0)
    }
    return some(if neg { -1 } else { 1 })
}
