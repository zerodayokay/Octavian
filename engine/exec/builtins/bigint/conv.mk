// Why: Implements ECMA-262 `BigInt` parsing, number-to-BigInt conversion, 64-bit modular wrapping, and base-2..36 string formatting.
// What: `StringToBigInt`, `NumberToBigInt`, `FromNumberWord`, `ToBigIntFromPrim`, `ToBigInt`, `ToBigUint64`, `ToBigInt64`, `BigIntToStringWord`.
// How: Parses decimal, binary, octal, and hex strings with JS whitespace trimming, switches from schoolbook to divide-and-conquer at 64 chunks/limbs, and polls interrupts every 4,096 iterations.

import builtins.object
import oct_heap.word
import oct_object.bigint
import oct_object.string
import oct_object.tuning
import oct_platform.wide
import runtime
import std.math

/// Largest decimal digit count that can fit in 2^(64 * BigIntMaxLimbs) - 1: ceil(64 * 2^24 * log10(2)).
const MaxDecimalDigits: int = 323_228_497

/// Threshold in base-10^19 chunks above which decimal parsing switches from schoolbook to divide-and-conquer.
const ParseSchoolbookChunks: int = 64

/// Leaf chunk count for divide-and-conquer decimal parsing.
const ParseDcLeafChunks: int = 32

/// Limb threshold above which non-power-of-two BigInt::toString switches to divide-and-conquer.
const FormatDcLimbThreshold: int = 64

/// Interrupt poll cadence mask (at least every 4,096 iterations).
const PollMask: int = 4095

/// Maximum power-of-two levels in the divide-and-conquer tables (2^26 > 2^24 limbs).
const MaxDcLevels: int = 28

/// 10^19, the largest power of 10 fitting in one 64-bit limb.
const DecChunkBase: u64 = 10_000_000_000_000_000_000
const DecDigitsPerChunk: int = 19

/// Internal status for scratch-level parsing and formatting (never escapes to JS directly).
error ConvInterrupted
error ConvTooBig
error ConvSyntax
type ConvError = OutOfMemory | ConvInterrupted | ConvTooBig | ConvSyntax

/// Maps a ConvError (other than ConvSyntax) to its JS return word (Term, RangeError, or InternalError).
ConvErrorWord(env: mut runtime.Env, err: ConvError): word.Value {
    return match err {
        ConvInterrupted { word.Term }
        ConvTooBig { runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Maximum BigInt size exceeded") }
        ConvSyntax { word.Undefined }
        _ { runtime.InternalIn(env) }
    }
}

/// Lowercase ASCII digit for value `d` in `0..35`.
DigitChar(d: u64): u8 {
    return if d < 10 { 0x30 + Trunc[u8](d) } else { 0x61 + Trunc[u8](d - 10) }
}

/// Decodes ASCII digit `c` in base `radix` (`2..36`), or returns `-1` if invalid.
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

/// Byte length (1, 2, or 3) of an ECMA-262 WhiteSpace or LineTerminator starting at `b[i]`, or 0 if none.
JsWhitespaceLenAt(b: []u8, i: int): int {
    n := b.Len()
    if i < 0 || i >= n {
        return 0
    }
    c0 := b[i]
    // WhiteSpace / LineTerminator ASCII: \t (0x09), \n (0x0A), \v (0x0B), \f (0x0C), \r (0x0D), space (0x20).
    if (c0 >= 0x09 && c0 <= 0x0D) || c0 == 0x20 {
        return 1
    }
    // U+00A0 (NBSP): C2 A0.
    if c0 == 0xC2 && i + 1 < n && b[i + 1] == 0xA0 {
        return 2
    }
    if i + 2 >= n {
        return 0
    }
    c1 := b[i + 1]
    c2 := b[i + 2]
    // U+1680 (Ogham Space Mark): E1 9A 80.
    if c0 == 0xE1 && c1 == 0x9A && c2 == 0x80 {
        return 3
    }
    // E2 80 ... : U+2000..U+200A (80..8A), U+2028 (A8), U+2029 (A9), U+202F (AF).
    if c0 == 0xE2 && c1 == 0x80 {
        if (c2 >= 0x80 && c2 <= 0x8A) || c2 == 0xA8 || c2 == 0xA9 || c2 == 0xAF {
            return 3
        }
        return 0
    }
    // U+205F (Medium Mathematical Space): E2 81 9F.
    if c0 == 0xE2 && c1 == 0x81 && c2 == 0x9F {
        return 3
    }
    // U+3000 (Ideographic Space): E3 80 80.
    if c0 == 0xE3 && c1 == 0x80 && c2 == 0x80 {
        return 3
    }
    // U+FEFF (ZWNBSP / BOM): EF BB BF.
    if c0 == 0xEF && c1 == 0xBB && c2 == 0xBF {
        return 3
    }
    return 0
}

/// Byte length (1, 2, or 3) of an ECMA-262 WhiteSpace or LineTerminator ending at `b[end]`, or 0 if none.
JsWhitespaceLenBefore(b: []u8, end: int): int {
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
    if end >= 3 && JsWhitespaceLenAt(b, end - 3) == 3 {
        return 3
    }
    return 0
}

/// In-place `x *= k`, returning the carry limb out (avoids slice aliasing with `bigint.Mul1`).
Mul1InPlace(x: mut []u64, k: u64): u64 {
    var c: u64 = 0
    for i in 0..x.Len() {
        p := wide.MulWide(x[i], k)
        t := math.AddCarry(p.lo, c, 0)
        x[i] = t.sum
        c = p.hi +% t.carry
    }
    return c
}

/// Parses `digits` (1..19 ASCII decimal digits) into one `u64` value.
ParseDecimalChunk(digits: []u8): u64 {
    var v: u64 = 0
    for i in 0..digits.Len() {
        v = v *% 10 +% u64(digits[i] - 0x30)
    }
    return v
}

/// Accumulates `chunks` (little-endian base 10^19) by schoolbook multiplication into `out` (zeroed first).
/// Returns the normalized limb count.
ParseChunksSchoolbook(chunks: []u64, out: mut []u64): int {
    out.Fill(0)
    var mlen := 0
    var i := chunks.Len()
    for i > 0 {
        i -= 1
        c1 := Mul1InPlace(mut out[0..mlen], DecChunkBase)
        c2 := bigint.AddLimb(mut out[0..mlen], chunks[i])
        carry := c1 +% c2
        if carry != 0 {
            out[mlen] = carry
            mlen += 1
        }
    }
    return bigint.NormLen(out[0..mlen])
}

/// Divide-and-conquer decimal chunk assembly into `out` (length >= `chunks.Len()`).
ParseDecimalDc(
    chunks: []u64,
    pows: [][]u64,
    out: mut []u64,
    sc: &Arena,
    env: &runtime.Env,
): ConvError!int {
    if runtime.TermPending(env) {
        fail ConvInterrupted
    }
    k := chunks.Len()
    if k <= ParseDcLeafChunks {
        return ParseChunksSchoolbook(chunks, out)
    }
    // Split at largest power of two m = 2^p < k.
    var p := 0
    for (1 << (p + 1)) < k {
        p += 1
    }
    m := 1 << p
    var sub := Arena.NewIn(sc.Alloc()) else {
        fail OutOfMemory
    }
    defer sub.Free()
    hi_chunks := chunks[m..k]
    lo_chunks := chunks[0..m]
    hi_buf := try sub.Slice[u64](hi_chunks.Len())
    hi_len := try ParseDecimalDc(hi_chunks, pows, hi_buf, &sub, env)
    lo_buf := try sub.Slice[u64](lo_chunks.Len())
    lo_len := try ParseDecimalDc(lo_chunks, pows, lo_buf, &sub, env)
    if hi_len == 0 {
        (mut out[0..lo_len]).CopyFrom(lo_buf[0..lo_len])
        return lo_len
    }
    pow := pows[p]
    if bigint.ProductTooBig(Trunc[u64](hi_len), Trunc[u64](pow.Len())) {
        fail ConvTooBig
    }
    prod_len := hi_len + pow.Len()
    prod_buf := try sub.Slice[u64](prod_len)
    mul_sc := try sub.Slice[u64](bigint.MulScratchLimbs(hi_len, pow.Len()))
    bigint.Mul(prod_buf, hi_buf[0..hi_len], pow, mul_sc)
    pn := bigint.NormLen(prod_buf[..])
    if Trunc[u64](pn) > tuning.BigIntMaxLimbs {
        fail ConvTooBig
    }
    max_l := if pn >= lo_len { pn } else { lo_len }
    a_s := if pn >= lo_len { prod_buf[0..pn] } else { lo_buf[0..lo_len] }
    b_s := if pn >= lo_len { lo_buf[0..lo_len] } else { prod_buf[0..pn] }
    carry := bigint.AddMag(mut out[0..max_l], a_s, b_s)
    var res_len := max_l
    if carry != 0 {
        out[max_l] = carry
        res_len = max_l + 1
    }
    if Trunc[u64](res_len) > tuning.BigIntMaxLimbs {
        fail ConvTooBig
    }
    return bigint.NormLen(out[0..res_len])
}

/// Validates and parses `StringIntegerLiteral` from `flat` string's bytes into `sc`, returning `(neg, mag)`.
ParseStringToScratch(
    env: &runtime.Env,
    sc: &Arena,
    flat: u32,
): ConvError!(neg: bool, mag: []u64) from sc {
    span := env.s.Cells().SpanOf(flat) else {
        fail OutOfMemory
    }
    bytes := env.s.Cells().SpanBytes(span) else {
        fail OutOfMemory
    }
    // 1. Trim leading and trailing StrWhiteSpace (with interrupt polls on long whitespace runs).
    var start := 0
    var steps := 0
    for start < bytes.Len() {
        if (steps & PollMask) == PollMask && runtime.TermPending(env) {
            fail ConvInterrupted
        }
        step := JsWhitespaceLenAt(bytes, start)
        if step == 0 {
            break
        }
        start += step
        steps += 1
    }
    var end := bytes.Len()
    for end > start {
        if (steps & PollMask) == PollMask && runtime.TermPending(env) {
            fail ConvInterrupted
        }
        step := JsWhitespaceLenBefore(bytes, end)
        if step == 0 {
            break
        }
        end -= step
        steps += 1
    }
    // Empty or whitespace-only string -> 0n.
    if start == end {
        empty := try sc.Slice[u64](0)
        return (neg: false, mag: empty[..])
    }
    // 2. NonDecimalIntegerLiteral: 0b/0B, 0o/0O, 0x/0X (no leading sign permitted).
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
                fail ConvSyntax
            }
            radix := Trunc[i32](1 << bpd)
            for i in dstart..end {
                if (i & PollMask) == PollMask && runtime.TermPending(env) {
                    fail ConvInterrupted
                }
                if DigitValue(bytes[i], radix) < 0 {
                    fail ConvSyntax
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
            first_d := Trunc[u32](DigitValue(bytes[nz], radix))
            top_bits := 32 - math.LeadingZeros32(first_d)
            total_bits := Trunc[u64](end - nz - 1) *% Trunc[u64](bpd) +% Trunc[u64](top_bits)
            nlimbs := (total_bits +% 63) / 64
            if nlimbs > tuning.BigIntMaxLimbs {
                fail ConvTooBig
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
                if (count & PollMask) == PollMask && runtime.TermPending(env) {
                    fail ConvInterrupted
                }
                d := Trunc[u64](DigitValue(bytes[pos], radix))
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
    // 3. SignedInteger: optional '+' or '-' followed by at least one decimal digit.
    var neg := false
    var dstart := start
    if bytes[start] == 0x2B {
        dstart += 1
    } else if bytes[start] == 0x2D {
        neg = true
        dstart += 1
    }
    if dstart >= end {
        fail ConvSyntax
    }
    for i in dstart..end {
        if (i & PollMask) == PollMask && runtime.TermPending(env) {
            fail ConvInterrupted
        }
        if bytes[i] < 0x30 || bytes[i] > 0x39 {
            fail ConvSyntax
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
    if ndigits > MaxDecimalDigits {
        fail ConvTooBig
    }
    if ndigits <= DecDigitsPerChunk {
        mag := try sc.Slice[u64](1)
        mag[0] = ParseDecimalChunk(bytes[nz..end])
        return (neg: neg, mag: mag[..])
    }
    nchunks := (ndigits + DecDigitsPerChunk - 1) / DecDigitsPerChunk
    chunks := try sc.Slice[u64](nchunks)
    var pos := end
    for ci in 0..nchunks {
        if (ci & PollMask) == PollMask && runtime.TermPending(env) {
            fail ConvInterrupted
        }
        lo := if pos - DecDigitsPerChunk > nz { pos - DecDigitsPerChunk } else { nz }
        chunks[ci] = ParseDecimalChunk(bytes[lo..pos])
        pos = lo
    }
    if nchunks <= ParseSchoolbookChunks {
        mag := try sc.Slice[u64](nchunks)
        mlen := ParseChunksSchoolbook(chunks[..], mag)
        return (neg: neg, mag: mag[0..mlen])
    }
    // Divide-and-conquer above 64 chunks: precompute (10^19)^(2^p) in `sc`.
    p0 := try sc.Slice[u64](1)
    p0[0] = DecChunkBase
    var pow_storage: [MaxDcLevels][]u64 = [p0[..]; MaxDcLevels]
    var npows := 1
    for (u64(1) << npows) < Trunc[u64](nchunks) {
        prev := pow_storage[npows - 1]
        if bigint.ProductTooBig(Trunc[u64](prev.Len()), Trunc[u64](prev.Len())) {
            fail ConvTooBig
        }
        next := try sc.Slice[u64](2 * prev.Len())
        mul_sc := try sc.Slice[u64](bigint.MulScratchLimbs(prev.Len(), prev.Len()))
        bigint.Mul(next, prev, prev, mul_sc)
        nlen := bigint.NormLen(next[..])
        if Trunc[u64](nlen) > tuning.BigIntMaxLimbs {
            fail ConvTooBig
        }
        pow_storage[npows] = next[0..nlen]
        npows += 1
    }
    mag := try sc.Slice[u64](nchunks)
    mlen := try ParseDecimalDc(chunks[..], pow_storage[0..npows], mag, sc, env)
    return (neg: neg, mag: mag[0..mlen])
}

// ECMA-262 7.1.16 StringToBigInt (sec-stringtobigint)
/// Parses String cell `s` into a BigInt word; returns `word.Undefined` if invalid syntax (step 2), or a sentinel on
/// RangeError / OutOfMemory / Term.
export StringToBigInt(env: mut runtime.Env, s: u32): word.Value {
    flat := env.s.Flatten(s) else {
        return runtime.InternalIn(env)
    }
    // Use a call-scoped scratch sub-arena so temporary limb buffers are released on return.
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    parsed := ParseStringToScratch(&*env, &sc, flat) else err {
        return ConvErrorWord(env, err)
    }
    return NewBigIntWord(env, parsed.neg, parsed.mag)
}

// ECMA-262 21.2.1.1.1 NumberToBigInt (sec-numbertobigint)
/// Converts integral Number `number` to a BigInt word, or throws a RangeError if `number` is non-finite or fractional.
export NumberToBigInt(env: mut runtime.Env, number: f64): word.Value {
    // 1. If IsIntegralNumber(number) is false, throw a RangeError exception.
    if !math.IsFinite(number) || math.RoundToZero(number) != number {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Cannot convert non-integer number to BigInt")
    }
    // 2. Return the BigInt value that represents ℝ(number).
    if number == 0.0 {
        return ZeroBigInt(env)
    }
    raw := number.Bits()
    neg := (raw >> 63) != 0
    exp := Cast[int]((raw >> 52) & 0x7FF) - 1023
    mant := (u64(1) << 52) | (raw & 0x000F_FFFF_FFFF_FFFF)
    if exp <= 52 {
        mag: [1]u64 = [mant >> (52 - exp)]
        return NewBigIntWord(env, neg, mag[..])
    }
    shift := exp - 52
    word_shift := shift / 64
    bit_shift := shift % 64
    var limbs: [17]u64 = [0; 17]
    limbs[word_shift] = mant << bit_shift
    if bit_shift > 0 {
        limbs[word_shift + 1] = mant >> (64 - bit_shift)
    }
    return NewBigIntWord(env, neg, limbs[0..17])
}

/// Converts a Number word (`Int32` or `Double`) to BigInt per NumberToBigInt.
export FromNumberWord(env: mut runtime.Env, n: word.Value): word.Value {
    if word.IsInt32(n) {
        return FromInt64(env, i64(word.UnboxInt32(n)))
    }
    return NumberToBigInt(env, word.UnboxDouble(n))
}

/// Converts primitive `prim` to BigInt per ECMA-262 7.1.15 Table 12 (no Object allowed).
export ToBigIntFromPrim(env: mut runtime.Env, prim: word.Value): word.Value {
    if word.IsBigInt(prim) {
        return prim
    }
    if prim == word.True {
        return OneBigInt(env)
    }
    if prim == word.False {
        return ZeroBigInt(env)
    }
    if word.IsString(prim) {
        res := StringToBigInt(env, word.RefIndex(prim))
        if word.IsUndefined(res) {
            return runtime.ThrowIn(env, runtime.ErrorKind.SyntaxError, "Cannot convert string to a BigInt")
        }
        return res
    }
    if word.IsUndefined(prim) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot convert undefined to a BigInt")
    }
    if word.IsNull(prim) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot convert null to a BigInt")
    }
    if word.IsNumber(prim) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot convert a Number to a BigInt")
    }
    if word.IsSymbol(prim) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot convert a Symbol to a BigInt")
    }
    return runtime.InternalIn(env)
}

// ECMA-262 7.1.15 ToBigInt (sec-tobigint)
/// Converts `argument` to a BigInt word, or returns a sentinel on TypeError / SyntaxError / RangeError.
export ToBigInt(env: mut runtime.Env, argument: word.Value): word.Value {
    // 1. Let prim be ? ToPrimitive(argument, number).
    prim := runtime.ToPrimitive(env, argument, runtime.Hint.Number)
    if word.IsSentinel(prim) {
        return prim
    }
    // 2. Return the value that prim corresponds to in Table 12.
    return ToBigIntFromPrim(env, prim)
}

// ECMA-262 7.1.18 ToBigUint64 (sec-tobiguint64)
/// Converts `argument` to an unsigned 64-bit integer (`ℝ(n) mod 2^64`), or `none` with `cx.pending` set.
export ToBigUint64(env: mut runtime.Env, argument: word.Value): ?u64 {
    // 1. Let n be ? ToBigInt(argument).
    v := ToBigInt(env, argument)
    if word.IsSentinel(v) {
        return none
    }
    // 2. Let int64bit be ℝ(n) modulo 2^64. 3. Return ℤ(int64bit).
    idx := word.RefIndex(v)
    cl := bigint.Cells(c: env.s.c, bt: &*env.s.bt)
    n := cl.LimbCount(idx)
    if n == 0 {
        return some(u64(0))
    }
    lo := cl.Limb(idx, n, 0)
    return some(if cl.IsNegative(idx) { 0 -% lo } else { lo })
}

// ECMA-262 7.1.17 ToBigInt64 (sec-tobigint64)
/// Converts `argument` to a signed 64-bit integer (`ℝ(n) mod 2^64` signed), or `none` with `cx.pending` set.
export ToBigInt64(env: mut runtime.Env, argument: word.Value): ?i64 {
    // 1. Let n be ? ToBigInt(argument). 2-3. Sign-interpret ℝ(n) modulo 2^64.
    u := ToBigUint64(env, argument) else {
        return none
    }
    return some(Trunc[i64](u))
}

/// Computes `(chunk_base, digits_per_chunk)` for `radix` in `3..36` where `chunk_base = radix^digits_per_chunk <= u64.Max`.
ChunkConfig(radix: i32): (base: u64, dpc: int) {
    r64 := Trunc[u64](radix)
    limit := 0xFFFF_FFFF_FFFF_FFFF / r64
    var base: u64 = 1
    var dpc := 0
    for base <= limit {
        base = base *% r64
        dpc += 1
    }
    return (base: base, dpc: dpc)
}

/// Formats normalized magnitude `x[0..nx]` (`nx <= 64`) in `radix` right-aligned at the end of `out`, returning
/// the number of ASCII bytes written (0 when `nx == 0`).
FormatSchoolbook(x: mut []u64, out: mut []u8, radix: u64, dpc: int, chunk_base: u64): int {
    var cur := bigint.NormLen(x[..])
    if cur == 0 {
        return 0
    }
    var pos := out.Len()
    for cur > 1 || x[0] >= chunk_base {
        rem := bigint.DivRem1(mut x[0..cur], chunk_base) else { 0 }
        var v := rem
        for _ in 0..dpc {
            pos -= 1
            out[pos] = DigitChar(v % radix)
            v = v / radix
        }
        for cur > 0 && x[cur - 1] == 0 {
            cur -= 1
        }
    }
    if cur == 1 && x[0] > 0 {
        var v := x[0]
        for v > 0 {
            pos -= 1
            out[pos] = DigitChar(v % radix)
            v = v / radix
        }
    }
    return out.Len() - pos
}

/// Divide-and-conquer formatting of `x` right-aligned at the end of `out`, returning exact digits written.
FormatDc(
    x: mut []u64,
    level: int,
    out: mut []u8,
    radix: u64,
    dpc: int,
    chunk_base: u64,
    pows: [][]u64,
    sc: &Arena,
    env: &runtime.Env,
): ConvError!int {
    if runtime.TermPending(env) {
        fail ConvInterrupted
    }
    nx := bigint.NormLen(x[..])
    if nx == 0 {
        return 0
    }
    if nx <= FormatDcLimbThreshold || level <= 0 {
        return FormatSchoolbook(mut x[0..nx], out, radix, dpc, chunk_base)
    }
    d := pows[level]
    if bigint.Cmp(x[0..nx], d) < 0 {
        return try FormatDc(mut x[0..nx], level - 1, out, radix, dpc, chunk_base, pows, sc, env)
    }
    half_digits := (1 << level) * dpc
    var sub := Arena.NewIn(sc.Alloc()) else {
        fail OutOfMemory
    }
    defer sub.Free()
    nd := d.Len()
    lq := nx - nd + 1
    q := try sub.Slice[u64](lq)
    r := try sub.Slice[u64](nd)
    div_sc := try sub.Slice[u64](bigint.DivScratchLimbs(nx, nd))
    bigint.DivMod(q, r, x[0..nx], d, div_sc)
    olen := out.Len()
    r_written := try FormatDc(r, level - 1, mut out[olen - half_digits..olen], radix, dpc, chunk_base, pows, &sub, env)
    for z in olen - half_digits..olen - r_written {
        out[z] = 0x30
    }
    q_written := try FormatDc(q, level - 1, mut out[0..olen - half_digits], radix, dpc, chunk_base, pows, &sub, env)
    return half_digits + q_written
}

/// Formats multi-limb `limbs` (`ln >= 2`) with sign `neg` in `radix` (`2..36`) into `sc`, returning the byte slice.
FormatLimbsToScratch(
    env: &runtime.Env,
    sc: &Arena,
    limbs: mut []u64,
    neg: bool,
    radix: i32,
): ConvError![]u8 from sc {
    ln := limbs.Len()
    sign_len := if neg { 1 } else { 0 }
    // Power-of-two radix fast path (2, 4, 8, 16, 32): exact bit-slicing in O(N) time.
    if (radix & (radix - 1)) == 0 {
        var bpd := 1
        if radix == 4 {
            bpd = 2
        } else if radix == 8 {
            bpd = 3
        } else if radix == 16 {
            bpd = 4
        } else if radix == 32 {
            bpd = 5
        }
        mask := (u64(1) << bpd) - 1
        top_bits := 64 - math.LeadingZeros64(limbs[ln - 1])
        total_bits := Trunc[u64](ln - 1) *% 64 +% Trunc[u64](top_bits)
        ndigits := Cast[int]((total_bits +% Trunc[u64](bpd) -% 1) / Trunc[u64](bpd))
        buf := try sc.Slice[u8](sign_len + ndigits)
        if neg {
            buf[0] = 0x2D
        }
        for d_idx in 0..ndigits {
            if (d_idx & PollMask) == PollMask && runtime.TermPending(env) {
                fail ConvInterrupted
            }
            bit_pos := Trunc[u64](d_idx) *% Trunc[u64](bpd)
            limb_i := Cast[int](bit_pos / 64)
            bit_off := Cast[int](bit_pos % 64)
            var val := (limbs[limb_i] >> bit_off) & mask
            if bit_off + bpd > 64 && limb_i + 1 < ln {
                val = val | ((limbs[limb_i + 1] << (64 - bit_off)) & mask)
            }
            buf[sign_len + ndigits - 1 - d_idx] = DigitChar(val)
        }
        return buf[..]
    }
    cfg := ChunkConfig(radix)
    r64 := Trunc[u64](radix)
    if ln <= FormatDcLimbThreshold {
        // Every radix >= 3 needs at most 41 digits per 64-bit limb.
        cap := 1 + 41 * ln
        buf := try sc.Slice[u8](cap)
        written := FormatSchoolbook(limbs, buf, r64, cfg.dpc, cfg.base)
        var start := cap - written
        if neg {
            start -= 1
            buf[start] = 0x2D
        }
        return buf[start..cap]
    }
    // Divide-and-conquer above 64 limbs: cfg.base >= 2^58, so ceil(64*ln/58) + 1 chunks bound all digits.
    max_chunks := (ln * 64 + 57) / 58 + 1
    cap := 1 + max_chunks * cfg.dpc
    buf := try sc.Slice[u8](cap)
    p0 := try sc.Slice[u64](1)
    p0[0] = cfg.base
    var pow_storage: [MaxDcLevels][]u64 = [p0[..]; MaxDcLevels]
    var npows := 1
    for {
        prev := pow_storage[npows - 1]
        cand := try sc.Slice[u64](2 * prev.Len())
        mul_sc := try sc.Slice[u64](bigint.MulScratchLimbs(prev.Len(), prev.Len()))
        bigint.Mul(cand, prev, prev, mul_sc)
        cn := bigint.NormLen(cand[..])
        if cn > ln || (cn == ln && bigint.Cmp(cand[0..cn], limbs[..]) > 0) {
            break
        }
        pow_storage[npows] = cand[0..cn]
        npows += 1
    }
    written := try FormatDc(limbs, npows - 1, buf, r64, cfg.dpc, cfg.base, pow_storage[0..npows], sc, env)
    var start := cap - written
    if neg {
        start -= 1
        buf[start] = 0x2D
    }
    return buf[start..cap]
}

/// Reads header metadata (limb count, sign, and first limb if `n == 1`) of BigInt `idx`.
ReadBigIntHeader(s: &string.StrHeap, idx: u32): (n: u64, neg: bool, w0: u64) {
    cl := bigint.Cells(c: s.c, bt: &*s.bt)
    n := cl.LimbCount(idx)
    neg := cl.IsNegative(idx)
    w0 := if n == 1 { cl.Limb(idx, 1, 0) } else { u64(0) }
    return (n: n, neg: neg, w0: w0)
}

/// Copies `n` limbs of BigInt `idx` into `limbs`.
LoadBigIntLimbs(s: &string.StrHeap, idx: u32, n: u64, limbs: mut []u64): bool {
    cl := bigint.Cells(c: s.c, bt: &*s.bt)
    return cl.LoadLimbs(idx, n, limbs)
}

// ECMA-262 6.1.6.2.18 BigInt::toString (sec-numeric-types-bigint-tostring)
/// Formats BigInt `bi` (`word.Value`) in `radix` (`2..36`), returning a String word or a sentinel.
export BigIntToStringWord(env: mut runtime.Env, bi: word.Value, radix: i32): word.Value {
    idx := word.RefIndex(bi)
    hdr := ReadBigIntHeader(&*env.s, idx)
    // 1-2. Zero and single-limb fast paths format on the stack with no scratch allocation.
    if hdr.n == 0 {
        return object.AtomString(env, "0")
    }
    if hdr.n == 1 {
        var buf: [65]u8 = [0; 65]
        var pos := 65
        var v := hdr.w0
        r64 := Trunc[u64](radix)
        for v > 0 {
            pos -= 1
            buf[pos] = DigitChar(v % r64)
            v = v / r64
        }
        if hdr.neg {
            pos -= 1
            buf[pos] = 0x2D
        }
        return object.NewString(env, buf[pos..65])
    }
    // Use a call-scoped scratch sub-arena so temporary limb buffers are released on return.
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    limbs := sc.Slice[u64](Cast[int](hdr.n)) else {
        return runtime.InternalIn(env)
    }
    if !LoadBigIntLimbs(&*env.s, idx, hdr.n, limbs) {
        return runtime.InternalIn(env)
    }
    formatted := FormatLimbsToScratch(&*env, &sc, limbs, hdr.neg, radix) else err {
        return ConvErrorWord(env, err)
    }
    return object.NewString(env, formatted)
}
