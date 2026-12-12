// Why: String repetition, padding, character-code construction, and UTF-16 well-formedness methods build new Strings from pieces.
//
// What: StringProtoRepeat, StringProtoPadStart, StringProtoPadEnd, StringFromCharCode, StringFromCodePoint, StringProtoIsWellFormed, and StringProtoToWellFormed.
//
// How: Uses a doubling rope for O(log n) repeat/padding concatenation, validates string length limits up front, and replaces lone surrogates with U+FFFD via Builder.

import builtins.math
import oct_heap.word
import oct_object.string
import oct_object.tuning
import oct_object.value
import runtime
import stdmath = std.math

/// repeat's and the pads' temporaries past S and fillString: the rope so far and the current power of the piece.
const RepeatAcc: u64 = RootOwn
const RepeatPow: u64 = RootOwn + 1
const RepeatOwn: u64 = 2

/// The String in rooted cell `cell` of `r` repeated `n` times (n >= 1, within max string length): the binary
/// digits of n over a doubling rope, so O(log n) Concats and a depth near 2 log2(n), under the rope depth limit. Its String,
/// left in RepeatAcc too, or a sentinel.
RepeatCell(env: mut runtime.Env, r: &Rooted, cell: u64, n: u64): word.Value {
    piece := r.Load(&*env.vs, cell)
    r.Store(mut *env.vs, RepeatPow, piece)
    var has_acc := false
    var k := n
    for {
        if (k & 1) != 0 {
            if has_acc {
                acc := env.s.Concat(word.RefIndex(r.Load(&*env.vs, RepeatAcc)), word.RefIndex(r.Load(&*env.vs, RepeatPow))) else err {
                    return StrFault(env, err)
                }
                r.Store(mut *env.vs, RepeatAcc, StrWord(acc))
            } else {
                pow := r.Load(&*env.vs, RepeatPow)
                r.Store(mut *env.vs, RepeatAcc, pow)
                has_acc = true
            }
        }
        k = k >> 1
        if k == 0 {
            break
        }
        pow := word.RefIndex(r.Load(&*env.vs, RepeatPow))
        doubled := env.s.Concat(pow, pow) else err {
            return StrFault(env, err)
        }
        r.Store(mut *env.vs, RepeatPow, StrWord(doubled))
    }
    // n >= 1, so bit 0 or a later bit set RepeatAcc before k reached 0.
    return r.Load(&*env.vs, RepeatAcc)
}

// ECMA-262 22.1.3.18 String.prototype.repeat (sec-string.prototype.repeat)
/// String.prototype.repeat as a native function over the frame at `fp`: its result, or a sentinel with `cx.pending`
/// set.
export StringProtoRepeat(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let O be ? RequireObjectCoercible(this value). 2. Let S be ? ToString(O).
    return StrMethod(env, fp, 1, false, RepeatOwn, RepeatSteps)
}

/// repeat's steps 3 to 6 over rooted S.
RepeatSteps(env: mut runtime.Env, r: &Rooted): word.Value {
    // 3. Let n be ? ToIntegerOrInfinity(count).
    nw := IntArg(env, r.fp, 0)
    if word.IsSentinel(nw) {
        return nw
    }
    n := value.NumberValue(nw)
    // 4. If n < 0 or n = +inf, throw a RangeError exception.
    if n < 0.0 || n > 1.0e300 {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid count value")
    }
    // 5. If n = 0, return the empty String.
    len := Units(&*env, r.S(&*env.vs))
    if n == 0.0 || len == 0 {
        return NamedString(env, "")
    }
    // A result past the max string length throws before anything is built.
    if n > Cast[f64](tuning.StringMaxUnits / len) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid string length")
    }
    // 6. Return the String value that is made from n copies of S appended together.
    return RepeatCell(env, r, RootS, Cast[u64](n))
}

// ECMA-262 22.1.3.17.1 StringPaddingBuiltinsImpl (sec-stringpaddingbuiltinsimpl)
// For padStart (`at_start`) and padEnd, over rooted S (step 1: StrMethod's ? ToString(? RequireObjectCoercible(O))).
PadBuiltin(env: mut runtime.Env, r: &Rooted, at_start: bool): word.Value {
    // 2. Let intMaxLength be R(? ToLength(maxLength)).
    ml := runtime.ToLength(env, runtime.Arg(&*env, r.fp, 0))
    if word.IsSentinel(ml) {
        return ml
    }
    max_length := value.NumberValue(ml)
    // 3. Let stringLength be the length of S. 4. If intMaxLength <= stringLength, return S.
    if max_length <= Cast[f64](Units(&*env, r.S(&*env.vs))) {
        return r.S(&*env.vs)
    }
    // 5. If fillString is undefined, set fillString to the String value consisting solely of the code unit 0x0020.
    // 6. Else, set fillString to ? ToString(fillString).
    fill := if word.IsUndefined(runtime.Arg(&*env, r.fp, 1)) { NamedString(env, " ") } else { runtime.ToString(env, runtime.Arg(&*env, r.fp, 1)) }
    if word.IsSentinel(fill) {
        return fill
    }
    r.Store(mut *env.vs, RootT, fill)
    // 7. Return StringPad(S, intMaxLength, fillString, placement).
    return StringPad(env, r, max_length, at_start)
}

// ECMA-262 22.1.3.17.2 StringPad (sec-stringpad)
// Over rooted S and fillString (RootT).
StringPad(env: mut runtime.Env, r: &Rooted, max_length: f64, at_start: bool): word.Value {
    // 1. Let stringLength be the length of S. 2. If maxLength <= stringLength, return S.
    len := Units(&*env, r.S(&*env.vs))
    // 3. If fillString is the empty String, return S.
    fill_len := Units(&*env, r.Load(&*env.vs, RootT))
    if fill_len == 0 {
        return r.S(&*env.vs)
    }
    // A result past the max string length throws before anything is built.
    if max_length > Cast[f64](tuning.StringMaxUnits) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid string length")
    }
    // 4. Let fillLen be maxLength - stringLength.
    fill_units := Cast[u64](max_length) - len
    // 5. Let truncatedStringFiller be the String value consisting of repeated concatenations of fillString truncated
    // to length fillLen: whole copies as a rope, then a prefix of one more.
    filler := Filler(env, r, fill_len, fill_units)
    if word.IsSentinel(filler) {
        return filler
    }
    // 6. If placement is start, return the string-concatenation of truncatedStringFiller and S. 7. Else, return the
    // string-concatenation of S and truncatedStringFiller.
    var left := word.RefIndex(filler)
    var right := word.RefIndex(r.S(&*env.vs))
    if !at_start {
        left = right
        right = word.RefIndex(filler)
    }
    out := env.s.Concat(left, right) else err {
        return StrFault(env, err)
    }
    return StrWord(out)
}

/// Rooted fillString (of `fill_len` units) repeated and cut to `units` units (units >= 1): the String, or a sentinel.
Filler(env: mut runtime.Env, r: &Rooted, fill_len: u64, units: u64): word.Value {
    whole := units / fill_len
    rest := units % fill_len
    if rest == 0 {
        return RepeatCell(env, r, RootT, whole)
    }
    if whole > 0 {
        acc := RepeatCell(env, r, RootT, whole)
        if word.IsSentinel(acc) {
            return acc
        }
    }
    tail := env.s.Substring(word.RefIndex(r.Load(&*env.vs, RootT)), 0, rest) else err {
        return StrFault(env, err)
    }
    if whole == 0 {
        return StrWord(tail)
    }
    // RepeatCell left the whole copies in RepeatAcc.
    out := env.s.Concat(word.RefIndex(r.Load(&*env.vs, RepeatAcc)), tail) else err {
        return StrFault(env, err)
    }
    return StrWord(out)
}

/// padStart's steps over rooted S.
PadStartSteps(env: mut runtime.Env, r: &Rooted): word.Value {
    return PadBuiltin(env, r, true)
}

/// padEnd's steps over rooted S.
PadEndSteps(env: mut runtime.Env, r: &Rooted): word.Value {
    return PadBuiltin(env, r, false)
}

// ECMA-262 22.1.3.17 String.prototype.padStart (sec-string.prototype.padstart)
/// String.prototype.padStart as a native function: 1. Let O be ? RequireObjectCoercible(this value). 2. Return ?
/// StringPaddingBuiltinsImpl(O, maxLength, fillString, start).
export StringProtoPadStart(env: mut runtime.Env, fp: u64): word.Value {
    return StrMethod(env, fp, 2, false, RepeatOwn, PadStartSteps)
}

// ECMA-262 22.1.3.16 String.prototype.padEnd (sec-string.prototype.padend)
/// String.prototype.padEnd as a native function: 1. Let O be ? RequireObjectCoercible(this value). 2. Return ?
/// StringPaddingBuiltinsImpl(O, maxLength, fillString, end).
export StringProtoPadEnd(env: mut runtime.Env, fp: u64): word.Value {
    return StrMethod(env, fp, 2, false, RepeatOwn, PadEndSteps)
}

// ECMA-262 22.1.2.1 String.fromCharCode (sec-string.fromcharcode)
/// String.fromCharCode as a native function over the frame at `fp`: its result, or a sentinel with `cx.pending` set.
export StringFromCharCode(env: mut runtime.Env, fp: u64): word.Value {
    // The argument count, read before the builder's reservation counts its temporaries in cell 3.
    argc := runtime.ArgCount(&*env, fp)
    // Integer primitives need no user coercions. Handle a character or
    // surrogate pair without setting up an entire balanced rope builder.
    if argc == 1 || argc == 2 {
        a := runtime.Arg(&*env, fp, 0)
        arg_b := runtime.Arg(&*env, fp, 1)
        if word.IsInt32(a) && (argc == 1 || word.IsInt32(arg_b)) {
            first := Trunc[u16](word.UnboxInt32(a))
            second := if argc == 2 { Trunc[u16](word.UnboxInt32(arg_b)) } else { u16(0) }
            return ShortCharCodes(env, first, second, argc == 2)
        }
    }
    // 1. Let result be the empty String.
    var b := NewBuilder(fp)
    defer b.ReleaseTemps(env)
    done := FromCharCodeInto(env, fp, argc, mut b)
    // 3. Return result.
    return b.End(env, done)
}

const ScalarBytes: int = 4
const PairBytes: int = 2 * ScalarBytes

/// Encode up to two units. Adjacent high and low halves must become a
/// single four-byte sequence, all other units retain their own encoding.
ShortCharCodes(env: mut runtime.Env, a: u16, b: u16, both: bool): word.Value {
    var buf: [PairBytes]u8 = [0; PairBytes]
    var part: [ScalarBytes]u8 = [0; ScalarBytes]
    var n := EncodeWtf8(u32(a), mut part)
    (mut buf[0..n]).CopyFrom(part[0..n])
    if both {
        m := EncodeWtf8(u32(b), mut part)
        if string.EndsWithHigh(buf[0..n]) && string.StartsWithLow(part[0..m]) {
            var joined: [ScalarBytes]u8 = [0; ScalarBytes]
            string.JoinPair(buf[0..n], part[0..m], mut joined)
            (mut buf[0..ScalarBytes]).CopyFrom(&joined)
            n = ScalarBytes
        } else {
            (mut buf[n..n + m]).CopyFrom(part[0..m])
            n += m
        }
    }
    idx := env.s.NewFlatTrustedWtf8(buf[0..n]) else err {
        return StrFault(env, err)
    }
    return StrWord(idx)
}

/// fromCharCode's step 2 over its `argc` arguments, into `b`: True, or a sentinel.
FromCharCodeInto(env: mut runtime.Env, fp: u64, argc: u32, b: mut Builder): word.Value {
    // 2. For each element next of codeUnits, do a. Let nextCU be the code unit whose numeric value is R(?
    // ToUint16(next)). b. Set result to the string-concatenation of result and nextCU.
    for i in 0..argc {
        n := runtime.ToNumber(env, runtime.Arg(&*env, fp, i))
        if word.IsSentinel(n) {
            return n
        }
        p := b.PushUnit(env, ToUint16(value.NumberValue(n)))
        if word.IsSentinel(p) {
            return p
        }
    }
    return word.True
}

/// ToUint16 (7.1.9) of a Number: its integer part modulo 2^16.
ToUint16(d: f64): u16 {
    if d != d || d == 0.0 || d > 1.0e300 || d < -1.0e300 {
        return 0
    }
    t := math.IntegerOrInfinity(d)
    m := t - 65536.0 * stdmath.Floor(t / 65536.0)
    return Trunc[u16](Cast[u32](m))
}

// The scratch buffer is bounded independently of the caller's argument
// limit. Tiny calls stay on the stack and very long ones use the rope builder.
const MinFlatPoints: u32 = 64
const MaxFlatPoints: u32 = 64 * 1024

// A run of integer scalar values needs neither user conversions nor
// surrogate joining. Decline the entire run before any observable action.
ScalarBytesInto(env: &runtime.Env, fp: u64, argc: u32, bytes: mut []u8): ?int {
    var n := 0
    var seq: [ScalarBytes]u8 = [0; ScalarBytes]
    for i in 0..argc {
        arg := runtime.Arg(env, fp, i)
        if !word.IsInt32(arg) {
            return none
        }
        cp := word.UnboxInt32(arg)
        if cp < 0 || cp > 0x10FFFF || (cp >= 0xD800 && cp <= 0xDFFF) {
            return none
        }
        size := EncodeWtf8(Cast[u32](cp), mut seq)
        (mut bytes[n..n + size]).CopyFrom(seq[..size])
        n += size
    }
    return some(n)
}

TryFlatPoints(env: mut runtime.Env, fp: u64, argc: u32): ?word.Value {
    var sc := env.scratch.Sub() else { return none }
    defer sc.Free()
    buf := sc.Slice[u8](Cast[int](argc) * ScalarBytes) else { return none }
    n := ScalarBytesInto(&*env, fp, argc, buf) else { return none }
    idx := env.s.NewFlatTrustedWtf8(buf[..n]) else err {
        return some(StrFault(env, err))
    }
    return some(StrWord(idx))
}

// ECMA-262 22.1.2.2 String.fromCodePoint (sec-string.fromcodepoint)
/// String.fromCodePoint as a native function over the frame at `fp`: its result, or a sentinel with `cx.pending` set.
export StringFromCodePoint(env: mut runtime.Env, fp: u64): word.Value {
    // The argument count, read before the builder's reservation counts its temporaries in cell 3.
    argc := runtime.ArgCount(&*env, fp)
    if argc >= MinFlatPoints && argc <= MaxFlatPoints {
        if flat := TryFlatPoints(env, fp, argc) {
            return flat
        }
    }
    // 1. Let result be the empty String.
    var b := NewBuilder(fp)
    defer b.ReleaseTemps(env)
    done := FromCodePointInto(env, fp, argc, mut b)
    // 3. Assert: If codePoints is empty, then result is the empty String. 4. Return result.
    return b.End(env, done)
}

/// fromCodePoint's step 2 over its `argc` arguments, into `b`: True, or a sentinel.
FromCodePointInto(env: mut runtime.Env, fp: u64, argc: u32, b: mut Builder): word.Value {
    // 2. For each element next of codePoints, do
    for i in 0..argc {
        // a. Let nextCP be ? ToNumber(next).
        n := runtime.ToNumber(env, runtime.Arg(&*env, fp, i))
        if word.IsSentinel(n) {
            return n
        }
        cp := value.NumberValue(n)
        // b. If IsIntegralNumber(nextCP) is false, throw a RangeError exception. c. If R(nextCP) < 0 or R(nextCP) >
        // 0x10FFFF, throw a RangeError exception.
        if cp != math.IntegerOrInfinity(cp) || cp < 0.0 || cp > 1114111.0 {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid code point")
        }
        // d. Set result to the string-concatenation of result and UTF16EncodeCodePoint(R(nextCP)): a surrogate code
        // point goes through PushUnit so that a high then a low one make a pair, as their units would.
        c := Cast[u32](cp)
        p := if c >= 0xD800 && c <= 0xDFFF { b.PushUnit(env, Trunc[u16](c)) } else { b.PushCodePoint(env, c) }
        if word.IsSentinel(p) {
            return p
        }
    }
    return word.True
}

// ECMA-262 22.1.3.10 String.prototype.isWellFormed (sec-string.prototype.iswellformed)
/// String.prototype.isWellFormed as a native function over the frame at `fp`: its result, or a sentinel with
/// `cx.pending` set.
export StringProtoIsWellFormed(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let O be ? RequireObjectCoercible(this value). 2. Let S be ? ToString(O).
    return StrMethod(env, fp, 0, false, 0, IsWellFormedSteps)
}

/// isWellFormed's step 3 over rooted S.
IsWellFormedSteps(env: mut runtime.Env, r: &Rooted): word.Value {
    // 3. Return IsStringWellFormedUnicode(S): the valid-UTF-8 flag first, else a scan for a lone surrogate.
    if IsUtf8(&*env, r.S(&*env.vs)) {
        return word.True
    }
    return word.BoxBool(!LoneSurrogateIn(env, r))
}

/// True when rooted S holds a lone surrogate (an internal error reads as false: the scan found none). S is flattened
/// (may collect) before its bytes are read.
LoneSurrogateIn(env: mut runtime.Env, r: &Rooted): bool {
    if !Flatten(env, r.S(&*env.vs)) {
        return false
    }
    span := SpanNow(&*env, r.S(&*env.vs)) else {
        return false
    }
    b := env.s.Cells().SpanBytes(span) else {
        return false
    }
    return HasLoneSurrogate(b)
}

// ECMA-262 22.1.3.31 String.prototype.toWellFormed (sec-string.prototype.towellformed)
/// String.prototype.toWellFormed as a native function over the frame at `fp`: its result, or a sentinel with
/// `cx.pending` set.
export StringProtoToWellFormed(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let O be ? RequireObjectCoercible(this value). 2. Let S be ? ToString(O).
    return StrMethod(env, fp, 0, false, 0, ToWellFormedSteps)
}

/// toWellFormed's steps 3 to 7 over rooted S.
ToWellFormedSteps(env: mut runtime.Env, r: &Rooted): word.Value {
    // 3-6. Each lone surrogate becomes U+FFFD: a well-formed S is its own result.
    if IsUtf8(&*env, r.S(&*env.vs)) || !LoneSurrogateIn(env, r) {
        return r.S(&*env.vs)
    }
    var b := NewBuilder(r.fp)
    defer b.ReleaseTemps(env)
    done := WellFormedInto(env, r, mut b)
    // 7. Return result.
    return b.End(env, done)
}

/// Writes rooted S (flattened by LoneSurrogateIn) to `b` with each lone surrogate rewritten. A lone surrogate is three
/// bytes (ED A0..BF xx in canonical WTF-8) and U+FFFD is three (EF BF BD): the bytes go through a stack window, cut at a sequence,
/// the surrogates rewritten in place, S's span taken again after each push (a flush may move it). True, or a
/// sentinel.
WellFormedInto(env: mut runtime.Env, r: &Rooted, b: mut Builder): word.Value {
    var win: [WindowBytes]u8 = [0; WindowBytes]
    var off: u64 = 0
    for {
        span := SpanNow(&*env, r.S(&*env.vs)) else {
            return runtime.InternalIn(env)
        }
        if off >= span.len {
            return word.True
        }
        left := span.len - off
        var n := if left < Cast[u64](WindowBytes) { Cast[int](left) } else { WindowBytes }
        env.s.Cells().ReadBytes(span.idx, span.size, span.off + off, mut win[0..n])
        if Cast[u64](n) < left {
            n = WholeSequences(win[0..n])
        }
        string.ReplaceLoneSurrogates(mut win[0..n])
        p := b.Push(env, win[0..n])
        if word.IsSentinel(p) {
            return p
        }
        off += Cast[u64](n)
    }
}

/// The bytes toWellFormed copies at a time.
const WindowBytes: int = 2048

/// The length of the longest prefix of `w` that ends at a sequence boundary (`w` holds at least one whole sequence).
WholeSequences(w: []u8): int {
    var p := w.Len()
    var steps := 0
    for p > 0 && steps < 4 {
        p -= 1
        steps += 1
        if (w[p] & 0xC0) != 0x80 {
            // w[p] is a lead byte: its sequence is whole when it ends within w.
            return if p + Cast[int](string.SeqLen(w[p])) <= w.Len() { w.Len() } else { p }
        }
    }
    return w.Len()
}
