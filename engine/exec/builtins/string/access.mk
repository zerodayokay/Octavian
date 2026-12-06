// Why: String.prototype indexing and slicing methods read UTF-16 code units and slice WTF-8 ropes without copying input strings.
//
// What: StringProtoAt, StringProtoCharAt, StringProtoCharCodeAt, StringProtoCodePointAt, StringProtoConcat, StringProtoSlice, StringProtoSubstring, StringProtoSubstr, StringProtoToString, and StringProtoValueOf.
//
// How: Uses StrMethod to keep the receiver rooted across argument ToIntegerOrInfinity conversions, indexing via CharCodeAt and slicing via Substring.

import builtins.math
import oct_heap.word
import oct_object.value
import runtime
import stdmath = std.math

/// ? ToIntegerOrInfinity(args[i]) as a Number word, or the sentinel ToNumber returned (EXC or TERM kept distinct).
IntArg(env: mut runtime.Env, fp: u64, i: u32): word.Value {
    n := runtime.ToNumber(env, runtime.Arg(&*env, fp, i))
    if word.IsSentinel(n) {
        return n
    }
    return value.FromNumber(math.IntegerOrInfinity(value.NumberValue(n)))
}

/// `x` clamped to [0, len] as a unit index.
Clamp(x: f64, len: u64): u64 {
    if x <= 0.0 {
        return 0
    }
    if x >= Cast[f64](len) {
        return len
    }
    return Cast[u64](x)
}

/// The code unit at `i` of String `s`, `i` below its length (CharCodeAt may build the index: a collection point).
UnitOf(env: mut runtime.Env, s: word.Value, i: u64): ?u16 {
    return env.s.CharCodeAt(word.RefIndex(s), i) else { none }
}

/// The substring [from, to) of String `s` (0 <= from <= to <= length) as a String word, or a throw (StrFault).
Sub(env: mut runtime.Env, s: word.Value, from: u64, to: u64): word.Value {
    r := env.s.Substring(word.RefIndex(s), from, to) else err {
        return StrFault(env, err)
    }
    return StrWord(r)
}

// ECMA-262 22.1.3.1 String.prototype.at (sec-string.prototype.at)
/// String.prototype.at as a native function over the frame at `fp`: its result, or a sentinel with `cx.pending` set.
export StringProtoAt(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let O be ? RequireObjectCoercible(this value). 2. Let S be ? ToString(O).
    return StrMethod(env, fp, 1, false, 0, AtSteps)
}

/// at's steps 3 to 7 over rooted S.
AtSteps(env: mut runtime.Env, r: &Rooted): word.Value {
    // 4. Let relativeIndex be ? ToIntegerOrInfinity(index).
    pw := IntArg(env, r.fp, 0)
    if word.IsSentinel(pw) {
        return pw
    }
    pos := value.NumberValue(pw)
    // 3. Let len be the length of S.
    s := r.S(&*env.vs)
    len := Units(&*env, s)
    // 5. If relativeIndex >= 0, let k be relativeIndex. 6. Else, let k be len + relativeIndex.
    k := if pos >= 0.0 { pos } else { Cast[f64](len) + pos }
    // 7. If k < 0 or k >= len, return undefined.
    if k < 0.0 || k >= Cast[f64](len) {
        return word.Undefined
    }
    // 8. Return the substring of S from k to k + 1.
    i := Cast[u64](k)
    return Sub(env, s, i, i + 1)
}

// ECMA-262 22.1.3.2 String.prototype.charAt (sec-string.prototype.charat)
/// String.prototype.charAt as a native function over the frame at `fp`: its result, or a sentinel with `cx.pending`
/// set.
export StringProtoCharAt(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let O be ? RequireObjectCoercible(this value). 2. Let S be ? ToString(O).
    return StrMethod(env, fp, 1, false, 0, CharAtSteps)
}

/// charAt's steps 3 to 6 over rooted S.
CharAtSteps(env: mut runtime.Env, r: &Rooted): word.Value {
    // 3. Let position be ? ToIntegerOrInfinity(pos).
    pw := IntArg(env, r.fp, 0)
    if word.IsSentinel(pw) {
        return pw
    }
    pos := value.NumberValue(pw)
    // 4. Let size be the length of S. 5. If position < 0 or position >= size, return the empty String.
    s := r.S(&*env.vs)
    if pos < 0.0 || pos >= Cast[f64](Units(&*env, s)) {
        return NamedString(env, "")
    }
    // 6. Return the substring of S from position to position + 1.
    i := Cast[u64](pos)
    return Sub(env, s, i, i + 1)
}

// ECMA-262 22.1.3.3 String.prototype.charCodeAt (sec-string.prototype.charcodeat)
/// String.prototype.charCodeAt as a native function over the frame at `fp`: its result, or a sentinel with
/// `cx.pending` set.
export StringProtoCharCodeAt(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let O be ? RequireObjectCoercible(this value). 2. Let S be ? ToString(O).
    return StrMethod(env, fp, 1, false, 0, CharCodeAtSteps)
}

/// charCodeAt's steps 3 to 6 over rooted S.
CharCodeAtSteps(env: mut runtime.Env, r: &Rooted): word.Value {
    // 3. Let position be ? ToIntegerOrInfinity(pos).
    pw := IntArg(env, r.fp, 0)
    if word.IsSentinel(pw) {
        return pw
    }
    pos := value.NumberValue(pw)
    // 4. Let size be the length of S. 5. If position < 0 or position >= size, return NaN.
    s := r.S(&*env.vs)
    if pos < 0.0 || pos >= Cast[f64](Units(&*env, s)) {
        return word.Box(stdmath.Nan)
    }
    // 6. Return the Number value for the numeric value of the code unit at index position.
    u := UnitOf(env, s, Cast[u64](pos)) else {
        return runtime.InternalIn(env)
    }
    return word.BoxInt32(i32(u))
}

// ECMA-262 22.1.3.4 String.prototype.codePointAt (sec-string.prototype.codepointat)
/// String.prototype.codePointAt as a native function over the frame at `fp`: its result, or a sentinel with
/// `cx.pending` set.
export StringProtoCodePointAt(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let O be ? RequireObjectCoercible(this value). 2. Let S be ? ToString(O).
    return StrMethod(env, fp, 1, false, 0, CodePointAtSteps)
}

/// codePointAt's steps 3 to 7 over rooted S.
CodePointAtSteps(env: mut runtime.Env, r: &Rooted): word.Value {
    // 3. Let position be ? ToIntegerOrInfinity(pos).
    pw := IntArg(env, r.fp, 0)
    if word.IsSentinel(pw) {
        return pw
    }
    pos := value.NumberValue(pw)
    // 4. Let size be the length of S. 5. If position < 0 or position >= size, return undefined.
    size := r.Units(&*env)
    if pos < 0.0 || pos >= Cast[f64](size) {
        return word.Undefined
    }
    // 6. Let cp be CodePointAt(S, position). 7. Return F(cp.[[CodePoint]]).
    i := Cast[u64](pos)
    first := r.UnitAt(env, i) else {
        return runtime.InternalIn(env)
    }
    // 11.1.4 CodePointAt 4-5: a unit that is no leading surrogate, or the last one, is its own code point.
    if first < 0xD800 || first > 0xDBFF || i + 1 >= size {
        return word.BoxInt32(i32(first))
    }
    second := r.UnitAt(env, i + 1) else {
        return runtime.InternalIn(env)
    }
    // 7-8. A trailing surrogate after it makes the pair's code point; else the leading one alone.
    if second < 0xDC00 || second > 0xDFFF {
        return word.BoxInt32(i32(first))
    }
    return word.BoxInt32(Cast[i32](0x10000 + ((u32(first) - 0xD800) << 10) + (u32(second) - 0xDC00)))
}

/// concat's temporaries past S: R, the String built so far.
const ConcatR: u64 = RootOwn
const ConcatOwn: u64 = 1

// ECMA-262 22.1.3.5 String.prototype.concat (sec-string.prototype.concat)
/// String.prototype.concat as a native function over the frame at `fp`: its result, or a sentinel with `cx.pending`
/// set.
export StringProtoConcat(env: mut runtime.Env, fp: u64): word.Value {
    // The argument count, read before Reserve counts the temporaries in cell 3.
    argc := runtime.ArgCount(&*env, fp)
    t := runtime.Reserve(env, fp, argc, RootOwn + ConcatOwn) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return ConcatIn(env, &Rooted(fp: fp, t: some(t)), argc)
}

/// concat's steps over its temporaries `r`, with `argc` arguments.
ConcatIn(env: mut runtime.Env, r: &Rooted, argc: u32): word.Value {
    // 1. Let O be ? RequireObjectCoercible(this value). 2. Let S be ? ToString(O). 3. Let R be S.
    s := ThisStr(env, r.fp)
    if word.IsSentinel(s) {
        return s
    }
    r.Store(mut *env.vs, ConcatR, s)
    // 4. For each element next of args, do a. Let nextString be ? ToString(next). b. Set R to the
    // string-concatenation of R and nextString: each an O(1) rope or a short copy.
    for i in 0..argc {
        next := ArgStr(env, r.fp, i)
        if word.IsSentinel(next) {
            return next
        }
        joined := env.s.Concat(word.RefIndex(r.Load(&*env.vs, ConcatR)), word.RefIndex(next)) else err {
            return StrFault(env, err)
        }
        r.Store(mut *env.vs, ConcatR, StrWord(joined))
    }
    // 5. Return R.
    return r.Load(&*env.vs, ConcatR)
}

// ECMA-262 22.1.3.22 String.prototype.slice (sec-string.prototype.slice)
/// String.prototype.slice as a native function over the frame at `fp`: its result, or a sentinel with `cx.pending`
/// set.
export StringProtoSlice(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let O be ? RequireObjectCoercible(this value). 2. Let S be ? ToString(O).
    return StrMethod(env, fp, 2, false, 0, SliceSteps)
}

/// slice's steps 3 to 13 over rooted S.
SliceSteps(env: mut runtime.Env, r: &Rooted): word.Value {
    // 3. Let len be the length of S.
    len := r.Units(&*env)
    // 4. Let intStart be ? ToIntegerOrInfinity(start). 5-7. from: max(len + intStart, 0) or min(intStart, len).
    int_start_w := IntArg(env, r.fp, 0)
    if word.IsSentinel(int_start_w) {
        return int_start_w
    }
    from := Relative(value.NumberValue(int_start_w), len)
    // 8. If end is undefined, let intEnd be len; else let intEnd be ? ToIntegerOrInfinity(end). 9-11. to, the same.
    var to := len
    if !word.IsUndefined(runtime.Arg(&*env, r.fp, 1)) {
        int_end_w := IntArg(env, r.fp, 1)
        if word.IsSentinel(int_end_w) {
            return int_end_w
        }
        to = Relative(value.NumberValue(int_end_w), len)
    }
    // 12. If from >= to, return the empty String. 13. Return the substring of S from from to to.
    if from >= to {
        return NamedString(env, "")
    }
    return Sub(env, r.S(&*env.vs), from, to)
}

/// A relative index's clamp (slice's steps 5 to 7): from the end when negative, then into [0, len].
Relative(x: f64, len: u64): u64 {
    if x < 0.0 {
        return Clamp(Cast[f64](len) + x, len)
    }
    return Clamp(x, len)
}

// ECMA-262 22.1.3.25 String.prototype.substring (sec-string.prototype.substring)
/// String.prototype.substring as a native function over the frame at `fp`: its result, or a sentinel with
/// `cx.pending` set.
export StringProtoSubstring(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let O be ? RequireObjectCoercible(this value). 2. Let S be ? ToString(O).
    return StrMethod(env, fp, 2, false, 0, SubstringSteps)
}

/// substring's steps 3 to 10 over rooted S.
SubstringSteps(env: mut runtime.Env, r: &Rooted): word.Value {
    // 3. Let len be the length of S.
    len := r.Units(&*env)
    // 4. Let intStart be ? ToIntegerOrInfinity(start).
    int_start_w := IntArg(env, r.fp, 0)
    if word.IsSentinel(int_start_w) {
        return int_start_w
    }
    int_start := value.NumberValue(int_start_w)
    // 5. If end is undefined, let intEnd be len; else, let intEnd be ? ToIntegerOrInfinity(end).
    var int_end := Cast[f64](len)
    if !word.IsUndefined(runtime.Arg(&*env, r.fp, 1)) {
        int_end_w := IntArg(env, r.fp, 1)
        if word.IsSentinel(int_end_w) {
            return int_end_w
        }
        int_end = value.NumberValue(int_end_w)
    }
    // 6. Let finalStart be the result of clamping intStart between 0 and len. 7. Let finalEnd be the same for intEnd.
    final_start := Clamp(int_start, len)
    final_end := Clamp(int_end, len)
    // 8. Let from be min(finalStart, finalEnd). 9. Let to be max(finalStart, finalEnd).
    // 10. Return the substring of S from from to to.
    if final_start <= final_end {
        return Sub(env, r.S(&*env.vs), final_start, final_end)
    }
    return Sub(env, r.S(&*env.vs), final_end, final_start)
}

// ECMA-262 B.2.2.1 String.prototype.substr (sec-string.prototype.substr)
/// String.prototype.substr as a native function over the frame at `fp`: its result, or a sentinel with `cx.pending`
/// set.
export StringProtoSubstr(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let O be ? RequireObjectCoercible(this value). 2. Let S be ? ToString(O).
    return StrMethod(env, fp, 2, false, 0, SubstrSteps)
}

/// substr's steps 3 to 11 over rooted S.
SubstrSteps(env: mut runtime.Env, r: &Rooted): word.Value {
    // 3. Let size be the length of S.
    size := r.Units(&*env)
    // 4. Let intStart be ? ToIntegerOrInfinity(start). 5-7. From the end when negative, clamped into [0, size].
    int_start_w := IntArg(env, r.fp, 0)
    if word.IsSentinel(int_start_w) {
        return int_start_w
    }
    start := Relative(value.NumberValue(int_start_w), size)
    // 8. If length is undefined, let intLength be size; otherwise ? ToIntegerOrInfinity(length).
    var int_length := Cast[f64](size)
    if !word.IsUndefined(runtime.Arg(&*env, r.fp, 1)) {
        int_length_w := IntArg(env, r.fp, 1)
        if word.IsSentinel(int_length_w) {
            return int_length_w
        }
        int_length = value.NumberValue(int_length_w)
    }
    // 9. Set intLength to the result of clamping intLength between 0 and size. 10. Let intEnd be min(intStart +
    // intLength, size). 11. Return the substring of S from intStart to intEnd.
    end := start + Clamp(int_length, size)
    return Sub(env, r.S(&*env.vs), start, if end > size { size } else { end })
}

// ECMA-262 22.1.3.29 String.prototype.toString (sec-string.prototype.tostring)
/// String.prototype.toString as a native function over the frame at `fp`: its result, or a sentinel with `cx.pending`
/// set.
export StringProtoToString(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Return ? thisStringValue(this value).
    return ThisStringValueOrThrow(env, fp)
}

// ECMA-262 22.1.3.35 String.prototype.valueOf (sec-string.prototype.valueof)
/// String.prototype.valueOf as a native function over the frame at `fp`: its result, or a sentinel with `cx.pending`
/// set.
export StringProtoValueOf(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Return ? thisStringValue(this value).
    return ThisStringValueOrThrow(env, fp)
}

/// thisStringValue(this value) (22.1.3.35.1), its step 3 throwing a TypeError.
ThisStringValueOrThrow(env: mut runtime.Env, fp: u64): word.Value {
    s := ThisStringValue(env, runtime.ThisArg(&*env, fp)) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "String.prototype.valueOf requires that 'this' be a String")
    }
    return s
}
