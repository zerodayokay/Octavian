// Why: ECMA-262 abstract type conversions must handle primitive fast paths as well as
// object coercion through Symbol.toPrimitive, valueOf, and toString.
// What: Hint, ToPrimitive, OrdinaryToPrimitive, IsHtmlDdaObj, ToBoolean, ToNumeric,
// ToNumber, ToIntegerOrInfinity, ToString, ToObject, ToPropertyKey, ToLength, ToIndex.
// How: returns a boxed value word or a sentinel with cx.pending set, rooting object
// operands in Temps whenever Get or Call may run user script.

import oct_base.num
import oct_heap.word
import oct_object.bigint
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.value
import oct_platform.vm
import stdmath = std.math

/// ToPrimitive's preferred type (7.1.1): none (`default`), String or Number.
export enum Hint {
    Default
    String
    Number
}

/// Byte offset of a Boolean, Number or Symbol wrapper's one internal word, its primitive value (O9).
const OffWrappedValue: u64 = 16

/// The largest integer a length holds, 2^53 - 1 (7.1.22 step 3).
const MaxSafeInteger: f64 = 9007199254740991.0

// ECMA-262 7.1.1 ToPrimitive (sec-toprimitive)
/// ToPrimitive(input, preferredType): `input` itself when it is no Object (nothing reserved); otherwise the result of
/// its @@toPrimitive method with the hint's String, or of OrdinaryToPrimitive, the Object waiting in a temporary across
/// every Get and Call.
export ToPrimitive(env: mut Env, input: word.Value, hint: Hint): word.Value {
    // 1. If input is an Object, then
    if !word.IsObject(input) {
        // 2. Return input.
        return input
    }
    t := ReserveTopWith(env, &[input]) else {
        return word.Exc
    }
    defer Release(env, t)
    return ToPrimitiveRooted(env, &t, hint)
}

// ToPrimitive's step 1 for the Object in temporary 0 of `t`.
ToPrimitiveRooted(env: mut Env, t: &Temps, hint: Hint): word.Value {
    // 1.a. Let exoticToPrim be ? GetMethod(input, @@toPrimitive).
    // OCT: an environment whose `names.to_primitive` is 0 has no well-known symbols yet (octavian fills it from the
    // cluster's WellKnownSymbols), and skips step 1.a to 1.b as if the method were undefined.
    if env.names.to_primitive != 0 {
        key := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), env.names.to_primitive))
        input := t.Load(&*env.vs, 0)
        exotic_to_prim := GetProperty(env, word.RefIndex(input), key, input)
        if word.IsSentinel(exotic_to_prim) {
            return exotic_to_prim
        }
        // 7.3.10 GetMethod 2. If func is either undefined or null, return undefined. 3. If IsCallable(func) is false,
        // throw a TypeError exception.
        if !word.IsUndefinedOrNull(exotic_to_prim) {
            etp_r := elements.PushWordRoot(env.root_scope, exotic_to_prim)
            defer etp_r.Pop()
            if !IsCallable(env, etp_r.Get()) {
                return ThrowIn(env, ErrorKind.TypeError, "Symbol.toPrimitive is not a function")
            }
            // 1.b.i-iv. Let hint be "default", "string" or "number" by preferredType.
            h := match hint {
                Hint.Default { env.names.hint_default }
                Hint.String { env.names.hint_string }
                Hint.Number { env.names.hint_number }
            }
            // 1.b.v. Let result be ? Call(exoticToPrim, input, « hint »): `input` read again after the getter.
            args := [AtomWord(h)]
            result := Call(env, etp_r.Get(), t.Load(&*env.vs, 0), &args)
            // 1.b.vi. If result is not an Object, return result. 1.b.vii. Throw a TypeError exception.
            if word.IsSentinel(result) || !word.IsObject(result) {
                return result
            }
            return ThrowIn(env, ErrorKind.TypeError, "Cannot convert object to primitive value")
        }
    }
    // 1.c. If preferredType is not present, let preferredType be number.
    // 1.d. Return ? OrdinaryToPrimitive(input, preferredType).
    number_first := match hint {
        Hint.String { false }
        _ { true }
    }
    return OrdinaryToPrimitiveRooted(env, t, number_first)
}

// ECMA-262 7.1.1.1 OrdinaryToPrimitive (sec-ordinarytoprimitive)
/// OrdinaryToPrimitive(O, hint): `valueOf` then `toString` for hint number (`number_first`), the reverse for hint
/// string; the first callable one's non-Object result, or a TypeError. `o` waits in a temporary across each Get and
/// Call.
export OrdinaryToPrimitive(env: mut Env, o: word.Value, number_first: bool): word.Value {
    t := ReserveTopWith(env, &[o]) else {
        return word.Exc
    }
    defer Release(env, t)
    return OrdinaryToPrimitiveRooted(env, &t, number_first)
}

// OrdinaryToPrimitive for the Object O in temporary 0 of `t`, read again for each Get and Call.
OrdinaryToPrimitiveRooted(env: mut Env, t: &Temps, number_first: bool): word.Value {
    // 1. If hint is string, let methodNames be « "toString", "valueOf" ». 2. Else « "valueOf", "toString" ».
    names := if number_first { [env.names.value_of, env.names.to_string] } else { [env.names.to_string, env.names.value_of] }
    // 3. For each element name of methodNames, do
    for name in names {
        // 3.a. Let method be ? Get(O, name).
        method := GenericGetNamed(env, t.Load(&*env.vs, 0), name)
        if word.IsSentinel(method) {
            return method
        }
        // 3.b. If IsCallable(method) is true, then i. Let result be ? Call(method, O). ii. If result is not an
        // Object, return result.
        m_r := elements.PushWordRoot(env.root_scope, method)
        defer m_r.Pop()
        if IsCallable(env, m_r.Get()) {
            result := Call0(env, m_r.Get(), t.Load(&*env.vs, 0))
            if word.IsSentinel(result) || !word.IsObject(result) {
                return result
            }
        }
    }
    // 4. Throw a TypeError exception.
    return ThrowIn(env, ErrorKind.TypeError, "Cannot convert object to primitive value")
}

/// True when `v` is an Object with the Annex B `[[IsHTMLDDA]]` internal slot (`ShapeFlagIsHtmlDda`).
export IsHtmlDdaObj(env: &Env, v: word.Value): bool {
    if !word.IsObject(v) {
        return false
    }
    return shape.IsHtmlDda(LookShape(env, word.RefIndex(v)).flags)
}

// ECMA-262 7.1.2 ToBoolean (sec-toboolean)
/// ToBoolean(argument): True or False, total: over the word-level check, the empty String, 0n, and `[[IsHTMLDDA]]`
/// objects read from their cells/shapes.
export ToBoolean(env: mut Env, argument: word.Value): word.Value {
    return match value.ToBoolean(argument) {
        value.BoolResult.True { word.True }
        value.BoolResult.False { word.False }
        // 2. If argument is the empty String, 0n, or an Object with [[IsHTMLDDA]] (B.3.6.1), return false. 4. Return true.
        value.BoolResult.ReadCell {
            if word.IsString(argument) {
                if env.s.Cells().Units(word.RefIndex(argument)) == 0 { word.False } else { word.True }
            } else if word.IsBigInt(argument) {
                if env.s.bt.CellLoadRef32(env.s.c, word.RefIndex(argument), bigint.HeaderBytes, bigint.OffLimbCount) == 0 { word.False } else { word.True }
            } else if IsHtmlDdaObj(&*env, argument) {
                word.False
            } else {
                word.True
            }
        }
    }
}

// ECMA-262 7.1.3 ToNumeric (sec-tonumeric)
/// ToNumeric(value): a Number, or a BigInt as it is.
export ToNumeric(env: mut Env, v: word.Value): word.Value {
    // 1. Let primValue be ? ToPrimitive(value, number).
    prim := ToPrimitive(env, v, Hint.Number)
    if word.IsSentinel(prim) {
        return prim
    }
    // 2. If primValue is a BigInt, return primValue. 3. Return ? ToNumber(primValue).
    if word.IsBigInt(prim) {
        return prim
    }
    return ToNumber(env, prim)
}

// ECMA-262 7.1.4 ToNumber (sec-tonumber)
/// ToNumber(argument): a Number word (int32 when integral, V3), or a sentinel.
export ToNumber(env: mut Env, argument: word.Value): word.Value {
    // 1. If argument is a Number, return argument.
    if word.IsNumber(argument) {
        return argument
    }
    // 2. If argument is either a Symbol or a BigInt, throw a TypeError exception.
    if word.IsSymbol(argument) || word.IsBigInt(argument) {
        return ThrowIn(env, ErrorKind.TypeError, "Cannot convert to a number")
    }
    // 3. If argument is undefined, return NaN. 4. If argument is either null or false, return +0. 5. If argument is
    // true, return 1.
    if word.IsUndefined(argument) {
        return word.Box(stdmath.Nan)
    }
    if word.IsNull(argument) || argument == word.False {
        return word.BoxInt32(0)
    }
    if argument == word.True {
        return word.BoxInt32(1)
    }
    // 6. If argument is a String, return StringToNumber(argument).
    if word.IsString(argument) {
        return StringToNumberIn(env, argument) else err {
            Fault(env, err)
        }
    }
    // 7. Assert: argument is an Object. 8. Let primValue be ? ToPrimitive(argument, number).
    if !word.IsObject(argument) {
        return InternalIn(env)
    }
    prim := ToPrimitive(env, argument, Hint.Number)
    if word.IsSentinel(prim) {
        return prim
    }
    // 9. Assert: primValue is not an Object. 10. Return ? ToNumber(primValue): a primitive needs no further call.
    return ToNumber(env, prim)
}

// ECMA-262 7.1.4.1.1 StringToNumber (sec-stringtonumber), over a string's WTF-8 bytes (oct_base.num's parser).
StringToNumberIn(env: mut Env, s: word.Value): vm.Error!word.Value {
    flat := try env.s.Flatten(word.RefIndex(s))
    cl := env.s.Cells()
    span := cl.SpanOf(flat) else {
        fail vm.RangeError
    }
    bytes := cl.SpanBytes(span) else {
        fail vm.RangeError
    }
    // A lone surrogate is no StringNumericLiteral code point: NaN.
    text := str.From(bytes) else {
        return word.Box(stdmath.Nan)
    }
    return value.FromNumber(num.StringToNumber(text))
}

// ECMA-262 7.1.5 ToIntegerOrInfinity (sec-tointegerorinfinity)
/// ToIntegerOrInfinity(argument) as an f64 (an integer, +0 for NaN, or an infinity), or none with `cx.pending` set.
export ToIntegerOrInfinity(env: mut Env, argument: word.Value): ?f64 {
    // 1. Let number be ? ToNumber(argument).
    n := ToNumber(env, argument)
    if word.IsSentinel(n) {
        return none
    }
    if word.IsInt32(n) {
        return some(f64(word.UnboxInt32(n)))
    }
    d := word.UnboxDouble(n)
    // 2. If number is one of NaN, +0, -0, return 0. 3. If number is +inf or -inf, return number.
    if d != d || d == 0.0 {
        return some(0.0)
    }
    // 4. Let integer be floor(abs(number)). 5. If number < -0, set integer to -integer. 6. Return integer.
    return some(if d < 0.0 { -stdmath.Floor(-d) } else { stdmath.Floor(d) })
}

// ECMA-262 7.1.19 ToString (sec-tostring)
/// ToString(argument): a String word, or a sentinel.
export ToString(env: mut Env, argument: word.Value): word.Value {
    // 1. If argument is a String, return argument.
    if word.IsString(argument) {
        return argument
    }
    // 2. If argument is a Symbol, throw a TypeError exception.
    if word.IsSymbol(argument) {
        return ThrowIn(env, ErrorKind.TypeError, "Cannot convert a Symbol value to a string")
    }
    // 3-6. undefined, null, true, false: their atoms (interned once, Names).
    if word.IsUndefined(argument) {
        return AtomWord(env.names.undefined)
    }
    if word.IsNull(argument) {
        return AtomWord(env.names.null)
    }
    if argument == word.True {
        return AtomWord(env.names.true_)
    }
    if argument == word.False {
        return AtomWord(env.names.false_)
    }
    // 7. If argument is a Number, return Number::toString(argument, 10): an int32 word's digits come from the
    // compile-time tables, the rest from Number::toString.
    if word.IsInt32(argument) {
        return Int32ToString(env, word.UnboxInt32(argument))
    }
    if word.IsNumber(argument) {
        return NumberToStringIn(env, value.NumberValue(argument)) else err {
            Fault(env, err)
        }
    }
    // 8. If argument is a BigInt, return BigInt::toString(argument, 10).
    if word.IsBigInt(argument) {
        return BigIntToString(env, argument)
    }
    // 9. Assert: argument is an Object. 10. Let primValue be ? ToPrimitive(argument, string).
    if !word.IsObject(argument) {
        return InternalIn(env)
    }
    prim := ToPrimitive(env, argument, Hint.String)
    if word.IsSentinel(prim) {
        return prim
    }
    // 11. Assert: primValue is not an Object. 12. Return ? ToString(primValue).
    return ToString(env, prim)
}

const BigIntDecChunkBase: u64 = 10_000_000_000_000_000_000
const BigIntDecDigitsPerChunk: int = 19
const BigIntFormatDcLimbThreshold: int = 64
const BigIntMaxDcLevels: int = 28

error BigIntConvInterrupted
type BigIntFormatError = OutOfMemory | BigIntConvInterrupted

FormatDecSchoolbook(x: mut []u64, out: mut []u8): int {
    var cur := bigint.NormLen(x[..])
    if cur == 0 {
        return 0
    }
    var pos := out.Len()
    for cur > 1 || x[0] >= BigIntDecChunkBase {
        rem := bigint.DivRem1(mut x[0..cur], BigIntDecChunkBase) else { 0 }
        var v := rem
        for _ in 0..BigIntDecDigitsPerChunk {
            pos -= 1
            out[pos] = 0x30 + Trunc[u8](v % 10)
            v = v / 10
        }
        for cur > 0 && x[cur - 1] == 0 {
            cur -= 1
        }
    }
    if cur == 1 && x[0] > 0 {
        var v := x[0]
        for v > 0 {
            pos -= 1
            out[pos] = 0x30 + Trunc[u8](v % 10)
            v = v / 10
        }
    }
    return out.Len() - pos
}

FormatDecDc(
    env: &Env,
    x: mut []u64,
    level: int,
    out: mut []u8,
    pows: [][]u64,
    sc: &Arena,
): BigIntFormatError!int {
    if TermPending(env) {
        fail BigIntConvInterrupted
    }
    nx := bigint.NormLen(x[..])
    if nx == 0 {
        return 0
    }
    if nx <= BigIntFormatDcLimbThreshold || level <= 0 {
        return FormatDecSchoolbook(mut x[0..nx], out)
    }
    d := pows[level]
    if bigint.Cmp(x[0..nx], d) < 0 {
        return try FormatDecDc(env, mut x[0..nx], level - 1, out, pows, sc)
    }
    half_digits := (1 << level) * BigIntDecDigitsPerChunk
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
    r_written := try FormatDecDc(env, r, level - 1, mut out[olen - half_digits..olen], pows, &sub)
    for z in olen - half_digits..olen - r_written {
        out[z] = 0x30
    }
    q_written := try FormatDecDc(env, q, level - 1, mut out[0..olen - half_digits], pows, &sub)
    return half_digits + q_written
}

// ECMA-262 6.1.6.2.18 BigInt::toString (sec-numeric-types-bigint-tostring), radix 10.
BigIntToString(env: mut Env, bi: word.Value): word.Value {
    idx := word.RefIndex(bi)
    var h := HeapOf(mut *env.s)
    cl := bigint.CellsOf(&h)
    n := cl.LimbCount(idx)
    if n == 0 {
        s := env.s.NewFlat("0".AsBytes()) else {
            return Fault(env, OutOfMemory)
        }
        return word.EncodeString(s) else { Fault(env, vm.RangeError) }
    }
    neg := cl.IsNegative(idx)
    if n == 1 {
        var buf: [24]u8 = [0; 24]
        var pos := 24
        var v := cl.Limb(idx, 1, 0)
        if v == 0 {
            s := env.s.NewFlat("0".AsBytes()) else {
                return Fault(env, OutOfMemory)
            }
            return word.EncodeString(s) else { Fault(env, vm.RangeError) }
        }
        for v > 0 {
            pos -= 1
            buf[pos] = 0x30 + Trunc[u8](v % 10)
            v = v / 10
        }
        if neg {
            pos -= 1
            buf[pos] = 0x2D
        }
        s := env.s.NewFlat(buf[pos..24]) else {
            return Fault(env, OutOfMemory)
        }
        return word.EncodeString(s) else { Fault(env, vm.RangeError) }
    }
    var sc := env.scratch.Sub() else {
        return InternalIn(env)
    }
    defer sc.Free()
    ln := Cast[int](n)
    limbs := sc.Slice[u64](ln) else {
        return InternalIn(env)
    }
    if !cl.LoadLimbs(idx, n, limbs) {
        return InternalIn(env)
    }
    var start := 0
    var cap := 0
    var out_buf: []u8 = "".AsBytes()
    if ln <= BigIntFormatDcLimbThreshold {
        cap = 1 + 20 * ln
        buf := sc.Slice[u8](cap) else {
            return InternalIn(env)
        }
        written := FormatDecSchoolbook(limbs, buf)
        start = cap - written
        if neg {
            start -= 1
            buf[start] = 0x2D
        }
        out_buf = buf[start..cap]
    } else {
        max_chunks := (ln * 64 + 62) / 63 + 1
        cap = 1 + max_chunks * BigIntDecDigitsPerChunk
        buf := sc.Slice[u8](cap) else {
            return InternalIn(env)
        }
        p0 := sc.Slice[u64](1) else {
            return InternalIn(env)
        }
        p0[0] = BigIntDecChunkBase
        var pow_storage: [BigIntMaxDcLevels][]u64 = [p0[..]; BigIntMaxDcLevels]
        var npows := 1
        for npows < BigIntMaxDcLevels {
            prev := pow_storage[npows - 1]
            cand := sc.Slice[u64](2 * prev.Len()) else {
                return InternalIn(env)
            }
            mul_sc := sc.Slice[u64](bigint.MulScratchLimbs(prev.Len(), prev.Len())) else {
                return InternalIn(env)
            }
            bigint.Mul(cand, prev, prev, mul_sc)
            cn := bigint.NormLen(cand[..])
            if cn > ln || (cn == ln && bigint.Cmp(cand[0..cn], limbs[..]) > 0) {
                break
            }
            pow_storage[npows] = cand[0..cn]
            npows += 1
        }
        written := FormatDecDc(&*env, limbs, npows - 1, buf, pow_storage[0..npows], &sc) else err {
            return match err {
                BigIntConvInterrupted { word.Term }
                _ { Fault(env, OutOfMemory) }
            }
        }
        start = cap - written
        if neg {
            start -= 1
            buf[start] = 0x2D
        }
        out_buf = buf[start..cap]
    }
    s := env.s.NewFlat(out_buf) else {
        return Fault(env, OutOfMemory)
    }
    return word.EncodeString(s) else { Fault(env, vm.RangeError) }
}

/// `num.SmallIntCount` as a double: the bound of the small integers whose Strings the agent caches.
const SmallIntLimit: f64 = f64(num.SmallIntCount)
/// The most digits a small integer has (`num.SmallIntDigits` packs them into one u32).
const SmallIntMaxDigits: int = 4
const SmallIntBitsPerByte: u32 = 8

// The String of the small integer `v` (below `num.SmallIntCount`) from the agent's small-integer string cache
//: the cached atom, else the atom of its compile-time digits (`num.SmallIntDigits`), interned (T14) and
// cached on this first use; none when interning fails (out of memory), for the caller's allocating path. An atom never
// moves and is never freed at L1 (T14), so the cache holds its word untraced, as the number-key cache does (PR1,
//); the public collector that frees atoms (L3) must clear both.
// OCT: an index-like atom carries its index (`FlagArrayIndex`, HS1), so `o[String(5)]` still names element 5.
SmallIntStringIn(env: mut Env, v: u32): ?word.Value {
    cached := env.s.state.SmallIntString(v)
    if cached != 0 {
        return some(cached)
    }
    if v >= num.SmallIntCount {
        return none
    }
    packed := num.SmallIntDigits[Cast[int](v)]
    n := num.SmallIntLen(v)
    var digits: [SmallIntMaxDigits]u8 = [0; SmallIntMaxDigits]
    for i in 0..n {
        digits[i] = Trunc[u8](packed >> (Cast[u32](i) * SmallIntBitsPerByte))
    }
    atom := env.s.InternBytes(env.atoms, digits[0..n]) else {
        return none
    }
    w := word.EncodeString(atom) else {
        return none
    }
    _ = env.s.state.SetSmallIntString(v, w)
    return some(w)
}

/// ECMA-262 6.1.6.1.20 Number::toString (sec-numeric-types-number-tostring) with radix 10 of an int32 `n` (
/// I4): a small non-negative `n` is the agent's cached atom, any other its digits from `num.Int32Decimal` (two per
/// table read) in one flat string, with no byte buffer. A String word, or a sentinel (out of memory).
export Int32ToString(env: mut Env, n: i32): word.Value {
    if n >= 0 && Cast[u32](n) < num.SmallIntCount {
        if w := SmallIntStringIn(env, Cast[u32](n)) {
            return w
        }
    }
    d := num.Int32Decimal(n)
    s := env.s.NewFlatAsciiWords(d.lo, d.hi, d.len) else {
        return Fault(env, OutOfMemory)
    }
    return word.EncodeString(s) else { Fault(env, vm.RangeError) }
}

// ECMA-262 6.1.6.1.20 Number::toString (sec-numeric-types-number-tostring), radix 10: the shortest digits in a stack
// buffer (oct_base.num), then one flat string; an integral value in 0..1023 (-0 included, step 2) is the agent's
// cached atom.
NumberToStringIn(env: mut Env, x: f64): vm.Error!word.Value {
    if x >= 0.0 && x < SmallIntLimit {
        u := Cast[u32](x)
        if f64(u) == x {
            if w := SmallIntStringIn(env, u) {
                return w
            }
        }
    }
    var buf: [num.NumberStringCap]u8 = [0; num.NumberStringCap]
    n := num.NumberToStringInto(mut buf, x)
    // Number::toString writes only ASCII (digits, '-', '.', 'e', '+', "NaN", "Infinity"), so the string
    // skips `NewFlat`'s validation and summary scans and takes the open-nursery-block store for short digits.
    s := env.s.NewFlatTrustedAscii(buf[0..n]) else {
        fail OutOfMemory
    }
    return word.EncodeString(s) else {
        fail vm.RangeError
    }
}

// ECMA-262 7.1.20 ToObject (sec-toobject)
/// ToObject(argument): the Object itself, or a new wrapper of a primitive whose prototype is the current realm's
/// intrinsic (String, Number, Boolean, Symbol, BigInt); a TypeError for undefined and null.
export ToObject(env: mut Env, argument: word.Value): word.Value {
    // Object: Return argument.
    if word.IsObject(argument) {
        return argument
    }
    // Undefined, Null: Throw a TypeError exception.
    if word.IsUndefinedOrNull(argument) {
        return ThrowIn(env, ErrorKind.TypeError, "Cannot convert undefined or null to object")
    }
    if word.IsBigInt(argument) {
        t := ReserveTopWith(env, &[argument]) else {
            return word.Exc
        }
        defer Release(env, t)
        return WrapBigIntIn(env, &t) else err {
            Fault(env, err)
        }
    }
    return WrapIn(env, argument) else err {
        Fault(env, err)
    }
}

// ToObject's wrapper for a BigInt rooted in temporary 0 of `t` (21.2).
WrapBigIntIn(env: mut Env, t: &Temps): vm.Error!word.Value {
    sid := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceBigIntWrapper, realm.EncodeIntrinsicProto(realm.IntrinsicId.BigIntProto), 0, 1, env.realm.Subspace(), 0))
    rec := env.ss.GetShape(sid)
    var h := HeapOf(mut *env.s)
    o := try closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, &closure.NoSlots)
    if !h.InitValue(o.idx, o.size, OffWrappedValue, t.Load(&*env.vs, 0)) {
        fail vm.RangeError
    }
    return word.EncodeObject(o.idx) else {
        fail vm.RangeError
    }
}

// ToObject's wrapper of primitive `p`: Boolean, Number and Symbol wrappers hold it in their one internal word (O9),
// a String wrapper is StringCreate's (10.4.3.4), its `length` its first slot.
WrapIn(env: mut Env, p: word.Value): vm.Error!word.Value {
    var t := cell.InstanceNumberWrapper
    var proto := realm.IntrinsicId.NumberProto
    if word.IsBoolean(p) {
        // Boolean: a new Boolean object whose [[BooleanData]] is argument (20.3).
        t = cell.InstanceBooleanWrapper
        proto = realm.IntrinsicId.BooleanProto
    } else if word.IsSymbol(p) {
        // Symbol: a new Symbol object whose [[SymbolData]] is argument (20.4).
        t = cell.InstanceSymbolWrapper
        proto = realm.IntrinsicId.SymbolProto
    } else if word.IsString(p) {
        // String: a new String object whose [[StringData]] is argument (22.1).
        t = cell.InstanceStringWrapper
        proto = realm.IntrinsicId.StringProto
    }
    // Number: a new Number object whose [[NumberData]] is argument (21.1).
    cap: u8 = if t == cell.InstanceStringWrapper { 1 } else { 0 }
    var sid := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(t, realm.EncodeIntrinsicProto(proto), cap, 1, env.realm.Subspace(), 0))
    if t == cell.InstanceStringWrapper {
        sid = try env.ss.AddDataProperty(sid, env.names.length, 0)
    }
    p_r := elements.PushWordRoot(env.root_scope, p)
    defer p_r.Pop()
    rec := env.ss.GetShape(sid)
    var h := HeapOf(mut *env.s)
    var obj: u32 = 0
    if t == cell.InstanceStringWrapper {
        obj = try exotic.StringCreate(mut h, sid, &rec, p_r.Get())
    } else {
        o := try closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, &closure.NoSlots)
        if !h.InitValue(o.idx, o.size, OffWrappedValue, p_r.Get()) {
            fail vm.RangeError
        }
        obj = o.idx
    }
    return word.EncodeObject(obj) else {
        fail vm.RangeError
    }
}

// ECMA-262 7.1.21 ToPropertyKey (sec-topropertykey)
/// ToPropertyKey(argument) as a primitive key value: a Symbol, a String, or a Number standing for its ToString
/// (PR1: `prop.ToPropertyKey` maps a Number to its index or atom without making the String); a sentinel when the
/// Object's ToPrimitive throws.
export ToPropertyKey(env: mut Env, argument: word.Value): word.Value {
    // 1. Let key be ? ToPrimitive(argument, string).
    key := ToPrimitive(env, argument, Hint.String)
    if word.IsSentinel(key) {
        return key
    }
    // 2. If key is a Symbol, return key. 3. Return ! ToString(key): a Number or a String keys as itself (PR1).
    if word.IsSymbol(key) || word.IsString(key) || word.IsNumber(key) {
        return key
    }
    return ToString(env, key)
}

// ECMA-262 7.1.22 ToLength (sec-tolength)
/// ToLength(argument): an integral Number in [0, 2^53 - 1], or a sentinel.
export ToLength(env: mut Env, argument: word.Value): word.Value {
    // 1. Let len be ? ToIntegerOrInfinity(argument).
    len := ToIntegerOrInfinity(env, argument) else {
        return word.Exc
    }
    // 2. If len <= 0, return +0. 3. Return min(len, 2^53 - 1).
    if len <= 0.0 {
        return word.BoxInt32(0)
    }
    return value.FromNumber(if len < MaxSafeInteger { len } else { MaxSafeInteger })
}

// ECMA-262 7.1.24 ToIndex (sec-toindex)
/// ToIndex(value): an integral Number in [0, 2^53 - 1], or a RangeError.
export ToIndex(env: mut Env, v: word.Value): word.Value {
    // 1. Let integer be ? ToIntegerOrInfinity(value).
    integer := ToIntegerOrInfinity(env, v) else {
        return word.Exc
    }
    // 2. If integer is not in the inclusive interval from 0 to 2^53 - 1, throw a RangeError exception.
    if integer < 0.0 || integer > MaxSafeInteger {
        return ThrowIn(env, ErrorKind.RangeError, "Invalid index")
    }
    // 3. Return integer.
    return value.FromNumber(integer)
}
