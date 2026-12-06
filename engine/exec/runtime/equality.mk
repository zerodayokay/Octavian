// Why: ECMA-262 7.2 equality and relational comparisons must handle NaN, -0, BigInts,
// WTF-8 string order, and ToPrimitive script side effects.
// What: SameValueZero, IsStrictlyEqual, IsLooselyEqual, and IsLessThan.
// How: iterates loose-equality coercions in a loop, compares strings in UTF-16 code-unit
// order over WTF-8 bytes, and roots operands in Temps across ToPrimitive or flattening.

import oct_heap.word
import oct_object.string
import oct_object.value

// ECMA-262 7.2.10 SameValueZero (sec-samevaluezero)
/// SameValueZero(x, y): SameValue with +0 and -0 the same.
export SameValueZero(env: mut Env, x: word.Value, y: word.Value): word.Value {
    // 1. If x is a Number, then a. If y is a Number, return Number::sameValueZero(x, y).
    if word.IsNumber(x) && word.IsNumber(y) {
        return word.BoxBool(value.SameNumberValueZero(x, y))
    }
    // 2. Return SameValueNonNumber(x, y).
    return Same(env, x, y)
}

// SameValue (objects.mk) as a word: True, False, or EXC when flattening a rope runs out of memory.
Same(env: mut Env, x: word.Value, y: word.Value): word.Value {
    r := SameValue(mut *env.s, x, y) else err {
        return Fault(env, err)
    }
    return word.BoxBool(r)
}

// ECMA-262 7.2.14 IsStrictlyEqual (sec-isstrictlyequal)
/// IsStrictlyEqual(x, y): `===`.
export IsStrictlyEqual(env: mut Env, x: word.Value, y: word.Value): word.Value {
    // 1. If Type(x) is not Type(y), return false. 2. If x is a Number, return Number::equal(x, y).
    if word.IsNumber(x) && word.IsNumber(y) {
        return word.BoxBool(value.NumberEqual(x, y))
    }
    // 3. Return SameValueNonNumber(x, y): equal words, or two Strings of the same code units.
    // OCT: two BigInts compare by identity until BigInt's cells exist (L3).
    return Same(env, x, y)
}

/// What IsLooselyEqual's step 1 compares as one type: the word's language type.
enum LangType {
    Undefined
    Null
    Boolean
    Number
    String
    Symbol
    BigInt
    Object
}

TypeOf(w: word.Value): LangType {
    if word.IsNumber(w) {
        return LangType.Number
    }
    if word.IsString(w) {
        return LangType.String
    }
    if word.IsObject(w) {
        return LangType.Object
    }
    if word.IsBoolean(w) {
        return LangType.Boolean
    }
    if word.IsSymbol(w) {
        return LangType.Symbol
    }
    if word.IsBigInt(w) {
        return LangType.BigInt
    }
    return if word.IsNull(w) { LangType.Null } else { LangType.Undefined }
}

// ECMA-262 7.2.13 IsLooselyEqual (sec-islooselyequal)
/// IsLooselyEqual(x, y): `==`. Its recursive steps convert one operand and compare again, so it is a loop. Only an
/// Object operand's ToPrimitive runs script, so only then do both operands wait in temporaries; a
/// primitive's conversion holds no cell of the other across an allocation.
export IsLooselyEqual(env: mut Env, x0: word.Value, y0: word.Value): word.Value {
    if word.IsObject(x0) || word.IsObject(y0) || word.IsBigInt(x0) || word.IsBigInt(y0) {
        t := ReserveTopWith(env, [x0, y0][..]) else {
            return word.Exc
        }
        defer Release(env, t)
        return LooseRooted(env, &t)
    }
    var x := x0
    var y := y0
    for {
        match LooseStep(env, x, y) {
            LooseNext.Done(v) {
                return v
            }
            LooseNext.X(v) {
                x = v
            }
            LooseNext.Y(v) {
                y = v
            }
        }
    }
}

// IsLooselyEqual over x and y in temporaries 0 and 1 of `t`, each conversion stored over its operand.
LooseRooted(env: mut Env, t: &Temps): word.Value {
    for {
        match LooseStep(env, t.Load(&*env.vs, 0), t.Load(&*env.vs, 1)) {
            LooseNext.Done(v) {
                return v
            }
            LooseNext.X(v) {
                t.Store(mut *env.vs, 0, v)
            }
            LooseNext.Y(v) {
                t.Store(mut *env.vs, 1, v)
            }
        }
    }
}

/// One turn of IsLooselyEqual: its answer (or a sentinel), or the operand its recursive step converts.
enum LooseNext {
    Done(v: word.Value)
    X(v: word.Value)
    Y(v: word.Value)
}

// IsLooselyEqual's steps 1 to 14 over `x` and `y`: the answer, or the converted operand of a recursive step.
LooseStep(env: mut Env, x: word.Value, y: word.Value): LooseNext {
    tx := TypeOf(x)
    ty := TypeOf(y)
    // 1. If Type(x) is Type(y), return IsStrictlyEqual(x, y).
    if tx == ty {
        return LooseNext.Done(v: IsStrictlyEqual(env, x, y))
    }
    // 2-3. If x is null and y is undefined (or the reverse), return true.
    // B.3.6.2 [[IsHTMLDDA]] equals undefined and null loosely (`x == null`, `x == undefined`).
    if word.IsUndefinedOrNull(x) && word.IsUndefinedOrNull(y) {
        return LooseNext.Done(v: word.True)
    }
    if (word.IsUndefinedOrNull(x) && IsHtmlDdaObj(&*env, y)) || (word.IsUndefinedOrNull(y) && IsHtmlDdaObj(&*env, x)) {
        return LooseNext.Done(v: word.True)
    }
    // 7. If x is a BigInt and y is a String, then let n be StringToBigInt(y); if undefined, return false; else x === n.
    if tx == LangType.BigInt && ty == LangType.String {
        n := StringToBigIntOpt(env, y) else {
            return LooseNext.Done(v: word.False)
        }
        return Converted(n, false)
    }
    // 8. If x is a String and y is a BigInt, return IsLooselyEqual(y, x).
    if tx == LangType.String && ty == LangType.BigInt {
        n := StringToBigIntOpt(env, x) else {
            return LooseNext.Done(v: word.False)
        }
        return Converted(n, true)
    }
    // 13. If (x is Number and y is BigInt) or (x is BigInt and y is Number), compare mathematical values.
    if tx == LangType.BigInt && ty == LangType.Number {
        c := BigIntCompareF64(&*env, x, value.NumberValue(y)) else {
            return LooseNext.Done(v: word.False)
        }
        return LooseNext.Done(v: word.BoxBool(c == 0))
    }
    if tx == LangType.Number && ty == LangType.BigInt {
        c := BigIntCompareF64(&*env, y, value.NumberValue(x)) else {
            return LooseNext.Done(v: word.False)
        }
        return LooseNext.Done(v: word.BoxBool(c == 0))
    }
    // 5. If x is a Number and y is a String, return ! IsLooselyEqual(x, ! ToNumber(y)).
    // 6. If x is a String and y is a Number, return ! IsLooselyEqual(! ToNumber(x), y).
    // 9. If x is a Boolean, return ! IsLooselyEqual(! ToNumber(x), y). 10. The same for y.
    if (tx == LangType.String && ty == LangType.Number) || tx == LangType.Boolean {
        return Converted(ToNumber(env, x), true)
    }
    if (tx == LangType.Number && ty == LangType.String) || ty == LangType.Boolean {
        return Converted(ToNumber(env, y), false)
    }
    // 11. If x is a String, Number, BigInt or Symbol and y is an Object, return ! IsLooselyEqual(x, ?
    // ToPrimitive(y)). 12. The reverse.
    if ty == LangType.Object && tx != LangType.Undefined && tx != LangType.Null {
        return Converted(ToPrimitive(env, y, Hint.Default), false)
    }
    if tx == LangType.Object && ty != LangType.Undefined && ty != LangType.Null {
        return Converted(ToPrimitive(env, x, Hint.Default), true)
    }
    // 14. Return false.
    return LooseNext.Done(v: word.False)
}

// The next turn after converting x (`is_x`) or y to `v`: the answer itself when the conversion threw.
Converted(v: word.Value, is_x: bool): LooseNext {
    if word.IsSentinel(v) {
        return LooseNext.Done(v: v)
    }
    return if is_x { LooseNext.X(v: v) } else { LooseNext.Y(v: v) }
}

// ECMA-262 7.2.12 IsLessThan (sec-islessthan)
/// IsLessThan(x, y, LeftFirst): True, False, Undefined (a NaN operand), or a sentinel. `left_first` orders the two
/// ToPrimitive calls, which may run script: only then do both operands wait in temporaries.
export IsLessThan(env: mut Env, x: word.Value, y: word.Value, left_first: bool): word.Value {
    if !word.IsObject(x) && !word.IsObject(y) {
        // 1-2. ToPrimitive of a primitive is the primitive.
        return LessPrimitives(env, x, y)
    }
    t := ReserveTopWith(env, [x, y][..]) else {
        return word.Exc
    }
    defer Release(env, t)
    return LessRooted(env, &t, left_first)
}

// IsLessThan's steps 1 and 2 over x and y in temporaries 0 and 1 of `t`, each primitive stored over its operand.
LessRooted(env: mut Env, t: &Temps, left_first: bool): word.Value {
    // 1. If LeftFirst is true: a. Let px be ? ToPrimitive(x, number). b. Let py be ? ToPrimitive(y, number).
    // 2. Else: a. Let py be ? ToPrimitive(y, number). b. Let px be ? ToPrimitive(x, number).
    first: u64 = if left_first { 0 } else { 1 }
    p := ToPrimitive(env, t.Load(&*env.vs, first), Hint.Number)
    if word.IsSentinel(p) {
        return p
    }
    t.Store(mut *env.vs, first, p)
    q := ToPrimitive(env, t.Load(&*env.vs, 1 - first), Hint.Number)
    if word.IsSentinel(q) {
        return q
    }
    t.Store(mut *env.vs, 1 - first, q)
    return LessPrimitives(env, t.Load(&*env.vs, 0), t.Load(&*env.vs, 1))
}

// IsLessThan's steps 3 and 4 over primitives `px` and `py`: their conversions run no script, and a String's
// flattening holds the other only when both are Strings (StringLess roots them then).
LessPrimitives(env: mut Env, px: word.Value, py: word.Value): word.Value {
    // 3. If px is a String and py is a String, then compare their code units (steps 3.a to 3.f).
    if word.IsString(px) && word.IsString(py) {
        return StringLess(env, px, py)
    }
    // 4.a. If px is a BigInt and py is a String: let ny be StringToBigInt(py); if undefined return undefined; else BigInt::lessThan(px, ny).
    if word.IsBigInt(px) && word.IsString(py) {
        init_bs := [px, py]
        t := ReserveTopWith(env, init_bs[..]) else {
            return word.Exc
        }
        defer Release(env, t)
        ny := StringToBigIntOpt(env, t.Load(&*env.vs, 1)) else {
            return word.Undefined
        }
        if word.IsSentinel(ny) {
            return ny
        }
        return word.BoxBool(BigIntSignedCmp(&*env, t.Load(&*env.vs, 0), ny) < 0)
    }
    // 4.b. If px is a String and py is a BigInt: let nx be StringToBigInt(px); if undefined return undefined; else BigInt::lessThan(nx, py).
    if word.IsString(px) && word.IsBigInt(py) {
        init_sb := [py, px]
        t := ReserveTopWith(env, init_sb[..]) else {
            return word.Exc
        }
        defer Release(env, t)
        nx := StringToBigIntOpt(env, t.Load(&*env.vs, 1)) else {
            return word.Undefined
        }
        if word.IsSentinel(nx) {
            return nx
        }
        return word.BoxBool(BigIntSignedCmp(&*env, nx, t.Load(&*env.vs, 0)) < 0)
    }
    // 4.c. NOTE: px and py are primitive, so these ToNumeric calls run no script. Root both across ToNumeric.
    init_p := [px, py, word.Undefined]
    tp := ReserveTopWith(env, init_p[..]) else {
        return word.Exc
    }
    defer Release(env, tp)
    nx := ToNumeric(env, tp.Load(&*env.vs, 0))
    if word.IsSentinel(nx) {
        return nx
    }
    tp.Store(mut *env.vs, 2, nx)
    ny := ToNumeric(env, tp.Load(&*env.vs, 1))
    if word.IsSentinel(ny) {
        return ny
    }
    nx_now := tp.Load(&*env.vs, 2)
    // 4.d. If Type(nx) is Type(ny): Number::lessThan or BigInt::lessThan.
    if word.IsBigInt(nx_now) && word.IsBigInt(ny) {
        return word.BoxBool(BigIntSignedCmp(&*env, nx_now, ny) < 0)
    }
    // 4.e-j. Mixed BigInt vs Number exact mathematical comparison.
    if word.IsBigInt(nx_now) {
        c := BigIntCompareF64(&*env, nx_now, value.NumberValue(ny)) else {
            return word.Undefined
        }
        return word.BoxBool(c < 0)
    }
    if word.IsBigInt(ny) {
        c := BigIntCompareF64(&*env, ny, value.NumberValue(nx_now)) else {
            return word.Undefined
        }
        return word.BoxBool(c > 0)
    }
    return NumberLess(value.NumberValue(nx_now), value.NumberValue(ny))
}

// ECMA-262 6.1.6.1.12 Number::lessThan (sec-numeric-types-number-lessThan): Undefined when either is NaN.
NumberLess(a: f64, b: f64): word.Value {
    if a != a || b != b {
        return word.Undefined
    }
    return word.BoxBool(a < b)
}

// IsLessThan steps 3.a to 3.f over Strings `px` and `py`: two flat Strings compare in place; a rope is flattened
// first, both Strings waiting in temporaries across each flattening (an allocation).
StringLess(env: mut Env, px: word.Value, py: word.Value): word.Value {
    cl := env.s.Cells()
    if cl.SpanOf(word.RefIndex(px)).IsSome() && cl.SpanOf(word.RefIndex(py)).IsSome() {
        return FlatLess(&*env, word.RefIndex(px), word.RefIndex(py))
    }
    t := ReserveTopWith(env, [px, py][..]) else {
        return word.Exc
    }
    defer Release(env, t)
    return FlattenedLess(env, &t)
}

// StringLess over the Strings in temporaries 0 and 1 of `t`, each flattened and stored back before the next.
FlattenedLess(env: mut Env, t: &Temps): word.Value {
    for i in 0..2 {
        f := env.s.Flatten(word.RefIndex(t.Load(&*env.vs, Cast[u64](i)))) else err {
            return Fault(env, err)
        }
        t.Store(mut *env.vs, Cast[u64](i), word.EncodeStringUnchecked(f))
    }
    return FlatLess(&*env, word.RefIndex(t.Load(&*env.vs, 0)), word.RefIndex(t.Load(&*env.vs, 1)))
}

// IsLessThan steps 3.a to 3.f over WTF-8 (T5) of flat Strings `fa` and `fb`, read in place: the shared byte prefix is
// a shared code-unit prefix, so the first differing byte's code point decides, compared as UTF-16 code units
// (3.c-3.e); a string that is a prefix of the other is less (3.a-3.b, 3.f).
FlatLess(env: &Env, fa: u32, fb: u32): word.Value {
    cl := env.s.Cells()
    sa := cl.SpanOf(fa) else {
        return word.False
    }
    sb := cl.SpanOf(fb) else {
        return word.False
    }
    a := cl.SpanBytes(sa) else {
        return word.False
    }
    b := cl.SpanBytes(sb) else {
        return word.False
    }
    n := if a.Len() < b.Len() { a.Len() } else { b.Len() }
    var i := 0
    for i < n && a[i] == b[i] {
        i = i + 1
    }
    if i == n {
        // 3.a. If px is a prefix of py, return true. 3.b. If py is a prefix of px, return false.
        return word.BoxBool(a.Len() < b.Len())
    }
    // The sequence holding byte i starts at the same offset in both: back over continuation bytes (10xxxxxx).
    var start := i
    for start > 0 && (a[start] & 0xC0) == 0x80 {
        start = start - 1
    }
    p := string.Pos(byte: Cast[u64](start), odd: false)
    // 3.c-3.e. Let m and n be the code units at the first index where they differ: m < n.
    ua := string.UnitAt(a, p) else { 0 }
    ub := string.UnitAt(b, p) else { 0 }
    if ua != ub {
        return word.BoxBool(ua < ub)
    }
    // A supplementary code point's first unit (its high surrogate) can match; the second differs.
    la := string.UnitAt(a, string.Pos(byte: Cast[u64](start), odd: true)) else { 0 }
    lb := string.UnitAt(b, string.Pos(byte: Cast[u64](start), odd: true)) else { 0 }
    return word.BoxBool(la < lb)
}
