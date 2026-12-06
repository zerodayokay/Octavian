// Why: ECMA-262 type conversions and relational/equality comparisons must obey hint order,
// primitive wrapping rules, BigInt coercion, and GC rooting across script callbacks.
// What: unit tests for ToPrimitive, ToNumber, ToString, ToObject, IsLooselyEqual,
// IsLessThan, SameValueZero, and BigInt conversions under moving GC.
// How: invokes conversions.mk and equality.mk on primitives, custom Symbol.toPrimitive
// objects, and BigInts with forced nursery collections.

import oct_heap.word
import oct_object.bigint
import oct_object.cell
import oct_object.realm
import oct_object.string
import oct_object.symbol
import stdmath = std.math

/// Native 8: returns 42.
Native42(env: mut Env, fp: u64): word.Value {
    _ = env
    _ = fp
    return word.BoxInt32(42)
}

/// Defines data property `name` of `obj` to `v`; true when it was defined.
Put(env: mut Env, obj: word.Value, name: str, v: word.Value): bool {
    k := Atom(env, name) else {
        return false
    }
    return GenericDefineNamed(env, obj, k, v) == v
}

/// A plain object whose `valueOf` and `toString` are the builtins of natives `vo` and `ts` (or absent for -1).
WithMethods(env: mut Env, vo: i32, ts: i32): word.Value {
    o := NewObj(env) else {
        return word.Undefined
    }
    w := word.EncodeObjectUnchecked(o)
    if vo >= 0 && !Put(env, w, "valueOf", Builtin(env, Cast[u32](vo), false)) {
        return word.Undefined
    }
    if ts >= 0 && !Put(env, w, "toString", Builtin(env, Cast[u32](ts), false)) {
        return word.Undefined
    }
    return w
}

ToPrimitiveCalls(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    // OrdinaryToPrimitive: valueOf first for number and default, toString first for string; a method answering an
    // Object is passed over (native 0 answers `this`), and a missing one too.
    o1 := WithMethods(env, 8, 2)
    ck.That(ToPrimitive(env, o1, Hint.Number) == word.BoxInt32(42) && ToPrimitive(env, o1, Hint.Default) == word.BoxInt32(42))
    ck.That(ToPrimitive(env, o1, Hint.String) == word.Undefined)
    o2 := WithMethods(env, 0, 8)
    ck.That(ToPrimitive(env, o2, Hint.Number) == word.BoxInt32(42))
    o3 := WithMethods(env, -1, 8)
    ck.That(ToPrimitive(env, o3, Hint.Number) == word.BoxInt32(42))
    // No callable method: a TypeError; a throwing one: its throw.
    o4 := WithMethods(env, 0, 0)
    ck.That(ThrewTypeError(env, ToPrimitive(env, o4, Hint.Number)))
    o5 := WithMethods(env, 3, 8)
    ck.That(ThrewTypeError(env, ToPrimitive(env, o5, Hint.Number)))
    // A primitive is its own primitive.
    ck.That(ToPrimitive(env, word.BoxInt32(5), Hint.String) == word.BoxInt32(5))
    // @@toPrimitive is called with the hint's String (native 2 answers its first argument), before valueOf.
    hasher := cell.AgentHashGen.New(env.s.state, TestAgent, TestSecret)
    wk := symbol.NewWellKnownSymbols(mut *env.s, env.atoms, &hasher) else {
        ck.That(false)
        return
    }
    env.names.to_primitive = wk.Get(symbol.WellKnownId.ToPrimitive)
    o6 := WithMethods(env, 8, 8)
    key := word.EncodeSymbolUnchecked(env.names.to_primitive)
    ck.That(GenericDefineKeyed(env, o6, key, Builtin(env, 2, false)) != word.Exc)
    ck.That(ToPrimitive(env, o6, Hint.String) == AtomWord(env.names.hint_string))
    ck.That(ToPrimitive(env, o6, Hint.Number) == AtomWord(env.names.hint_number))
    ck.That(ToPrimitive(env, o6, Hint.Default) == AtomWord(env.names.hint_default))
    // A non-callable @@toPrimitive is a TypeError; one answering an Object too.
    o7 := WithMethods(env, 8, 8)
    ck.That(GenericDefineKeyed(env, o7, key, word.BoxInt32(1)) != word.Exc)
    ck.That(ThrewTypeError(env, ToPrimitive(env, o7, Hint.Number)))
    o8 := WithMethods(env, 8, 8)
    ck.That(GenericDefineKeyed(env, o8, key, Builtin(env, 0, false)) != word.Exc)
    ck.That(ThrewTypeError(env, ToPrimitive(env, o8, Hint.Number)))
    env.names.to_primitive = 0
}

test "L1-63: ToPrimitive calls Symbol.toPrimitive, valueOf and toString in the hint's order" (sys: &System) {
    Assert(WithEnv(sys, ToPrimitiveCalls).Must())
}

NumberAndString(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    nan := word.Box(stdmath.Nan)
    s1 := Str(env, "  12.5 \n") else {
        ck.That(false)
        return
    }
    s2 := Str(env, "abc") else {
        ck.That(false)
        return
    }
    s3 := Str(env, "") else {
        ck.That(false)
        return
    }
    ck.That(ToNumber(env, s1) == word.Box(12.5) && ToNumber(env, s3) == word.BoxInt32(0))
    ck.That(ToNumber(env, s2) == nan && ToNumber(env, word.Undefined) == nan)
    ck.That(ToNumber(env, word.True) == word.BoxInt32(1) && ToNumber(env, word.Null) == word.BoxInt32(0))
    ck.That(ToNumber(env, WithMethods(env, 8, -1)) == word.BoxInt32(42))
    ck.That(ToNumeric(env, WithMethods(env, 8, -1)) == word.BoxInt32(42))
    // ToString: Number::toString's shortest form, -0 as "0", the special values' names, an Object's toString.
    ck.That(IsStr(env, ToString(env, word.BoxInt32(42)), "42") && IsStr(env, ToString(env, word.Box(-0.0)), "0"))
    ck.That(IsStr(env, ToString(env, word.Box(1.5)), "1.5") && IsStr(env, ToString(env, word.Box(1e21)), "1e+21"))
    ck.That(IsStr(env, ToString(env, word.Undefined), "undefined") && IsStr(env, ToString(env, word.False), "false"))
    ck.That(ToString(env, s2) == s2)
    ck.That(IsStr(env, ToString(env, WithMethods(env, 0, 8)), "42"))
    // ToBoolean: the empty String is false, any other String and any Object true.
    ck.That(ToBoolean(env, s3) == word.False && ToBoolean(env, s2) == word.True && ToBoolean(env, WithMethods(env, -1, -1)) == word.True)
    ck.That(ToBoolean(env, word.Box(stdmath.Nan)) == word.False && ToBoolean(env, word.BoxInt32(3)) == word.True)
    // ToPropertyKey: an Object keys as its toString's result, here the Number 42, which stays a Number standing for
    // its String (PR1); a String or a Symbol is its own key.
    ck.That(ToPropertyKey(env, WithMethods(env, 0, 8)) == word.BoxInt32(42) && ToPropertyKey(env, word.BoxInt32(3)) == word.BoxInt32(3))
    ck.That(ToPropertyKey(env, s2) == s2 && IsStr(env, ToPropertyKey(env, word.True), "true"))
    // ToLength and ToIndex.
    ck.That(ToLength(env, word.BoxInt32(-5)) == word.BoxInt32(0) && ToLength(env, word.Box(3.7)) == word.BoxInt32(3))
    ck.That(ToLength(env, word.Box(1e300)) == word.Box(9007199254740991.0))
    ck.That(ToIndex(env, word.Undefined) == word.BoxInt32(0) && ToIndex(env, word.Box(5.9)) == word.BoxInt32(5))
    ck.That(ToIndex(env, word.BoxInt32(-1)) == word.Exc)
    env.s.agent_cx.pending = word.Undefined
}

test "L1-63: ToNumber, ToNumeric, ToString, ToBoolean, ToPropertyKey, ToLength and ToIndex" (sys: &System) {
    Assert(WithEnv(sys, NumberAndString).Must())
}

Objects(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    // ToObject: an Object is itself; a Number and a String are wrapped in the realm's prototypes; undefined throws.
    o := WithMethods(env, -1, -1)
    ck.That(ToObject(env, o) == o)
    n := ToObject(env, word.BoxInt32(7))
    ck.That(word.IsObject(n) && GetPrototypeOf(env, word.RefIndex(n)) == env.realm.GetIntrinsic(realm.IntrinsicId.NumberProto))
    s := Str(env, "abc") else {
        ck.That(false)
        return
    }
    w := ToObject(env, s)
    ck.That(word.IsObject(w) && GenericGetNamed(env, w, env.names.length) == word.BoxInt32(3))
    ck.That(GenericGetKeyed(env, w, word.BoxInt32(1)) != word.Exc)
    ck.That(ThrewTypeError(env, ToObject(env, word.Undefined)) && ThrewTypeError(env, ToObject(env, word.Null)))
    ck.That(ThrewTypeError(env, ToNumber(env, word.EncodeSymbolUnchecked(TestSymbol(env)))))
}

/// A fresh symbol, for the TypeError of ToNumber(Symbol).
TestSymbol(env: mut Env): u32 {
    hasher := cell.AgentHashGen.New(env.s.state, TestAgent, TestSecret)
    wk := symbol.NewWellKnownSymbols(mut *env.s, env.atoms, &hasher) else {
        return 0
    }
    return wk.Get(symbol.WellKnownId.Iterator)
}

test "L1-63: ToObject wraps primitives in the realm's prototypes and throws for undefined and null" (sys: &System) {
    Assert(WithEnv(sys, Objects).Must())
}

Comparisons(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    one := Str(env, "1") else {
        ck.That(false)
        return
    }
    a1 := Str(env, "a") else {
        ck.That(false)
        return
    }
    a2 := Str(env, "a") else {
        ck.That(false)
        return
    }
    aa := Str(env, "aa") else {
        ck.That(false)
        return
    }
    b := Str(env, "b") else {
        ck.That(false)
        return
    }
    nan := word.Box(stdmath.Nan)
    // IsStrictlyEqual: Numbers by value (NaN unequal, +0 equal to -0), Strings by code units, others by identity.
    ck.That(IsStrictlyEqual(env, a1, a2) == word.True && IsStrictlyEqual(env, a1, b) == word.False)
    ck.That(IsStrictlyEqual(env, nan, nan) == word.False && IsStrictlyEqual(env, word.Box(-0.0), word.BoxInt32(0)) == word.True)
    ck.That(IsStrictlyEqual(env, word.BoxInt32(1), one) == word.False)
    // SameValue and SameValueZero on zeros and NaN.
    ck.That(SameValueZero(env, word.Box(-0.0), word.BoxInt32(0)) == word.True && SameValueZero(env, nan, nan) == word.True)
    ck.That(Same(env, word.Box(-0.0), word.BoxInt32(0)) == word.False)
    // IsLooselyEqual: conversions between Number, String and Boolean, null and undefined, and ToPrimitive of an Object.
    ck.That(IsLooselyEqual(env, word.BoxInt32(1), one) == word.True && IsLooselyEqual(env, one, word.True) == word.True)
    ck.That(IsLooselyEqual(env, word.Null, word.Undefined) == word.True && IsLooselyEqual(env, word.Null, word.BoxInt32(0)) == word.False)
    ck.That(IsLooselyEqual(env, word.BoxInt32(0), word.False) == word.True && IsLooselyEqual(env, nan, nan) == word.False)
    ck.That(IsLooselyEqual(env, WithMethods(env, 8, -1), word.BoxInt32(42)) == word.True)
    ck.That(IsLooselyEqual(env, word.Undefined, WithMethods(env, 8, -1)) == word.False)
    // IsLessThan: code-unit order of Strings, a prefix first, NaN undefined, Numbers by value.
    ck.That(IsLessThan(env, a1, b, true) == word.True && IsLessThan(env, b, a1, true) == word.False)
    ck.That(IsLessThan(env, a1, aa, true) == word.True && IsLessThan(env, aa, a1, false) == word.False)
    ck.That(IsLessThan(env, word.BoxInt32(1), nan, true) == word.Undefined)
    ck.That(IsLessThan(env, one, word.BoxInt32(2), true) == word.True)
    // U+1F600 is "😀" in UTF-16, so it sorts below U+FFFF, although its UTF-8 bytes sort above.
    emoji := env.s.NewFlat([u8(0xF0), 0x9F, 0x98, 0x80][..]) else {
        ck.That(false)
        return
    }
    top := env.s.NewFlat([u8(0xEF), 0xBF, 0xBF][..]) else {
        ck.That(false)
        return
    }
    ck.That(IsLessThan(env, word.EncodeStringUnchecked(emoji), word.EncodeStringUnchecked(top), true) == word.True)
    ck.That(IsLessThan(env, WithMethods(env, 8, -1), word.BoxInt32(43), true) == word.True)
}

test "L1-63: IsStrictlyEqual, SameValue(Zero), IsLooselyEqual and IsLessThan" (sys: &System) {
    Assert(WithEnv(sys, Comparisons).Must())
}

MakeBigIntWord(env: mut Env, negative: bool, limbs: []u64): ?word.Value {
    var h := HeapOf(mut *env.s)
    idx := bigint.NewBigInt(mut h, negative, limbs) else {
        return none
    }
    return some(word.EncodeBigIntUnchecked(idx))
}

StrEquals(env: mut Env, got: word.Value, expected: str): bool {
    if !word.IsString(got) {
        return false
    }
    w := Str(env, expected) else {
        return false
    }
    return StringsEqual(mut *env.s, word.RefIndex(got), word.RefIndex(w)) else { false }
}

BigIntConversions(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    zero := MakeBigIntWord(env, false, [u64(0)][..]) else {
        ck.That(false)
        return
    }
    one := MakeBigIntWord(env, false, [u64(1)][..]) else {
        ck.That(false)
        return
    }
    neg_one := MakeBigIntWord(env, true, [u64(1)][..]) else {
        ck.That(false)
        return
    }
    two_64 := MakeBigIntWord(env, false, [u64(0), 1][..]) else {
        ck.That(false)
        return
    }
    neg_two_64 := MakeBigIntWord(env, true, [u64(0), 1][..]) else {
        ck.That(false)
        return
    }
    // 1. ToBoolean(BigInt): 0n is false, any nonzero BigInt is true.
    ck.That(ToBoolean(env, zero) == word.False)
    ck.That(ToBoolean(env, one) == word.True)
    ck.That(ToBoolean(env, neg_one) == word.True)
    ck.That(ToBoolean(env, two_64) == word.True)
    // 2. ToString(BigInt): radix-10 across zero, 1-limb, multi-limb, negative.
    ck.That(StrEquals(env, ToString(env, zero), "0"))
    ck.That(StrEquals(env, ToString(env, one), "1"))
    ck.That(StrEquals(env, ToString(env, neg_one), "-1"))
    ck.That(StrEquals(env, ToString(env, two_64), "18446744073709551616"))
    ck.That(StrEquals(env, ToString(env, neg_two_64), "-18446744073709551616"))
    // 3. Multi-limb (>64 limbs) divide-and-conquer BigInt formatting: 10^(18 * 75) (> 4400 bits, > 69 limbs).
    ten18: [1]u64 = [u64(1_000_000_000) *% u64(1_000_000_000)]
    var a_buf: [128]u64 = [0; 128]
    var b_buf: [128]u64 = [0; 128]
    a_buf[0] = 1
    var n_limbs := 1
    var empty_sc: [0]u64 = []
    for _ in 0..75 {
        for j in 0..n_limbs + 1 {
            b_buf[j] = 0
        }
        bigint.Mul(mut b_buf[0..n_limbs + 1], a_buf[0..n_limbs], ten18[..], mut empty_sc[..])
        n_limbs += 1
        for n_limbs > 1 && b_buf[n_limbs - 1] == 0 {
            n_limbs -= 1
        }
        for j in 0..n_limbs {
            a_buf[j] = b_buf[j]
        }
    }
    big_w := MakeBigIntWord(env, false, a_buf[0..n_limbs]) else {
        ck.That(false)
        return
    }
    t := ReserveTopWith(env, [big_w, neg_two_64, word.Undefined][..]) else {
        ck.That(false)
        return
    }
    defer Release(env, t)
    ck.That(bigint.CellsOf(&HeapOf(mut *env.s)).LimbCount(word.RefIndex(t.Load(&*env.vs, 0))) > 64)
    big_s := ToString(env, t.Load(&*env.vs, 0))
    ck.That(word.IsString(big_s))
    if word.IsString(big_s) {
        s_idx := word.RefIndex(big_s)
        expected_len := 1 + 75 * 18
        ck.That(env.s.Cells().ByteLen(s_idx) == Cast[u32](expected_len))
        if span := env.s.Cells().SpanOf(s_idx) {
            var d_buf: [1400]u8 = [0; 1400]
            env.s.Cells().ReadBytes(span.idx, span.size, span.off, mut d_buf[0..expected_len])
            var dec_ok := d_buf[0] == 0x31
            for j in 1..expected_len {
                if d_buf[j] != 0x30 {
                    dec_ok = false
                    break
                }
            }
            ck.That(dec_ok)
        } else {
            ck.That(false)
        }
    }
    // 4. ToObject(BigInt): InstanceBigIntWrapper with BigIntProto, survives moving GC.
    env.s.nursery.Attach(env.s.c, mut *env.s.agent_cx)
    wrapped := ToObject(env, t.Load(&*env.vs, 1))
    ck.That(word.IsObject(wrapped))
    t.Store(mut *env.vs, 2, wrapped)
    before_gc := CollectionCount(&*env)
    env.s.agent_cx.collect_due = 1
    Safepoint(env)
    ck.That(CollectionCount(&*env) > before_gc)
    w_after := t.Load(&*env.vs, 2)
    ck.That(word.IsObject(w_after))
    w_idx := word.RefIndex(w_after)
    ck.That(GetPrototypeOf(env, w_idx) == env.realm.GetIntrinsic(realm.IntrinsicId.BigIntProto))
    var h2 := HeapOf(mut *env.s)
    rec2 := env.ss.GetShape(h2.ShapeId(w_idx))
    ck.That(rec2.instance_type == cell.InstanceBigIntWrapper)
    inner := h2.LoadValue(w_idx, cell.ObjectCellSize(u32(rec2.internal_words), u32(rec2.inline_cap)), OffWrappedValue)
    ck.That(word.IsBigInt(inner) && StrEquals(env, ToString(env, inner), "-18446744073709551616"))
}

test "L3-67: BigInt ToBoolean, ToString and ToObject with moving GC" (sys: &System) {
    Assert(WithEnv(sys, BigIntConversions).Must())
}
