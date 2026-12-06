// Why: Verify `Number`, `Boolean`, `Number.*` statics, `%Number.prototype%` formatting, and exact `Number(BigInt)` rounding through `runtime.Call`.
// What: `Natives` and three `test` blocks covering constructors/wrappers/statics, formatting over `oct_base.num`, and `Number(BigInt)` round-to-nearest-even cases.
// How: Runs native calls inside `object.WithEnv`, checking prototype overrides, `RangeError` bounds, and 53-bit `BigInt` rounding ties.

import builtins.object
import oct_heap.word
import oct_object.bigint
import oct_object.realm
import oct_object.string
import runtime

const Natives: [9]runtime.NativeFn = [NumberNative, BooleanNative, ToStringNative, ValueOfNative, BooleanToStringNative, BooleanValueOfNative, ToFixedNative, ToExponentialNative, ToPrecisionNative]

/// The layout natives' indexes in Natives.
const NToString: u32 = 2
const NToFixed: u32 = 6
const NToExponential: u32 = 7
const NToPrecision: u32 = 8

CtorBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    s := object.Str(env, " 12 ") else {
        ck.That(false)
        return
    }
    // Number(value) converts; Number() is +0; new Number(5) is a wrapper of %Number.prototype%.
    ck.That(object.NumOf(object.CallNative(env, 0, word.Undefined, [s][..])) == 12.0)
    ck.That(object.CallNative(env, 0, word.Undefined, object.NoValues[..]) == word.BoxInt32(0))
    ctor := object.NativeFunction(env, 0, true) else {
        ck.That(false)
        return
    }
    w := runtime.Construct(env, ctor, [word.BoxInt32(5)][..], ctor)
    ck.That(word.IsObject(w) && runtime.GetPrototypeOf(env, word.RefIndex(w)) == env.realm.GetIntrinsic(realm.IntrinsicId.NumberProto))
    ck.That(object.CallNative(env, 3, w, object.NoValues[..]) == word.BoxInt32(5) && object.IsStr(env, object.CallNative(env, 2, w, object.NoValues[..]), "5"))
    // A newTarget whose `prototype` is an object gives the wrapper that prototype.
    p := object.NewObj(env) else {
        ck.That(false)
        return
    }
    ck.That(!word.IsSentinel(runtime.GenericDefineNamed(env, ctor, env.names.prototype, p)))
    w2 := runtime.Construct(env, ctor, [word.BoxInt32(6)][..], ctor)
    ck.That(runtime.GetPrototypeOf(env, word.RefIndex(w2)) == p && object.CallNative(env, 3, w2, object.NoValues[..]) == word.BoxInt32(6))
    // thisNumberValue refuses a non-number.
    ck.That(object.ThrewOf(env, object.CallNative(env, 3, s, object.NoValues[..]), realm.IntrinsicId.TypeErrorProto))
    // The statics take no conversion.
    ck.That(IsInteger(word.Box(3.0)) && !IsInteger(word.Box(3.5)) && !IsInteger(s))
    ck.That(IsSafeInteger(word.Box(9007199254740991.0)) && !IsSafeInteger(word.Box(9007199254740992.0)))
    ck.That(IsNaN(word.Box(0.0 / 0.0)) && !IsNaN(s) && IsFinite(word.BoxInt32(1)) && !IsFinite(word.Box(1.0 / 0.0)) && !IsFinite(s))
    // Boolean: a conversion when called, a wrapper with `new`, toString and valueOf on both.
    ck.That(object.CallNative(env, 1, word.Undefined, [s][..]) == word.True && object.CallNative(env, 1, word.Undefined, object.NoValues[..]) == word.False)
    bctor := object.NativeFunction(env, 1, true) else {
        ck.That(false)
        return
    }
    bw := runtime.Construct(env, bctor, [word.BoxInt32(0)][..], bctor)
    ck.That(word.IsObject(bw) && object.CallNative(env, 5, bw, object.NoValues[..]) == word.False)
    ck.That(object.IsStr(env, object.CallNative(env, 4, word.True, object.NoValues[..]), "true") && object.IsStr(env, object.CallNative(env, 4, bw, object.NoValues[..]), "false"))
    ck.That(object.ThrewOf(env, object.CallNative(env, 4, word.BoxInt32(1), object.NoValues[..]), realm.IntrinsicId.TypeErrorProto))
}

test "L1-75 Number and Boolean: constructors, wrappers, statics, valueOf (ECMA-262 20.3, 21.1.1, 21.1.2)" (sys: &System) {
    Assert(try object.WithEnv(sys, Natives[..], CtorBody))
}

/// Calls layout native `i` with `this` and one argument `arg`.
Layout(env: mut runtime.Env, i: u32, this: word.Value, arg: word.Value): word.Value {
    return object.CallNative(env, i, this, [arg][..])
}

LayoutBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    x := word.Box(1.5)
    ck.That(object.IsStr(env, Layout(env, NToFixed, x, word.BoxInt32(2)), "1.50") && object.IsStr(env, Layout(env, NToFixed, x, word.Undefined), "2"))
    ck.That(object.ThrewOf(env, Layout(env, NToFixed, x, word.BoxInt32(101)), realm.IntrinsicId.RangeErrorProto))
    ck.That(object.ThrewOf(env, Layout(env, NToFixed, x, word.Box(1.0 / 0.0)), realm.IntrinsicId.RangeErrorProto))
    ck.That(object.IsStr(env, Layout(env, NToExponential, word.BoxInt32(123), word.BoxInt32(1)), "1.2e+2"))
    ck.That(object.ThrewOf(env, Layout(env, NToExponential, x, word.BoxInt32(-1)), realm.IntrinsicId.RangeErrorProto))
    ck.That(object.IsStr(env, Layout(env, NToPrecision, word.Box(123.456), word.BoxInt32(4)), "123.5") && object.IsStr(env, Layout(env, NToPrecision, x, word.Undefined), "1.5"))
    ck.That(object.ThrewOf(env, Layout(env, NToPrecision, x, word.BoxInt32(0)), realm.IntrinsicId.RangeErrorProto))
    // Infinity's layouts are its String once the conversions pass, before the range check.
    ck.That(object.IsStr(env, Layout(env, NToPrecision, word.Box(1.0 / 0.0), word.BoxInt32(200)), "Infinity"))
    ck.That(object.IsStr(env, Layout(env, NToString, word.BoxInt32(255), word.BoxInt32(16)), "ff"))
    ck.That(object.IsStr(env, Layout(env, NToString, word.Box(-0.5), word.BoxInt32(2)), "-0.1"))
    ck.That(object.ThrewOf(env, Layout(env, NToString, x, word.BoxInt32(37)), realm.IntrinsicId.RangeErrorProto))
    ck.That(object.ThrewOf(env, Layout(env, NToString, x, word.BoxInt32(1)), realm.IntrinsicId.RangeErrorProto))
}

test "L1-75 Number.prototype toString(radix), toFixed, toExponential, toPrecision over oct_base.num (ECMA-262 21.1.3)" (sys: &System) {
    Assert(try object.WithEnv(sys, Natives[..], LayoutBody))
}

BigIntToNumberBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    m1: [1]u64 = [1]
    bi1 := bigint.NewBigInt(mut runtime.HeapOf(mut *env.s), false, m1[..]) else {
        ck.That(false)
        return
    }
    ck.That(object.NumOf(object.CallNative(env, 0, word.Undefined, [word.EncodeBigIntUnchecked(bi1)][..])) == 1.0)
    m42: [1]u64 = [42]
    bi_neg := bigint.NewBigInt(mut runtime.HeapOf(mut *env.s), true, m42[..]) else {
        ck.That(false)
        return
    }
    ck.That(object.NumOf(object.CallNative(env, 0, word.Undefined, [word.EncodeBigIntUnchecked(bi_neg)][..])) == -42.0)
    // Ties to even at 2^53 + 1 -> 2^53 (9007199254740992.0); 2^53 + 3 -> 2^53 + 4 (9007199254740996.0).
    m_even: [1]u64 = [9007199254740993]
    bi_tie_even := bigint.NewBigInt(mut runtime.HeapOf(mut *env.s), false, m_even[..]) else {
        ck.That(false)
        return
    }
    ck.That(object.NumOf(object.CallNative(env, 0, word.Undefined, [word.EncodeBigIntUnchecked(bi_tie_even)][..])) == 9007199254740992.0)
    m_odd: [1]u64 = [9007199254740995]
    bi_tie_odd := bigint.NewBigInt(mut runtime.HeapOf(mut *env.s), false, m_odd[..]) else {
        ck.That(false)
        return
    }
    ck.That(object.NumOf(object.CallNative(env, 0, word.Undefined, [word.EncodeBigIntUnchecked(bi_tie_odd)][..])) == 9007199254740996.0)
    // 2^1024 overflows binary64 to +Infinity.
    var m_inf: [17]u64 = [0; 17]
    m_inf[16] = 1
    bi_inf := bigint.NewBigInt(mut runtime.HeapOf(mut *env.s), false, m_inf[..]) else {
        ck.That(false)
        return
    }
    ck.That(object.NumOf(object.CallNative(env, 0, word.Undefined, [word.EncodeBigIntUnchecked(bi_inf)][..])) == 1.0 / 0.0)
}

test "O07A Number(BigInt) exact round-to-nearest-even conversion (ECMA-262 21.1.1.1)" (sys: &System) {
    Assert(try object.WithEnv(sys, Natives[..], BigIntToNumberBody))
}
