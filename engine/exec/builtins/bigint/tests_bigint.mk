// Why: Verifies `BigInt` construction, `asIntN`/`asUintN`, prototype methods, clause-7 conversions, >64-limb divide-and-conquer parity with `std.big`, interrupt polls, and root rewriting.
// What: Eight `test` blocks covering constructor coercion, string/number parsing, bit-wrapping bounds, divide-and-conquer correctness, `TERM` polling, and `RewriteRoots` GC safety.
// How: Cross-checks arbitrary-precision parse and formatting output against `std.big.Int` over real `runtime.Call` frames.

import builtins.object
import oct_heap.word
import oct_object.bigint
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_object.tuning
import runtime
import std.big
import std.math

const Natives: [7]runtime.NativeFn = [
    BigIntNative,
    AsIntNNative,
    AsUintNNative,
    ToStringNative,
    ToLocaleStringNative,
    ValueOfNative,
    Mover,
]

const NBigInt: u32 = 0
const NAsIntN: u32 = 1
const NAsUintN: u32 = 2
const NToString: u32 = 3
const NToLocaleString: u32 = 4
const NValueOf: u32 = 5
const NMover: u32 = 6

/// Callback for `valueOf` / `toString` tests: when `from` is set, rewrites roots `from -> to` once; returns `ret`.
Mover(env: mut runtime.Env, fp: u64): word.Value {
    from := Prop(env, runtime.CalleeArg(&*env, fp), "from")
    if !word.IsUndefined(from) {
        n := runtime.RewriteRoots(env, from, Prop(env, runtime.CalleeArg(&*env, fp), "to"))
        SetProp(env, runtime.CalleeArg(&*env, fp), "from", word.Undefined)
        SetProp(env, runtime.CalleeArg(&*env, fp), "moved", word.BoxInt32(Cast[i32](n)))
    }
    return Prop(env, runtime.CalleeArg(&*env, fp), "ret")
}

/// Property `name` of object `o`.
Prop(env: mut runtime.Env, o: word.Value, name: str): word.Value {
    atom := object.Atom(env, name) else {
        return word.Exc
    }
    return runtime.GenericGetNamed(env, o, atom)
}

/// Defines data property `name` of object `o` as `v`.
SetProp(env: mut runtime.Env, o: word.Value, name: str, v: word.Value) {
    atom := object.Atom(env, name) else {
        return
    }
    _ = runtime.GenericDefineNamed(env, o, atom, v)
}

/// Calls `BigInt(arg)`.
CallBigInt(env: mut runtime.Env, arg: word.Value): word.Value {
    return object.CallNative(env, NBigInt, word.Undefined, [arg][..])
}

/// Creates a BigInt from decimal/hex/binary/octal literal string `s`.
Bi(env: mut runtime.Env, s: str): word.Value {
    sv := object.Str(env, s) else {
        return word.Exc
    }
    return CallBigInt(env, sv)
}

/// True when `w` is a BigInt equal to `std.big.Int` `want` and passes canonical limb normalization.
BigIntIs(env: mut runtime.Env, w: word.Value, want: &big.Int): bool {
    if !word.IsBigInt(w) {
        return false
    }
    idx := word.RefIndex(w)
    var h := runtime.HeapOf(mut *env.s)
    cl := bigint.CellsOf(&h)
    words := want.Words()
    n := cl.LimbCount(idx)
    if cl.IsNegative(idx) != (want.Sign() < 0) || n != Trunc[u64](words.Len()) {
        return false
    }
    if n > 0 && cl.Limb(idx, n, n -% 1) == 0 {
        return false
    }
    for i in 0..words.Len() {
        if cl.Limb(idx, n, Trunc[u64](i)) != words[i] {
            return false
        }
    }
    return true
}

/// True when `w` is a BigInt whose decimal string equals `want`.
BiStrIs(env: mut runtime.Env, w: word.Value, want: str): bool {
    if !word.IsBigInt(w) {
        return false
    }
    s := object.CallNative(env, NToString, w, object.NoValues[..])
    return object.IsStr(env, s, want)
}

/// Builds a `BigInt` wrapper object (`InstanceBigIntWrapper`, `[[BigIntData]]` = `bi`).
MakeBigIntWrapper(env: mut runtime.Env, bi: word.Value): word.Value {
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceBigIntWrapper, realm.EncodeIntrinsicProto(realm.IntrinsicId.BigIntProto), 0, 1, env.realm.Subspace(), 0)) else {
        return word.Exc
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, closure.NoSlots[..]) else {
        return word.Exc
    }
    if !h.InitValue(o.idx, o.size, object.OffPrimitiveData, bi) {
        return word.Exc
    }
    return word.EncodeObjectUnchecked(o.idx)
}

/// Registers `%BigInt.prototype%` in the test fixture's realm (needed until `object/test_host.mk` adds it).
EnsureBigIntProto(env: mut runtime.Env): bool {
    p := object.NewPlain(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto)) else {
        return false
    }
    return env.realm.SetIntrinsic(realm.IntrinsicId.BigIntProto, word.EncodeObjectUnchecked(p))
}

CtorNumsBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    ck.That(EnsureBigIntProto(env))
    // new BigInt(...) throws TypeError before inspecting argument.
    ctor := object.NativeFunction(env, NBigInt, true) else {
        ck.That(false)
        return
    }
    bad_arg := object.NewObj(env) else {
        ck.That(false)
        return
    }
    m_throw := object.NativeFunction(env, NMover, false) else {
        ck.That(false)
        return
    }
    SetProp(env, m_throw, "ret", word.Box(1.5))
    SetProp(env, bad_arg, "valueOf", m_throw)
    ck.That(object.ThrewOf(env, runtime.Construct(env, ctor, [bad_arg][..], ctor), realm.IntrinsicId.TypeErrorProto))
    // BigInt() with no argument, undefined, null, Symbol throws TypeError.
    ck.That(object.ThrewOf(env, object.CallNative(env, NBigInt, word.Undefined, object.NoValues[..]), realm.IntrinsicId.TypeErrorProto))
    ck.That(object.ThrewOf(env, CallBigInt(env, word.Undefined), realm.IntrinsicId.TypeErrorProto))
    ck.That(object.ThrewOf(env, CallBigInt(env, word.Null), realm.IntrinsicId.TypeErrorProto))
    // Booleans and BigInt passthrough.
    ck.That(BiStrIs(env, CallBigInt(env, word.True), "1") && BiStrIs(env, CallBigInt(env, word.False), "0"))
    b42 := Bi(env, "42")
    ck.That(CallBigInt(env, b42) == b42)
    // Int32 and integral doubles (including -0, 2^53, 2^64, max finite f64).
    ck.That(BiStrIs(env, CallBigInt(env, word.BoxInt32(0)), "0"))
    ck.That(BiStrIs(env, CallBigInt(env, word.Box(-0.0)), "0"))
    ck.That(BiStrIs(env, CallBigInt(env, word.BoxInt32(-12345)), "-12345"))
    ck.That(BiStrIs(env, CallBigInt(env, word.Box(9007199254740991.0)), "9007199254740991"))
    ck.That(BiStrIs(env, CallBigInt(env, word.Box(9007199254740992.0)), "9007199254740992"))
    ck.That(BiStrIs(env, CallBigInt(env, word.Box(-9007199254740992.0)), "-9007199254740992"))
    ck.That(BiStrIs(env, CallBigInt(env, word.Box(18446744073709551616.0)), "18446744073709551616"))
    max_f64 := f64.FromBits(0x7FEF_FFFF_FFFF_FFFF)
    max_hex := object.CallNative(env, NToString, CallBigInt(env, word.Box(max_f64)), [word.BoxInt32(16)][..])
    ck.That(object.IsStr(env, max_hex, "fffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"))
    // Non-integral or non-finite doubles throw RangeError.
    for bad_num in [1.5, -0.5, 0.0 / 0.0, 1.0 / 0.0, -1.0 / 0.0] {
        ck.That(object.ThrewOf(env, CallBigInt(env, word.Box(bad_num)), realm.IntrinsicId.RangeErrorProto))
    }
}

test "BigInt(value) constructor: new rejection, numbers, Booleans (ECMA-262 21.2.1.1)" (sys: &System) {
    Assert(try object.WithEnv(sys, Natives[..], CtorNumsBody))
}

CtorStringsBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    // String parsing: whitespace, signed, non-decimal prefixes, invalid syntax.
    for zstr in ["", "   ", "\t\n\r \u{00A0}\u{1680}\u{2000}\u{200A}\u{2028}\u{2029}\u{202F}\u{205F}\u{3000}\u{FEFF}", "0", "+0", "-0", "0000", "-0000", "0x0", "0b0", "0o0"] {
        ck.That(BiStrIs(env, Bi(env, zstr), "0"))
    }
    vt_ff := word.EncodeStringUnchecked(env.s.NewFlat([u8(0x0B), 0x0C, 0x34, 0x32, 0x0B, 0x0C][..]) else { 0 })
    ck.That(BiStrIs(env, CallBigInt(env, vt_ff), "42"))
    ck.That(BiStrIs(env, Bi(env, "  +0042 \n"), "42"))
    ck.That(BiStrIs(env, Bi(env, "\u{3000}-999999999999999999999\u{FEFF}"), "-999999999999999999999"))
    ck.That(BiStrIs(env, Bi(env, "0b11111111111111111111111111111111111111111111111111111111111111111"), "36893488147419103231"))
    ck.That(BiStrIs(env, Bi(env, "0O7777777777777777777777"), "73786976294838206463"))
    ck.That(BiStrIs(env, Bi(env, "0xdeadBEEFcafeBABE0123456789abcdef"), "295990755076957304698161171062762229231"))
    for bad_str in ["+0x1", "-0x1", "+0b1", "-0o1", "0x", "0b", "0o", "0xG", "0b2", "0o8", "1_000", "1.0", "1e2", "1n", "abc", "+", "-", "1 2"] {
        ck.That(object.ThrewOf(env, Bi(env, bad_str), realm.IntrinsicId.SyntaxErrorProto))
    }
    // Lone surrogate in string fails SyntaxError.
    surr := word.EncodeStringUnchecked(env.s.NewFlat([u8(0x31), 0xED, 0xA0, 0x80][..]) else { 0 })
    ck.That(object.ThrewOf(env, CallBigInt(env, surr), realm.IntrinsicId.SyntaxErrorProto))
}

test "BigInt(value) constructor: strings, whitespace, radices, syntax errors (ECMA-262 21.2.1.1)" (sys: &System) {
    Assert(try object.WithEnv(sys, Natives[..], CtorStringsBody))
}

CtorToPrimBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    bad_arg := object.NewObj(env) else {
        ck.That(false)
        return
    }
    // Object ToPrimitive(hint="number"): valueOf preferred over toString; fallback to toString when valueOf returns Object.
    obj := object.NewObj(env) else {
        ck.That(false)
        return
    }
    m_val := object.NativeFunction(env, NMover, false) else {
        ck.That(false)
        return
    }
    SetProp(env, m_val, "ret", object.Str(env, "123") else { word.Undefined })
    m_str := object.NativeFunction(env, NMover, false) else {
        ck.That(false)
        return
    }
    SetProp(env, m_str, "ret", object.Str(env, "456") else { word.Undefined })
    SetProp(env, obj, "valueOf", m_val)
    SetProp(env, obj, "toString", m_str)
    ck.That(BiStrIs(env, CallBigInt(env, obj), "123"))
    SetProp(env, m_val, "ret", bad_arg)
    ck.That(BiStrIs(env, CallBigInt(env, obj), "456"))
}

test "BigInt(value) constructor: ToPrimitive ordering (ECMA-262 21.2.1.1)" (sys: &System) {
    Assert(try object.WithEnv(sys, Natives[..], CtorToPrimBody))
}

AsNBitsBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    // 0 bits and 0n.
    ck.That(BiStrIs(env, object.CallNative(env, NAsIntN, word.Undefined, [word.BoxInt32(0), Bi(env, "-999")][..]), "0"))
    ck.That(BiStrIs(env, object.CallNative(env, NAsUintN, word.Undefined, [word.BoxInt32(0), Bi(env, "-999")][..]), "0"))
    ck.That(BiStrIs(env, object.CallNative(env, NAsIntN, word.Undefined, [word.Undefined, Bi(env, "123")][..]), "0"))
    // 1-bit edge cases.
    ck.That(BiStrIs(env, object.CallNative(env, NAsIntN, word.Undefined, [word.BoxInt32(1), Bi(env, "1")][..]), "-1"))
    ck.That(BiStrIs(env, object.CallNative(env, NAsIntN, word.Undefined, [word.BoxInt32(1), Bi(env, "-1")][..]), "-1"))
    ck.That(BiStrIs(env, object.CallNative(env, NAsIntN, word.Undefined, [word.BoxInt32(1), Bi(env, "2")][..]), "0"))
    ck.That(BiStrIs(env, object.CallNative(env, NAsUintN, word.Undefined, [word.BoxInt32(1), Bi(env, "-1")][..]), "1"))
    // 64-bit boundary.
    ck.That(BiStrIs(env, object.CallNative(env, NAsIntN, word.Undefined, [word.BoxInt32(64), Bi(env, "9223372036854775807")][..]), "9223372036854775807"))
    ck.That(BiStrIs(env, object.CallNative(env, NAsIntN, word.Undefined, [word.BoxInt32(64), Bi(env, "9223372036854775808")][..]), "-9223372036854775808"))
    ck.That(BiStrIs(env, object.CallNative(env, NAsIntN, word.Undefined, [word.BoxInt32(64), Bi(env, "-9223372036854775808")][..]), "-9223372036854775808"))
    ck.That(BiStrIs(env, object.CallNative(env, NAsIntN, word.Undefined, [word.BoxInt32(64), Bi(env, "-9223372036854775809")][..]), "9223372036854775807"))
    ck.That(BiStrIs(env, object.CallNative(env, NAsUintN, word.Undefined, [word.BoxInt32(64), Bi(env, "-1")][..]), "18446744073709551615"))
    // Exact ToIndex / ToBigInt error ordering and types.
    ck.That(object.ThrewOf(env, object.CallNative(env, NAsIntN, word.Undefined, [word.BoxInt32(-1), word.BoxInt32(42)][..]), realm.IntrinsicId.RangeErrorProto))
    ck.That(object.ThrewOf(env, object.CallNative(env, NAsIntN, word.Undefined, [word.Box(1.0 / 0.0), word.BoxInt32(42)][..]), realm.IntrinsicId.RangeErrorProto))
    ck.That(object.ThrewOf(env, object.CallNative(env, NAsIntN, word.Undefined, [word.BoxInt32(8), word.BoxInt32(42)][..]), realm.IntrinsicId.TypeErrorProto))
    ck.That(object.ThrewOf(env, object.CallNative(env, NAsUintN, word.Undefined, [word.BoxInt32(8), object.Str(env, "bad") else { word.Exc }][..]), realm.IntrinsicId.SyntaxErrorProto))
    // Max safe bits (2^53 - 1) and exact bit-limit boundary (64 * BigIntMaxLimbs + 1) on negative asUintN.
    max_bits := word.Box(9007199254740991.0)
    bg2_bits := word.Box(Cast[f64](tuning.BigIntMaxLimbs *% 64 +% 1))
    neg_small := Bi(env, "-123456789012345678901234567890")
    pos_small := Bi(env, "123456789012345678901234567890")
    ck.That(object.CallNative(env, NAsIntN, word.Undefined, [max_bits, neg_small][..]) == neg_small)
    ck.That(object.CallNative(env, NAsUintN, word.Undefined, [max_bits, pos_small][..]) == pos_small)
    ck.That(object.ThrewOf(env, object.CallNative(env, NAsUintN, word.Undefined, [max_bits, neg_small][..]), realm.IntrinsicId.RangeErrorProto))
    ck.That(object.ThrewOf(env, object.CallNative(env, NAsUintN, word.Undefined, [bg2_bits, neg_small][..]), realm.IntrinsicId.RangeErrorProto))
    // Multi-limb property check against std.big.
    var rng := math.Rng.New(0x4153_4E5F_4249_3731)
    for bits in [2, 7, 63, 64, 65, 127, 128, 129, 200, 256] {
        var one_w: [1]u64 = [1]
        pow_b := big.FromWords(one_w[..], false).Shl(a, bits) else {
            ck.That(false)
            return
        }
        half_b := big.FromWords(one_w[..], false).Shl(a, bits - 1) else {
            ck.That(false)
            return
        }
        for trial in 0..8 {
            nlimbs := (trial % 5) + 1
            ws := a.Slice[u64](nlimbs) else {
                ck.That(false)
                return
            }
            for i in 0..nlimbs {
                ws[i] = rng.U64()
            }
            // Also hit exact boundary multiples of 2^bits.
            if trial == 0 {
                ws.Fill(0)
                ws[nlimbs - 1] = 1 << 63
            }
            for neg in [false, true] {
                bx := big.FromWords(ws[..], neg)
                bv := NewBigIntWord(env, neg, ws[..])
                // std.big Mod returns floor-modulo in [0, 2^bits - 1].
                mod_b := bx.Mod(a, &pow_b) else {
                    ck.That(false)
                    return
                }
                uint_res := object.CallNative(env, NAsUintN, word.Undefined, [word.BoxInt32(Cast[i32](bits)), bv][..])
                ck.That(BigIntIs(env, uint_res, &mod_b))
                sint_want := if mod_b.Cmp(&half_b) >= 0 {
                    mod_b.Sub(a, &pow_b) else {
                        ck.That(false)
                        return
                    }
                } else {
                    mod_b
                }
                int_res := object.CallNative(env, NAsIntN, word.Undefined, [word.BoxInt32(Cast[i32](bits)), bv][..])
                ck.That(BigIntIs(env, int_res, &sint_want))
            }
        }
    }
}

test "BigInt.asIntN and BigInt.asUintN: edge cases, BG2 bounds, and BI7 vs std.big (ECMA-262 21.2.2)" (sys: &System) {
    Assert(try object.WithEnv(sys, Natives[..], AsNBitsBody))
}

ProtoBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    ck.That(EnsureBigIntProto(env))
    x := Bi(env, "-255")
    z := Bi(env, "0")
    // Primitive and wrapper receivers.
    w := MakeBigIntWrapper(env, x)
    ck.That(!word.IsSentinel(w))
    ck.That(object.CallNative(env, NValueOf, x, object.NoValues[..]) == x)
    ck.That(object.CallNative(env, NValueOf, w, object.NoValues[..]) == x)
    ck.That(object.IsStr(env, object.CallNative(env, NToString, x, object.NoValues[..]), "-255"))
    ck.That(object.IsStr(env, object.CallNative(env, NToString, w, [word.BoxInt32(16)][..]), "-ff"))
    ck.That(object.IsStr(env, object.CallNative(env, NToString, z, [word.BoxInt32(2)][..]), "0"))
    ck.That(object.IsStr(env, object.CallNative(env, NToString, x, [word.Box(2.9)][..]), "-11111111"))
    ck.That(object.IsStr(env, object.CallNative(env, NToString, Bi(env, "35"), [word.Box(36.9)][..]), "z"))
    // toLocaleString ignores reserved arguments and formats decimal.
    ck.That(object.IsStr(env, object.CallNative(env, NToLocaleString, x, [object.Str(env, "en-US") else { word.Exc }][..]), "-255"))
    ck.That(object.IsStr(env, object.CallNative(env, NToLocaleString, w, object.NoValues[..]), "-255"))
    // Invalid radix throws RangeError.
    for bad_r in [word.BoxInt32(0), word.BoxInt32(1), word.BoxInt32(37), word.BoxInt32(-1), word.Box(0.0 / 0.0), word.Box(1.0 / 0.0), word.Box(-1.0 / 0.0)] {
        ck.That(object.ThrewOf(env, object.CallNative(env, NToString, x, [bad_r][..]), realm.IntrinsicId.RangeErrorProto))
    }
    // Incompatible receivers throw TypeError before checking radix.
    for bad_this in [word.Undefined, word.Null, word.BoxInt32(42), word.True, object.Str(env, "42") else { word.Exc }, object.NewObj(env) else { word.Exc }] {
        ck.That(object.ThrewOf(env, object.CallNative(env, NValueOf, bad_this, object.NoValues[..]), realm.IntrinsicId.TypeErrorProto))
        ck.That(object.ThrewOf(env, object.CallNative(env, NToLocaleString, bad_this, object.NoValues[..]), realm.IntrinsicId.TypeErrorProto))
        ck.That(object.ThrewOf(env, object.CallNative(env, NToString, bad_this, [word.BoxInt32(99)][..]), realm.IntrinsicId.TypeErrorProto))
    }
}

test "BigInt.prototype.{toString, toLocaleString, valueOf} and BigInt wrappers (ECMA-262 21.2.3)" (sys: &System) {
    Assert(try object.WithEnv(sys, Natives[..], ProtoBody))
}

IsI64(env: mut runtime.Env, s: str, want: i64): bool {
    v := ToBigInt64(env, Bi(env, s)) else {
        return false
    }
    return v == want
}

IsU64(env: mut runtime.Env, s: str, want: u64): bool {
    v := ToBigUint64(env, Bi(env, s)) else {
        return false
    }
    return v == want
}

HelpersBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    // ToBigInt.
    ck.That(BiStrIs(env, ToBigInt(env, word.True), "1") && BiStrIs(env, ToBigInt(env, word.False), "0"))
    ck.That(BiStrIs(env, ToBigInt(env, object.Str(env, " -123456789012345678901234567890 ") else { word.Exc }), "-123456789012345678901234567890"))
    ck.That(object.ThrewOf(env, ToBigInt(env, word.BoxInt32(1)), realm.IntrinsicId.TypeErrorProto))
    ck.That(object.ThrewOf(env, ToBigInt(env, word.Undefined), realm.IntrinsicId.TypeErrorProto))
    ck.That(object.ThrewOf(env, ToBigInt(env, word.Null), realm.IntrinsicId.TypeErrorProto))
    // ToBigInt64 and ToBigUint64.
    ck.That(IsI64(env, "0", 0) && IsU64(env, "0", 0))
    ck.That(IsI64(env, "-1", -1) && IsU64(env, "-1", 0xFFFF_FFFF_FFFF_FFFF))
    ck.That(IsI64(env, "9223372036854775807", 9223372036854775807))
    ck.That(IsI64(env, "9223372036854775808", -9223372036854775808))
    ck.That(IsI64(env, "-9223372036854775808", -9223372036854775808))
    ck.That(IsI64(env, "-9223372036854775809", 9223372036854775807))
    ck.That(IsU64(env, "18446744073709551621", 5))
    ck.That(IsU64(env, "-18446744073709551621", 0xFFFF_FFFF_FFFF_FFFB))
    ck.That(ToBigInt64(env, word.BoxInt32(1)).IsNone())
    env.s.agent_cx.pending = word.Undefined
    ck.That(ToBigUint64(env, word.BoxInt32(1)).IsNone())
    env.s.agent_cx.pending = word.Undefined
}

test "ToBigInt, ToBigInt64, ToBigUint64 helpers (ECMA-262 7.1.15, 7.1.17, 7.1.18)" (sys: &System) {
    Assert(try object.WithEnv(sys, Natives[..], HelpersBody))
}

DcAndPollBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    var rng := math.Rng.New(0x4443_5F42_4937_3133)
    // Property checks across schoolbook (2, 16, 64 limbs) and divide-and-conquer (65, 130, 260 limbs) for toString and parse.
    for nlimbs in [2, 16, 64, 65, 130, 260] {
        ws := a.Slice[u64](nlimbs) else {
            ck.That(false)
            return
        }
        for i in 0..nlimbs {
            ws[i] = rng.U64()
        }
        ws[nlimbs - 1] = ws[nlimbs - 1] | (u64(1) << 63)
        for neg in [false, true] {
            bx := big.FromWords(ws[..], neg)
            bv := NewBigIntWord(env, neg, ws[..])
            for radix in [2, 3, 4, 8, 10, 16, 32, 36] {
                want := bx.Text(a, radix) else {
                    ck.That(false)
                    return
                }
                got := object.CallNative(env, NToString, bv, [word.BoxInt32(Cast[i32](radix))][..])
                ck.That(object.IsStr(env, got, want))
                if radix == 10 {
                    // Round-trip >64-limb decimal parse back to BigInt cell and compare against std.big.
                    parsed := CallBigInt(env, got)
                    ck.That(BigIntIs(env, parsed, &bx))
                }
            }
        }
    }
    // Interrupt poll test on >64-limb parse and toString: 80 limbs (> 1,500 decimal digits, > 5,100 binary digits).
    ws80 := a.Slice[u64](80) else {
        ck.That(false)
        return
    }
    for i in 0..80 {
        ws80[i] = 0x9E37_79B9_7F4A_7C15 ^ Trunc[u64](i)
    }
    big80 := NewBigIntWord(env, false, ws80[..])
    dec80 := object.CallNative(env, NToString, big80, [word.BoxInt32(10)][..])
    ck.That(word.IsString(dec80))
    bin80 := object.CallNative(env, NToString, big80, [word.BoxInt32(2)][..])
    ck.That(word.IsString(bin80))
    runtime.RaiseTermForTest(&*env)
    ck.That(object.CallNative(env, NToString, big80, [word.BoxInt32(10)][..]) == word.Term)
    ck.That(object.CallNative(env, NToString, big80, [word.BoxInt32(3)][..]) == word.Term)
    ck.That(object.CallNative(env, NToString, big80, [word.BoxInt32(2)][..]) == word.Term)
    ck.That(CallBigInt(env, dec80) == word.Term)
}

test "BI7/BI3: divide-and-conquer >64-limb toString(2..36) & parse against std.big, and TERM polls" (sys: &System) {
    Assert(try object.WithEnv(sys, Natives[..], DcAndPollBody))
}

RootsBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    ck.That(EnsureBigIntProto(env))
    old_bi := Bi(env, "123456789012345678901234567890")
    new_bi := Bi(env, "-987654321098765432109876543210")
    // Case 1: BigInt.prototype.toString(radix) where radix.valueOf moves `this` BigInt in roots.
    m1 := object.NativeFunction(env, NMover, false) else {
        ck.That(false)
        return
    }
    SetProp(env, m1, "from", old_bi)
    SetProp(env, m1, "to", new_bi)
    SetProp(env, m1, "ret", word.BoxInt32(10))
    radix_obj := object.NewObj(env) else {
        ck.That(false)
        return
    }
    SetProp(env, radix_obj, "valueOf", m1)
    s1 := object.CallNative(env, NToString, old_bi, [radix_obj][..])
    ck.That(Prop(env, m1, "moved") != word.BoxInt32(0))
    ck.That(object.IsStr(env, s1, "-987654321098765432109876543210"))
    // Case 2: BigInt.prototype.toString(radix) on a BigInt wrapper whose [[BigIntData]] moves during radix.valueOf.
    w := MakeBigIntWrapper(env, old_bi)
    m2 := object.NativeFunction(env, NMover, false) else {
        ck.That(false)
        return
    }
    SetProp(env, m2, "from", old_bi)
    SetProp(env, m2, "to", new_bi)
    SetProp(env, m2, "ret", word.BoxInt32(16))
    SetProp(env, radix_obj, "valueOf", m2)
    s2 := object.CallNative(env, NToString, w, [radix_obj][..])
    ck.That(Prop(env, m2, "moved") != word.BoxInt32(0))
    ck.That(object.IsStr(env, s2, "-c7748819dffb62438d1c67eea"))
    // Case 3: BigInt.asIntN(bits, bigint) where bits.valueOf rewrites `bigint` in the frame cell.
    m3 := object.NativeFunction(env, NMover, false) else {
        ck.That(false)
        return
    }
    SetProp(env, m3, "from", old_bi)
    SetProp(env, m3, "to", new_bi)
    SetProp(env, m3, "ret", word.BoxInt32(8))
    bits_obj := object.NewObj(env) else {
        ck.That(false)
        return
    }
    SetProp(env, bits_obj, "valueOf", m3)
    res3 := object.CallNative(env, NAsIntN, word.Undefined, [bits_obj, old_bi][..])
    ck.That(Prop(env, m3, "moved") != word.BoxInt32(0))
    // -987654321098765432109876543210 mod 256: -234 -> +22.
    ck.That(BiStrIs(env, res3, "22"))
}

test "CS38/L-367: BigInt.prototype.toString and BigInt.asIntN survive root rewriting across calls" (sys: &System) {
    Assert(try object.WithEnv(sys, Natives[..], RootsBody))
}
