// Why: Verify the global numeric, `eval`, and URI builtins end to end through `runtime.Call`.
// What: Helper functions (`NumericBody`, `EvalBody`, `UriOf`, `UriBody`) and three `test` blocks for global numeric functions, indirect `eval`, and URI codecs.
// How: Registers each native slice in `object.WithEnv` and checks conversions, `URIError` cases, lone surrogates, and multi-chunk `StrBuilder` strings.

import builtins.object
import oct_heap.word
import oct_object.realm
import oct_object.string
import runtime
import std.math

const Natives: [4]runtime.NativeFn = [IsNaNNative, IsFiniteNative, ParseFloatNative, ParseIntNative]

NumericBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    u := word.Undefined
    ck.That(object.CallNative(env, 0, u, [word.Undefined][..]) == word.True)
    ck.That(object.CallNative(env, 0, u, [word.BoxInt32(3)][..]) == word.False)
    ck.That(object.CallNative(env, 1, u, [word.Box(1.0 / 0.0)][..]) == word.False)
    ck.That(object.CallNative(env, 1, u, [word.Null][..]) == word.True)
    s := object.Str(env, "  -0x1F tail") else {
        ck.That(false)
        return
    }
    ck.That(object.NumOf(object.CallNative(env, 3, u, [s][..])) == -31.0)
    ck.That(object.NumOf(object.CallNative(env, 3, u, [s, word.BoxInt32(10)][..])) == -0.0 && math.IsNan(object.NumOf(object.CallNative(env, 3, u, [s, word.BoxInt32(37)][..]))))
    f := object.Str(env, "\n3.5e2xyz") else {
        ck.That(false)
        return
    }
    ck.That(object.NumOf(object.CallNative(env, 2, u, [f][..])) == 350.0)
    ck.That(math.IsNan(object.NumOf(object.CallNative(env, 2, u, [word.Undefined][..]))))
}

test "L1-75 isNaN, isFinite, parseInt and parseFloat through Call (ECMA-262 19.2.2-19.2.5)" (sys: &System) {
    Assert(try object.WithEnv(sys, Natives[..], NumericBody))
}

const EvalNatives: [1]runtime.NativeFn = [EvalNative]

EvalBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    // Indirect eval of a value that is no String returns it (PerformEval step 2), objects included.
    o := object.NewObj(env) else {
        ck.That(false)
        return
    }
    ck.That(object.CallNative(env, 0, word.Undefined, [word.BoxInt32(3)][..]) == word.BoxInt32(3))
    ck.That(object.CallNative(env, 0, word.Undefined, [o][..]) == o && object.CallNative(env, 0, word.Undefined, object.NoValues[..]) == word.Undefined)
}

test "L1-79 indirect eval through Call returns a non-String argument (ECMA-262 19.2.1)" (sys: &System) {
    Assert(try object.WithEnv(sys, EvalNatives[..], EvalBody))
}

const UriNatives: [4]runtime.NativeFn = [EncodeUriNative, EncodeUriComponentNative, DecodeUriNative, DecodeUriComponentNative]

/// Native `i` of UriNatives over the String of WTF-8 bytes `b`.
UriOf(env: mut runtime.Env, i: u32, b: []u8): word.Value {
    s := env.s.NewFlat(b) else {
        return word.Exc
    }
    return object.CallNative(env, i, word.Undefined, [word.EncodeStringUnchecked(s)][..])
}

UriBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    ck.That(object.IsStr(env, UriOf(env, 1, "a b/\u{e9}".AsBytes()), "a%20b%2F%C3%A9"))
    ck.That(object.IsStr(env, UriOf(env, 0, "a b/?#\u{e9}".AsBytes()), "a%20b/?#%C3%A9"))
    ck.That(object.IsStr(env, UriOf(env, 0, "\u{1F600}".AsBytes()), "%F0%9F%98%80"))
    ck.That(object.IsStr(env, UriOf(env, 2, "%41%2F%C3%A9".AsBytes()), "A%2F\u{e9}"))
    ck.That(object.IsStr(env, UriOf(env, 3, "%41%2f%C3%A9%F0%9F%98%80".AsBytes()), "A/\u{e9}\u{1F600}"))
    // A lone surrogate cannot be encoded; a truncated, overlong, surrogate or bad escape cannot be decoded.
    lone: [4]u8 = [0x61, 0xED, 0xA0, 0x80]
    ck.That(object.ThrewOf(env, UriOf(env, 1, lone[..]), realm.IntrinsicId.UriErrorProto))
    for bad in ["%E0%A4", "%C0%80", "%ED%A0%80", "%4", "%zz", "%80", "%F8%80%80%80"] {
        ck.That(object.ThrewOf(env, UriOf(env, 3, bad.AsBytes()), realm.IntrinsicId.UriErrorProto))
    }
    // A long input crosses the builder's chunk: 3000 escapes make 9000 bytes, decoded back to 3000 characters.
    var buf: [3000]u8 = [0x20; 3000]
    enc := UriOf(env, 1, buf[..])
    ck.That(word.IsString(enc) && env.s.Cells().Units(word.RefIndex(enc)) == 9000)
    dec := object.CallNative(env, 3, word.Undefined, [enc][..])
    ck.That(word.IsString(dec) && env.s.Cells().Units(word.RefIndex(dec)) == 3000)
}

test "L1-75 the URI functions: escapes, reserved sets, malformed input and long strings (ECMA-262 19.2.6)" (sys: &System) {
    Assert(try object.WithEnv(sys, UriNatives[..], UriBody))
}
