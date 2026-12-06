// Why: Implements `RegExp.prototype` property getters (`source`, flag accessors, `flags`) and `toString`.
// What: `RegExpProtoSource`, `RegExpProtoHasIndices`, `RegExpProtoGlobal`, `RegExpProtoIgnoreCase`, `RegExpProtoMultiline`, `RegExpProtoDotAll`, `RegExpProtoUnicode`, `RegExpProtoUnicodeSets`, `RegExpProtoSticky`, `RegExpProtoFlags`, and `RegExpProtoToString`.
// How: Implements ECMA-262 22.2.6.1–22.2.6.16, returning `"(?:)"` on `%RegExp.prototype%` for `source`, reading flag bits in canonical `dgimsuvy` order, and formatting `/source/flags`.

import builtins.object
import oct_heap.word
import oct_object.realm
import runtime

/// `get RegExp.prototype.source`: returns `"(?:)"` on `%RegExp.prototype%`, escaped source on a RegExp instance,
/// or throws a `TypeError`.
export RegExpProtoSource(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let R be the this value. 2. If R is not an Object, throw a TypeError exception.
    r := runtime.ThisArg(&*env, fp)
    if !word.IsObject(r) {
        return NotARegExp(env)
    }
    // 3.a. If SameValue(R, %RegExp.prototype%) is true, return "(?:)".
    if r == env.realm.GetIntrinsic(realm.IntrinsicId.RegExpProto) {
        return object.AtomString(env, "(?:)")
    }
    // 3.b. If R does not have an [[OriginalSource]] internal slot, throw a TypeError exception.
    re := ThisRegExp(env, r) else {
        return NotARegExp(env)
    }
    // 4-5. Let src be R.[[OriginalSource]], flags be R.[[OriginalFlags]].
    if !IsInitialized(env, re) {
        return object.AtomString(env, "(?:)")
    }
    // 6. Return EscapeRegExpPattern(src, flags).
    return EscapeRegExpPattern(env, OriginalSource(env, re))
}

/// Shared implementation for the eight boolean flag getters on `RegExp.prototype`.
FlagGetter(env: mut runtime.Env, fp: u64, bit: u64): word.Value {
    // 1. Let R be the this value. 2. If R is not an Object, throw a TypeError exception.
    r := runtime.ThisArg(&*env, fp)
    if !word.IsObject(r) {
        return NotARegExp(env)
    }
    // 3.a. If SameValue(R, %RegExp.prototype%) is true, return undefined.
    if r == env.realm.GetIntrinsic(realm.IntrinsicId.RegExpProto) {
        return word.Undefined
    }
    // 3.b. If R does not have an [[OriginalFlags]] internal slot, throw a TypeError exception.
    re := ThisRegExp(env, r) else {
        return NotARegExp(env)
    }
    // 4. Return true if flag bit is set in R.[[OriginalFlags]], else false.
    return word.BoxBool((FlagsMask(env, re) & bit) != 0)
}

// ECMA-262 22.2.6.6 get RegExp.prototype.hasIndices (sec-get-regexp.prototype.hasIndices)
/// `get RegExp.prototype.hasIndices`.
export RegExpProtoHasIndices(env: mut runtime.Env, fp: u64): word.Value {
    return FlagGetter(env, fp, FlagHasIndices)
}

// ECMA-262 22.2.6.5 get RegExp.prototype.global (sec-get-regexp.prototype.global)
/// `get RegExp.prototype.global`.
export RegExpProtoGlobal(env: mut runtime.Env, fp: u64): word.Value {
    return FlagGetter(env, fp, FlagGlobal)
}

// ECMA-262 22.2.6.7 get RegExp.prototype.ignoreCase (sec-get-regexp.prototype.ignorecase)
/// `get RegExp.prototype.ignoreCase`.
export RegExpProtoIgnoreCase(env: mut runtime.Env, fp: u64): word.Value {
    return FlagGetter(env, fp, FlagIgnoreCase)
}

// ECMA-262 22.2.6.10 get RegExp.prototype.multiline (sec-get-regexp.prototype.multiline)
/// `get RegExp.prototype.multiline`.
export RegExpProtoMultiline(env: mut runtime.Env, fp: u64): word.Value {
    return FlagGetter(env, fp, FlagMultiline)
}

// ECMA-262 22.2.6.3 get RegExp.prototype.dotAll (sec-get-regexp.prototype.dotAll)
/// `get RegExp.prototype.dotAll`.
export RegExpProtoDotAll(env: mut runtime.Env, fp: u64): word.Value {
    return FlagGetter(env, fp, FlagDotAll)
}

// ECMA-262 22.2.6.18 get RegExp.prototype.unicode (sec-get-regexp.prototype.unicode)
/// `get RegExp.prototype.unicode`.
export RegExpProtoUnicode(env: mut runtime.Env, fp: u64): word.Value {
    return FlagGetter(env, fp, FlagUnicode)
}

// ECMA-262 22.2.6.19 get RegExp.prototype.unicodeSets (sec-get-regexp.prototype.unicodesets)
/// `get RegExp.prototype.unicodeSets`.
export RegExpProtoUnicodeSets(env: mut runtime.Env, fp: u64): word.Value {
    return FlagGetter(env, fp, FlagUnicodeSets)
}

// ECMA-262 22.2.6.15 get RegExp.prototype.sticky (sec-get-regexp.prototype.sticky)
/// `get RegExp.prototype.sticky`.
export RegExpProtoSticky(env: mut runtime.Env, fp: u64): word.Value {
    return FlagGetter(env, fp, FlagSticky)
}

/// Flag property names and canonical characters in ECMA-262 22.2.6.4 step order (`dgimsuvy`).
const FlagPropNames: [8]str = ["hasIndices", "global", "ignoreCase", "multiline", "dotAll", "unicode", "unicodeSets", "sticky"]
const FlagPropChars: [8]u8 = [0x64, 0x67, 0x69, 0x6D, 0x73, 0x75, 0x76, 0x79]

// ECMA-262 22.2.6.4 get RegExp.prototype.flags (sec-get-regexp.prototype.flags)
/// `get RegExp.prototype.flags`: reads the eight flag properties in `dgimsuvy` order on any Object `this`.
export RegExpProtoFlags(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let R be the this value. 2. If R is not an Object, throw a TypeError exception.
    if !word.IsObject(runtime.ThisArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "RegExp.prototype.flags getter called on non-object")
    }
    t := runtime.Reserve(env, fp, 0, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))

    var buf: [8]u8 = [0; 8]
    var n := 0
    // 3-11. Read hasIndices, global, ignoreCase, multiline, dotAll, unicode, unicodeSets, sticky in order.
    for i in 0..8 {
        atom := env.s.InternBytes(env.atoms, FlagPropNames[i].AsBytes()) else {
            return runtime.InternalIn(env)
        }
        v := runtime.GenericGetNamed(env, t.Load(&*env.vs, 0), atom)
        if word.IsSentinel(v) {
            return v
        }
        if runtime.ToBoolean(env, v) == word.True {
            buf[n] = FlagPropChars[i]
            n += 1
        }
    }
    // 12. Return result.
    res := env.s.InternBytes(env.atoms, buf[0..n]) else {
        return runtime.InternalIn(env)
    }
    return word.EncodeStringUnchecked(res)
}

// ECMA-262 22.2.6.17 RegExp.prototype.toString (sec-regexp.prototype.tostring)
/// `RegExp.prototype.toString()`: returns `"/" + ToString(R.source) + "/" + ToString(R.flags)`.
export RegExpProtoToString(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let R be the this value. 2. If R is not an Object, throw a TypeError exception.
    if !word.IsObject(runtime.ThisArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "RegExp.prototype.toString called on non-object")
    }
    t := runtime.Reserve(env, fp, 0, 3) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))

    // 3. Let pattern be ? ToString(? Get(R, "source")).
    src_atom := env.s.InternBytes(env.atoms, "source".AsBytes()) else {
        return runtime.InternalIn(env)
    }
    src_val := runtime.GenericGetNamed(env, t.Load(&*env.vs, 0), src_atom)
    if word.IsSentinel(src_val) {
        return src_val
    }
    pat := runtime.ToString(env, src_val)
    if word.IsSentinel(pat) {
        return pat
    }
    t.Store(mut *env.vs, 1, pat)

    // 4. Let flags be ? ToString(? Get(R, "flags")).
    flags_atom := env.s.InternBytes(env.atoms, "flags".AsBytes()) else {
        return runtime.InternalIn(env)
    }
    flags_val := runtime.GenericGetNamed(env, t.Load(&*env.vs, 0), flags_atom)
    if word.IsSentinel(flags_val) {
        return flags_val
    }
    flags_str := runtime.ToString(env, flags_val)
    if word.IsSentinel(flags_str) {
        return flags_str
    }
    t.Store(mut *env.vs, 2, flags_str)

    // 5. Return the string-concatenation of "/", pattern, "/", and flags.
    slash := object.AtomString(env, "/")
    if word.IsSentinel(slash) {
        return slash
    }
    t.Store(mut *env.vs, 0, slash)
    p1 := object.Join(env, t.Load(&*env.vs, 0), t.Load(&*env.vs, 1))
    if word.IsSentinel(p1) {
        return p1
    }
    t.Store(mut *env.vs, 1, p1)
    p2 := object.Join(env, t.Load(&*env.vs, 1), t.Load(&*env.vs, 0))
    if word.IsSentinel(p2) {
        return p2
    }
    t.Store(mut *env.vs, 1, p2)
    return object.Join(env, t.Load(&*env.vs, 1), t.Load(&*env.vs, 2))
}
