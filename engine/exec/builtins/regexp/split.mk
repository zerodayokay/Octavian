// Why: Implements `RegExp.prototype[@@split]` for splitting strings by a regular expression.
// What: `RegExpProtoSymbolSplit`.
// How: Implements ECMA-262 22.2.6.14 using species-constructed splitters, sticky matching loops with `AdvanceStringIndex`, capture group copying, and `runtime.Temps` rooting.

import builtins.object
import oct_heap.word
import oct_object.realm
import oct_object.value
import runtime

const SpRx: u64 = 0
const SpS: u64 = 1
const SpCtor: u64 = 2
const SpFlags: u64 = 3
const SpSplitter: u64 = 4
const SpArr: u64 = 5
const SpMatch: u64 = 6
const SpTmp: u64 = 7
const SpCells: u64 = 8

// ECMA-262 22.2.6.14 RegExp.prototype [ %Symbol.split% ] (sec-regexp.prototype-%symbol.split%)
/// `RegExp.prototype[Symbol.split](string, limit)`: splits `string` using `this` RegExp up to `limit` items.
export RegExpProtoSymbolSplit(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let rx be the this value. 2. If rx is not an Object, throw a TypeError exception.
    if !word.IsObject(runtime.ThisArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "RegExp.prototype[Symbol.split] called on non-object")
    }
    t := runtime.Reserve(env, fp, 2, SpCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, SpRx, runtime.ThisArg(&*env, fp))
    // 3. Let S be ? ToString(string).
    s := runtime.ToString(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(s) {
        return s
    }
    t.Store(mut *env.vs, SpS, s)
    // 4. Let C be ? SpeciesConstructor(rx, %RegExp%).
    ctor := SpeciesConstructor(env, &t, SpRx, realm.IntrinsicId.RegExp)
    if word.IsSentinel(ctor) {
        return ctor
    }
    t.Store(mut *env.vs, SpCtor, ctor)
    // 5. Let flags be ? ToString(? Get(rx, "flags")).
    flags_atom := env.s.InternBytes(env.atoms, "flags".AsBytes()) else {
        return runtime.InternalIn(env)
    }
    flags_v := runtime.GenericGetNamed(env, t.Load(&*env.vs, SpRx), flags_atom)
    if word.IsSentinel(flags_v) {
        return flags_v
    }
    flags_s := runtime.ToString(env, flags_v)
    if word.IsSentinel(flags_s) {
        return flags_s
    }
    t.Store(mut *env.vs, SpFlags, flags_s)
    // 6. If flags contains "u" or flags contains "v", let unicodeMatching be true; else false.
    var unicode_matching: bool = false
    unicode_matching = StringWordContainsByte(env, t.Load(&*env.vs, SpFlags), b'u') || StringWordContainsByte(env, t.Load(&*env.vs, SpFlags), b'v')
    // 7. If flags contains "y", let newFlags be flags; else flags + "y".
    if !StringWordContainsByte(env, t.Load(&*env.vs, SpFlags), b'y') {
        y_str := object.AtomString(env, "y")
        if word.IsSentinel(y_str) {
            return y_str
        }
        joined := object.Join(env, t.Load(&*env.vs, SpFlags), y_str)
        if word.IsSentinel(joined) {
            return joined
        }
        t.Store(mut *env.vs, SpFlags, joined)
    }
    // 8. Let splitter be ? Construct(C, « rx, newFlags »).
    c_args: [2]word.Value = [t.Load(&*env.vs, SpRx), t.Load(&*env.vs, SpFlags)]
    splitter := runtime.Construct(env, t.Load(&*env.vs, SpCtor), c_args[..], t.Load(&*env.vs, SpCtor))
    if word.IsSentinel(splitter) {
        return splitter
    }
    t.Store(mut *env.vs, SpSplitter, splitter)
    // 9. Let A be ! ArrayCreate(0). 10. Let lengthA be 0.
    if !runtime.NewListIn(env, &t, SpArr) {
        return word.Exc
    }
    var length_a: u32 = 0
    // 11. If limit is undefined, let lim be 2^32 - 1; else let lim be ℝ(? ToUint32(limit)).
    var lim: u32 = 0xFFFF_FFFF
    limit_arg := runtime.Arg(&*env, fp, 1)
    if !word.IsUndefined(limit_arg) {
        var sent := word.Undefined
        u := ToUint32Word(env, limit_arg, mut sent) else {
            return sent
        }
        lim = u
    }
    // 12. If lim = 0, return A.
    if lim == 0 {
        return t.Load(&*env.vs, SpArr)
    }
    // 13. Let size be the length of S.
    var size: u64 = 0
    size = u64(env.s.Cells().Units(word.RefIndex(t.Load(&*env.vs, SpS))))
    // 14. If size = 0:
    if size == 0 {
        z := RegExpExec(env, &t, SpSplitter, SpS)
        if word.IsSentinel(z) {
            return z
        }
        if z != word.Null {
            return t.Load(&*env.vs, SpArr)
        }
        if !runtime.SetItemIn(env, &t, SpArr, 0, t.Load(&*env.vs, SpS)) {
            return word.Exc
        }
        return t.Load(&*env.vs, SpArr)
    }
    // 15-17. Split loop.
    var p: u64 = 0
    var q: u64 = 0
    var iter_n: u32 = 0
    for q < size {
        iter_n = iter_n +% 1
        if (iter_n & 4095) == 4095 && runtime.TermPending(&*env) {
            return word.Term
        }
        // 17.a. Perform ? Set(splitter, "lastIndex", 𝔽(q), true).
        li_atom := env.s.InternBytes(env.atoms, "lastIndex".AsBytes()) else {
            return runtime.InternalIn(env)
        }
        set_q := runtime.GenericSetNamed(env, t.Load(&*env.vs, SpSplitter), li_atom, value.FromNumber(Cast[f64](q)), true)
        if word.IsSentinel(set_q) {
            return set_q
        }
        // 17.b. Let z be ? RegExpExec(splitter, S).
        z := RegExpExec(env, &t, SpSplitter, SpS)
        if word.IsSentinel(z) {
            return z
        }
        t.Store(mut *env.vs, SpMatch, z)
        // 17.c. If z is null, set q to AdvanceStringIndex(S, q, unicodeMatching).
        if t.Load(&*env.vs, SpMatch) == word.Null {
            q = AdvanceStringIndex(env, t.Load(&*env.vs, SpS), q, unicode_matching) else {
                return word.Exc
            }
            continue
        }
        // 17.d.i. Let e be ℝ(? ToLength(? Get(splitter, "lastIndex"))), clamped to size.
        li_atom2 := env.s.InternBytes(env.atoms, "lastIndex".AsBytes()) else {
            return runtime.InternalIn(env)
        }
        e_v := runtime.GenericGetNamed(env, t.Load(&*env.vs, SpSplitter), li_atom2)
        if word.IsSentinel(e_v) {
            return e_v
        }
        e_n := runtime.ToLength(env, e_v)
        if word.IsSentinel(e_n) {
            return e_n
        }
        raw_e := Cast[u64](value.NumberValue(e_n))
        e := if raw_e < size { raw_e } else { size }
        // 17.d.iii. If e = p, set q to AdvanceStringIndex(S, q, unicodeMatching).
        if e == p {
            q = AdvanceStringIndex(env, t.Load(&*env.vs, SpS), q, unicode_matching) else {
                return word.Exc
            }
            continue
        }
        // 17.d.iv.1-4. Append T = S[p..q] to A.
        sub := env.s.Substring(word.RefIndex(t.Load(&*env.vs, SpS)), p, q) else {
            return runtime.InternalIn(env)
        }
        t.Store(mut *env.vs, SpTmp, word.EncodeStringUnchecked(sub))
        if !runtime.SetItemIn(env, &t, SpArr, length_a, t.Load(&*env.vs, SpTmp)) {
            return word.Exc
        }
        length_a += 1
        if length_a == lim {
            return t.Load(&*env.vs, SpArr)
        }
        p = e
        // 17.d.iv.7-11. Append capturing groups z[1..numberOfCaptures].
        var sent := word.Undefined
        raw_len := LengthOfArrayLikeIn(env, &t, SpMatch, mut sent) else {
            return sent
        }
        num_caps := if raw_len > 1 { raw_len - 1 } else { 0 }
        var ci: u64 = 1
        for ci <= num_caps {
            if (ci & 4095) == 4095 && runtime.TermPending(&*env) {
                return word.Term
            }
            next_cap := GetIndexOn(env, &t, SpMatch, ci)
            if word.IsSentinel(next_cap) {
                return next_cap
            }
            t.Store(mut *env.vs, SpTmp, next_cap)
            if !runtime.SetItemIn(env, &t, SpArr, length_a, t.Load(&*env.vs, SpTmp)) {
                return word.Exc
            }
            length_a += 1
            if length_a == lim {
                return t.Load(&*env.vs, SpArr)
            }
            ci += 1
        }
        q = p
    }
    // 18-20. Append trailing S[p..size] and return A.
    tail := env.s.Substring(word.RefIndex(t.Load(&*env.vs, SpS)), p, size) else {
        return runtime.InternalIn(env)
    }
    t.Store(mut *env.vs, SpTmp, word.EncodeStringUnchecked(tail))
    if !runtime.SetItemIn(env, &t, SpArr, length_a, t.Load(&*env.vs, SpTmp)) {
        return word.Exc
    }
    return t.Load(&*env.vs, SpArr)
}
