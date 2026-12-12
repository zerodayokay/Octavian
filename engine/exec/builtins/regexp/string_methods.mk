// Why: Implements the RegExp-delegating `String.prototype` methods (`match`, `matchAll`, `replace`, `replaceAll`, `search`, `split`).
// What: `StringProtoMatch`, `StringProtoMatchAll`, `StringProtoReplace`, `StringProtoReplaceAll`, `StringProtoSearch`, and `StringProtoSplit`.
// How: Implements ECMA-262 22.1.3.13–22.1.3.23 here above `builtins.string` in the dependency DAG so string methods share `RegExpCreate`, `GetSubstitution`, `IsRegExp`, and `StringIndexOfWords` without cycles.

import builtins.object
import jsstr = builtins.string
import oct_heap.word
import oct_object.value
import runtime

const SMStr: u64 = 0
const SMArg0: u64 = 1
const SMArg1: u64 = 2
const SMMeth: u64 = 3
const SMWork: u64 = 4
const SMExtra: u64 = 5
const SMCells: u64 = 6

/// Throws TypeError if `this` is `null` or `undefined` (ECMA-262 7.2.1 RequireObjectCoercible).
RequireCoercibleThis(env: mut runtime.Env, fp: u64): bool {
    if word.IsUndefinedOrNull(runtime.ThisArg(&*env, fp)) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "String.prototype method called on null or undefined")
        return false
    }
    return true
}

/// Validates that a RegExp argument to `matchAll` or `replaceAll` has the `"g"` flag; throws TypeError otherwise.
CheckGlobalRegExpFlag(env: mut runtime.Env, t: &runtime.Temps, arg_slot: u64): word.Value {
    is_re := IsRegExp(env, t.Load(&*env.vs, arg_slot))
    if word.IsSentinel(is_re) {
        return is_re
    }
    if is_re != word.True {
        return word.True
    }
    flags_atom := env.s.InternBytes(env.atoms, "flags".AsBytes()) else {
        return runtime.InternalIn(env)
    }
    flags := runtime.GenericGetNamed(env, t.Load(&*env.vs, arg_slot), flags_atom)
    if word.IsSentinel(flags) {
        return flags
    }
    if word.IsUndefinedOrNull(flags) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "RegExp argument has null or undefined flags")
    }
    flags_s := runtime.ToString(env, flags)
    if word.IsSentinel(flags_s) {
        return flags_s
    }
    if !StringWordContainsByte(env, flags_s, b'g') {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "String.prototype method called with a non-global RegExp argument")
    }
    return word.True
}

// ECMA-262 22.1.3.13 String.prototype.match (sec-string.prototype.match)
/// `String.prototype.match(regexp)`: delegates to `regexp[Symbol.match]` or compiles a new RegExp.
export StringProtoMatch(env: mut runtime.Env, fp: u64): word.Value {
    if !RequireCoercibleThis(env, fp) {
        return word.Exc
    }
    t := runtime.Reserve(env, fp, 1, SMCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, SMStr, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, SMArg0, runtime.Arg(&*env, fp, 0))
    // 2. If regexp is neither undefined nor null, delegate to GetMethod(regexp, @@match).
    if !word.IsUndefinedOrNull(t.Load(&*env.vs, SMArg0)) {
        matcher := GetMethodSym(env, t.Load(&*env.vs, SMArg0), env.names.match_)
        if word.IsSentinel(matcher) {
            return matcher
        }
        if !word.IsUndefined(matcher) {
            t.Store(mut *env.vs, SMMeth, matcher)
            c_args: [1]word.Value = [t.Load(&*env.vs, SMStr)]
            return runtime.Call(env, t.Load(&*env.vs, SMMeth), t.Load(&*env.vs, SMArg0), &c_args)
        }
    }
    // 3. Let S be ? ToString(O). 4. Let rx be ? RegExpCreate(regexp, undefined).
    s := runtime.ToString(env, t.Load(&*env.vs, SMStr))
    if word.IsSentinel(s) {
        return s
    }
    t.Store(mut *env.vs, SMStr, s)
    rx := RegExpCreate(env, t.Load(&*env.vs, SMArg0), word.Undefined)
    if word.IsSentinel(rx) {
        return rx
    }
    t.Store(mut *env.vs, SMWork, rx)
    // 5. Return ? Invoke(rx, @@match, « S »).
    m_fn := GetMethodSym(env, t.Load(&*env.vs, SMWork), env.names.match_)
    if word.IsSentinel(m_fn) {
        return m_fn
    }
    if word.IsUndefined(m_fn) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "RegExp[Symbol.match] is not a function")
    }
    t.Store(mut *env.vs, SMMeth, m_fn)
    m_args: [1]word.Value = [t.Load(&*env.vs, SMStr)]
    return runtime.Call(env, t.Load(&*env.vs, SMMeth), t.Load(&*env.vs, SMWork), &m_args)
}

// ECMA-262 22.1.3.14 String.prototype.matchAll (sec-string.prototype.matchall)
/// `String.prototype.matchAll(regexp)`: validates `"g"` flag on RegExp arguments and delegates to `@@matchAll`.
export StringProtoMatchAll(env: mut runtime.Env, fp: u64): word.Value {
    if !RequireCoercibleThis(env, fp) {
        return word.Exc
    }
    t := runtime.Reserve(env, fp, 1, SMCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, SMStr, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, SMArg0, runtime.Arg(&*env, fp, 0))
    // 2. If regexp is neither undefined nor null: check IsRegExp + "g" flag, then delegate to @@matchAll.
    if !word.IsUndefinedOrNull(t.Load(&*env.vs, SMArg0)) {
        chk := CheckGlobalRegExpFlag(env, &t, SMArg0)
        if word.IsSentinel(chk) {
            return chk
        }
        matcher := GetMethodSym(env, t.Load(&*env.vs, SMArg0), env.names.match_all)
        if word.IsSentinel(matcher) {
            return matcher
        }
        if !word.IsUndefined(matcher) {
            t.Store(mut *env.vs, SMMeth, matcher)
            c_args: [1]word.Value = [t.Load(&*env.vs, SMStr)]
            return runtime.Call(env, t.Load(&*env.vs, SMMeth), t.Load(&*env.vs, SMArg0), &c_args)
        }
    }
    // 3. Let S be ? ToString(O). 4. Let rx be ? RegExpCreate(regexp, "g").
    s := runtime.ToString(env, t.Load(&*env.vs, SMStr))
    if word.IsSentinel(s) {
        return s
    }
    t.Store(mut *env.vs, SMStr, s)
    g_str := object.AtomString(env, "g")
    if word.IsSentinel(g_str) {
        return g_str
    }
    t.Store(mut *env.vs, SMExtra, g_str)
    rx := RegExpCreate(env, t.Load(&*env.vs, SMArg0), t.Load(&*env.vs, SMExtra))
    if word.IsSentinel(rx) {
        return rx
    }
    t.Store(mut *env.vs, SMWork, rx)
    // 5. Return ? Invoke(rx, @@matchAll, « S »).
    m_fn := GetMethodSym(env, t.Load(&*env.vs, SMWork), env.names.match_all)
    if word.IsSentinel(m_fn) {
        return m_fn
    }
    if word.IsUndefined(m_fn) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "RegExp[Symbol.matchAll] is not a function")
    }
    t.Store(mut *env.vs, SMMeth, m_fn)
    m_args: [1]word.Value = [t.Load(&*env.vs, SMStr)]
    return runtime.Call(env, t.Load(&*env.vs, SMMeth), t.Load(&*env.vs, SMWork), &m_args)
}

// ECMA-262 22.1.3.19 String.prototype.replace (sec-string.prototype.replace)
/// `String.prototype.replace(searchValue, replaceValue)`: delegates to `@@replace` or replaces first substring match.
export StringProtoReplace(env: mut runtime.Env, fp: u64): word.Value {
    if !RequireCoercibleThis(env, fp) {
        return word.Exc
    }
    t := runtime.Reserve(env, fp, 2, SMCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, SMStr, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, SMArg0, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, SMArg1, runtime.Arg(&*env, fp, 1))
    // 2. If searchValue is neither undefined nor null, delegate to GetMethod(searchValue, @@replace).
    if !word.IsUndefinedOrNull(t.Load(&*env.vs, SMArg0)) {
        replacer := GetMethodSym(env, t.Load(&*env.vs, SMArg0), env.names.replace)
        if word.IsSentinel(replacer) {
            return replacer
        }
        if !word.IsUndefined(replacer) {
            t.Store(mut *env.vs, SMMeth, replacer)
            c_args: [2]word.Value = [t.Load(&*env.vs, SMStr), t.Load(&*env.vs, SMArg1)]
            return runtime.Call(env, t.Load(&*env.vs, SMMeth), t.Load(&*env.vs, SMArg0), &c_args)
        }
    }
    // 3-6. ToString(O), ToString(searchValue), functionalReplace / ToString(replaceValue).
    s := runtime.ToString(env, t.Load(&*env.vs, SMStr))
    if word.IsSentinel(s) {
        return s
    }
    t.Store(mut *env.vs, SMStr, s)
    ss := runtime.ToString(env, t.Load(&*env.vs, SMArg0))
    if word.IsSentinel(ss) {
        return ss
    }
    t.Store(mut *env.vs, SMArg0, ss)
    var functional: bool = false
    functional = runtime.IsCallable(env, t.Load(&*env.vs, SMArg1))
    if !functional {
        rv := runtime.ToString(env, t.Load(&*env.vs, SMArg1))
        if word.IsSentinel(rv) {
            return rv
        }
        t.Store(mut *env.vs, SMArg1, rv)
    }
    // 7-8. SIMD-accelerated StringIndexOf(string, searchString, 0).
    var pos: u64 = 0
    pos = jsstr.StringIndexOfWords(env, t.Load(&*env.vs, SMStr), t.Load(&*env.vs, SMArg0), 0) else {
        return t.Load(&*env.vs, SMStr)
    }
    var replacement := word.Undefined
    if functional {
        c_args: [3]word.Value = [t.Load(&*env.vs, SMArg0), value.FromNumber(Cast[f64](pos)), t.Load(&*env.vs, SMStr)]
        call_r := runtime.Call(env, t.Load(&*env.vs, SMArg1), word.Undefined, &c_args)
        if word.IsSentinel(call_r) {
            return call_r
        }
        rs := runtime.ToString(env, call_r)
        if word.IsSentinel(rs) {
            return rs
        }
        replacement = rs
    } else {
        rs := GetSubstitution(env, t.Load(&*env.vs, SMArg0), t.Load(&*env.vs, SMStr), pos, word.Undefined, 0, word.Undefined, t.Load(&*env.vs, SMArg1))
        if word.IsSentinel(rs) {
            return rs
        }
        replacement = rs
    }
    t.Store(mut *env.vs, SMWork, replacement)
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    var out := List[u8].New(&sc)
    var s_len: u64 = 0
    s_len = u64(env.s.Cells().Units(word.RefIndex(t.Load(&*env.vs, SMStr))))
    var search_len: u64 = 0
    search_len = u64(env.s.Cells().Units(word.RefIndex(t.Load(&*env.vs, SMArg0))))
    if !AppendSubWordToWtf8(env, mut out, t.Load(&*env.vs, SMStr), 0, pos) { return word.Exc }
    if !AppendStringWordToWtf8(env, mut out, t.Load(&*env.vs, SMWork)) { return word.Exc }
    if !AppendSubWordToWtf8(env, mut out, t.Load(&*env.vs, SMStr), pos + search_len, s_len) { return word.Exc }
    return object.NewString(env, out.Items())
}

// ECMA-262 22.1.3.20 String.prototype.replaceAll (sec-string.prototype.replaceall)
/// `String.prototype.replaceAll(searchValue, replaceValue)`: replaces all occurrences using `@@replace` or SIMD search.
export StringProtoReplaceAll(env: mut runtime.Env, fp: u64): word.Value {
    if !RequireCoercibleThis(env, fp) {
        return word.Exc
    }
    t := runtime.Reserve(env, fp, 2, SMCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, SMStr, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, SMArg0, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, SMArg1, runtime.Arg(&*env, fp, 1))
    // 2. If searchValue is neither undefined nor null: check IsRegExp + "g" flag, then delegate to @@replace.
    if !word.IsUndefinedOrNull(t.Load(&*env.vs, SMArg0)) {
        chk := CheckGlobalRegExpFlag(env, &t, SMArg0)
        if word.IsSentinel(chk) {
            return chk
        }
        replacer := GetMethodSym(env, t.Load(&*env.vs, SMArg0), env.names.replace)
        if word.IsSentinel(replacer) {
            return replacer
        }
        if !word.IsUndefined(replacer) {
            t.Store(mut *env.vs, SMMeth, replacer)
            c_args: [2]word.Value = [t.Load(&*env.vs, SMStr), t.Load(&*env.vs, SMArg1)]
            return runtime.Call(env, t.Load(&*env.vs, SMMeth), t.Load(&*env.vs, SMArg0), &c_args)
        }
    }
    // 3-6. ToString(O), ToString(searchValue), functionalReplace / ToString(replaceValue).
    s := runtime.ToString(env, t.Load(&*env.vs, SMStr))
    if word.IsSentinel(s) {
        return s
    }
    t.Store(mut *env.vs, SMStr, s)
    ss := runtime.ToString(env, t.Load(&*env.vs, SMArg0))
    if word.IsSentinel(ss) {
        return ss
    }
    t.Store(mut *env.vs, SMArg0, ss)
    var functional: bool = false
    functional = runtime.IsCallable(env, t.Load(&*env.vs, SMArg1))
    if !functional {
        rv := runtime.ToString(env, t.Load(&*env.vs, SMArg1))
        if word.IsSentinel(rv) {
            return rv
        }
        t.Store(mut *env.vs, SMArg1, rv)
        if result := TryLiteralReplaceAll(env, &t) {
            return result
        }
    }
    // 7-13. Find all match positions using SIMD StringIndexOfWords.
    var search_len: u64 = 0
    search_len = u64(env.s.Cells().Units(word.RefIndex(t.Load(&*env.vs, SMArg0))))
    advance_by: u64 = if search_len > 1 { search_len } else { 1 }
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    var positions := List[u64].New(&sc)
    var cur := jsstr.StringIndexOfWords(env, t.Load(&*env.vs, SMStr), t.Load(&*env.vs, SMArg0), 0)
    var count: u32 = 0
    for {
        p := cur else {
            break
        }
        count = count +% 1
        if (count & 4095) == 4095 && runtime.TermPending(&*env) {
            return word.Term
        }
        positions.Push(p) else {
            return runtime.InternalIn(env)
        }
        cur = jsstr.StringIndexOfWords(env, t.Load(&*env.vs, SMStr), t.Load(&*env.vs, SMArg0), p + advance_by)
    }
    if positions.Len() == 0 {
        return t.Load(&*env.vs, SMStr)
    }
    var out := List[u8].New(&sc)
    var end_of_last: u64 = 0
    for idx, p in positions.Items() {
        if (Cast[u32](Cast[u64](idx)) & 4095) == 4095 && runtime.TermPending(&*env) {
            return word.Term
        }
        var rep := word.Undefined
        if functional {
            c_args: [3]word.Value = [t.Load(&*env.vs, SMArg0), value.FromNumber(Cast[f64](p)), t.Load(&*env.vs, SMStr)]
            call_r := runtime.Call(env, t.Load(&*env.vs, SMArg1), word.Undefined, &c_args)
            if word.IsSentinel(call_r) {
                return call_r
            }
            rs := runtime.ToString(env, call_r)
            if word.IsSentinel(rs) {
                return rs
            }
            rep = rs
        } else {
            rs := GetSubstitution(env, t.Load(&*env.vs, SMArg0), t.Load(&*env.vs, SMStr), p, word.Undefined, 0, word.Undefined, t.Load(&*env.vs, SMArg1))
            if word.IsSentinel(rs) {
                return rs
            }
            rep = rs
        }
        t.Store(mut *env.vs, SMWork, rep)
        if !AppendSubWordToWtf8(env, mut out, t.Load(&*env.vs, SMStr), end_of_last, p) { return word.Exc }
        if !AppendStringWordToWtf8(env, mut out, t.Load(&*env.vs, SMWork)) { return word.Exc }
        end_of_last = p + search_len
    }
    s_len := u64(env.s.Cells().Units(word.RefIndex(t.Load(&*env.vs, SMStr))))
    if end_of_last < s_len {
        if !AppendSubWordToWtf8(env, mut out, t.Load(&*env.vs, SMStr), end_of_last, s_len) { return word.Exc }
    }
    return object.NewString(env, out.Items())
}

// ECMA-262 22.1.3.21 String.prototype.search (sec-string.prototype.search)
/// `String.prototype.search(regexp)`: delegates to `regexp[Symbol.search]` or compiles a new RegExp.
export StringProtoSearch(env: mut runtime.Env, fp: u64): word.Value {
    if !RequireCoercibleThis(env, fp) {
        return word.Exc
    }
    t := runtime.Reserve(env, fp, 1, SMCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, SMStr, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, SMArg0, runtime.Arg(&*env, fp, 0))
    // 2. If regexp is neither undefined nor null, delegate to GetMethod(regexp, @@search).
    if !word.IsUndefinedOrNull(t.Load(&*env.vs, SMArg0)) {
        searcher := GetMethodSym(env, t.Load(&*env.vs, SMArg0), env.names.search)
        if word.IsSentinel(searcher) {
            return searcher
        }
        if !word.IsUndefined(searcher) {
            t.Store(mut *env.vs, SMMeth, searcher)
            c_args: [1]word.Value = [t.Load(&*env.vs, SMStr)]
            return runtime.Call(env, t.Load(&*env.vs, SMMeth), t.Load(&*env.vs, SMArg0), &c_args)
        }
    }
    // 3. Let string be ? ToString(O). 4. Let rx be ? RegExpCreate(regexp, undefined).
    s := runtime.ToString(env, t.Load(&*env.vs, SMStr))
    if word.IsSentinel(s) {
        return s
    }
    t.Store(mut *env.vs, SMStr, s)
    rx := RegExpCreate(env, t.Load(&*env.vs, SMArg0), word.Undefined)
    if word.IsSentinel(rx) {
        return rx
    }
    t.Store(mut *env.vs, SMWork, rx)
    // 5. Return ? Invoke(rx, @@search, « string »).
    s_fn := GetMethodSym(env, t.Load(&*env.vs, SMWork), env.names.search)
    if word.IsSentinel(s_fn) {
        return s_fn
    }
    if word.IsUndefined(s_fn) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "RegExp[Symbol.search] is not a function")
    }
    t.Store(mut *env.vs, SMMeth, s_fn)
    s_args: [1]word.Value = [t.Load(&*env.vs, SMStr)]
    return runtime.Call(env, t.Load(&*env.vs, SMMeth), t.Load(&*env.vs, SMWork), &s_args)
}

// ECMA-262 22.1.3.23 String.prototype.split (sec-string.prototype.split)
/// `String.prototype.split(separator, limit)`: delegates to `@@split` or splits using SIMD substring search.
export StringProtoSplit(env: mut runtime.Env, fp: u64): word.Value {
    if !RequireCoercibleThis(env, fp) {
        return word.Exc
    }
    t := runtime.Reserve(env, fp, 2, SMCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, SMStr, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, SMArg0, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, SMArg1, runtime.Arg(&*env, fp, 1))
    // 2. If separator is neither undefined nor null, delegate to GetMethod(separator, @@split).
    if !word.IsUndefinedOrNull(t.Load(&*env.vs, SMArg0)) {
        splitter := GetMethodSym(env, t.Load(&*env.vs, SMArg0), env.names.split)
        if word.IsSentinel(splitter) {
            return splitter
        }
        if !word.IsUndefined(splitter) {
            t.Store(mut *env.vs, SMMeth, splitter)
            c_args: [2]word.Value = [t.Load(&*env.vs, SMStr), t.Load(&*env.vs, SMArg1)]
            return runtime.Call(env, t.Load(&*env.vs, SMMeth), t.Load(&*env.vs, SMArg0), &c_args)
        }
    }
    // 3. Let S be ? ToString(O).
    s := runtime.ToString(env, t.Load(&*env.vs, SMStr))
    if word.IsSentinel(s) {
        return s
    }
    t.Store(mut *env.vs, SMStr, s)
    // 4-5. Let lim be 2^32 - 1 if limit is undefined, else ? ToUint32(limit).
    var lim: u32 = 0xFFFF_FFFF
    if !word.IsUndefined(t.Load(&*env.vs, SMArg1)) {
        var sent := word.Undefined
        u := ToUint32Word(env, t.Load(&*env.vs, SMArg1), mut sent) else {
            return sent
        }
        lim = u
    }
    // 6. Let R be ? ToString(separator) (MUST execute before lim == 0 check!).
    var sep_is_undef: bool = false
    sep_is_undef = word.IsUndefined(t.Load(&*env.vs, SMArg0))
    r_str := runtime.ToString(env, t.Load(&*env.vs, SMArg0))
    if word.IsSentinel(r_str) {
        return r_str
    }
    t.Store(mut *env.vs, SMArg0, r_str)
    if !runtime.NewListIn(env, &t, SMWork) {
        return word.Exc
    }
    // 7. If lim = 0, return [].
    if lim == 0 {
        return t.Load(&*env.vs, SMWork)
    }
    // 8. If separator is undefined, return [S].
    if sep_is_undef {
        if !runtime.SetItemIn(env, &t, SMWork, 0, t.Load(&*env.vs, SMStr)) {
            return word.Exc
        }
        return t.Load(&*env.vs, SMWork)
    }
    var s_len: u64 = 0
    s_len = u64(env.s.Cells().Units(word.RefIndex(t.Load(&*env.vs, SMStr))))
    var r_len: u64 = 0
    r_len = u64(env.s.Cells().Units(word.RefIndex(t.Load(&*env.vs, SMArg0))))
    // 9. If S is empty: if R is not empty return [""], else return [].
    if s_len == 0 {
        if r_len > 0 {
            if !runtime.SetItemIn(env, &t, SMWork, 0, t.Load(&*env.vs, SMStr)) {
                return word.Exc
            }
        }
        return t.Load(&*env.vs, SMWork)
    }
    // 10. If R is empty, split into individual UTF-16 code units up to lim.
    var out_n: u32 = 0
    if r_len == 0 {
        var i: u64 = 0
        for i < s_len && out_n < lim {
            if (out_n & 4095) == 4095 && runtime.TermPending(&*env) {
                return word.Term
            }
            ch := env.s.Substring(word.RefIndex(t.Load(&*env.vs, SMStr)), i, i + 1) else {
                return runtime.InternalIn(env)
            }
            t.Store(mut *env.vs, SMExtra, word.EncodeStringUnchecked(ch))
            if !runtime.SetItemIn(env, &t, SMWork, out_n, t.Load(&*env.vs, SMExtra)) {
                return word.Exc
            }
            out_n += 1
            i += 1
        }
        return t.Load(&*env.vs, SMWork)
    }
    // 11-16. General non-empty separator split using SIMD StringIndexOfWords.
    var p: u64 = 0
    for {
        if (out_n & 4095) == 4095 && runtime.TermPending(&*env) {
            return word.Term
        }
        var hit: u64 = 0
        hit = jsstr.StringIndexOfWords(env, t.Load(&*env.vs, SMStr), t.Load(&*env.vs, SMArg0), p) else {
            break
        }
        sub := env.s.Substring(word.RefIndex(t.Load(&*env.vs, SMStr)), p, hit) else {
            return runtime.InternalIn(env)
        }
        t.Store(mut *env.vs, SMExtra, word.EncodeStringUnchecked(sub))
        if !runtime.SetItemIn(env, &t, SMWork, out_n, t.Load(&*env.vs, SMExtra)) {
            return word.Exc
        }
        out_n += 1
        if out_n == lim {
            return t.Load(&*env.vs, SMWork)
        }
        p = hit + r_len
    }
    tail := env.s.Substring(word.RefIndex(t.Load(&*env.vs, SMStr)), p, s_len) else {
        return runtime.InternalIn(env)
    }
    t.Store(mut *env.vs, SMExtra, word.EncodeStringUnchecked(tail))
    if !runtime.SetItemIn(env, &t, SMWork, out_n, t.Load(&*env.vs, SMExtra)) {
        return word.Exc
    }
    return t.Load(&*env.vs, SMWork)
}
