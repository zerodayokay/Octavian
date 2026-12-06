// Why: Implements RegExp protocol methods for matching, global match iteration, and searching on strings.
// What: `RegExpProtoSymbolMatch`, `RegExpProtoSymbolMatchAll`, `RegExpStringIteratorNext`, and `RegExpProtoSymbolSearch`.
// How: Implements ECMA-262 22.2.6.8, 22.2.6.9, 22.2.9.2.1, and 22.2.6.12; stores `%RegExpStringIterator%` state inside `cell.InstanceGenerator` cells with an internal magic tag and flag bits.

import oct_heap.cage
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.realm
import oct_object.shape
import oct_object.value
import runtime

/// Fixed cell size of `cell.InstanceGenerator` (`16 + 3 * 8 = 40`).
const ReIterCellBytes: u64 = cage.ObjectHeaderBytes +% 24
const OffReIterTag: u64 = cage.ObjectHeaderBytes
const OffReIterRegExp: u64 = cage.ObjectHeaderBytes +% 8
const OffReIterStrRefLo: u64 = cage.ObjectHeaderBytes +% 16
const OffReIterHiPad: u64 = cage.ObjectHeaderBytes +% 20

/// Magic prefix (`"LXRI"` in high 32 bits) distinguishing RegExpStringIterator from other `InstanceGenerator`s.
const MagicRegExpStrIter: u64 = 0x4C58_5249_0000_0000
const ReIterMagicMask: u64 = 0xFFFF_FFFF_0000_0000
const ReIterFlagGlobal: u64 = 1 << 0
const ReIterFlagUnicode: u64 = 1 << 1
const ReIterFlagDone: u64 = 1 << 2

const MatchRx: u64 = 0
const MatchS: u64 = 1
const MatchArr: u64 = 2
const MatchRes: u64 = 3
const MatchFlags: u64 = 4
const MatchCells: u64 = 5

// ECMA-262 22.2.6.8 RegExp.prototype [ %Symbol.match% ] (sec-regexp.prototype-%symbol.match%)
/// `RegExp.prototype[Symbol.match](string)`: runs single or global RegExp matching against `string`.
export RegExpProtoSymbolMatch(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let rx be the this value. 2. If rx is not an Object, throw a TypeError exception.
    if !word.IsObject(runtime.ThisArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "RegExp.prototype[Symbol.match] called on non-object")
    }
    t := runtime.Reserve(env, fp, 1, MatchCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, MatchRx, runtime.ThisArg(&*env, fp))
    // 3. Let S be ? ToString(string).
    s := runtime.ToString(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(s) {
        return s
    }
    t.Store(mut *env.vs, MatchS, s)
    // 4. Let flags be ? ToString(? Get(rx, "flags")).
    flags_atom := env.s.InternBytes(env.atoms, "flags".AsBytes()) else {
        return runtime.InternalIn(env)
    }
    flags_v := runtime.GenericGetNamed(env, t.Load(&*env.vs, MatchRx), flags_atom)
    if word.IsSentinel(flags_v) {
        return flags_v
    }
    flags_s := runtime.ToString(env, flags_v)
    if word.IsSentinel(flags_s) {
        return flags_s
    }
    t.Store(mut *env.vs, MatchFlags, flags_s)
    // 5. If flags does not contain "g", return ? RegExpExec(rx, S).
    if !StringWordContainsByte(env, t.Load(&*env.vs, MatchFlags), b'g') {
        return RegExpExec(env, &t, MatchRx, MatchS)
    }
    // 6.a. If flags contains "u" or flags contains "v", let fullUnicode be true; else false.
    var full_unicode: bool = false
    full_unicode = StringWordContainsByte(env, t.Load(&*env.vs, MatchFlags), b'u') || StringWordContainsByte(env, t.Load(&*env.vs, MatchFlags), b'v')
    // 6.b. Perform ? Set(rx, "lastIndex", +0𝔽, true).
    li_atom := env.s.InternBytes(env.atoms, "lastIndex".AsBytes()) else {
        return runtime.InternalIn(env)
    }
    set0 := runtime.GenericSetNamed(env, t.Load(&*env.vs, MatchRx), li_atom, word.BoxInt32(0), true)
    if word.IsSentinel(set0) {
        return set0
    }
    // 6.c. Let A be ! ArrayCreate(0). 6.d. Let n be 0.
    if !runtime.NewListIn(env, &t, MatchArr) {
        return word.Exc
    }
    var n: u32 = 0
    for {
        if (n & 4095) == 4095 && runtime.TermPending(&*env) {
            return word.Term
        }
        // 6.e.i. Let result be ? RegExpExec(rx, S).
        res := RegExpExec(env, &t, MatchRx, MatchS)
        if word.IsSentinel(res) {
            return res
        }
        // 6.e.ii. If result is null: if n = 0 return null; return A.
        if res == word.Null {
            return if n == 0 { word.Null } else { t.Load(&*env.vs, MatchArr) }
        }
        t.Store(mut *env.vs, MatchRes, res)
        // 6.e.iii.1. Let matchStr be ? ToString(? Get(result, "0")).
        m0 := GetIndexOn(env, &t, MatchRes, 0)
        if word.IsSentinel(m0) {
            return m0
        }
        match_str := runtime.ToString(env, m0)
        if word.IsSentinel(match_str) {
            return match_str
        }
        t.Store(mut *env.vs, MatchRes, match_str)
        // 6.e.iii.2. Perform ! CreateDataPropertyOrThrow(A, ! ToString(𝔽(n)), matchStr).
        if !runtime.SetItemIn(env, &t, MatchArr, n, t.Load(&*env.vs, MatchRes)) {
            return word.Exc
        }
        // 6.e.iii.3. If matchStr is the empty String, advance lastIndex via AdvanceStringIndex.
        if env.s.Cells().Units(word.RefIndex(t.Load(&*env.vs, MatchRes))) == 0 {
            li_a := env.s.InternBytes(env.atoms, "lastIndex".AsBytes()) else {
                return runtime.InternalIn(env)
            }
            cur_li := runtime.GenericGetNamed(env, t.Load(&*env.vs, MatchRx), li_a)
            if word.IsSentinel(cur_li) {
                return cur_li
            }
            len_li := runtime.ToLength(env, cur_li)
            if word.IsSentinel(len_li) {
                return len_li
            }
            this_index := Cast[u64](value.NumberValue(len_li))
            var next_index: u64 = 0
            next_index = AdvanceStringIndex(env, t.Load(&*env.vs, MatchS), this_index, full_unicode) else {
                return word.Exc
            }
            li_a2 := env.s.InternBytes(env.atoms, "lastIndex".AsBytes()) else {
                return runtime.InternalIn(env)
            }
            set_n := runtime.GenericSetNamed(env, t.Load(&*env.vs, MatchRx), li_a2, value.FromNumber(Cast[f64](next_index)), true)
            if word.IsSentinel(set_n) {
                return set_n
            }
        }
        n = n +% 1
    }
}

const MAObj: u64 = 0
const MAStr: u64 = 1
const MACtor: u64 = 2
const MAFlags: u64 = 3
const MAMatcher: u64 = 4
const MALastIdx: u64 = 5
const MACells: u64 = 6

// ECMA-262 22.2.6.9 RegExp.prototype [ %Symbol.matchAll% ] (sec-regexp-prototype-%symbol.matchall%)
/// `RegExp.prototype[Symbol.matchAll](string)`: returns a `%RegExpStringIteratorPrototype%` iterator.
export RegExpProtoSymbolMatchAll(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let R be the this value. 2. If R is not an Object, throw a TypeError exception.
    if !word.IsObject(runtime.ThisArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "RegExp.prototype[Symbol.matchAll] called on non-object")
    }
    t := runtime.Reserve(env, fp, 1, MACells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, MAObj, runtime.ThisArg(&*env, fp))
    // 3. Let S be ? ToString(string).
    s := runtime.ToString(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(s) {
        return s
    }
    t.Store(mut *env.vs, MAStr, s)
    // 4. Let C be ? SpeciesConstructor(R, %RegExp%).
    ctor := SpeciesConstructor(env, &t, MAObj, realm.IntrinsicId.RegExp)
    if word.IsSentinel(ctor) {
        return ctor
    }
    t.Store(mut *env.vs, MACtor, ctor)
    // 5. Let flags be ? ToString(? Get(R, "flags")).
    flags_atom := env.s.InternBytes(env.atoms, "flags".AsBytes()) else {
        return runtime.InternalIn(env)
    }
    flags_v := runtime.GenericGetNamed(env, t.Load(&*env.vs, MAObj), flags_atom)
    if word.IsSentinel(flags_v) {
        return flags_v
    }
    flags_s := runtime.ToString(env, flags_v)
    if word.IsSentinel(flags_s) {
        return flags_s
    }
    t.Store(mut *env.vs, MAFlags, flags_s)
    // 6. Let matcher be ? Construct(C, « R, flags »).
    c_args: [2]word.Value = [t.Load(&*env.vs, MAObj), t.Load(&*env.vs, MAFlags)]
    matcher := runtime.Construct(env, t.Load(&*env.vs, MACtor), c_args[..], t.Load(&*env.vs, MACtor))
    if word.IsSentinel(matcher) {
        return matcher
    }
    t.Store(mut *env.vs, MAMatcher, matcher)
    // 7-10. Determine global and fullUnicode from flags.
    var global: bool = false
    global = StringWordContainsByte(env, t.Load(&*env.vs, MAFlags), b'g')
    var full_unicode: bool = false
    full_unicode = StringWordContainsByte(env, t.Load(&*env.vs, MAFlags), b'u') || StringWordContainsByte(env, t.Load(&*env.vs, MAFlags), b'v')
    // 11. Let lastIndex be ? ToLength(? Get(R, "lastIndex")).
    li_atom := env.s.InternBytes(env.atoms, "lastIndex".AsBytes()) else {
        return runtime.InternalIn(env)
    }
    li_v := runtime.GenericGetNamed(env, t.Load(&*env.vs, MAObj), li_atom)
    if word.IsSentinel(li_v) {
        return li_v
    }
    li_n := runtime.ToLength(env, li_v)
    if word.IsSentinel(li_n) {
        return li_n
    }
    t.Store(mut *env.vs, MALastIdx, li_n)
    // 12. Perform ? Set(matcher, "lastIndex", lastIndex, true).
    li_atom2 := env.s.InternBytes(env.atoms, "lastIndex".AsBytes()) else {
        return runtime.InternalIn(env)
    }
    set_li := runtime.GenericSetNamed(env, t.Load(&*env.vs, MAMatcher), li_atom2, t.Load(&*env.vs, MALastIdx), true)
    if word.IsSentinel(set_li) {
        return set_li
    }
    // 13. Return CreateRegExpStringIterator(matcher, S, global, fullUnicode).
    return CreateRegExpStringIterator(env, &t, MAMatcher, MAStr, global, full_unicode)
}

// ECMA-262 22.2.9.1 CreateRegExpStringIterator ( R, S, global, fullUnicode )
CreateRegExpStringIterator(
    env: mut runtime.Env,
    t: &runtime.Temps,
    rx_slot: u64,
    s_slot: u64,
    global: bool,
    full_unicode: bool,
): word.Value {
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceGenerator, realm.EncodeIntrinsicProto(realm.IntrinsicId.RegExpStringIteratorProto), 0, 3, env.realm.Subspace(), 0)) else {
        return runtime.InternalIn(env)
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindNone, closure.NoSlots[..]) else {
        return runtime.InternalIn(env)
    }
    var tag: u64 = MagicRegExpStrIter
    if global {
        tag = tag | ReIterFlagGlobal
    }
    if full_unicode {
        tag = tag | ReIterFlagUnicode
    }
    s_idx := word.RefIndex(t.Load(&*env.vs, s_slot))
    if !h.StoreRaw64(o.idx, o.size, OffReIterTag, tag) || !h.InitRef32(o.idx, o.size, OffReIterStrRefLo, s_idx) || !h.StoreRaw32(o.idx, o.size, OffReIterHiPad, 0) {
        return runtime.InternalIn(env)
    }
    if !h.InitValue(o.idx, o.size, OffReIterRegExp, t.Load(&*env.vs, rx_slot)) {
        return runtime.InternalIn(env)
    }
    return word.EncodeObjectUnchecked(o.idx)
}

IsRegExpStringIterator(env: &runtime.Env, v: word.Value): bool {
    if !word.IsObject(v) {
        return false
    }
    idx := word.RefIndex(v)
    sid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.ObjectHeaderBytes)
    if env.ss.GetShape(sid).instance_type != cell.InstanceGenerator {
        return false
    }
    tag := env.s.bt.CellLoadValue(env.s.c, idx, ReIterCellBytes, OffReIterTag)
    return (tag & ReIterMagicMask) == MagicRegExpStrIter
}

const RNIter: u64 = 0
const RNRx: u64 = 1
const RNS: u64 = 2
const RNMatch: u64 = 3
const RNObj: u64 = 4
const RNCells: u64 = 5

// ECMA-262 22.2.9.2.1 %RegExpStringIteratorPrototype%.next (sec-%regexpstringiteratorprototype%.next)
/// `%RegExpStringIteratorPrototype%.next()`: advances a RegExp String Iterator and returns `{ value, done }`.
export RegExpStringIteratorNext(env: mut runtime.Env, fp: u64): word.Value {
    if !IsRegExpStringIterator(&*env, runtime.ThisArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Method RegExp String Iterator.prototype.next called on incompatible receiver")
    }
    t := runtime.Reserve(env, fp, 0, RNCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, RNIter, runtime.ThisArg(&*env, fp))
    iter_idx := word.RefIndex(t.Load(&*env.vs, RNIter))
    tag := env.s.bt.CellLoadValue(env.s.c, iter_idx, ReIterCellBytes, OffReIterTag)
    if (tag & ReIterFlagDone) != 0 {
        t.Store(mut *env.vs, RNMatch, word.Undefined)
        return CreateRegExpIterResult(env, &t, RNMatch, RNObj, true)
    }
    global := (tag & ReIterFlagGlobal) != 0
    full_unicode := (tag & ReIterFlagUnicode) != 0
    rx := env.s.bt.CellLoadValue(env.s.c, iter_idx, ReIterCellBytes, OffReIterRegExp)
    s_idx := env.s.bt.CellLoadRef32(env.s.c, iter_idx, ReIterCellBytes, OffReIterStrRefLo)
    t.Store(mut *env.vs, RNRx, rx)
    t.Store(mut *env.vs, RNS, word.EncodeStringUnchecked(s_idx))
    // 9. Let match be ? RegExpExec(R, S).
    m := RegExpExec(env, &t, RNRx, RNS)
    if word.IsSentinel(m) {
        return m
    }
    // 10. If match is null, set O.[[Done]] to true and return CreateIterResultObject(undefined, true).
    if m == word.Null {
        var cur_tag: u64 = 0
        cur_tag = env.s.bt.CellLoadValue(env.s.c, word.RefIndex(t.Load(&*env.vs, RNIter)), ReIterCellBytes, OffReIterTag)
        var h := runtime.HeapOf(mut *env.s)
        _ = h.StoreRaw64(word.RefIndex(t.Load(&*env.vs, RNIter)), ReIterCellBytes, OffReIterTag, cur_tag | ReIterFlagDone)
        t.Store(mut *env.vs, RNMatch, word.Undefined)
        return CreateRegExpIterResult(env, &t, RNMatch, RNObj, true)
    }
    t.Store(mut *env.vs, RNMatch, m)
    // 11. If global is false, set O.[[Done]] to true and return CreateIterResultObject(match, false).
    if !global {
        var cur_tag: u64 = 0
        cur_tag = env.s.bt.CellLoadValue(env.s.c, word.RefIndex(t.Load(&*env.vs, RNIter)), ReIterCellBytes, OffReIterTag)
        var h := runtime.HeapOf(mut *env.s)
        _ = h.StoreRaw64(word.RefIndex(t.Load(&*env.vs, RNIter)), ReIterCellBytes, OffReIterTag, cur_tag | ReIterFlagDone)
        return CreateRegExpIterResult(env, &t, RNMatch, RNObj, false)
    }
    // 11.a. Let matchStr be ? ToString(? Get(match, "0")).
    m0 := GetIndexOn(env, &t, RNMatch, 0)
    if word.IsSentinel(m0) {
        return m0
    }
    ms := runtime.ToString(env, m0)
    if word.IsSentinel(ms) {
        return ms
    }
    // 11.b. If matchStr is the empty String, advance lastIndex via AdvanceStringIndex.
    if env.s.Cells().Units(word.RefIndex(ms)) == 0 {
        li_atom := env.s.InternBytes(env.atoms, "lastIndex".AsBytes()) else {
            return runtime.InternalIn(env)
        }
        cur_li := runtime.GenericGetNamed(env, t.Load(&*env.vs, RNRx), li_atom)
        if word.IsSentinel(cur_li) {
            return cur_li
        }
        li_len := runtime.ToLength(env, cur_li)
        if word.IsSentinel(li_len) {
            return li_len
        }
        var next_idx: u64 = 0
        next_idx = AdvanceStringIndex(env, t.Load(&*env.vs, RNS), Cast[u64](value.NumberValue(li_len)), full_unicode) else {
            return word.Exc
        }
        li_atom2 := env.s.InternBytes(env.atoms, "lastIndex".AsBytes()) else {
            return runtime.InternalIn(env)
        }
        set_li := runtime.GenericSetNamed(env, t.Load(&*env.vs, RNRx), li_atom2, value.FromNumber(Cast[f64](next_idx)), true)
        if word.IsSentinel(set_li) {
            return set_li
        }
    }
    return CreateRegExpIterResult(env, &t, RNMatch, RNObj, false)
}

const SearchRx: u64 = 0
const SearchS: u64 = 1
const SearchPrevLi: u64 = 2
const SearchRes: u64 = 3
const SearchCells: u64 = 4

// ECMA-262 22.2.6.12 RegExp.prototype [ %Symbol.search% ] (sec-regexp.prototype-%symbol.search%)
/// `RegExp.prototype[Symbol.search](string)`: returns first match index or `-1`, preserving `lastIndex`.
export RegExpProtoSymbolSearch(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let rx be the this value. 2. If rx is not an Object, throw a TypeError exception.
    if !word.IsObject(runtime.ThisArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "RegExp.prototype[Symbol.search] called on non-object")
    }
    t := runtime.Reserve(env, fp, 1, SearchCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, SearchRx, runtime.ThisArg(&*env, fp))
    // 3. Let S be ? ToString(string).
    s := runtime.ToString(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(s) {
        return s
    }
    t.Store(mut *env.vs, SearchS, s)
    // 4. Let previousLastIndex be ? Get(rx, "lastIndex").
    li_atom := env.s.InternBytes(env.atoms, "lastIndex".AsBytes()) else {
        return runtime.InternalIn(env)
    }
    prev_li := runtime.GenericGetNamed(env, t.Load(&*env.vs, SearchRx), li_atom)
    if word.IsSentinel(prev_li) {
        return prev_li
    }
    t.Store(mut *env.vs, SearchPrevLi, prev_li)
    // 5. If SameValue(previousLastIndex, +0𝔽) is false, Perform ? Set(rx, "lastIndex", +0𝔽, true).
    same0 := runtime.SameValue(mut *env.s, t.Load(&*env.vs, SearchPrevLi), word.BoxInt32(0)) else {
        return runtime.InternalIn(env)
    }
    if !same0 {
        li_a := env.s.InternBytes(env.atoms, "lastIndex".AsBytes()) else {
            return runtime.InternalIn(env)
        }
        set0 := runtime.GenericSetNamed(env, t.Load(&*env.vs, SearchRx), li_a, word.BoxInt32(0), true)
        if word.IsSentinel(set0) {
            return set0
        }
    }
    // 6. Let result be ? RegExpExec(rx, S).
    res := RegExpExec(env, &t, SearchRx, SearchS)
    if word.IsSentinel(res) {
        return res
    }
    t.Store(mut *env.vs, SearchRes, res)
    // 7. Let currentLastIndex be ? Get(rx, "lastIndex").
    li_a2 := env.s.InternBytes(env.atoms, "lastIndex".AsBytes()) else {
        return runtime.InternalIn(env)
    }
    cur_li := runtime.GenericGetNamed(env, t.Load(&*env.vs, SearchRx), li_a2)
    if word.IsSentinel(cur_li) {
        return cur_li
    }
    // 8. If SameValue(currentLastIndex, previousLastIndex) is false, restore previousLastIndex.
    same_prev := runtime.SameValue(mut *env.s, cur_li, t.Load(&*env.vs, SearchPrevLi)) else {
        return runtime.InternalIn(env)
    }
    if !same_prev {
        li_a3 := env.s.InternBytes(env.atoms, "lastIndex".AsBytes()) else {
            return runtime.InternalIn(env)
        }
        set_back := runtime.GenericSetNamed(env, t.Load(&*env.vs, SearchRx), li_a3, t.Load(&*env.vs, SearchPrevLi), true)
        if word.IsSentinel(set_back) {
            return set_back
        }
    }
    // 9. If result is null, return -1𝔽. 10. Return ? Get(result, "index").
    if t.Load(&*env.vs, SearchRes) == word.Null {
        return word.BoxInt32(-1)
    }
    idx_atom := env.s.InternBytes(env.atoms, "index".AsBytes()) else {
        return runtime.InternalIn(env)
    }
    return runtime.GenericGetNamed(env, t.Load(&*env.vs, SearchRes), idx_atom)
}
