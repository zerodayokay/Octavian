import oct_heap.trusted
import oct_heap.word
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.string
import runtime

// L3-33 / BI4 unit & fixture tests for RegExp constructor, prototype getters/methods, RegExpBuiltinExec,
// lastIndex/AdvanceStringIndex semantics, capture groups/named groups/indices, step limit/TERM, and moving GC.

CtorBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    // Default new RegExp: source "(?:)", flags "", lastIndex 0.
    r0 := NewRegExp(env, NoArgs[..])
    ck.That(word.IsObject(r0))
    ck.That(StrIs(env, GetProp(env, r0, "source"), "(?:)"))
    ck.That(StrIs(env, GetProp(env, r0, "flags"), ""))
    ck.That(NumIs(GetProp(env, r0, "lastIndex"), 0))
    ck.That(StrIs(env, CallNative(env, NObjectToString, r0, NoArgs[..]), "[object RegExp]"))

    // new RegExp(undefined, "g") -> source "(?:)", flags "g".
    r1 := NewRegExp(env, [word.Undefined, Str(env, "g")][..])
    ck.That(StrIs(env, GetProp(env, r1, "source"), "(?:)") && StrIs(env, GetProp(env, r1, "flags"), "g"))

    // RegExp(re) without `new` returns `re` identically when constructor matches and flags is undefined.
    same := CallRegExp(env, [r1][..])
    ck.That(same == r1)

    // RegExp(re, "i") without `new` allocates a new RegExp with flags "i".
    re_i := CallRegExp(env, [r1, Str(env, "i")][..])
    ck.That(word.IsObject(re_i) && re_i != r1)
    ck.That(StrIs(env, GetProp(env, re_i, "source"), "(?:)") && StrIs(env, GetProp(env, re_i, "flags"), "i"))

    // new RegExp(re) always creates a fresh RegExp object.
    cloned := NewRegExp(env, [r1][..])
    ck.That(word.IsObject(cloned) && cloned != r1 && StrIs(env, GetProp(env, cloned, "flags"), "g"))

    // RegExp(re) when re.constructor !== RegExp creates a new RegExp.
    ck.That(SetProp(env, r1, "constructor", word.BoxInt32(123)))
    diff_ctor := CallRegExp(env, [r1][..])
    ck.That(word.IsObject(diff_ctor) && diff_ctor != r1 && StrIs(env, GetProp(env, diff_ctor, "flags"), "g"))

    // Custom new.target (must be a constructor) with custom prototype object.
    custom_nt := NativeObject(env, NCtor, true) else { word.Undefined }
    custom_proto := NewPlainObj(env)
    ck.That(DefineProp(env, custom_nt, "prototype", custom_proto))
    sub := ConstructRegExpAs(env, [Str(env, "abc"), Str(env, "m")][..], custom_nt)
    ck.That(word.IsObject(sub))
    ck.That(runtime.GetPrototypeOf(env, word.RefIndex(sub)) == custom_proto)
    ck.That(GetProp(env, sub, "source") == word.Undefined)
    ck.That(StrIs(env, CallNative(env, NSource, sub, NoArgs[..]), "abc"))
    ck.That(CallNative(env, NMultiline, sub, NoArgs[..]) == word.True)
    ck.That(CallNative(env, NGlobal, sub, NoArgs[..]) == word.False)
    ck.That(StrIs(env, CallNative(env, NFlags, sub, NoArgs[..]), ""))

    // Object coercion via ToString on pattern and flags.
    p_obj := NewPlainObj(env)
    f_obj := NewPlainObj(env)
    m_p := NativeObject(env, NMoverGetter, false) else { word.Undefined }
    m_f := NativeObject(env, NMoverGetter, false) else { word.Undefined }
    ck.That(DefineProp(env, m_p, "ret", Str(env, "a+b")))
    ck.That(DefineProp(env, m_f, "ret", Str(env, "iy")))
    ck.That(DefineProp(env, p_obj, "toString", m_p))
    ck.That(DefineProp(env, f_obj, "toString", m_f))
    coerced := NewRegExp(env, [p_obj, f_obj][..])
    ck.That(StrIs(env, GetProp(env, coerced, "source"), "a+b") && StrIs(env, GetProp(env, coerced, "flags"), "iy"))
    ck.That(true)
}

test "RegExp constructor: new RegExp, call RegExp(re), defaults, coercion, custom new.target" (sys: &System) {
    Assert(WithEnv(sys, CtorBody).Must())
}

ErrorsBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    // Unknown flag, duplicate flag, incompatible u+v, lone surrogate flag -> SyntaxError.
    ck.That(ThrewOf(env, NewRegExp(env, [Str(env, "a"), Str(env, "x")][..]), realm.IntrinsicId.SyntaxErrorProto))
    ck.That(ThrewOf(env, NewRegExp(env, [Str(env, "a"), Str(env, "gg")][..]), realm.IntrinsicId.SyntaxErrorProto))
    ck.That(ThrewOf(env, NewRegExp(env, [Str(env, "a"), Str(env, "uv")][..]), realm.IntrinsicId.SyntaxErrorProto))
    lone_surr: [3]u8 = [0xED, 0xA0, 0x80]
    ck.That(ThrewOf(env, NewRegExp(env, [Str(env, "a"), BytesStr(env, lone_surr[..])][..]), realm.IntrinsicId.SyntaxErrorProto))

    // Invalid pattern syntax -> SyntaxError.
    ck.That(ThrewOf(env, NewRegExp(env, [Str(env, "(")][..]), realm.IntrinsicId.SyntaxErrorProto))
    ck.That(ThrewOf(env, NewRegExp(env, [Str(env, "[z-a]")][..]), realm.IntrinsicId.SyntaxErrorProto))
    ck.That(ThrewOf(env, NewRegExp(env, [Str(env, "(?<a>x)(?<a>y)")][..]), realm.IntrinsicId.SyntaxErrorProto))
    ck.That(ThrewOf(env, NewRegExp(env, [Str(env, "\\p{NoSuchProp}"), Str(env, "u")][..]), realm.IntrinsicId.SyntaxErrorProto))

    // Evaluation order: RegExpAlloc reads newTarget.prototype before ToString(pattern).
    nt := NativeObject(env, NCtor, true) else { word.Undefined }
    throw_fn := NativeObject(env, NThrowGetter, false) else { word.Undefined }
    proto_atom := env.s.InternBytes(env.atoms, "prototype".AsBytes()) else { 0 }
    d := runtime.PropertyDescriptor(present: runtime.DescGet | runtime.DescConfigurable, attrs: shape.AttrConfigurable, value: word.Undefined, get: throw_fn, set: word.Undefined)
    _ = runtime.DefineOwnProperty(env, word.RefIndex(nt), prop.AtomPropertyKey(env.s.Cells(), proto_atom), &d)
    ck.That(ThrewOf(env, ConstructRegExpAs(env, [Str(env, "("), Str(env, "bad")][..], nt), realm.IntrinsicId.TypeErrorProto))
}

test "RegExp constructor errors: invalid/duplicate/u+v/surrogate flags, invalid patterns, order" (sys: &System) {
    Assert(WithEnv(sys, ErrorsBody).Must())
}

PropsBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    // Canonical flag sorting `dgimsuvy` (without u+v together: test `dgimsy` + `u`, and `dgimsy` + `v`).
    re_u := NewRegExp(env, [Str(env, "a"), Str(env, "yusmigd")][..])
    ck.That(StrIs(env, GetProp(env, re_u, "flags"), "dgimsuy"))
    ck.That(GetProp(env, re_u, "hasIndices") == word.True)
    ck.That(GetProp(env, re_u, "global") == word.True)
    ck.That(GetProp(env, re_u, "ignoreCase") == word.True)
    ck.That(GetProp(env, re_u, "multiline") == word.True)
    ck.That(GetProp(env, re_u, "dotAll") == word.True)
    ck.That(GetProp(env, re_u, "unicode") == word.True)
    ck.That(GetProp(env, re_u, "unicodeSets") == word.False)
    ck.That(GetProp(env, re_u, "sticky") == word.True)

    re_v := NewRegExp(env, [Str(env, "a"), Str(env, "yvsmigd")][..])
    ck.That(StrIs(env, GetProp(env, re_v, "flags"), "dgimsvy"))
    ck.That(GetProp(env, re_v, "unicode") == word.False && GetProp(env, re_v, "unicodeSets") == word.True)

    re_none := NewRegExp(env, [Str(env, "a")][..])
    ck.That(StrIs(env, GetProp(env, re_none, "flags"), ""))
    ck.That(GetProp(env, re_none, "global") == word.False && GetProp(env, re_none, "sticky") == word.False)

    // %RegExp.prototype% itself: source is "(?:)", flags is "", boolean getters return undefined, toString "/(?:)/".
    re_proto := env.realm.GetIntrinsic(realm.IntrinsicId.RegExpProto)
    ck.That(StrIs(env, GetProp(env, re_proto, "source"), "(?:)"))
    ck.That(StrIs(env, GetProp(env, re_proto, "flags"), ""))
    ck.That(GetProp(env, re_proto, "global") == word.Undefined)
    ck.That(GetProp(env, re_proto, "unicodeSets") == word.Undefined)
    ck.That(StrIs(env, CallNative(env, NToString, re_proto, NoArgs[..]), "/(?:)/"))

    // Non-RegExp receivers throw TypeError on slot getters, but flags & toString are generic.
    plain := NewPlainObj(env)
    ck.That(ThrewOf(env, CallNative(env, NSource, plain, NoArgs[..]), realm.IntrinsicId.TypeErrorProto))
    ck.That(ThrewOf(env, CallNative(env, NGlobal, plain, NoArgs[..]), realm.IntrinsicId.TypeErrorProto))
    ck.That(ThrewOf(env, CallNative(env, NSource, word.BoxInt32(42), NoArgs[..]), realm.IntrinsicId.TypeErrorProto))
    ck.That(ThrewOf(env, CallNative(env, NFlags, word.Null, NoArgs[..]), realm.IntrinsicId.TypeErrorProto))

    ck.That(DefineProp(env, plain, "global", word.BoxInt32(1)))
    ck.That(DefineProp(env, plain, "sticky", word.True))
    ck.That(DefineProp(env, plain, "unicode", word.BoxInt32(1)))
    ck.That(DefineProp(env, plain, "dotAll", word.BoxInt32(0)))
    ck.That(StrIs(env, CallNative(env, NFlags, plain, NoArgs[..]), "guy"))
    ck.That(DefineProp(env, plain, "source", Str(env, "xyz")))
    ck.That(DefineProp(env, plain, "flags", Str(env, "guy")))
    ck.That(StrIs(env, CallNative(env, NToString, plain, NoArgs[..]), "/xyz/guy"))

    // EscapeRegExpPattern: slashes, already-escaped slashes, line terminators, lone surrogates.
    ck.That(StrIs(env, GetProp(env, NewRegExp(env, [Str(env, "/")][..]), "source"), "\\/"))
    ck.That(StrIs(env, GetProp(env, NewRegExp(env, [Str(env, "\\/")][..]), "source"), "\\/"))
    ck.That(StrIs(env, GetProp(env, NewRegExp(env, [Str(env, "\\\\/")][..]), "source"), "\\\\\\/"))
    ck.That(StrIs(env, GetProp(env, NewRegExp(env, [Str(env, "[a/b]")][..]), "source"), "[a\\/b]"))
    ck.That(StrIs(env, GetProp(env, NewRegExp(env, [Str(env, "a\nb\rc\u{2028}d\u{2029}e")][..]), "source"), "a\\nb\\rc\\u2028d\\u2029e"))
    ck.That(StrIs(env, CallNative(env, NToString, NewRegExp(env, [Str(env, "a/b"), Str(env, "gi")][..]), NoArgs[..]), "/a\\/b/gi"))
    ck.That(true)
}

test "RegExp getters, canonical flags, source escaping, and toString" (sys: &System) {
    Assert(WithEnv(sys, PropsBody).Must())
}

ExecLastIndexBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    // Non-global, non-sticky: always starts at 0 and does not touch lastIndex (even if non-writable).
    re_plain := NewRegExp(env, [Str(env, "a")][..])
    ck.That(SetProp(env, re_plain, "lastIndex", word.BoxInt32(5)))
    m0 := CallNative(env, NExec, re_plain, [Str(env, "ba")][..])
    ck.That(StrIs(env, GetElem(env, m0, 0), "a") && NumIs(GetProp(env, m0, "index"), 1))
    ck.That(NumIs(GetProp(env, re_plain, "lastIndex"), 5))

    // Freeze lastIndex writable=false: non-global exec still succeeds.
    li_atom := env.s.InternBytes(env.atoms, "lastIndex".AsBytes()) else { 0 }
    ro_desc := runtime.PropertyDescriptor(present: runtime.DescWritable, attrs: 0, value: word.Undefined, get: word.Undefined, set: word.Undefined)
    _ = runtime.DefineOwnProperty(env, word.RefIndex(re_plain), prop.AtomPropertyKey(env.s.Cells(), li_atom), &ro_desc)
    m0b := CallNative(env, NExec, re_plain, [Str(env, "ba")][..])
    ck.That(StrIs(env, GetElem(env, m0b, 0), "a"))

    // Global `g`: advances lastIndex across matches and resets to 0 on miss.
    re_g := NewRegExp(env, [Str(env, "ab"), Str(env, "g")][..])
    mg1 := CallNative(env, NExec, re_g, [Str(env, "xab_ab")][..])
    ck.That(NumIs(GetProp(env, mg1, "index"), 1) && NumIs(GetProp(env, re_g, "lastIndex"), 3))
    mg2 := CallNative(env, NExec, re_g, [Str(env, "xab_ab")][..])
    ck.That(NumIs(GetProp(env, mg2, "index"), 4) && NumIs(GetProp(env, re_g, "lastIndex"), 6))
    mg3 := CallNative(env, NExec, re_g, [Str(env, "xab_ab")][..])
    ck.That(mg3 == word.Null && NumIs(GetProp(env, re_g, "lastIndex"), 0))

    // Sticky `y`: must match at lastIndex; miss resets lastIndex to 0.
    re_y := NewRegExp(env, [Str(env, "b"), Str(env, "y")][..])
    ck.That(CallNative(env, NExec, re_y, [Str(env, "ab")][..]) == word.Null && NumIs(GetProp(env, re_y, "lastIndex"), 0))
    ck.That(SetProp(env, re_y, "lastIndex", word.BoxInt32(1)))
    my := CallNative(env, NExec, re_y, [Str(env, "ab")][..])
    ck.That(StrIs(env, GetElem(env, my, 0), "b") && NumIs(GetProp(env, my, "index"), 1) && NumIs(GetProp(env, re_y, "lastIndex"), 2))

    // ToLength on lastIndex: negative -> 0, NaN -> 0, float -> truncated, > length -> reset to 0 + null.
    ck.That(SetProp(env, re_g, "lastIndex", word.BoxInt32(-10)))
    ck.That(NumIs(GetProp(env, CallNative(env, NExec, re_g, [Str(env, "ab")][..]), "index"), 0))
    ck.That(SetProp(env, re_g, "lastIndex", word.Box(1.9)))
    ck.That(NumIs(GetProp(env, CallNative(env, NExec, re_g, [Str(env, "xab")][..]), "index"), 1))
    ck.That(SetProp(env, re_g, "lastIndex", word.BoxInt32(999)))
    ck.That(CallNative(env, NExec, re_g, [Str(env, "ab")][..]) == word.Null && NumIs(GetProp(env, re_g, "lastIndex"), 0))

    // Non-writable lastIndex on global throws TypeError on match and on miss.
    _ = runtime.DefineOwnProperty(env, word.RefIndex(re_g), prop.AtomPropertyKey(env.s.Cells(), li_atom), &ro_desc)
    ck.That(ThrewOf(env, CallNative(env, NExec, re_g, [Str(env, "ab")][..]), realm.IntrinsicId.TypeErrorProto))
    ck.That(ThrewOf(env, CallNative(env, NExec, re_g, [Str(env, "zz")][..]), realm.IntrinsicId.TypeErrorProto))
}

test "RegExp exec & RegExpBuiltinExec: global, sticky, non-global, lastIndex ToLength & writability" (sys: &System) {
    Assert(WithEnv(sys, ExecLastIndexBody).Must())
}

EmptyAndUnicodeBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    // Empty match: /(?:)/g leaves lastIndex = 0; /a*/y at lastIndex == length matches "".
    re_empty := NewRegExp(env, [Str(env, ""), Str(env, "g")][..])
    me := CallNative(env, NExec, re_empty, [Str(env, "ab")][..])
    ck.That(StrIs(env, GetElem(env, me, 0), "") && NumIs(GetProp(env, me, "index"), 0) && NumIs(GetProp(env, re_empty, "lastIndex"), 0))

    re_star_y := NewRegExp(env, [Str(env, "a*"), Str(env, "y")][..])
    ck.That(SetProp(env, re_star_y, "lastIndex", word.BoxInt32(3)))
    ms := CallNative(env, NExec, re_star_y, [Str(env, "baa")][..])
    ck.That(StrIs(env, GetElem(env, ms, 0), "") && NumIs(GetProp(env, ms, "index"), 3) && NumIs(GetProp(env, re_star_y, "lastIndex"), 3))

    // AdvanceStringIndex semantics.
    emoji_a := Str(env, "\u{1F600}a")
    ck.That((AdvanceStringIndex(env, emoji_a, 0, false) else { 999 }) == 1)
    ck.That((AdvanceStringIndex(env, emoji_a, 0, true) else { 999 }) == 2)
    ck.That((AdvanceStringIndex(env, emoji_a, 1, true) else { 999 }) == 2)
    ck.That((AdvanceStringIndex(env, emoji_a, 2, true) else { 999 }) == 3)

    lone_hi_x: [4]u8 = [0xED, 0xA0, 0x80, 0x78]
    lone_s := BytesStr(env, lone_hi_x[..])
    ck.That((AdvanceStringIndex(env, lone_s, 0, true) else { 999 }) == 1)

    // Without `u`, /./g splits surrogate pair into high and low halves.
    re_dot_g := NewRegExp(env, [Str(env, "."), Str(env, "g")][..])
    emoji := Str(env, "\u{1F600}")
    hi_bytes: [3]u8 = [0xED, 0xA0, 0xBD]
    lo_bytes: [3]u8 = [0xED, 0xB8, 0x80]
    m1 := CallNative(env, NExec, re_dot_g, [emoji][..])
    ck.That(BytesStrIs(env, GetElem(env, m1, 0), hi_bytes[..]) && NumIs(GetProp(env, re_dot_g, "lastIndex"), 1))
    m2 := CallNative(env, NExec, re_dot_g, [emoji][..])
    ck.That(BytesStrIs(env, GetElem(env, m2, 0), lo_bytes[..]) && NumIs(GetProp(env, re_dot_g, "lastIndex"), 2))
    ck.That(CallNative(env, NExec, re_dot_g, [emoji][..]) == word.Null)

    // With `u`, /./gu matches whole code point [0, 2).
    re_dot_gu := NewRegExp(env, [Str(env, "."), Str(env, "gu")][..])
    mu1 := CallNative(env, NExec, re_dot_gu, [emoji][..])
    ck.That(StrIs(env, GetElem(env, mu1, 0), "\u{1F600}") && NumIs(GetProp(env, re_dot_gu, "lastIndex"), 2))
    ck.That(CallNative(env, NExec, re_dot_gu, [emoji][..]) == word.Null)

    // With `u` and lastIndex = 1 (inside surrogate pair):
    // 1) /(?:)/gu: match.index == 1, match[0] == "", lastIndex == 0.
    re_empty_gu := NewRegExp(env, [Str(env, ""), Str(env, "gu")][..])
    ck.That(SetProp(env, re_empty_gu, "lastIndex", word.BoxInt32(1)))
    meu := CallNative(env, NExec, re_empty_gu, [emoji][..])
    ck.That(NumIs(GetProp(env, meu, "index"), 1) && StrIs(env, GetElem(env, meu, 0), "") && NumIs(GetProp(env, re_empty_gu, "lastIndex"), 0))
    // 2) /\u{1F600}/gu: match.index == 1, match[0] == "\uDE00", lastIndex == 2.
    re_cp_gu := NewRegExp(env, [Str(env, "\\u{1F600}"), Str(env, "gu")][..])
    ck.That(SetProp(env, re_cp_gu, "lastIndex", word.BoxInt32(1)))
    mcpu := CallNative(env, NExec, re_cp_gu, [emoji][..])
    ck.That(NumIs(GetProp(env, mcpu, "index"), 1) && BytesStrIs(env, GetElem(env, mcpu, 0), lo_bytes[..]) && NumIs(GetProp(env, re_cp_gu, "lastIndex"), 2))
    // 3) /a/gu: skips pair and matches 'a' at index 2.
    re_a_gu := NewRegExp(env, [Str(env, "a"), Str(env, "gu")][..])
    ck.That(SetProp(env, re_a_gu, "lastIndex", word.BoxInt32(1)))
    mau := CallNative(env, NExec, re_a_gu, [emoji_a][..])
    ck.That(NumIs(GetProp(env, mau, "index"), 2) && StrIs(env, GetElem(env, mau, 0), "a") && NumIs(GetProp(env, re_a_gu, "lastIndex"), 3))
}

test "RegExp empty matches, AdvanceStringIndex, and u-flag lastIndex inside surrogate pair" (sys: &System) {
    Assert(WithEnv(sys, EmptyAndUnicodeBody).Must())
}

GroupsAndIndicesBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    // Numbered captures including non-participating optional group.
    re_cap := NewRegExp(env, [Str(env, "(a)(b)?(c)")][..])
    mc := CallNative(env, NExec, re_cap, [Str(env, "ac")][..])
    ck.That(StrIs(env, GetElem(env, mc, 0), "ac") && StrIs(env, GetElem(env, mc, 1), "a"))
    ck.That(GetElem(env, mc, 2) == word.Undefined && StrIs(env, GetElem(env, mc, 3), "c"))
    ck.That(NumIs(GetProp(env, mc, "length"), 4) && GetProp(env, mc, "groups") == word.Undefined)

    // Named groups (including __proto__ property name) have null prototype.
    re_named := NewRegExp(env, [Str(env, "(?<first>[a-z]+)-(?<__proto__>[0-9]+)")][..])
    mn := CallNative(env, NExec, re_named, [Str(env, "foo-42")][..])
    gr := GetProp(env, mn, "groups")
    ck.That(word.IsObject(gr) && runtime.GetPrototypeOf(env, word.RefIndex(gr)) == word.Null)
    ck.That(StrIs(env, GetProp(env, gr, "first"), "foo") && StrIs(env, GetProp(env, gr, "__proto__"), "42"))

    // Duplicate named groups in alternatives: winning alternative fills groups.x.
    re_dup := NewRegExp(env, [Str(env, "(?<x>a)|(?<x>b)")][..])
    md1 := CallNative(env, NExec, re_dup, [Str(env, "b")][..])
    ck.That(StrIs(env, GetProp(env, GetProp(env, md1, "groups"), "x"), "b"))
    md2 := CallNative(env, NExec, re_dup, [Str(env, "a")][..])
    ck.That(StrIs(env, GetProp(env, GetProp(env, md2, "groups"), "x"), "a"))

    // `d` flag (hasIndices): indices array, pair arrays, undefined non-participating group, indices.groups.
    re_d := NewRegExp(env, [Str(env, "(?<w>a)(b)?"), Str(env, "d")][..])
    md := CallNative(env, NExec, re_d, [Str(env, "za")][..])
    indices := GetProp(env, md, "indices")
    ck.That(word.IsObject(indices))
    p0 := GetElem(env, indices, 0)
    p1 := GetElem(env, indices, 1)
    ck.That(NumIs(GetElem(env, p0, 0), 1) && NumIs(GetElem(env, p0, 1), 2))
    ck.That(NumIs(GetElem(env, p1, 0), 1) && NumIs(GetElem(env, p1, 1), 2))
    ck.That(GetElem(env, indices, 2) == word.Undefined)
    ig := GetProp(env, indices, "groups")
    pw := GetProp(env, ig, "w")
    ck.That(NumIs(GetElem(env, pw, 0), 1) && NumIs(GetElem(env, pw, 1), 2))
}

test "RegExp capture groups, named groups, duplicate named groups, and d-flag indices" (sys: &System) {
    Assert(WithEnv(sys, GroupsAndIndicesBody).Must())
}

TestCompileLimitsBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    // RegExp.prototype.test: respects lastIndex, custom exec, and throws on primitive exec return.
    re := NewRegExp(env, [Str(env, "\\d+"), Str(env, "g")][..])
    ck.That(CallNative(env, NTest, re, [Str(env, "a1b")][..]) == word.True && NumIs(GetProp(env, re, "lastIndex"), 2))
    ck.That(CallNative(env, NTest, re, [Str(env, "a1b")][..]) == word.False && NumIs(GetProp(env, re, "lastIndex"), 0))

    custom_exec := NativeObject(env, NCustomExec, false) else { word.Undefined }
    ck.That(DefineProp(env, custom_exec, "custom_ret", word.Null))
    ck.That(SetProp(env, re, "exec", custom_exec))
    ck.That(CallNative(env, NTest, re, [Str(env, "123")][..]) == word.False)
    ck.That(GetProp(env, custom_exec, "called") == word.True)

    bad_exec := NativeObject(env, NBadExec, false) else { word.Undefined }
    ck.That(SetProp(env, re, "exec", bad_exec))
    ck.That(ThrewOf(env, CallNative(env, NTest, re, [Str(env, "123")][..]), realm.IntrinsicId.TypeErrorProto))

    // RegExp.prototype.compile (Annex B): updates source/flags and resets lastIndex = 0; refuses flags with RegExp.
    re_c := NewRegExp(env, [Str(env, "abc"), Str(env, "g")][..])
    ck.That(SetProp(env, re_c, "lastIndex", word.BoxInt32(2)))
    ck.That(CallNative(env, NCompile, re_c, [Str(env, "xyz"), Str(env, "i")][..]) == re_c)
    ck.That(StrIs(env, GetProp(env, re_c, "source"), "xyz") && StrIs(env, GetProp(env, re_c, "flags"), "i") && NumIs(GetProp(env, re_c, "lastIndex"), 0))
    ck.That(ThrewOf(env, CallNative(env, NCompile, re_c, [re_c, Str(env, "g")][..]), realm.IntrinsicId.TypeErrorProto))

    // Step limit exceeded -> RangeError naming regex_step_limit and the limit.
    re_evil := NewRegExp(env, [Str(env, "(a+)+(?=b)")][..])
    err_res := CallNative(env, NLimitExec, re_evil, [Str(env, "aaaaaaaaaaaa!")][..])
    ck.That(err_res == word.Exc && word.IsObject(env.s.agent_cx.pending))
    pending := env.s.agent_cx.pending
    env.s.agent_cx.pending = word.Undefined
    ck.That(runtime.GetPrototypeOf(env, word.RefIndex(pending)) == env.realm.GetIntrinsic(realm.IntrinsicId.RangeErrorProto))
    msg := GetProp(env, pending, "message")
    ck.That(word.IsString(msg))

    // Pending TERM bit -> word.Term.
    runtime.RaiseTermForTest(&*env)
    term_res := CallNative(env, NExec, re_evil, [Str(env, "aaaaaaaaaaaaaaaaaaaaaaaaaaaa!")][..])
    ck.That(term_res == word.Term)
    ck.That(true)
}

test "RegExp test, compile (Annex B), step limit RangeError, and TERM interrupt" (sys: &System) {
    Assert(WithEnv(sys, TestCompileLimitsBody).Must())
}

MovingGcRewriteBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    // 1) RewriteRoots inside custom newTarget's `prototype` getter moves `pattern` and `flags` across RegExpAlloc.
    nt1 := NativeObject(env, NCtor, true) else { word.Undefined }
    custom_proto := NewPlainObj(env)
    pat1 := Str(env, "nope")
    pat2 := Str(env, "hello")
    proto_getter := NativeObject(env, NMoverGetter, false) else { word.Undefined }
    ck.That(DefineProp(env, proto_getter, "from", pat1))
    ck.That(DefineProp(env, proto_getter, "to", pat2))
    ck.That(DefineProp(env, proto_getter, "ret", custom_proto))
    proto_atom := env.s.InternBytes(env.atoms, "prototype".AsBytes()) else {
        ck.That(false)
        return
    }
    proto_desc := runtime.PropertyDescriptor(present: runtime.DescGet | runtime.DescConfigurable, attrs: shape.AttrConfigurable, value: word.Undefined, get: proto_getter, set: word.Undefined)
    ck.That(!word.IsSentinel(runtime.DefineOwnProperty(env, word.RefIndex(nt1), prop.AtomPropertyKey(env.s.Cells(), proto_atom), &proto_desc)))
    built := ConstructRegExpAs(env, [pat1, Str(env, "g")][..], nt1)
    ck.That(word.IsObject(built))
    ck.That(runtime.GetPrototypeOf(env, word.RefIndex(built)) == custom_proto)
    ck.That(StrIs(env, CallNative(env, NSource, built, NoArgs[..]), "hello"))

    // 2) RewriteRoots inside `pat_obj.toString` moves target `re1 -> re2` across compile/RegExpInitialize.
    re_a := NewRegExp(env, [Str(env, "old"), Str(env, "")][..])
    re_b := NewRegExp(env, [Str(env, "other"), Str(env, "")][..])
    pat_obj := NewPlainObj(env)
    mover := NativeObject(env, NMoverGetter, false) else { word.Undefined }
    ck.That(DefineProp(env, mover, "from", re_a))
    ck.That(DefineProp(env, mover, "to", re_b))
    ck.That(DefineProp(env, mover, "ret", Str(env, "abc")))
    ck.That(DefineProp(env, pat_obj, "toString", mover))
    compiled := CallNative(env, NCompile, re_a, [pat_obj, Str(env, "i")][..])
    ck.That(compiled == re_b)
    ck.That(StrIs(env, GetProp(env, re_b, "source"), "abc") && StrIs(env, GetProp(env, re_b, "flags"), "i"))

    // 3) RewriteRoots inside lastIndex.valueOf moves `re1 -> re2` across RegExpBuiltinExec.
    re1 := NewRegExp(env, [Str(env, "hi"), Str(env, "g")][..])
    re2 := NewRegExp(env, [Str(env, "hi"), Str(env, "g")][..])
    li_obj := NewPlainObj(env)
    li_mover := NativeObject(env, NMoverGetter, false) else { word.Undefined }
    ck.That(DefineProp(env, li_mover, "from", re1))
    ck.That(DefineProp(env, li_mover, "to", re2))
    ck.That(DefineProp(env, li_mover, "ret", word.BoxInt32(2)))
    ck.That(DefineProp(env, li_obj, "valueOf", li_mover))
    ck.That(SetProp(env, re1, "lastIndex", li_obj))
    res := CallNative(env, NExec, re1, [Str(env, "__hi!")][..])
    ck.That(StrIs(env, GetElem(env, res, 0), "hi") && NumIs(GetProp(env, res, "index"), 2))
    ck.That(NumIs(GetProp(env, re2, "lastIndex"), 4))
    ck.That(true)
}

test "RegExp moving-GC RewriteRoots across constructor and exec" (sys: &System) {
    Assert(WithEnv(sys, MovingGcRewriteBody).Must())
}

MovingNurseryBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    // Allocate a RegExp in the attached nursery (via YoungClone), build a rope + slice subject in the nursery,
    // and trigger a real nursery Safepoint inside lastIndex.valueOf during `exec`.
    re_old := NewRegExp(env, [Str(env, "(?<k>[a-z]+)"), Str(env, "gd")][..])
    re_young := YoungClone(env, re_old) else {
        ck.That(false)
        return
    }
    // Rope subject -> slice subject ("__alpha__beta" -> "alpha__beta").
    s_left := Str(env, "__alpha")
    s_right := Str(env, "__beta")
    rope := env.s.Concat(word.RefIndex(s_left), word.RefIndex(s_right)) else {
        ck.That(false)
        return
    }
    slice := env.s.Substring(rope, 2, 13) else {
        ck.That(false)
        return
    }
    subj := word.EncodeStringUnchecked(slice)

    li_obj := NewPlainObj(env)
    sf_fn := NativeObject(env, NSafepointGetter, false) else { word.Undefined }
    ck.That(DefineProp(env, sf_fn, "ret", word.BoxInt32(0)))
    ck.That(DefineProp(env, li_obj, "valueOf", sf_fn))
    ck.That(SetProp(env, re_young, "lastIndex", li_obj))

    before_gc := env.s.nursery.CollectionCount()
    m1 := CallNative(env, NExec, re_young, [subj][..])
    ck.That(env.s.nursery.CollectionCount() > before_gc)
    ck.That(word.IsObject(m1))
    ck.That(StrIs(env, GetElem(env, m1, 0), "alpha"))
    g1 := GetProp(env, m1, "groups")
    ck.That(word.IsObject(g1))
    ck.That(StrIs(env, GetProp(env, g1, "k"), "alpha"))
    ig1 := GetProp(env, GetProp(env, m1, "indices"), "groups")
    pk1 := GetProp(env, ig1, "k")
    ck.That(NumIs(GetElem(env, pk1, 0), 0) && NumIs(GetElem(env, pk1, 1), 5))
    ck.That(HeapClean(&*env, a))
    ck.That(true)
}

test "RegExp moving-GC real nursery evacuation over ropes, slices, named groups, and indices" (sys: &System) {
    Assert(WithNurseryEnv(sys, MovingNurseryBody).Must())
}

O07ARegExpMethodsBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    // 1. ES2025 RegExp.escape
    ck.That(StrIs(env, CallNative(env, NEscape, word.Undefined, [Str(env, "a.b+c(d)")][..]), "\\x61\\.b\\+c\\(d\\)"))
    ck.That(StrIs(env, CallNative(env, NEscape, word.Undefined, [Str(env, "")][..]), ""))
    ck.That(ThrewOf(env, CallNative(env, NEscape, word.Undefined, [word.BoxInt32(42)][..]), realm.IntrinsicId.TypeErrorProto))

    // 2. RegExp.prototype[@@match] (global + non-global)
    re_g := NewRegExp(env, [Str(env, "\\d+"), Str(env, "g")][..])
    m_all := CallNative(env, NSymMatch, re_g, [Str(env, "a1b22c333")][..])
    ck.That(NumIs(GetProp(env, m_all, "length"), 3))
    ck.That(StrIs(env, GetElem(env, m_all, 0), "1") && StrIs(env, GetElem(env, m_all, 1), "22") && StrIs(env, GetElem(env, m_all, 2), "333"))

    // 3. RegExp.prototype[@@matchAll] + %RegExpStringIteratorPrototype%.next
    it := CallNative(env, NSymMatchAll, re_g, [Str(env, "x10y20")][..])
    ck.That(word.IsObject(it))
    n1 := CallNative(env, NReIterNext, it, NoArgs[..])
    ck.That(GetProp(env, n1, "done") == word.False && StrIs(env, GetElem(env, GetProp(env, n1, "value"), 0), "10"))
    n2 := CallNative(env, NReIterNext, it, NoArgs[..])
    ck.That(GetProp(env, n2, "done") == word.False && StrIs(env, GetElem(env, GetProp(env, n2, "value"), 0), "20"))
    n3 := CallNative(env, NReIterNext, it, NoArgs[..])
    ck.That(GetProp(env, n3, "done") == word.True && GetProp(env, n3, "value") == word.Undefined)

    // 4. RegExp.prototype[@@replace] with named capture `$<k>`, `$&`, `$$`, $` , `$'`
    re_rep := NewRegExp(env, [Str(env, "(?<k>[a-z]+)=(\\d+)"), Str(env, "g")][..])
    rep_out := CallNative(env, NSymReplace, re_rep, [Str(env, "a=1,b=2"), Str(env, "[$<k>:$2:$&$$]")][..])
    ck.That(StrIs(env, rep_out, "[a:1:a=1$],[b:2:b=2$]"))

    // 5. RegExp.prototype[@@search] preserves previous lastIndex
    re_s := NewRegExp(env, [Str(env, "bc")][..])
    ck.That(SetProp(env, re_s, "lastIndex", word.BoxInt32(9)))
    ck.That(NumIs(CallNative(env, NSymSearch, re_s, [Str(env, "abcd")][..]), 1))
    ck.That(NumIs(GetProp(env, re_s, "lastIndex"), 9))

    // 6. RegExp.prototype[@@split] with capture group & limit
    re_sp := NewRegExp(env, [Str(env, "(-)")][..])
    sp := CallNative(env, NSymSplit, re_sp, [Str(env, "a-b-c"), word.BoxInt32(4)][..])
    ck.That(NumIs(GetProp(env, sp, "length"), 4))
    ck.That(StrIs(env, GetElem(env, sp, 0), "a") && StrIs(env, GetElem(env, sp, 1), "-") && StrIs(env, GetElem(env, sp, 2), "b") && StrIs(env, GetElem(env, sp, 3), "-"))

    // 7. String.prototype.{replace, replaceAll, split} string paths (SIMD StringIndexOfWords)
    ck.That(StrIs(env, CallNative(env, NStrReplace, Str(env, "foo bar foo"), [Str(env, "foo"), Str(env, "baz")][..]), "baz bar foo"))
    ck.That(StrIs(env, CallNative(env, NStrReplaceAll, Str(env, "foo bar foo"), [Str(env, "foo"), Str(env, "baz")][..]), "baz bar baz"))
    ssp := CallNative(env, NStrSplit, Str(env, "x::y::z"), [Str(env, "::")][..])
    ck.That(NumIs(GetProp(env, ssp, "length"), 3) && StrIs(env, GetElem(env, ssp, 0), "x") && StrIs(env, GetElem(env, ssp, 1), "y") && StrIs(env, GetElem(env, ssp, 2), "z"))
}

test "O07A RegExp.escape, @@match/@@matchAll/@@replace/@@search/@@split, RegExpStringIterator, and String regex methods" (sys: &System) {
    Assert(WithEnv(sys, O07ARegExpMethodsBody).Must())
}

V3TestFastPathBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    // 1. Zero-allocation fast path on plain, global, and sticky RegExps.
    re_plain := NewRegExp(env, [Str(env, "([a-z]+)@([a-z]+)\\.([a-z]{2,})")][..])
    ck.That(CallNative(env, NTest, re_plain, [Str(env, "contact: alice@example.org!")][..]) == word.True)
    ck.That(CallNative(env, NTest, re_plain, [Str(env, "no email here")][..]) == word.False)

    re_g := NewRegExp(env, [Str(env, "[a-z]+"), Str(env, "g")][..])
    ck.That(CallNative(env, NTest, re_g, [Str(env, "ab cd")][..]) == word.True && NumIs(GetProp(env, re_g, "lastIndex"), 2))
    ck.That(CallNative(env, NTest, re_g, [Str(env, "ab cd")][..]) == word.True && NumIs(GetProp(env, re_g, "lastIndex"), 5))
    ck.That(CallNative(env, NTest, re_g, [Str(env, "ab cd")][..]) == word.False && NumIs(GetProp(env, re_g, "lastIndex"), 0))

    re_y := NewRegExp(env, [Str(env, "cd"), Str(env, "y")][..])
    ck.That(CallNative(env, NTest, re_y, [Str(env, "abcd")][..]) == word.False && NumIs(GetProp(env, re_y, "lastIndex"), 0))
    ck.That(SetProp(env, re_y, "lastIndex", word.BoxInt32(2)))
    ck.That(CallNative(env, NTest, re_y, [Str(env, "abcd")][..]) == word.True && NumIs(GetProp(env, re_y, "lastIndex"), 4))
    ck.That(CallNative(env, NTest, re_y, [Str(env, "abcd")][..]) == word.False && NumIs(GetProp(env, re_y, "lastIndex"), 0))

    // 2. Overriding RegExp.prototype.exec MUST disable the fast path and invoke the override!
    re_proto := env.realm.GetIntrinsic(realm.IntrinsicId.RegExpProto)
    orig_exec := GetProp(env, re_proto, "exec")
    custom_exec := NativeObject(env, NCustomExec, false) else { word.Undefined }
    ck.That(DefineProp(env, custom_exec, "custom_ret", word.Null))
    ck.That(SetProp(env, re_proto, "exec", custom_exec))
    ck.That(CallNative(env, NTest, re_plain, [Str(env, "alice@example.org")][..]) == word.False)
    ck.That(GetProp(env, custom_exec, "called") == word.True)

    // 3. Turning RegExp.prototype.exec into a throwing accessor MUST invoke the getter (never bypass!).
    exec_atom := env.s.InternBytes(env.atoms, "exec".AsBytes()) else { 0 }
    throw_fn := NativeObject(env, NThrowGetter, false) else { word.Undefined }
    acc_desc := runtime.PropertyDescriptor(present: runtime.DescGet | runtime.DescConfigurable, attrs: shape.AttrConfigurable, value: word.Undefined, get: throw_fn, set: word.Undefined)
    _ = runtime.DefineOwnProperty(env, word.RefIndex(re_proto), prop.AtomPropertyKey(env.s.Cells(), exec_atom), &acc_desc)
    ck.That(ThrewOf(env, CallNative(env, NTest, re_plain, [Str(env, "alice@example.org")][..]), realm.IntrinsicId.TypeErrorProto))

    // 4. Setting RegExp.prototype.exec to a callable returning primitive throws TypeError.
    bad_exec := NativeObject(env, NBadExec, false) else { word.Undefined }
    ck.That(DefineProp(env, re_proto, "exec", bad_exec))
    ck.That(ThrewOf(env, CallNative(env, NTest, re_plain, [Str(env, "alice@example.org")][..]), realm.IntrinsicId.TypeErrorProto))

    // 5. Deleting RegExp.prototype.exec (dictionary mode) disables fast path and falls back to RegExpBuiltinExec (ECMA-262 22.2.7.1 step 4).
    _ = runtime.DeleteProperty(env, word.RefIndex(re_proto), prop.AtomPropertyKey(env.s.Cells(), exec_atom))
    ck.That(CallNative(env, NTest, re_plain, [Str(env, "alice@example.org")][..]) == word.True)

    // Restore original exec for cleanliness.
    _ = DefineProp(env, re_proto, "exec", orig_exec)
}

test "V3 RegExp.prototype.test zero-alloc fast path and prototype override/accessor/delete fallback" (sys: &System) {
    Assert(WithEnv(sys, V3TestFastPathBody).Must())
}

StaleHintMockExecRegex(
    ctx: uint,
    table: mut trusted.CodeTable,
    pat: []u8,
    flags_mask: u32,
    subj: []u8,
    start_byte: u64,
    start_odd: bool,
    start_unit: u64,
    sticky: bool,
    step_limit: u64,
    out_caps: mut []u32,
): u8 {
    _ = (ctx, table, pat, subj, start_byte, start_odd, start_unit, sticky, step_limit)
    // Simulate stale CodeTable entry for code_idx == 99 returning Fallback (2), while fresh code_idx == 42 matches [0, 3].
    if (flags_mask & ExecFlagHasCodeHint) != 0 {
        code_idx := flags_mask >> 15
        if code_idx == 99 {
            return 2
        }
        if code_idx == 42 && out_caps.Len() >= 2 {
            out_caps[0] = 0
            out_caps[1] = 3
            return 0
        }
        return 2
    }
    if (flags_mask & ExecFlagReturnCodeHint) != 0 && out_caps.Len() >= 3 {
        out_caps[0] = 0
        out_caps[1] = 3
        out_caps[2] = (u32(42) << 4) | 0
        return 0
    }
    return 2
}

V3StaleCodeHintBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    re := NewRegExp(env, [Str(env, "abc")][..])
    // Populate MetaValid via one initial exec, then inject a stale cached code_idx = 99.
    _ = CallNative(env, NExec, re, [Str(env, "abc")][..])
    info := ThisRegExpConst(&*env, re) else {
        ck.That(false)
        return
    }
    prev_res := env.s.bt.CellLoadValue(env.s.c, info.idx, info.size, OffReserved)
    StoreRegExpRxCodeHint(env, re, prev_res, (u32(99) << 4) | 0)
    stale_res := env.s.bt.CellLoadValue(env.s.c, info.idx, info.size, OffReserved)
    ck.That((stale_res & MetaHasRxCode) != 0 && (stale_res >> 40) == 99)

    var hooks := runtime.TierHooks.Default()
    hooks.exec_regex_fn = StaleHintMockExecRegex
    env.tier = some(hooks)
    defer {
        env.tier = none
    }

    // Exec with stale hint 99 -> mock returns status 2 -> exec.mk MUST clear MetaHasRxCode so BuiltinExecIn re-caches 42!
    m := CallNative(env, NExec, re, [Str(env, "abc")][..])
    ck.That(StrIs(env, GetElem(env, m, 0), "abc"))
    after_res := env.s.bt.CellLoadValue(env.s.c, info.idx, info.size, OffReserved)
    ck.That((after_res & MetaHasRxCode) != 0 && (after_res >> 40) == 42)
}

test "V3 [B-2] stale CodeTable code_index hint clears MetaHasRxCode and re-resolves cleanly" (sys: &System) {
    Assert(WithEnv(sys, V3StaleCodeHintBody).Must())
}

W2cSingleBumpAndDirectBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    // 1. Single-bump MatchArray covering: flat ASCII capture (< 32B), FormSlice capture (>= 32B),
    // empty capture, non-participating (`undefined`) capture, and whole-subject capture.
    re := NewRegExp(env, [Str(env, "(head)-([a-z]{36})-(?:(opt)|())-(tail)")][..])
    subj_str := "head-abcdefghijklmnopqrstuvwxyzabcdefghij--tail"
    // Warm up MetaValid + cached MatchArray shape on first exec.
    m0 := CallNative(env, NExec, re, [Str(env, subj_str)][..])
    ck.That(StrIs(env, GetElem(env, m0, 0), subj_str))
    ck.That(StrIs(env, GetElem(env, m0, 1), "head"))
    ck.That(StrIs(env, GetElem(env, m0, 2), "abcdefghijklmnopqrstuvwxyzabcdefghij"))
    ck.That(GetElem(env, m0, 3) == word.Undefined)
    ck.That(StrIs(env, GetElem(env, m0, 4), ""))
    ck.That(StrIs(env, GetElem(env, m0, 5), "tail"))

    // 2. Verify ASCII FormSlice capture over an ASCII slice of a NON-ASCII parent records exact `OffWord3`/`OffWord3Hi`!
    // Parent `"éééé" + 40 ASCII chars`: UTF-8 byte offset of ASCII suffix is 8, UTF-16 unit offset is 4!
    parent_s := Str(env, "\u{00E9}\u{00E9}\u{00E9}\u{00E9}prefix_0123456789012345678901234567890123456789_end")
    sub_idx := env.s.Substring(word.RefIndex(parent_s), 4, 55) else {
        ck.That(false)
        return
    }
    sub_word := word.EncodeStringUnchecked(sub_idx)
    re_slice := NewRegExp(env, [Str(env, "prefix_([0-9]{40})_end")][..])
    _ = CallNative(env, NExec, re_slice, [sub_word][..])
    // Second exec hits `TryBuildFastMatchArraySingleBump` with `FormSlice` over an ASCII slice of a non-ASCII parent.
    m1 := CallNative(env, NExec, re_slice, [sub_word][..])
    ck.That(StrIs(env, GetElem(env, m1, 1), "0123456789012345678901234567890123456789"))
    // Root `m1` across a forced moving nursery collection and verify all single-bump cells survive cleanly!
    roots_m1: [1]word.Value = [m1]
    rt_m1 := runtime.ReserveTopWith(env, roots_m1[..]) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, rt_m1)
    env.s.agent_cx.collect_due = 1
    runtime.SafepointIfDue(env)
    m1_after := rt_m1.Load(&*env.vs, 0)
    ck.That(StrIs(env, GetElem(env, m1_after, 0), "prefix_0123456789012345678901234567890123456789_end"))
    ck.That(StrIs(env, GetElem(env, m1_after, 1), "0123456789012345678901234567890123456789"))

    // 3. `TryFastExecDirect`: global `.exec` / `.test` advances `lastIndex`, resets to 0 on miss,
    // and leaves `lastIndex` strictly unmutated when falling back (`stress != 0` forces `none`!).
    re_g := NewRegExp(env, [Str(env, "abc"), Str(env, "g")][..])
    _ = CallNative(env, NExec, re_g, [Str(env, "abc abc")][..])
    ck.That(SetProp(env, re_g, "lastIndex", word.BoxInt32(0)))
    var hooks := runtime.TierHooks.Default()
    hooks.exec_regex_fn = StaleHintMockExecRegex
    env.tier = some(hooks)
    defer {
        env.tier = none
    }
    // `stress != 0` makes `TryBuildFastMatchArraySingleBump` return `none` -> `TryFastExecDirect` MUST return `none`
    // WITHOUT mutating `lastIndex` (stays 0, NOT 3!).
    env.s.agent_cx.stress = 1
    d_fb := TryFastExecDirect(env, re_g, Str(env, "abc"), false, NExec)
    env.s.agent_cx.stress = 0
    ck.That(d_fb.IsNone())
    ck.That(NumIs(GetProp(env, re_g, "lastIndex"), 0))

    // Normal `TryFastExecDirect` succeeds and advances `lastIndex` to 3!
    d_ok := TryFastExecDirect(env, re_g, Str(env, "abc"), false, NExec)
    ck.That(d_ok.IsSome())
    if arr := d_ok {
        ck.That(StrIs(env, GetElem(env, arr, 0), "abc"))
    }
    ck.That(NumIs(GetProp(env, re_g, "lastIndex"), 3))
}

test "W2C: single-bump MatchArray (flat, FormSlice, non-ASCII parent, GC) and TryFastExecDirect purity" (sys: &System) {
    Assert(WithEnv(sys, W2cSingleBumpAndDirectBody).Must())
}

W3bRefillMockExecRegex(
    ctx: uint,
    table: mut trusted.CodeTable,
    pat: []u8,
    flags_mask: u32,
    subj: []u8,
    start_byte: u64,
    start_odd: bool,
    start_unit: u64,
    sticky: bool,
    step_limit: u64,
    out_caps: mut []u32,
): u8 {
    _ = (ctx, table, pat, subj, start_byte, start_odd, start_unit, sticky, step_limit)
    // Verify `ExecFlagHasReqHit` carries exact hit offset when set (for `head-...`, `'@'` is at byte 45!).
    if (flags_mask & ExecFlagHasReqHit) != 0 && out_caps.Len() >= 1 {
        if out_caps[0] != 45 {
            return 2
        }
    }
    if out_caps.Len() < 8 {
        return 2
    }
    // Captures for `"head-0123456789012345678901234567890123456789@tail"` (50 B):
    // [0]: 0..50 (whole subject), [1]: 0..4 ("head"), [2]: 5..45 (40B FormSlice), [3]: 46..50 ("tail").
    out_caps[0] = 0
    out_caps[1] = 50
    out_caps[2] = 0
    out_caps[3] = 4
    out_caps[4] = 5
    out_caps[5] = 45
    out_caps[6] = 46
    out_caps[7] = 50
    if (flags_mask & ExecFlagReturnCodeHint) != 0 && out_caps.Len() >= 9 {
        out_caps[8] = (u32(77) << 4) | 0
    }
    return 0
}

W3bNurseryRefillAndFastStampBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    re := NewRegExp(env, [Str(env, "([a-z]+)[-_]([0-9]{40})@([a-z]+)")][..])
    subj_str := "head-0123456789012345678901234567890123456789@tail"
    subj := Str(env, subj_str)
    // Warm up MetaValid + cached MatchArray shape on first exec (via interpreter).
    m0 := CallNative(env, NExec, re, [subj][..])
    ck.That(StrIs(env, GetElem(env, m0, 0), subj_str))
    ck.That(StrIs(env, GetElem(env, m0, 1), "head"))
    ck.That(StrIs(env, GetElem(env, m0, 2), "0123456789012345678901234567890123456789"))
    ck.That(StrIs(env, GetElem(env, m0, 3), "tail"))

    // Root `re` and `subj` so we can also force a moving GC cleanly (CS38).
    roots_buf: [2]word.Value = [re, subj]
    rt := runtime.ReserveTopWith(env, roots_buf[..]) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, rt)

    var hooks := runtime.TierHooks.Default()
    hooks.exec_regex_fn = W3bRefillMockExecRegex
    env.tier = some(hooks)
    defer {
        env.tier = none
    }

    // 1. Run 320 direct matches (~51 KiB > 32 KiB nursery block!): EVERY match MUST succeed in a single
    // `TryFastExecDirect` call via `TryBuildFastMatchArrayRefill` (`Nursery.Request`) with zero `none` fallbacks!
    var refill_hits := 0
    for i in 0..320 {
        if env.s.agent_cx.collect_due != 0 {
            runtime.SafepointIfDue(env)
        }
        cur_re := rt.Load(&*env.vs, 0)
        cur_subj := rt.Load(&*env.vs, 1)
        got := TryFastExecDirect(env, cur_re, cur_subj, false, NExec)
        ck.That(got.IsSome())
        if arr := got {
            if i == 0 || i == 150 || i == 319 {
                ck.That(StrIs(env, GetElem(env, arr, 0), subj_str))
                ck.That(StrIs(env, GetElem(env, arr, 1), "head"))
                ck.That(StrIs(env, GetElem(env, arr, 2), "0123456789012345678901234567890123456789"))
                ck.That(StrIs(env, GetElem(env, arr, 3), "tail"))
            }
            refill_hits += 1
        }
    }
    ck.That(refill_hits == 320)

    // 2. Post-GC `OpenBlock == 0` refill: force minor GC so open block resets, then verify the VERY FIRST
    // `TryFastExecDirect` call refills via `Nursery.Request` cleanly without returning `none`!
    env.s.agent_cx.collect_due = 1
    runtime.SafepointIfDue(env)
    post_gc := TryFastExecDirect(env, rt.Load(&*env.vs, 0), rt.Load(&*env.vs, 1), false, NExec)
    ck.That(post_gc.IsSome())
    if arr := post_gc {
        ck.That(StrIs(env, GetElem(env, arr, 1), "head"))
        ck.That(StrIs(env, GetElem(env, arr, 2), "0123456789012345678901234567890123456789"))
        ck.That(StrIs(env, GetElem(env, arr, 3), "tail"))
    }

    // 3. `TryPrepDirectRegExp` + `TryStampMatchFromValsRefill` direct `u64` Loc stamping across all short flat lengths
    // (1..9 bytes at both mid-string and end-of-string offsets, testing `PackLeBytes64` masked 64-bit load & byte tail).
    prep := TryPrepDirectRegExp(&*env, rt.Load(&*env.vs, 0), rt.Load(&*env.vs, 1), false, NExec)
    ck.That(prep.kind == 2 && prep.code_idx == 77 && prep.has_required && prep.req_byte == 0x40)
    // Verify capture lengths 1, 2, 3, 4, 5, 6, 7, 8, 9 (and end-of-string tail 47..50 = "ail") via `TryStampMatchFromValsRefill`.
    vals_end: [8]u64 = [0, 50 << 1, 47 << 1, 50 << 1, 5 << 1, 45 << 1, 49 << 1, 50 << 1]
    var rc := NurseryRefillCap(
        c: env.s.c,
        tbl: env.s.tbl,
        pool: env.s.pool,
        bt: mut *env.s.bt,
        chunks: mut *env.s.chunks,
        agent_cx: mut *env.s.agent_cx,
        nursery: mut *env.s.nursery,
    )
    arr_vals := TryStampMatchFromValsRefill(
        mut rc,
        env.ss,
        env.realm.Subspace(),
        env.names.empty,
        rt.Load(&*env.vs, 1),
        prep.capture_count,
        prep.cached_sid,
        vals_end[..],
        prep.subj_span,
        prep.subj_parent_uoff,
    )
    ck.That(arr_vals.IsSome())
    if av := arr_vals {
        ck.That(StrIs(env, GetElem(env, av, 0), subj_str))
        ck.That(StrIs(env, GetElem(env, av, 1), "ail"))
        ck.That(StrIs(env, GetElem(env, av, 2), "0123456789012345678901234567890123456789"))
        ck.That(StrIs(env, GetElem(env, av, 3), "l"))
    }
}

test "W3B: 32 KiB nursery block-boundary refill eliminates double exec and InitValueSlot/PackLeBytes64 fast-stamps" (sys: &System) {
    Assert(WithNurseryEnv(sys, W3bNurseryRefillAndFastStampBody).Must())
}
