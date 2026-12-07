import builtins.array
import oct_heap.halo
import oct_heap.word
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_object.value
import runtime

/// Verifies agent-persistent `JsonParseCache`, `JsonStringifyCache`, `Object.prototype.toJSON` invalidation,
/// gap vs compact cache isolation, EMA pre-sizing, and `AllocFastObj16`/`AllocFastObj64` open-nursery writes.
PersistentCacheBody(env: mut runtime.Env, ck: mut string.Checks) {
    // 1. Warm parse + stringify across repeated calls with identical 6-field schema (AllocFastObj16).
    sample := "[{\"id\":1,\"tag\":\"alpha\",\"ok\":true,\"n\":42,\"nil\":null,\"s8\":\"12345678\"},{\"id\":2,\"tag\":\"beta\",\"ok\":false,\"n\":-7,\"nil\":null,\"s8\":\"abcdefgh\"}]"
    v1 := CallJ(env, "parse", [T(env, sample)][..])
    ck.That(array.IsArray(env, v1) && env.jobs.json_parse_cache.initialized)
    ck.That(env.jobs.json_parse_cache.key_bytes.Len() > 0 && env.jobs.json_parse_cache.tpl_bytes.Len() > 0)
    key_bytes_after_1 := env.jobs.json_parse_cache.key_bytes.Len()
    tpl_bytes_after_1 := env.jobs.json_parse_cache.tpl_bytes.Len()

    // Second call with identical schema hits persistent key_cache & ShapeTemplate without re-growing pools.
    v2 := CallJ(env, "parse", [T(env, sample)][..])
    ck.That(env.jobs.json_parse_cache.key_bytes.Len() == key_bytes_after_1)
    ck.That(env.jobs.json_parse_cache.tpl_bytes.Len() == tpl_bytes_after_1)

    // Stringify call 1 populates persistent compact CleanShapeMeta + EMA output length.
    s1 := CallJ(env, "stringify", [v1][..])
    ck.That(IsText(env, s1, sample.AsBytes()))
    ck.That(env.jobs.json_stringify_cache.initialized && env.jobs.json_stringify_cache.clean_bytes.Len() > 0)
    ck.That(env.jobs.json_stringify_cache.ema_out_len > 0)
    clean_bytes_after_1 := env.jobs.json_stringify_cache.clean_bytes.Len()

    // Stringify call 2 reuses the cached compact shape with zero new clean_bytes appended.
    s2 := CallJ(env, "stringify", [v2][..])
    ck.That(IsText(env, s2, sample.AsBytes()))
    ck.That(env.jobs.json_stringify_cache.clean_bytes.Len() == clean_bytes_after_1)

    // Pretty-printed stringify (has_gap = true) must not corrupt the persistent compact cache.
    pretty := CallJ(env, "stringify", [v2, word.Undefined, word.BoxInt32(2)][..])
    ck.That(word.IsString(pretty) && env.jobs.json_stringify_cache.clean_bytes.Len() == clean_bytes_after_1)
    s3 := CallJ(env, "stringify", [v2][..])
    ck.That(IsText(env, s3, sample.AsBytes()))

    // 2. Test AllocFastObj64 (>16 properties) direct open-nursery writer + round-trip.
    obj20 := "{\"p0\":0,\"p1\":1,\"p2\":2,\"p3\":3,\"p4\":4,\"p5\":5,\"p6\":6,\"p7\":7,\"p8\":8,\"p9\":9,\"p10\":10,\"p11\":11,\"p12\":12,\"p13\":13,\"p14\":14,\"p15\":15,\"p16\":16,\"p17\":17,\"p18\":\"eighteen\",\"p19\":true}"
    o20 := CallJ(env, "parse", [T(env, obj20)][..])
    ck.That(IsText(env, CallJ(env, "stringify", [o20][..]), obj20.AsBytes()))

    // 3. Object-level Ensure headroom transition: long string (>16B) + double + nested object + trailing fields.
    mixed := "{\"long\":\"abcdefghijklmnopqrstuvwxyz0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ\",\"dbl\":1.25,\"sub\":{\"k\":9},\"i\":7,\"s\":\"ok\",\"f\":false}"
    om := CallJ(env, "parse", [T(env, mixed)][..])
    ck.That(IsText(env, CallJ(env, "stringify", [om][..]), mixed.AsBytes()))
    // Run a second time so `om` hits cached CleanShapeMeta (`FastSerializeCleanCompactInline`).
    ck.That(IsText(env, CallJ(env, "stringify", [om][..]), mixed.AsBytes()))

    // 4. CRITICAL SOUNDNESS: mutating Object.prototype.toJSON MUST invalidate ordinary cached shapes immediately,
    // while null-prototype objects remain unaffected!
    plain := CallJ(env, "parse", [T(env, "{\"a\":1,\"b\":\"ok\"}")][..])
    ck.That(IsText(env, CallJ(env, "stringify", [plain][..]), "{\"a\":1,\"b\":\"ok\"}".AsBytes()))

    null_obj := NullProtoObject(env)
    k_atom := array.Atom(env, "k") else {
        ck.That(false)
        return
    }
    _ = runtime.GenericDefineNamed(env, null_obj, k_atom, word.BoxInt32(7))
    ck.That(IsText(env, CallJ(env, "stringify", [null_obj][..]), "{\"k\":7}".AsBytes()))

    // Install Object.prototype.toJSON = CbToJson (returns "X").
    to_json_atom := array.Atom(env, "toJSON") else {
        ck.That(false)
        return
    }
    obj_proto := env.realm.GetIntrinsic(realm.IntrinsicId.ObjectProto)
    _ = runtime.GenericDefineNamed(env, obj_proto, to_json_atom, Callback(env, 3))
    // Must NOT hit stale CleanShapeMeta for ordinary `plain` — must invoke Object.prototype.toJSON -> "\"X\""!
    ck.That(IsText(env, CallJ(env, "stringify", [plain][..]), "\"X\"".AsBytes()))
    // Null-prototype object has no Object.prototype in its chain -> still serializes as `{"k":7}`!
    ck.That(IsText(env, CallJ(env, "stringify", [null_obj][..]), "{\"k\":7}".AsBytes()))
}

test "W2D JSON persistent caches, prototype.toJSON invalidation, and AllocFastObj16/64" (sys: &System) {
    Assert(try WithEnv(sys, PersistentCacheBody))
}

/// Verifies 64-bit SWAR `QuoteStringFast` across every length 0..8 and boundary byte, plus `NewFlatTrustedAscii` 0..48.
SwarAndAsciiBody(env: mut runtime.Env, ck: mut string.Checks) {
    // 1. Direct open-nursery `NewFlatTrustedAscii` across lengths 0..48 (covers <=8, 9..40, and >40).
    var src: [48]u8 = [0; 48]
    for i in 0..48 {
        src[i] = 0x41 + Trunc[u8](Cast[u64](i % 26))
    }
    for n in 0..49 {
        s := env.s.NewFlatTrustedAscii(src[0..n]) else {
            ck.That(false)
            return
        }
        sv := word.EncodeStringUnchecked(s)
        ck.That(IsText(env, sv, src[0..n]))
        ck.That(env.s.Cells().ByteLen(s) == Trunc[u32](Cast[u64](n)))
        ck.That(env.s.Cells().Units(s) == Trunc[u32](Cast[u64](n)))
        ck.That((env.s.Cells().Flags(s) & (string.FlagAscii | string.FlagUtf8)) == (string.FlagAscii | string.FlagUtf8))
        // Round-trip through QuoteStringFast + JSON.parse.
        q := CallJ(env, "stringify", [sv][..])
        back := CallJ(env, "parse", [q][..])
        ck.That(IsText(env, back, src[0..n]))
    }

    // 2. Exhaustive 64-bit SWAR boundary test for lengths 1..8 at every byte position 0..len-1.
    // Includes clean boundaries (0x20, 0x21, 0x23, 0x5B, 0x5D, 0x7F) and dirty boundaries (0x00, 0x01, 0x08, 0x09,
    // 0x0A, 0x0C, 0x0D, 0x1F, 0x22, 0x5C).
    probes: [16]u8 = [0x00, 0x01, 0x08, 0x09, 0x0A, 0x0C, 0x0D, 0x1F, 0x20, 0x21, 0x22, 0x23, 0x5B, 0x5C, 0x5D, 0x7F]
    for len in 1..9 {
        for pos in 0..len {
            for b in probes {
                var buf: [8]u8 = [0x61; 8]
                buf[pos] = b
                s := env.s.NewFlatTrustedAscii(buf[0..len]) else {
                    ck.That(false)
                    return
                }
                sv := word.EncodeStringUnchecked(s)
                q := CallJ(env, "stringify", [sv][..])
                ck.That(word.IsString(q))
                // Must round-trip back to the exact original bytes through JSON.parse!
                back := CallJ(env, "parse", [q][..])
                ck.That(IsText(env, back, buf[0..len]))
                // Clean bytes (0x20, 0x21, 0x23, 0x5B, 0x5D, 0x7F) must not expand beyond `len + 2`.
                qlen := env.s.Cells().ByteLen(word.RefIndex(q))
                is_dirty := b < 0x20 || b == 0x22 || b == 0x5C
                if is_dirty {
                    ck.That(qlen > Trunc[u32](Cast[u64](len + 2)))
                } else {
                    ck.That(qlen == Trunc[u32](Cast[u64](len + 2)))
                }
            }
        }
    }

    // 3. Empty string through QuoteStringFast (blen == 0 fast path).
    empty_s := env.s.NewFlatTrustedAscii(src[0..0]) else {
        ck.That(false)
        return
    }
    ck.That(IsText(env, CallJ(env, "stringify", [word.EncodeStringUnchecked(empty_s)][..]), "\"\"".AsBytes()))
    _ = value.NumberValue(word.BoxInt32(0))
}

test "W2D SWAR QuoteStringFast exhaustive boundaries and NewFlatTrustedAscii nursery writer" (sys: &System) {
    Assert(try WithEnv(sys, SwarAndAsciiBody))
}

/// Callback returning `"HIJACKED"` for `Object.prototype.toJSON` mutation regression tests (`B1`).
CbToJsonHijacked(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    return array.AtomString(env, "HIJACKED")
}

/// Static native table for B1 regression tests (preserves `Natives[0..4]` indices for `CallJ`/`Method`).
const B1Natives: []runtime.NativeFn = [
    JsonIsRawJson,
    JsonParse,
    JsonRawJson,
    JsonStringify,
    CbGetterMutateProto,
    CbToJsonHijacked,
]

/// Getter callback that installs `Object.prototype.toJSON = CbToJsonHijacked` and returns `1` (`B1`).
CbGetterMutateProto(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    to_json_atom := array.Atom(env, "toJSON") else {
        return word.Exc
    }
    obj_proto := env.realm.GetIntrinsic(realm.IntrinsicId.ObjectProto)
    hijack_fn := FnObj(env, 5, false) else {
        return word.Exc
    }
    _ = runtime.GenericDefineNamed(env, obj_proto, to_json_atom, hijack_fn)
    return word.BoxInt32(1)
}

/// Installs extra B1 test callbacks (`CbGetterMutateProto`, `CbToJsonHijacked`) onto `env.natives`.
InstallB1Callbacks(env: mut runtime.Env): (getter: word.Value, ok: bool) {
    nt := runtime.RegisterNatives(mut *env.code, B1Natives) else {
        return (getter: word.Undefined, ok: false)
    }
    env.natives = nt
    getter := FnObj(env, 4, false) else {
        return (getter: word.Undefined, ok: false)
    }
    return (getter: getter, ok: true)
}

/// B1 regression: slow-path object getter mutating `Object.prototype.toJSON` must invalidate `s.protos`
/// before `TryFastSubtree` serializes a null-proto wrapper containing an already-cached ordinary shape.
B1ObjectGetterBody(env: mut runtime.Env, ck: mut string.Checks) {
    inst := InstallB1Callbacks(env)
    if !inst.ok {
        ck.That(false)
        return
    }
    // 1. Warm `JsonStringifyCache` with the ordinary shape `{x: 42}`.
    inner := CallJ(env, "parse", [T(env, "{\"x\":42}")][..])
    ck.That(IsText(env, CallJ(env, "stringify", [inner][..]), "{\"x\":42}".AsBytes()))

    // 2. Build null-proto wrapper `b = Object.create(null); b.inner = inner`.
    b_obj := NullProtoObject(env)
    inner_atom := array.Atom(env, "inner") else {
        ck.That(false)
        return
    }
    _ = runtime.GenericDefineNamed(env, b_obj, inner_atom, inner)

    // 3. Build outer object `{ get a { Object.prototype.toJSON = => "HIJACKED"; return 1; }, b: b_obj }`.
    outer := CallJ(env, "parse", [T(env, "{}")][..])
    a_atom := array.Atom(env, "a") else {
        ck.That(false)
        return
    }
    b_atom := array.Atom(env, "b") else {
        ck.That(false)
        return
    }
    acc := runtime.AccessorDescriptor(inst.getter, word.Undefined, shape.AttrEnumerable | shape.AttrConfigurable)
    _ = runtime.DefineOwnProperty(env, word.RefIndex(outer), prop.AtomPropertyKey(env.s.Cells(), a_atom), &acc)
    _ = runtime.GenericDefineNamed(env, outer, b_atom, b_obj)

    // 4. `a`'s getter mutates `Object.prototype.toJSON`; `b` (null-proto) must still serialize `b.inner` via `toJSON`!
    got := CallJ(env, "stringify", [outer][..])
    ck.That(IsText(env, got, "{\"a\":1,\"b\":{\"inner\":\"HIJACKED\"}}".AsBytes()))
}

test "W2D B1: object getter mutating Object.prototype.toJSON invalidates cached shape inside null-proto wrapper" (sys: &System) {
    Assert(try WithEnv(sys, B1ObjectGetterBody))
}

/// B1 regression: slow-path array index-0 getter mutating `Object.prototype.toJSON` must invalidate `s.protos`
/// before `FastHasNoToJson` / `TryFastSubtree` serializes a cached ordinary shape at index 1.
B1ArrayGetterBody(env: mut runtime.Env, ck: mut string.Checks) {
    inst := InstallB1Callbacks(env)
    if !inst.ok {
        ck.That(false)
        return
    }
    // 1. Warm `JsonStringifyCache` with the ordinary shape `{x: 42}`.
    elem1 := CallJ(env, "parse", [T(env, "{\"x\":42}")][..])
    ck.That(IsText(env, CallJ(env, "stringify", [elem1][..]), "{\"x\":42}".AsBytes()))

    // 2. Build array `[<getter at 0 mutating Object.prototype.toJSON>, elem1]`.
    arr := array.NewArray(env, 0)
    _ = array.StoreElement(env, word.RefIndex(arr), 1, elem1)
    acc := runtime.AccessorDescriptor(inst.getter, word.Undefined, shape.AttrEnumerable | shape.AttrConfigurable)
    _ = runtime.DefineOwnProperty(env, word.RefIndex(arr), prop.PropertyKey.Index(i: 0), &acc)

    // 3. Index 0 getter mutates `Object.prototype.toJSON`; index 1 must serialize via `toJSON` -> `[1,"HIJACKED"]`!
    got := CallJ(env, "stringify", [arr][..])
    ck.That(IsText(env, got, "[1,\"HIJACKED\"]".AsBytes()))
}

test "W2D B1: array index-0 getter mutating Object.prototype.toJSON invalidates cached shape at index 1" (sys: &System) {
    Assert(try WithEnv(sys, B1ArrayGetterBody))
}

/// B2 regression: `JsonParseCache.Prepare` and `JsonStringifyCache.Prepare` must clear cached shapes and refuse
/// reuse throughout `PubPhaseSweeping` (and on `PublicShapeEpochUncacheable`), then resume cleanly after sweep ends.
B2CacheSweepBody(env: mut runtime.Env, ck: mut string.Checks) {
    sample := "{\"k1\":1,\"k2\":\"v\"}"
    v1 := CallJ(env, "parse", [T(env, sample)][..])
    ck.That(IsText(env, CallJ(env, "stringify", [v1][..]), sample.AsBytes()))
    ck.That(env.jobs.json_parse_cache.tpl_bytes.Len() > 0 && env.jobs.json_stringify_cache.clean_bytes.Len() > 0)

    rid := env.realm.Id()
    sub := env.realm.Subspace()
    op := env.jobs.json_stringify_cache.obj_proto_obj
    sweep_epoch := (u32(1) << 3) | halo.PubPhaseSweeping

    // Entering `PubPhaseSweeping` clears both caches and returns `false` (no caching while sweeping).
    ck.That(!env.jobs.json_parse_cache.Prepare(rid, sub, sweep_epoch))
    ck.That(env.jobs.json_parse_cache.tpl_bytes.Len() == 0 && env.jobs.json_parse_cache.arr_root == 0)
    ck.That(!env.jobs.json_stringify_cache.Prepare(rid, sub, op, sweep_epoch))
    ck.That(env.jobs.json_stringify_cache.clean_bytes.Len() == 0)

    // Uncacheable sentinel (`PublicShapeEpochUncacheable`) also clears and refuses reuse.
    ck.That(!env.jobs.json_parse_cache.Prepare(rid, sub, halo.PublicShapeEpochUncacheable))
    ck.That(!env.jobs.json_stringify_cache.Prepare(rid, sub, op, halo.PublicShapeEpochUncacheable))

    // Once sweeping finishes (`PubPhaseIdle` at cycle 1), caching resumes cleanly.
    idle_epoch := (u32(1) << 3) | halo.PubPhaseIdle
    ck.That(env.jobs.json_parse_cache.Prepare(rid, sub, idle_epoch))
    ck.That(env.jobs.json_stringify_cache.Prepare(rid, sub, op, idle_epoch))
}

test "W2D B2: JSON caches clear and refuse reuse during PubPhaseSweeping" (sys: &System) {
    Assert(try WithEnv(sys, B2CacheSweepBody))
}
