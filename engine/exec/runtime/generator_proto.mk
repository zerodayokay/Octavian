// Why: each realm lazily initializes shared prototypes and constructors for generators,
// async functions, and async generators without bloating Env or Realm fields.
// What: KindGenNext through KindAsyncGenFnCtor constants and per-realm prototype builders.
// How: caches constructed prototypes and intrinsic constructors in InternalRegistry so all
// prototype chains stay strongly rooted and shared across the realm.

import oct_front.lumen
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.prop
import oct_object.realm
import oct_object.shape

/// PromiseInternalNative kind for `%GeneratorPrototype%.next`.
export const KindGenNext: i32 = 26
/// PromiseInternalNative kind for `%GeneratorPrototype%.return`.
export const KindGenReturn: i32 = 27
/// PromiseInternalNative kind for `%GeneratorPrototype%.throw`.
export const KindGenThrow: i32 = 28
/// PromiseInternalNative kind for async `Await` fulfillment continuation.
export const KindAsyncResumeFulfill: i32 = 29
/// PromiseInternalNative kind for async `Await` rejection continuation.
export const KindAsyncResumeReject: i32 = 30
/// PromiseInternalNative kind for `%AsyncGeneratorPrototype%.next`.
export const KindAsyncGenNext: i32 = 31
/// PromiseInternalNative kind for `%AsyncGeneratorPrototype%.return`.
export const KindAsyncGenReturn: i32 = 32
/// PromiseInternalNative kind for `%AsyncGeneratorPrototype%.throw`.
export const KindAsyncGenThrow: i32 = 33
/// PromiseInternalNative kind for `AsyncGeneratorAwaitReturn` fulfillment continuation.
export const KindAsyncGenReturnFulfill: i32 = 34
/// PromiseInternalNative kind for `AsyncGeneratorAwaitReturn` rejection continuation.
export const KindAsyncGenReturnReject: i32 = 35
/// PromiseInternalNative kind for `return this` (`%AsyncIteratorPrototype%[@@asyncIterator]`).
export const KindReturnThis: i32 = 36
/// PromiseInternalNative kind for `%AsyncFunction%` dynamic constructor.
export const KindAsyncFnCtor: i32 = 37
/// PromiseInternalNative kind for `%GeneratorFunction%` dynamic constructor.
export const KindGenFnCtor: i32 = 38
/// PromiseInternalNative kind for `%AsyncGeneratorFunction%` dynamic constructor.
export const KindAsyncGenFnCtor: i32 = 39

// Helper: defines a data property on `t[obj_slot]` keyed by `atom` with `val` and `attrs`.
DefineDataAtomProp(env: mut Env, t: &Temps, obj_slot: u64, atom: u32, val: word.Value, attrs: u8): word.Value {
    desc := PropertyDescriptor(
        present: DescValue | DescWritable | DescEnumerable | DescConfigurable,
        attrs: attrs,
        value: val,
        get: word.Undefined,
        set: word.Undefined,
    )
    return DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, obj_slot)), prop.AtomPropertyKey(env.s.Cells(), atom), &desc)
}

// Helper: defines a data property on `t[obj_slot]` keyed by symbol `sym_idx` with `val` and `attrs`.
DefineDataSymProp(env: mut Env, t: &Temps, obj_slot: u64, sym_idx: u32, val: word.Value, attrs: u8): word.Value {
    if sym_idx == 0 {
        return word.Undefined
    }
    desc := PropertyDescriptor(
        present: DescValue | DescWritable | DescEnumerable | DescConfigurable,
        attrs: attrs,
        value: val,
        get: word.Undefined,
        set: word.Undefined,
    )
    key := KeyOf(env, word.EncodeSymbolUnchecked(sym_idx)) else err {
        return Fault(env, err)
    }
    return DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, obj_slot)), key, &desc)
}

// Helper: creates a named prototype method (`writable | configurable`) backed by `PromiseInternalNative(kind)`
// and installs it on `t[obj_slot]` under `name_str`.
InstallProtoMethod(env: mut Env, t: &Temps, obj_slot: u64, scratch_slot: u64, name_str: str, kind: i32, length: u32): word.Value {
    fn_w := NewPromiseFunction(env, kind, length, 1, t, scratch_slot)
    if word.IsSentinel(fn_w) {
        return fn_w
    }
    t.Store(mut *env.vs, scratch_slot, fn_w)
    name_atom := env.s.InternBytes(env.atoms, name_str.AsBytes()) else {
        return Fault(env, OutOfMemory)
    }
    sn := SetFunctionNameIn(env, t.Load(&*env.vs, scratch_slot), word.EncodeStringUnchecked(name_atom), lumen.NamePrefixNone)
    if word.IsSentinel(sn) {
        return sn
    }
    return DefineDataAtomProp(env, t, obj_slot, name_atom, t.Load(&*env.vs, scratch_slot), shape.AttrWritable | shape.AttrConfigurable)
}

// Helper: returns `this` unchanged (`%AsyncIteratorPrototype%[@@asyncIterator]`).
ReturnThisNative(env: mut Env, fp: u64): word.Value {
    return env.vs.ReadReg(fp, 0)
}

// Dynamic constructor native for `%AsyncFunction%` (`dyn_kind=1`), `%GeneratorFunction%` (`dyn_kind=2`),
// and `%AsyncGeneratorFunction%` (`dyn_kind=3`).
DynamicSpecialFnNative(env: mut Env, fp: u64, dyn_kind: i32): word.Value {
    argc := ArgCount(&*env, fp)
    var sc := env.scratch.Sub() else {
        return InternalIn(env)
    }
    defer sc.Free()
    var params := List[word.Value].New(&sc)
    defer {
        _ = params.Done()
    }
    var body := word.Undefined
    if argc == 0 {
        body = EvalAtom(env, "")
        if word.IsSentinel(body) {
            return body
        }
    } else {
        for i in 0..(argc -% 1) {
            params.Push(Arg(&*env, fp, i)) else {
                return Fault(env, OutOfMemory)
            }
        }
        body = Arg(&*env, fp, argc -% 1)
    }
    callee := CalleeArg(&*env, fp)
    nt := NewTargetArg(&*env, fp)
    return CreateDynamicFunctionWithKind(env, callee, nt, dyn_kind, params.Items(), body)
}

// Formats a per-realm cache key `"<prefix><realm_id>"` into `sc`.
RealmCacheKey(sc: &Arena, prefix: str, rid: u32): ?[]u8 from sc {
    s := sc.Fmt("{p}{r}", (p: prefix, r: rid)) else {
        return none
    }
    return some(s.AsBytes())
}

// Looks up a pinned `CaptureList` cached in `InternalRegistry` under `key` (HV1-clean: boxed pin index in `Place.Slot`).
GetPinnedProtoCache(env: mut Env, key: []u8): word.Value {
    v := InternalRegGetBytes(env, key)
    if word.IsSentinel(v) {
        return v
    }
    if word.IsInt32(v) {
        raw := word.UnboxInt32(v)
        if raw >= 0 {
            cl := GetPinnedJobRoot(&*env, Trunc[u32](raw))
            if word.IsObject(cl) {
                return cl
            }
        }
    }
    return word.Undefined
}

// Pins the `CaptureList` currently in `t[slot]` into `env.jobs` and stores its boxed pin index in `InternalRegistry`.
SetPinnedProtoCache(env: mut Env, key: []u8, t: &Temps, slot: u64): word.Value {
    pin := PinJobRoot(env, t.Load(&*env.vs, slot)) else {
        return Fault(env, OutOfMemory)
    }
    sr := InternalRegSetBytes(env, key, word.BoxInt32(Cast[i32](pin)))
    if word.IsSentinel(sr) {
        return sr
    }
    return t.Load(&*env.vs, slot)
}

// Returns the cached 3-slot CaptureList `[%GeneratorPrototype%, %GeneratorFunction.prototype%, %GeneratorFunction%]`
// for the current realm, creating it lazily on first use.
GetGeneratorProtos(env: mut Env): word.Value {
    var sc := env.scratch.Sub() else {
        return InternalIn(env)
    }
    defer sc.Free()
    key := RealmCacheKey(&sc, "__gen_p_", env.realm.Id()) else {
        return Fault(env, OutOfMemory)
    }
    cached := GetPinnedProtoCache(env, key)
    if word.IsSentinel(cached) || word.IsObject(cached) {
        return cached
    }
    // Temps: 0=gen_proto, 1=gen_fn_proto, 2=gen_fn_ctor, 3=scratch.
    t := ReserveTop(env, 4) else {
        return word.Exc
    }
    defer Release(env, t)
    iter_proto := env.realm.GetIntrinsic(realm.IntrinsicId.IteratorProto)
    has_iter_proto := word.IsObject(iter_proto)
    base_proto := if has_iter_proto { iter_proto } else { word.Undefined }
    gp := NewOrdinaryObject(env, base_proto, realm.IntrinsicId.ObjectProto) else err {
        return Fault(env, err)
    }
    t.Store(mut *env.vs, 0, gp)
    // If IteratorProto wasn't installed in a minimal test realm, install [Symbol.iterator] directly.
    if !has_iter_proto && env.names.iterator != 0 {
        it_fn := NewPromiseFunction(env, KindReturnThis, 0, 1, &t, 3)
        if word.IsSentinel(it_fn) {
            return it_fn
        }
        t.Store(mut *env.vs, 3, it_fn)
        r := DefineDataSymProp(env, &t, 0, env.names.iterator, t.Load(&*env.vs, 3), shape.AttrWritable | shape.AttrConfigurable)
        if word.IsSentinel(r) {
            return r
        }
    }
    methods := [(name: "next", kind: KindGenNext), (name: "return", kind: KindGenReturn), (name: "throw", kind: KindGenThrow)]
    for pair in methods[..] {
        r := InstallProtoMethod(env, &t, 0, 3, pair.name, pair.kind, 1)
        if word.IsSentinel(r) {
            return r
        }
    }
    tag_gen := EvalAtom(env, "Generator")
    if word.IsSentinel(tag_gen) {
        return tag_gen
    }
    r_tag := DefineDataSymProp(env, &t, 0, env.names.to_string_tag, tag_gen, shape.AttrConfigurable)
    if word.IsSentinel(r_tag) {
        return r_tag
    }

    // %GeneratorFunction.prototype% inherits from %Function.prototype%.
    gfp := NewOrdinaryObject(env, word.Undefined, realm.IntrinsicId.FunctionProto) else err {
        return Fault(env, err)
    }
    t.Store(mut *env.vs, 1, gfp)
    r_gp := DefineDataAtomProp(env, &t, 1, env.names.prototype, t.Load(&*env.vs, 0), shape.AttrConfigurable)
    if word.IsSentinel(r_gp) {
        return r_gp
    }
    tag_gfn := EvalAtom(env, "GeneratorFunction")
    if word.IsSentinel(tag_gfn) {
        return tag_gfn
    }
    r_gtag := DefineDataSymProp(env, &t, 1, env.names.to_string_tag, tag_gfn, shape.AttrConfigurable)
    if word.IsSentinel(r_gtag) {
        return r_gtag
    }
    r_gctor := DefineDataAtomProp(env, &t, 0, env.names.constructor, t.Load(&*env.vs, 1), shape.AttrConfigurable)
    if word.IsSentinel(r_gctor) {
        return r_gctor
    }

    // %GeneratorFunction% constructor ([[Prototype]] = %Function%, .prototype = %GeneratorFunction.prototype%).
    gctor := NewConstructiblePromiseFunction(env, KindGenFnCtor, 1, 1, &t, 3)
    if word.IsSentinel(gctor) {
        return gctor
    }
    t.Store(mut *env.vs, 2, gctor)
    fn_ctor := env.realm.GetIntrinsic(realm.IntrinsicId.Function)
    if word.IsObject(fn_ctor) {
        _ = SetPrototypeOf(env, word.RefIndex(t.Load(&*env.vs, 2)), fn_ctor)
    }
    gfn_name := EvalAtom(env, "GeneratorFunction")
    if !word.IsSentinel(gfn_name) {
        _ = SetFunctionNameIn(env, t.Load(&*env.vs, 2), gfn_name, lumen.NamePrefixNone)
    }
    _ = DefineDataAtomProp(env, &t, 2, env.names.prototype, t.Load(&*env.vs, 1), 0)
    _ = DefineDataAtomProp(env, &t, 1, env.names.constructor, t.Load(&*env.vs, 2), shape.AttrConfigurable)

    if env.realm.IntrinsicsFrozen() {
        _ = FreezeObjectWord(env, t.Load(&*env.vs, 0))
        _ = FreezeObjectWord(env, t.Load(&*env.vs, 1))
        _ = FreezeObjectWord(env, t.Load(&*env.vs, 2))
    }

    var h := HeapOf(mut *env.s)
    var items: [3]word.Value = [t.Load(&*env.vs, 0), t.Load(&*env.vs, 1), t.Load(&*env.vs, 2)]
    cl := closure.NewCaptureList(mut h, &items) else err {
        return Fault(env, err)
    }
    t.Store(mut *env.vs, 3, word.EncodeObjectUnchecked(cl))
    return SetPinnedProtoCache(env, key, &t, 3)
}

// Returns the cached 4-slot CaptureList
// `[%AsyncIteratorPrototype%, %AsyncGeneratorPrototype%, %AsyncGeneratorFunction.prototype%, %AsyncGeneratorFunction%]`.
GetAsyncGeneratorProtos(env: mut Env): word.Value {
    var sc := env.scratch.Sub() else {
        return InternalIn(env)
    }
    defer sc.Free()
    key := RealmCacheKey(&sc, "__agen_p_", env.realm.Id()) else {
        return Fault(env, OutOfMemory)
    }
    cached := GetPinnedProtoCache(env, key)
    if word.IsSentinel(cached) || word.IsObject(cached) {
        return cached
    }
    // Temps: 0=async_iter_proto, 1=agen_proto, 2=agen_fn_proto, 3=agen_fn_ctor, 4=scratch.
    t := ReserveTop(env, 5) else {
        return word.Exc
    }
    defer Release(env, t)
    aip := NewOrdinaryObject(env, word.Undefined, realm.IntrinsicId.ObjectProto) else err {
        return Fault(env, err)
    }
    t.Store(mut *env.vs, 0, aip)
    for method in [
        (symbol: env.names.async_iterator, kind: KindReturnThis, name: "[Symbol.asyncIterator]"),
        (symbol: env.names.async_dispose, kind: KindAsyncIteratorDispose, name: "[Symbol.asyncDispose]"),
    ] {
        if method.symbol == 0 {
            continue
        }
        f := NewPromiseFunction(env, method.kind, 0, 1, &t, 4)
        if word.IsSentinel(f) {
            return f
        }
        t.Store(mut *env.vs, 4, f)
        name := EvalAtom(env, method.name)
        if word.IsSentinel(name) {
            return name
        }
        named := SetFunctionNameIn(env, t.Load(&*env.vs, 4), name, lumen.NamePrefixNone)
        if word.IsSentinel(named) {
            return named
        }
        r := DefineDataSymProp(env, &t, 0, method.symbol, t.Load(&*env.vs, 4), shape.AttrWritable | shape.AttrConfigurable)
        if word.IsSentinel(r) {
            return r
        }
    }

    agp := NewOrdinaryObject(env, t.Load(&*env.vs, 0), realm.IntrinsicId.ObjectProto) else err {
        return Fault(env, err)
    }
    t.Store(mut *env.vs, 1, agp)
    methods := [(name: "next", kind: KindAsyncGenNext), (name: "return", kind: KindAsyncGenReturn), (name: "throw", kind: KindAsyncGenThrow)]
    for pair in methods[..] {
        r := InstallProtoMethod(env, &t, 1, 4, pair.name, pair.kind, 1)
        if word.IsSentinel(r) {
            return r
        }
    }
    tag_ag := EvalAtom(env, "AsyncGenerator")
    if word.IsSentinel(tag_ag) {
        return tag_ag
    }
    r_tag := DefineDataSymProp(env, &t, 1, env.names.to_string_tag, tag_ag, shape.AttrConfigurable)
    if word.IsSentinel(r_tag) {
        return r_tag
    }

    agfp := NewOrdinaryObject(env, word.Undefined, realm.IntrinsicId.FunctionProto) else err {
        return Fault(env, err)
    }
    t.Store(mut *env.vs, 2, agfp)
    r_gp := DefineDataAtomProp(env, &t, 2, env.names.prototype, t.Load(&*env.vs, 1), shape.AttrConfigurable)
    if word.IsSentinel(r_gp) {
        return r_gp
    }
    tag_agfn := EvalAtom(env, "AsyncGeneratorFunction")
    if word.IsSentinel(tag_agfn) {
        return tag_agfn
    }
    _ = DefineDataSymProp(env, &t, 2, env.names.to_string_tag, tag_agfn, shape.AttrConfigurable)
    _ = DefineDataAtomProp(env, &t, 1, env.names.constructor, t.Load(&*env.vs, 2), shape.AttrConfigurable)

    agctor := NewConstructiblePromiseFunction(env, KindAsyncGenFnCtor, 1, 1, &t, 4)
    if word.IsSentinel(agctor) {
        return agctor
    }
    t.Store(mut *env.vs, 3, agctor)
    fn_ctor := env.realm.GetIntrinsic(realm.IntrinsicId.Function)
    if word.IsObject(fn_ctor) {
        _ = SetPrototypeOf(env, word.RefIndex(t.Load(&*env.vs, 3)), fn_ctor)
    }
    agfn_name := EvalAtom(env, "AsyncGeneratorFunction")
    if !word.IsSentinel(agfn_name) {
        _ = SetFunctionNameIn(env, t.Load(&*env.vs, 3), agfn_name, lumen.NamePrefixNone)
    }
    _ = DefineDataAtomProp(env, &t, 3, env.names.prototype, t.Load(&*env.vs, 2), 0)
    _ = DefineDataAtomProp(env, &t, 2, env.names.constructor, t.Load(&*env.vs, 3), shape.AttrConfigurable)

    if env.realm.IntrinsicsFrozen() {
        _ = FreezeObjectWord(env, t.Load(&*env.vs, 0))
        _ = FreezeObjectWord(env, t.Load(&*env.vs, 1))
        _ = FreezeObjectWord(env, t.Load(&*env.vs, 2))
        _ = FreezeObjectWord(env, t.Load(&*env.vs, 3))
    }

    var h := HeapOf(mut *env.s)
    var items: [4]word.Value = [t.Load(&*env.vs, 0), t.Load(&*env.vs, 1), t.Load(&*env.vs, 2), t.Load(&*env.vs, 3)]
    cl := closure.NewCaptureList(mut h, &items) else err {
        return Fault(env, err)
    }
    t.Store(mut *env.vs, 4, word.EncodeObjectUnchecked(cl))
    return SetPinnedProtoCache(env, key, &t, 4)
}

// Returns the cached 2-slot CaptureList `[%AsyncFunction.prototype%, %AsyncFunction%]` for the current realm.
GetAsyncFunctionProtos(env: mut Env): word.Value {
    var sc := env.scratch.Sub() else {
        return InternalIn(env)
    }
    defer sc.Free()
    key := RealmCacheKey(&sc, "__afn_p_", env.realm.Id()) else {
        return Fault(env, OutOfMemory)
    }
    cached := GetPinnedProtoCache(env, key)
    if word.IsSentinel(cached) || word.IsObject(cached) {
        return cached
    }
    // Temps: 0=afn_proto, 1=afn_ctor, 2=scratch.
    t := ReserveTop(env, 3) else {
        return word.Exc
    }
    defer Release(env, t)
    afp := NewOrdinaryObject(env, word.Undefined, realm.IntrinsicId.FunctionProto) else err {
        return Fault(env, err)
    }
    t.Store(mut *env.vs, 0, afp)
    tag_afn := EvalAtom(env, "AsyncFunction")
    if word.IsSentinel(tag_afn) {
        return tag_afn
    }
    _ = DefineDataSymProp(env, &t, 0, env.names.to_string_tag, tag_afn, shape.AttrConfigurable)

    actor := NewConstructiblePromiseFunction(env, KindAsyncFnCtor, 1, 1, &t, 2)
    if word.IsSentinel(actor) {
        return actor
    }
    t.Store(mut *env.vs, 1, actor)
    fn_ctor := env.realm.GetIntrinsic(realm.IntrinsicId.Function)
    if word.IsObject(fn_ctor) {
        _ = SetPrototypeOf(env, word.RefIndex(t.Load(&*env.vs, 1)), fn_ctor)
    }
    afn_name := EvalAtom(env, "AsyncFunction")
    if !word.IsSentinel(afn_name) {
        _ = SetFunctionNameIn(env, t.Load(&*env.vs, 1), afn_name, lumen.NamePrefixNone)
    }
    _ = DefineDataAtomProp(env, &t, 1, env.names.prototype, t.Load(&*env.vs, 0), 0)
    _ = DefineDataAtomProp(env, &t, 0, env.names.constructor, t.Load(&*env.vs, 1), shape.AttrConfigurable)

    if env.realm.IntrinsicsFrozen() {
        _ = FreezeObjectWord(env, t.Load(&*env.vs, 0))
        _ = FreezeObjectWord(env, t.Load(&*env.vs, 1))
    }

    var h := HeapOf(mut *env.s)
    var items: [2]word.Value = [t.Load(&*env.vs, 0), t.Load(&*env.vs, 1)]
    cl := closure.NewCaptureList(mut h, &items) else err {
        return Fault(env, err)
    }
    t.Store(mut *env.vs, 2, word.EncodeObjectUnchecked(cl))
    return SetPinnedProtoCache(env, key, &t, 2)
}

// Returns `%GeneratorPrototype%` (`is_async == false`) or `%AsyncGeneratorPrototype%` (`is_async == true`).
GetGenInstanceProto(env: mut Env, is_async: bool): word.Value {
    if is_async {
        cl := GetAsyncGeneratorProtos(env)
        if word.IsSentinel(cl) {
            return cl
        }
        return CaptureListAtIn(&*env, word.RefIndex(cl), 4, 1)
    }
    cl := GetGeneratorProtos(env)
    if word.IsSentinel(cl) {
        return cl
    }
    return CaptureListAtIn(&*env, word.RefIndex(cl), 3, 0)
}

// Configures `[[Prototype]]` and (for generator functions) own `.prototype` on a freshly allocated
// `InstanceAsyncFunction`, `InstanceGeneratorFunction`, or `InstanceAsyncGeneratorFunction` closure.
SetupSpecialFunctionClosure(env: mut Env, fw: word.Value, inst_type: u16, size: u64, words: u32): word.Value {
    init_sp := [fw, word.Undefined]
    t := ReserveTopWith(env, &init_sp) else {
        return word.Exc
    }
    defer Release(env, t)
    // Only attach full prototypes when the realm has PromiseInternalNative / FunctionProto installed.
    if PromiseInternalIndex(env).IsNone() || !word.IsObject(env.realm.GetIntrinsic(realm.IntrinsicId.FunctionProto)) {
        if inst_type == cell.InstanceGeneratorFunction || inst_type == cell.InstanceAsyncGeneratorFunction {
            gp := NewOrdinaryObject(env, word.Undefined, realm.IntrinsicId.ObjectProto) else err {
                return Fault(env, err)
            }
            t.Store(mut *env.vs, 1, gp)
            var h_min := HeapOf(mut *env.s)
            if !h_min.StoreValue(word.RefIndex(t.Load(&*env.vs, 0)), size, cell.InlineSlotOffset(words, 2), t.Load(&*env.vs, 1)) {
                return InternalIn(env)
            }
        }
        return t.Load(&*env.vs, 0)
    }
    if inst_type == cell.InstanceAsyncFunction {
        cl := GetAsyncFunctionProtos(env)
        if word.IsSentinel(cl) {
            return cl
        }
        af_proto := CaptureListAtIn(&*env, word.RefIndex(cl), 2, 0)
        sp := SetPrototypeOf(env, word.RefIndex(t.Load(&*env.vs, 0)), af_proto)
        if word.IsSentinel(sp) {
            return sp
        }
        return t.Load(&*env.vs, 0)
    }
    is_async_gen := inst_type == cell.InstanceAsyncGeneratorFunction
    var fn_proto := word.Undefined
    var inst_proto := word.Undefined
    if is_async_gen {
        cl := GetAsyncGeneratorProtos(env)
        if word.IsSentinel(cl) {
            return cl
        }
        t.Store(mut *env.vs, 1, cl)
        inst_proto = CaptureListAtIn(&*env, word.RefIndex(t.Load(&*env.vs, 1)), 4, 1)
        fn_proto = CaptureListAtIn(&*env, word.RefIndex(t.Load(&*env.vs, 1)), 4, 2)
    } else {
        cl := GetGeneratorProtos(env)
        if word.IsSentinel(cl) {
            return cl
        }
        t.Store(mut *env.vs, 1, cl)
        inst_proto = CaptureListAtIn(&*env, word.RefIndex(t.Load(&*env.vs, 1)), 3, 0)
        fn_proto = CaptureListAtIn(&*env, word.RefIndex(t.Load(&*env.vs, 1)), 3, 1)
    }
    t.Store(mut *env.vs, 1, inst_proto)
    sp := SetPrototypeOf(env, word.RefIndex(t.Load(&*env.vs, 0)), fn_proto)
    if word.IsSentinel(sp) {
        return sp
    }
    own_proto := NewOrdinaryObject(env, t.Load(&*env.vs, 1), realm.IntrinsicId.ObjectProto) else err {
        return Fault(env, err)
    }
    t.Store(mut *env.vs, 1, own_proto)
    var hp := HeapOf(mut *env.s)
    if !hp.StoreValue(word.RefIndex(t.Load(&*env.vs, 0)), size, cell.InlineSlotOffset(words, 2), t.Load(&*env.vs, 1)) {
        return InternalIn(env)
    }
    return t.Load(&*env.vs, 0)
}
