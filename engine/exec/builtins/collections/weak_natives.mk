// Why: Declares the native descriptor table and `[Symbol.toStringTag]` metadata for `WeakMap`, `WeakSet`, `WeakRef`, and `FinalizationRegistry`.
// What: `WeakToStringTag`, `WeakNatives`, `WeakToStringTags`, `InstallWeakToStringTags`.
// How: Lists prototype and constructor natives in static tables and installs configurable non-writable `@@toStringTag` data properties onto their prototype intrinsics.

import oct_heap.word
import oct_object.prop
import oct_object.realm
import oct_object.shape
import runtime

/// `[Symbol.toStringTag]` data property descriptor for a prototype intrinsic (ECMA-262 24.3.3.8, 24.4.3.5, 26.1.3.3, 26.2.3.4).
export struct WeakToStringTag {
    export holder: realm.IntrinsicId
    export tag: str
}

/// All WeakMap, WeakSet, WeakRef, and FinalizationRegistry native entry points.
export const WeakNatives: []Native = [
    Native(holder: realm.IntrinsicId.WeakMap, name: "WeakMap", length: 0, call: WeakMapConstructor, polls: true),
    Native(holder: realm.IntrinsicId.WeakMapProto, name: "delete", length: 1, call: WeakMapProtoDelete, polls: false),
    Native(holder: realm.IntrinsicId.WeakMapProto, name: "get", length: 1, call: WeakMapProtoGet, polls: false),
    Native(holder: realm.IntrinsicId.WeakMapProto, name: "getOrInsert", length: 2, call: WeakMapProtoGetOrInsert, polls: false),
    Native(holder: realm.IntrinsicId.WeakMapProto, name: "getOrInsertComputed", length: 2, call: WeakMapProtoGetOrInsertComputed, polls: true),
    Native(holder: realm.IntrinsicId.WeakMapProto, name: "has", length: 1, call: WeakMapProtoHas, polls: false),
    Native(holder: realm.IntrinsicId.WeakMapProto, name: "set", length: 2, call: WeakMapProtoSet, polls: false),
    Native(holder: realm.IntrinsicId.WeakSet, name: "WeakSet", length: 0, call: WeakSetConstructor, polls: true),
    Native(holder: realm.IntrinsicId.WeakSetProto, name: "add", length: 1, call: WeakSetProtoAdd, polls: false),
    Native(holder: realm.IntrinsicId.WeakSetProto, name: "delete", length: 1, call: WeakSetProtoDelete, polls: false),
    Native(holder: realm.IntrinsicId.WeakSetProto, name: "has", length: 1, call: WeakSetProtoHas, polls: false),
    Native(holder: realm.IntrinsicId.WeakRef, name: "WeakRef", length: 1, call: WeakRefConstructor, polls: false),
    Native(holder: realm.IntrinsicId.WeakRefProto, name: "deref", length: 0, call: WeakRefProtoDeref, polls: false),
    Native(holder: realm.IntrinsicId.FinalizationRegistry, name: "FinalizationRegistry", length: 1, call: FinalizationRegistryConstructor, polls: false),
    Native(holder: realm.IntrinsicId.FinalizationRegistryProto, name: "register", length: 2, call: FinalizationRegistryProtoRegister, polls: false),
    Native(holder: realm.IntrinsicId.FinalizationRegistryProto, name: "unregister", length: 1, call: FinalizationRegistryProtoUnregister, polls: true),
]

/// `[Symbol.toStringTag]` data properties (`{ writable: false, enumerable: false, configurable: true }`).
export const WeakToStringTags: [4]WeakToStringTag = [
    WeakToStringTag(holder: realm.IntrinsicId.WeakMapProto, tag: "WeakMap"),
    WeakToStringTag(holder: realm.IntrinsicId.WeakSetProto, tag: "WeakSet"),
    WeakToStringTag(holder: realm.IntrinsicId.WeakRefProto, tag: "WeakRef"),
    WeakToStringTag(holder: realm.IntrinsicId.FinalizationRegistryProto, tag: "FinalizationRegistry"),
]

/// Installs `[Symbol.toStringTag]` on `%WeakMap.prototype%`, `%WeakSet.prototype%`, `%WeakRef.prototype%`, and
/// `%FinalizationRegistry.prototype%` using well-known symbol `sym_to_string_tag`.
export InstallWeakToStringTags(env: mut runtime.Env, sym_to_string_tag: u32): bool {
    t := runtime.ReserveTop(env, 1) else {
        return false
    }
    defer runtime.Release(env, t)
    for row in WeakToStringTags {
        holder := env.realm.GetIntrinsic(row.holder)
        if !word.IsObject(holder) {
            continue
        }
        t.Store(mut *env.vs, 0, holder)
        tag_str := env.s.NewFlat(row.tag.AsBytes()) else {
            return false
        }
        key := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), sym_to_string_tag))
        desc := runtime.DataDescriptor(word.EncodeStringUnchecked(tag_str), shape.AttrConfigurable)
        if runtime.DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, 0)), key, &desc) != word.True {
            return false
        }
    }
    return true
}
