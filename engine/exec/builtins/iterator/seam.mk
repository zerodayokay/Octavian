// Why: Provide realm-lookup helpers for Iterator intrinsics and well-known symbols across full realms and minimal test environments.
// What: `HiddenIteratorHelperProto`, `HiddenWrapForValidIteratorProto`, `HiddenSymbolIterator`, `HiddenSymbolToStringTag`, `IteratorProtoObject`, `IteratorConstructorObject`, `IteratorHelperProtoObject`, `WrapForValidIteratorProtoObject`, `SymbolIteratorIndex`, `SymbolToStringTagIndex`, and `RootProtoShapeKey`.
// How: Queries `env.realm.GetIntrinsic` and `env.names` first, falling back to hidden script-scope or global bindings when running in isolated test environments.

import oct_heap.word
import oct_object.exotic
import oct_object.realm
import oct_platform.vm
import runtime

/// Hidden script-scope key for `%IteratorHelperPrototype%` before `IntrinsicId` wiring lands.
export const HiddenIteratorHelperProto: str = "%IteratorHelperPrototype%"
/// Hidden script-scope key for `%WrapForValidIteratorPrototype%` before `IntrinsicId` wiring lands.
export const HiddenWrapForValidIteratorProto: str = "%WrapForValidIteratorPrototype%"
/// Hidden script-scope key for `%Symbol.iterator%` before `Names` wiring lands.
export const HiddenSymbolIterator: str = "%Symbol.iterator%"
/// Hidden script-scope key for `%Symbol.toStringTag%` before `Names` wiring lands.
export const HiddenSymbolToStringTag: str = "%Symbol.toStringTag%"

/// `%Iterator.prototype%` object in the current realm (`word.Undefined` if uninstalled).
export IteratorProtoObject(env: &runtime.Env): word.Value {
    return env.realm.GetIntrinsic(realm.IntrinsicId.IteratorProto)
}

/// `%Iterator%` constructor object in the current realm (`word.Undefined` if uninstalled).
export IteratorConstructorObject(env: mut runtime.Env): word.Value {
    c := env.realm.GetIntrinsic(realm.IntrinsicId.Iterator)
    if word.IsObject(c) {
        return c
    }
    atom := env.s.InternBytes(env.atoms, "Iterator".AsBytes()) else {
        return word.Undefined
    }
    res := env.realm.GetGlobalBinding(atom)
    if res.status == exotic.GlobalReadStatus.Ok {
        return res.val
    }
    return word.Undefined
}

/// Looks up a hidden script-scope binding by non-identifier key `name`, returning `none` if absent.
ReadHiddenBinding(env: mut runtime.Env, name: str): ?word.Value {
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else {
        return none
    }
    res := env.realm.GetGlobalBinding(atom)
    if res.status == exotic.GlobalReadStatus.Ok {
        return some(res.val)
    }
    return none
}

/// `%IteratorHelperPrototype%` object in the current realm, falling back to `%Iterator.prototype%` if uninstalled.
export IteratorHelperProtoObject(env: mut runtime.Env): word.Value {
    obj := env.realm.GetIntrinsic(realm.IntrinsicId.IteratorHelperProto)
    if word.IsObject(obj) {
        return obj
    }
    if hidden := ReadHiddenBinding(env, HiddenIteratorHelperProto) {
        if word.IsObject(hidden) {
            return hidden
        }
    }
    return IteratorProtoObject(&*env)
}

/// `%WrapForValidIteratorPrototype%` object in the current realm, falling back to `%Iterator.prototype%` if uninstalled.
export WrapForValidIteratorProtoObject(env: mut runtime.Env): word.Value {
    obj := env.realm.GetIntrinsic(realm.IntrinsicId.WrapForValidIteratorProto)
    if word.IsObject(obj) {
        return obj
    }
    if hidden := ReadHiddenBinding(env, HiddenWrapForValidIteratorProto) {
        if word.IsObject(hidden) {
            return hidden
        }
    }
    return IteratorProtoObject(&*env)
}

/// Resolves `%Symbol.iterator%`'s cage index if wired, else `none`.
export SymbolIteratorIndex(env: mut runtime.Env): ?u32 {
    if env.names.iterator != 0 {
        return some(env.names.iterator)
    }
    if sym := ReadHiddenBinding(env, HiddenSymbolIterator) {
        if word.IsSymbol(sym) {
            return some(word.RefIndex(sym))
        }
    }
    return none
}

/// Resolves `%Symbol.toStringTag%`'s cage index if wired, else `none`.
export SymbolToStringTagIndex(env: mut runtime.Env): ?u32 {
    if env.names.to_string_tag != 0 {
        return some(env.names.to_string_tag)
    }
    if sym := ReadHiddenBinding(env, HiddenSymbolToStringTag) {
        if word.IsSymbol(sym) {
            return some(word.RefIndex(sym))
        }
    }
    return none
}

/// Builds a root-shape `(key, owner)` pair for `t[proto_slot]` falling back to `fallback` intrinsic.
export RootProtoShapeKey(env: mut runtime.Env, t: &runtime.Temps, proto_slot: u64, fallback: realm.IntrinsicId): vm.Error!(key: u64, owner: u32) {
    fallback_obj := env.realm.GetIntrinsic(fallback)
    proto_val := t.Load(&*env.vs, proto_slot)
    if word.IsObject(proto_val) && proto_val != fallback_obj {
        var h := runtime.HeapOf(mut *env.s)
        info := try runtime.PrototypeKey(mut h, env.ss, word.RefIndex(t.Load(&*env.vs, proto_slot)))
        owner := if info.private { env.realm.AgentId() } else { u32(0) }
        return (key: info.key, owner: owner)
    }
    return (key: realm.EncodeIntrinsicProto(fallback), owner: 0)
}
