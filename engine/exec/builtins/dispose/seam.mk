// Why: Bridges `builtins/dispose` to realm prototypes, well-known symbols, `%DisposeInternal%`, atom interning, `GetMethod`, and interrupt polling.
// What: `HiddenSuppressedErrorProto`, `HiddenDisposableStackProto`, `HiddenAsyncDisposableStackProto`, `HiddenDisposeInternal`, `HiddenSymbolDispose`, `HiddenSymbolAsyncDispose`, `HiddenSymbolToStringTag`, `Poll`, `InternAtom`, `SuppressedErrorProtoObject`, `DisposableStackProtoObject`, `AsyncDisposableStackProtoObject`, `DisposeInternalIndex`, `SymbolDisposeIndex`, `SymbolAsyncDisposeIndex`, `RootProtoShapeKey`, `GetMethodSymbolOnObject`.
// How: Resolves prototypes and symbols via `env.realm` or script-scope hidden bindings when not yet wired into fixed `IntrinsicId` slots, keeping `dispose` decoupled from higher layers.

import oct_heap.word
import oct_object.closure
import oct_object.exotic
import oct_object.prop
import oct_object.realm
import oct_platform.vm
import runtime

/// Hidden script-scope fallback key for `%SuppressedError.prototype%`.
export const HiddenSuppressedErrorProto: str = "%SuppressedError.prototype%"
/// Hidden script-scope fallback key for `%DisposableStack.prototype%`.
export const HiddenDisposableStackProto: str = "%DisposableStack.prototype%"
/// Hidden script-scope fallback key for `%AsyncDisposableStack.prototype%`.
export const HiddenAsyncDisposableStackProto: str = "%AsyncDisposableStack.prototype%"
/// Hidden script-scope fallback key for `%DisposeInternal%`.
export const HiddenDisposeInternal: str = "%DisposeInternal%"
/// Hidden script-scope fallback key for `%Symbol.dispose%`.
export const HiddenSymbolDispose: str = "%Symbol.dispose%"
/// Hidden script-scope fallback key for `%Symbol.asyncDispose%`.
export const HiddenSymbolAsyncDispose: str = "%Symbol.asyncDispose%"
/// Hidden script-scope fallback key for `%Symbol.toStringTag%`.
export const HiddenSymbolToStringTag: str = "%Symbol.toStringTag%"

/// Iterations between interrupt polls.
const PollMask: u64 = 4095

/// Polls the interrupt word every 4,096 loop iterations: `word.Term` on termination, else `word.Undefined`.
export Poll(env: mut runtime.Env, i: u64): word.Value {
    if (i & PollMask) != PollMask {
        return word.Undefined
    }
    if runtime.TermPending(&*env) {
        return word.Term
    }
    return word.Undefined
}

/// Interns ASCII string `name` as an atom, or `none` with an internal error pending.
export InternAtom(env: mut runtime.Env, name: str): ?u32 {
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else {
        _ = runtime.InternalIn(env)
        return none
    }
    return some(atom)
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

/// `%SuppressedError.prototype%` object in the current realm, falling back to `%Error.prototype%`.
export SuppressedErrorProtoObject(env: mut runtime.Env): word.Value {
    obj := env.realm.GetIntrinsic(realm.IntrinsicId.SuppressedErrorProto)
    if word.IsObject(obj) {
        return obj
    }
    if hidden := ReadHiddenBinding(env, HiddenSuppressedErrorProto) {
        if word.IsObject(hidden) {
            return hidden
        }
    }
    return env.realm.GetIntrinsic(realm.IntrinsicId.ErrorProto)
}

/// `%DisposableStack.prototype%` object in the current realm, falling back to `%Object.prototype%`.
export DisposableStackProtoObject(env: mut runtime.Env): word.Value {
    obj := env.realm.GetIntrinsic(realm.IntrinsicId.DisposableStackProto)
    if word.IsObject(obj) {
        return obj
    }
    if hidden := ReadHiddenBinding(env, HiddenDisposableStackProto) {
        if word.IsObject(hidden) {
            return hidden
        }
    }
    return env.realm.GetIntrinsic(realm.IntrinsicId.ObjectProto)
}

/// `%AsyncDisposableStack.prototype%` object in the current realm, falling back to `%Object.prototype%`.
export AsyncDisposableStackProtoObject(env: mut runtime.Env): word.Value {
    obj := env.realm.GetIntrinsic(realm.IntrinsicId.AsyncDisposableStackProto)
    if word.IsObject(obj) {
        return obj
    }
    if hidden := ReadHiddenBinding(env, HiddenAsyncDisposableStackProto) {
        if word.IsObject(hidden) {
            return hidden
        }
    }
    return env.realm.GetIntrinsic(realm.IntrinsicId.ObjectProto)
}

/// Resolves the function index of `DisposeInternalNative`, or `none` if uninstalled.
export DisposeInternalIndex(env: mut runtime.Env): ?u32 {
    fn_obj := env.realm.GetIntrinsic(realm.IntrinsicId.DisposeInternal)
    if word.IsObject(fn_obj) {
        idx := word.RefIndex(fn_obj)
        var h := runtime.HeapOf(mut *env.s)
        return some(closure.FunctionIndex(&h, idx))
    }
    if hidden := ReadHiddenBinding(env, HiddenDisposeInternal) {
        if word.IsObject(hidden) {
            idx := word.RefIndex(hidden)
            var h := runtime.HeapOf(mut *env.s)
            return some(closure.FunctionIndex(&h, idx))
        }
    }
    return none
}

/// Reads well-known symbol property `prop_name` from `%Symbol%` in the current realm if installed.
ReadRealmWellKnownSymbol(env: mut runtime.Env, prop_name: str): ?u32 {
    if !word.IsObject(env.realm.GetIntrinsic(realm.IntrinsicId.Symbol)) {
        return none
    }
    atom := env.s.InternBytes(env.atoms, prop_name.AsBytes()) else {
        return none
    }
    sym_ctor := env.realm.GetIntrinsic(realm.IntrinsicId.Symbol)
    val := runtime.GenericGetNamed(env, sym_ctor, atom)
    if word.IsSymbol(val) {
        return some(word.RefIndex(val))
    }
    return none
}

/// Resolves `%Symbol.dispose%`'s cage index if wired, else `none`.
export SymbolDisposeIndex(env: mut runtime.Env): ?u32 {
    if env.names.dispose != 0 {
        return some(env.names.dispose)
    }
    if sym_idx := ReadRealmWellKnownSymbol(env, "dispose") {
        return some(sym_idx)
    }
    if sym := ReadHiddenBinding(env, HiddenSymbolDispose) {
        if word.IsSymbol(sym) {
            return some(word.RefIndex(sym))
        }
    }
    return none
}

/// Resolves `%Symbol.asyncDispose%`'s cage index if wired, else `none`.
export SymbolAsyncDisposeIndex(env: mut runtime.Env): ?u32 {
    if env.names.async_dispose != 0 {
        return some(env.names.async_dispose)
    }
    if sym_idx := ReadRealmWellKnownSymbol(env, "asyncDispose") {
        return some(sym_idx)
    }
    if sym := ReadHiddenBinding(env, HiddenSymbolAsyncDispose) {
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

/// Looks up symbol-keyed method `sym_idx` on object `t[val_slot]` (`GetDisposeMethod` step 1 verified Object),
/// using `t[out_slot]` as a GC root: callable, `word.Undefined`, or a sentinel.
export GetMethodSymbolOnObject(env: mut runtime.Env, t: &runtime.Temps, val_slot: u64, sym_idx: u32, out_slot: u64): word.Value {
    // Spec: ECMA-262 7.3.10 GetMethod (sec-getmethod)
    // 1. Let func be ? GetV(V, P).
    key := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), sym_idx))
    t.Store(mut *env.vs, out_slot, runtime.GetProperty(env, word.RefIndex(t.Load(&*env.vs, val_slot)), key, t.Load(&*env.vs, val_slot)))
    if word.IsSentinel(t.Load(&*env.vs, out_slot)) {
        return t.Load(&*env.vs, out_slot)
    }
    // 2. If func is either undefined or null, return undefined.
    if word.IsUndefinedOrNull(t.Load(&*env.vs, out_slot)) {
        return word.Undefined
    }
    // 3. If IsCallable(func) is false, throw a TypeError exception.
    if !runtime.IsCallable(env, t.Load(&*env.vs, out_slot)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Dispose method is not a function")
    }
    // 4. Return func.
    return t.Load(&*env.vs, out_slot)
}
