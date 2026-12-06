// Why: Proxy internal methods 10.5.1-10.5.6 and runtime dispatch entrypoints must invoke handler traps and enforce target invariants.
//
// What: OwnPropOutcome, OwnPropResult, GetMethod, Dispatch* helpers (13 internal methods), and ProxyGetPrototypeOf through ProxyDefineOwnProperty.
//
// How: Loops iteratively through un-trapped Proxy chains, roots descriptors and objects in Temps across trap calls, and validates target invariants after each trap.

import builtins.object
import oct_heap.word
import oct_object.elements
import oct_object.prop
import oct_object.shape
import runtime

/// Empty PropertyDescriptor metadata sentinel.
const EmptyDescMeta: runtime.PropertyDescriptor = runtime.PropertyDescriptor(
    present: 0,
    attrs: 0,
    value: word.Undefined,
    get: word.Undefined,
    set: word.Undefined,
)

/// Outcome of `[[GetOwnProperty]]` dispatch across Proxy and ordinary/exotic objects.
export enum OwnPropOutcome {
    Absent
    Found
    Threw
}

/// Result of `DispatchGetOwnProperty`: when `outcome == Found`, `meta` holds `present` and `attrs`,
/// while `[[Value]]`, `[[Get]]`, and `[[Set]]` are stored in the caller's `Temps` descriptor block.
export struct OwnPropResult {
    export outcome: OwnPropOutcome
    export meta: runtime.PropertyDescriptor
}

/// Returns the cage index of rooted object `t[slot]`.
SlotIndex(env: &runtime.Env, t: &runtime.Temps, slot: u64): u32 {
    return word.RefIndex(t.Load(&*env.vs, slot))
}

/// Returns the JS array length of rooted Array `t[slot]`.
ListLen(env: mut runtime.Env, t: &runtime.Temps, slot: u64): u32 {
    idx := SlotIndex(&*env, t, slot)
    var h := runtime.HeapOf(mut *env.s)
    return elements.ArrayLength(&h, idx)
}

// ECMA-262 7.3.10 GetMethod (sec-getmethod)
/// Looks up trap `trap_name` on `t[handler_slot]` via `DispatchGet`, storing `undefined` or the callable
/// function into `t[trap_slot]`. Returns `false` with `cx.pending` set on throw or non-callable trap.
export GetMethod(env: mut runtime.Env, t: &runtime.Temps, handler_slot: u64, trap_slot: u64, trap_name: str): bool {
    key := object.NamedKey(env, trap_name) else {
        return false
    }
    h := t.Load(&*env.vs, handler_slot)
    func := DispatchGet(env, h, key, h)
    if word.IsSentinel(func) {
        return false
    }
    if word.IsUndefinedOrNull(func) {
        t.Store(mut *env.vs, trap_slot, word.Undefined)
        return true
    }
    t.Store(mut *env.vs, trap_slot, func)
    if !IsCallableValue(env, t.Load(&*env.vs, trap_slot)) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Proxy trap is not a function")
        return false
    }
    return true
}

/// Dispatches `[[GetPrototypeOf]]` on any object `obj`: Proxy traps or `runtime.GetPrototypeOf`.
export DispatchGetPrototypeOf(env: mut runtime.Env, obj: word.Value): word.Value {
    if IsProxy(&*env, obj) {
        return ProxyGetPrototypeOf(env, obj)
    }
    return runtime.GetPrototypeOf(env, word.RefIndex(obj))
}

/// Dispatches `[[SetPrototypeOf]]` on any object `obj` to `v` (Object or null).
export DispatchSetPrototypeOf(env: mut runtime.Env, obj: word.Value, v: word.Value): word.Value {
    if IsProxy(&*env, obj) {
        return ProxySetPrototypeOf(env, obj, v)
    }
    return runtime.SetPrototypeOf(env, word.RefIndex(obj), v)
}

/// Dispatches `[[IsExtensible]]` on any object `obj`: `word.True`, `word.False`, or `word.Exc`.
export DispatchIsExtensible(env: mut runtime.Env, obj: word.Value): word.Value {
    if IsProxy(&*env, obj) {
        return ProxyIsExtensible(env, obj)
    }
    return runtime.IsExtensible(env, word.RefIndex(obj))
}

/// Dispatches `[[PreventExtensions]]` on any object `obj`.
export DispatchPreventExtensions(env: mut runtime.Env, obj: word.Value): word.Value {
    if IsProxy(&*env, obj) {
        return ProxyPreventExtensions(env, obj)
    }
    return runtime.PreventExtensions(env, word.RefIndex(obj))
}

/// Dispatches `[[GetOwnProperty]]` on `obj` for `key`, placing value fields into `t` at `desc_block`.
export DispatchGetOwnProperty(
    env: mut runtime.Env,
    t: &runtime.Temps,
    desc_block: u64,
    obj: word.Value,
    key: prop.PropertyKey,
): OwnPropResult {
    if IsProxy(&*env, obj) {
        return ProxyGetOwnProperty(env, t, desc_block, obj, key)
    }
    res := runtime.GetOwnPropertyStatus(env, word.RefIndex(obj), key)
    if res.outcome == runtime.ProxyOwnOutcome.Exc || res.outcome == runtime.ProxyOwnOutcome.Term {
        return OwnPropResult(outcome: OwnPropOutcome.Threw, meta: EmptyDescMeta)
    }
    if res.outcome == runtime.ProxyOwnOutcome.Absent {
        return OwnPropResult(outcome: OwnPropOutcome.Absent, meta: EmptyDescMeta)
    }
    t.Store(mut *env.vs, desc_block +% object.BlockValue, res.desc.value)
    t.Store(mut *env.vs, desc_block +% object.BlockGet, res.desc.get)
    t.Store(mut *env.vs, desc_block +% object.BlockSet, res.desc.set)
    return OwnPropResult(outcome: OwnPropOutcome.Found, meta: res.desc)
}

/// Dispatches `[[GetOwnProperty]]` on rooted object `t[obj_slot]` for `key`.
DispatchGetOwnPropertyIn(
    env: mut runtime.Env,
    t: &runtime.Temps,
    desc_block: u64,
    obj_slot: u64,
    key: prop.PropertyKey,
): OwnPropResult {
    return DispatchGetOwnProperty(env, t, desc_block, t.Load(&*env.vs, obj_slot), key)
}

/// Dispatches `[[DefineOwnProperty]]` on `obj` for `key` with descriptor `desc_meta` whose value fields
/// are rooted in `t` at `desc_block`.
export DispatchDefineOwnProperty(
    env: mut runtime.Env,
    t: &runtime.Temps,
    desc_block: u64,
    obj: word.Value,
    key: prop.PropertyKey,
    desc_meta: &runtime.PropertyDescriptor,
): word.Value {
    if IsProxy(&*env, obj) {
        return ProxyDefineOwnProperty(env, t, desc_block, obj, key, desc_meta)
    }
    d := object.Described(&*env, t, desc_block, desc_meta)
    return runtime.DefineOwnProperty(env, word.RefIndex(obj), key, &d)
}

/// Dispatches `[[HasProperty]]` on any object `obj` for `key`.
export DispatchHasProperty(env: mut runtime.Env, obj: word.Value, key: prop.PropertyKey): word.Value {
    if IsProxy(&*env, obj) {
        return ProxyHasProperty(env, obj, key)
    }
    return runtime.ObjectHasProperty(env, word.RefIndex(obj), key)
}

/// Dispatches `[[Get]]` on any object `obj` for `key` with `receiver`.
export DispatchGet(env: mut runtime.Env, obj: word.Value, key: prop.PropertyKey, receiver: word.Value): word.Value {
    if IsProxy(&*env, obj) {
        return ProxyGet(env, obj, key, receiver)
    }
    return runtime.GetProperty(env, word.RefIndex(obj), key, receiver)
}

/// Convenience: dispatches `[[Get]]` for named atom `atom` with `obj` as receiver.
export DispatchGetNamed(env: mut runtime.Env, obj: word.Value, atom: u32): word.Value {
    key := prop.AtomPropertyKey(env.s.Cells(), atom)
    return DispatchGet(env, obj, key, obj)
}

/// Convenience: dispatches `[[Get]]` for array index `idx` with `obj` as receiver.
export DispatchGetIndex(env: mut runtime.Env, obj: word.Value, idx: u32): word.Value {
    return DispatchGet(env, obj, prop.PropertyKey.Index(i: idx), obj)
}

/// Dispatches `[[Set]]` on any object `obj` for `key` to `v` with `receiver`.
export DispatchSet(env: mut runtime.Env, obj: word.Value, key: prop.PropertyKey, v: word.Value, receiver: word.Value): word.Value {
    if IsProxy(&*env, obj) {
        return ProxySet(env, obj, key, v, receiver)
    }
    return runtime.SetProperty(env, word.RefIndex(obj), key, v, receiver)
}

/// Dispatches `[[Delete]]` on any object `obj` for `key`.
export DispatchDelete(env: mut runtime.Env, obj: word.Value, key: prop.PropertyKey): word.Value {
    if IsProxy(&*env, obj) {
        return ProxyDelete(env, obj, key)
    }
    return runtime.DeleteProperty(env, word.RefIndex(obj), key)
}

/// Dispatches `[[OwnPropertyKeys]]` on `obj`, returning a JS Array of String/Symbol keys (or `word.Exc`).
export DispatchOwnPropertyKeys(env: mut runtime.Env, obj: word.Value): word.Value {
    if IsProxy(&*env, obj) {
        return ProxyOwnPropertyKeys(env, obj)
    }
    t := runtime.ReserveTopWith(env, [obj, word.Undefined][..]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    if !NonProxyOwnKeysInto(env, &t, 0, 1) {
        return word.Exc
    }
    return t.Load(&*env.vs, 1)
}

/// Dispatches `[[Call]]` on `f` with `this` and `args`.
export DispatchCall(env: mut runtime.Env, f: word.Value, this: word.Value, args: []word.Value): word.Value {
    if IsProxy(&*env, f) {
        return ProxyCall(env, f, this, args)
    }
    return runtime.Call(env, f, this, args)
}

/// Dispatches `[[Construct]]` on `f` with `args` and `new_target`.
export DispatchConstruct(env: mut runtime.Env, f: word.Value, args: []word.Value, new_target: word.Value): word.Value {
    if IsProxy(&*env, f) {
        return ProxyConstruct(env, f, args, new_target)
    }
    return runtime.Construct(env, f, args, new_target)
}

// ============================================================================
// 10.5.1 [[GetPrototypeOf]]
// ============================================================================

const GpProxy: u64 = 0
const GpTarget: u64 = 1
const GpHandler: u64 = 2
const GpTrap: u64 = 3
const GpRes: u64 = 4
const GpCells: u64 = 5

// ECMA-262 10.5.1 [[GetPrototypeOf]] (sec-proxy-object-internal-methods-and-internal-slots-getprototypeof)
/// Implements Proxy `[[GetPrototypeOf]]` with invariant enforcement.
export ProxyGetPrototypeOf(env: mut runtime.Env, proxy: word.Value): word.Value {
    init := [proxy, word.Undefined, word.Undefined, word.Undefined, word.Undefined]
    t := runtime.ReserveTopWith(env, init[..]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return ProxyGetPrototypeOfIn(env, &t)
}

ProxyGetPrototypeOfIn(env: mut runtime.Env, t: &runtime.Temps): word.Value {
    for {
        // 1-4. ValidateNonRevokedProxy -> target, handler.
        if !ValidateNonRevokedProxy(env, t.Load(&*env.vs, GpProxy), t, GpTarget, GpHandler) {
            return word.Exc
        }
        // 5. Let trap be ? GetMethod(handler, "getPrototypeOf").
        if !GetMethod(env, t, GpHandler, GpTrap, "getPrototypeOf") {
            return word.Exc
        }
        // 6. If trap is undefined, return ? target.[[GetPrototypeOf]]().
        if word.IsUndefined(t.Load(&*env.vs, GpTrap)) {
            if IsProxy(&*env, t.Load(&*env.vs, GpTarget)) {
                t.Store(mut *env.vs, GpProxy, t.Load(&*env.vs, GpTarget))
                continue
            }
            return runtime.GetPrototypeOf(env, word.RefIndex(t.Load(&*env.vs, GpTarget)))
        }
        // 7. Let handlerProto be ? Call(trap, handler, « target »).
        hp := DispatchCall(env, t.Load(&*env.vs, GpTrap), t.Load(&*env.vs, GpHandler), [t.Load(&*env.vs, GpTarget)][..])
        if word.IsSentinel(hp) {
            return hp
        }
        t.Store(mut *env.vs, GpRes, hp)
        // 8. If handlerProto is not an Object and handlerProto is not null, throw a TypeError exception.
        if !word.IsObject(t.Load(&*env.vs, GpRes)) && !word.IsNull(t.Load(&*env.vs, GpRes)) {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "'getPrototypeOf' on proxy: trap returned neither object nor null")
        }
        // 9. Let extensibleTarget be ? IsExtensible(target).
        ext := DispatchIsExtensible(env, t.Load(&*env.vs, GpTarget))
        if word.IsSentinel(ext) {
            return ext
        }
        // 10. If extensibleTarget is true, return handlerProto.
        if ext == word.True {
            return t.Load(&*env.vs, GpRes)
        }
        // 11. Let targetProto be ? target.[[GetPrototypeOf]]().
        tp := DispatchGetPrototypeOf(env, t.Load(&*env.vs, GpTarget))
        if word.IsSentinel(tp) {
            return tp
        }
        // 12. If SameValue(handlerProto, targetProto) is false, throw a TypeError exception.
        if tp != t.Load(&*env.vs, GpRes) {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "'getPrototypeOf' on proxy: trap returned a prototype that does not match non-extensible target")
        }
        // 13. Return handlerProto.
        return t.Load(&*env.vs, GpRes)
    }
}

// ============================================================================
// 10.5.2 [[SetPrototypeOf]]
// ============================================================================

const SpProxy: u64 = 0
const SpProto: u64 = 1
const SpTarget: u64 = 2
const SpHandler: u64 = 3
const SpTrap: u64 = 4
const SpCells: u64 = 5

// ECMA-262 10.5.2 [[SetPrototypeOf]] (sec-proxy-object-internal-methods-and-internal-slots-setprototypeof-v)
/// Implements Proxy `[[SetPrototypeOf]]` with invariant enforcement.
export ProxySetPrototypeOf(env: mut runtime.Env, proxy: word.Value, v: word.Value): word.Value {
    init := [proxy, v, word.Undefined, word.Undefined, word.Undefined]
    t := runtime.ReserveTopWith(env, init[..]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return ProxySetPrototypeOfIn(env, &t)
}

ProxySetPrototypeOfIn(env: mut runtime.Env, t: &runtime.Temps): word.Value {
    for {
        // 1-4. ValidateNonRevokedProxy.
        if !ValidateNonRevokedProxy(env, t.Load(&*env.vs, SpProxy), t, SpTarget, SpHandler) {
            return word.Exc
        }
        // 5. Let trap be ? GetMethod(handler, "setPrototypeOf").
        if !GetMethod(env, t, SpHandler, SpTrap, "setPrototypeOf") {
            return word.Exc
        }
        // 6. If trap is undefined, return ? target.[[SetPrototypeOf]](V).
        if word.IsUndefined(t.Load(&*env.vs, SpTrap)) {
            if IsProxy(&*env, t.Load(&*env.vs, SpTarget)) {
                t.Store(mut *env.vs, SpProxy, t.Load(&*env.vs, SpTarget))
                continue
            }
            return runtime.SetPrototypeOf(env, word.RefIndex(t.Load(&*env.vs, SpTarget)), t.Load(&*env.vs, SpProto))
        }
        // 7. Let booleanTrapResult be ToBoolean(? Call(trap, handler, « target, V »)).
        raw := DispatchCall(env, t.Load(&*env.vs, SpTrap), t.Load(&*env.vs, SpHandler), [t.Load(&*env.vs, SpTarget), t.Load(&*env.vs, SpProto)][..])
        if word.IsSentinel(raw) {
            return raw
        }
        // 8. If booleanTrapResult is false, return false.
        if runtime.ToBoolean(env, raw) == word.False {
            return word.False
        }
        // 9. Let extensibleTarget be ? IsExtensible(target).
        ext := DispatchIsExtensible(env, t.Load(&*env.vs, SpTarget))
        if word.IsSentinel(ext) {
            return ext
        }
        // 10. If extensibleTarget is true, return true.
        if ext == word.True {
            return word.True
        }
        // 11. Let targetProto be ? target.[[GetPrototypeOf]]().
        tp := DispatchGetPrototypeOf(env, t.Load(&*env.vs, SpTarget))
        if word.IsSentinel(tp) {
            return tp
        }
        // 12. If SameValue(V, targetProto) is false, throw a TypeError exception.
        if tp != t.Load(&*env.vs, SpProto) {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "'setPrototypeOf' on proxy: trap returned truthy for non-extensible target with different prototype")
        }
        // 13. Return true.
        return word.True
    }
}

// ============================================================================
// 10.5.3 [[IsExtensible]]
// ============================================================================

const IeProxy: u64 = 0
const IeTarget: u64 = 1
const IeHandler: u64 = 2
const IeTrap: u64 = 3
const IeCells: u64 = 4

// ECMA-262 10.5.3 [[IsExtensible]] (sec-proxy-object-internal-methods-and-internal-slots-isextensible)
/// Implements Proxy `[[IsExtensible]]` with invariant enforcement.
export ProxyIsExtensible(env: mut runtime.Env, proxy: word.Value): word.Value {
    init := [proxy, word.Undefined, word.Undefined, word.Undefined]
    t := runtime.ReserveTopWith(env, init[..]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return ProxyIsExtensibleIn(env, &t)
}

ProxyIsExtensibleIn(env: mut runtime.Env, t: &runtime.Temps): word.Value {
    for {
        // 1-4. ValidateNonRevokedProxy.
        if !ValidateNonRevokedProxy(env, t.Load(&*env.vs, IeProxy), t, IeTarget, IeHandler) {
            return word.Exc
        }
        // 5. Let trap be ? GetMethod(handler, "isExtensible").
        if !GetMethod(env, t, IeHandler, IeTrap, "isExtensible") {
            return word.Exc
        }
        // 6. If trap is undefined, return ? IsExtensible(target).
        if word.IsUndefined(t.Load(&*env.vs, IeTrap)) {
            if IsProxy(&*env, t.Load(&*env.vs, IeTarget)) {
                t.Store(mut *env.vs, IeProxy, t.Load(&*env.vs, IeTarget))
                continue
            }
            return runtime.IsExtensible(env, word.RefIndex(t.Load(&*env.vs, IeTarget)))
        }
        // 7. Let booleanTrapResult be ToBoolean(? Call(trap, handler, « target »)).
        raw := DispatchCall(env, t.Load(&*env.vs, IeTrap), t.Load(&*env.vs, IeHandler), [t.Load(&*env.vs, IeTarget)][..])
        if word.IsSentinel(raw) {
            return raw
        }
        t.Store(mut *env.vs, IeTrap, runtime.ToBoolean(env, raw))
        // 8. Let targetResult be ? IsExtensible(target).
        tgt_bool := DispatchIsExtensible(env, t.Load(&*env.vs, IeTarget))
        if word.IsSentinel(tgt_bool) {
            return tgt_bool
        }
        // 9. If booleanTrapResult is not targetResult, throw a TypeError exception.
        if t.Load(&*env.vs, IeTrap) != tgt_bool {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "'isExtensible' on proxy: trap result does not match target extensibility")
        }
        // 10. Return booleanTrapResult.
        return t.Load(&*env.vs, IeTrap)
    }
}

// ============================================================================
// 10.5.4 [[PreventExtensions]]
// ============================================================================

const PeProxy: u64 = 0
const PeTarget: u64 = 1
const PeHandler: u64 = 2
const PeTrap: u64 = 3
const PeCells: u64 = 4

// ECMA-262 10.5.4 [[PreventExtensions]] (sec-proxy-object-internal-methods-and-internal-slots-preventextensions)
/// Implements Proxy `[[PreventExtensions]]` with invariant enforcement.
export ProxyPreventExtensions(env: mut runtime.Env, proxy: word.Value): word.Value {
    init := [proxy, word.Undefined, word.Undefined, word.Undefined]
    t := runtime.ReserveTopWith(env, init[..]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return ProxyPreventExtensionsIn(env, &t)
}

ProxyPreventExtensionsIn(env: mut runtime.Env, t: &runtime.Temps): word.Value {
    for {
        // 1-4. ValidateNonRevokedProxy.
        if !ValidateNonRevokedProxy(env, t.Load(&*env.vs, PeProxy), t, PeTarget, PeHandler) {
            return word.Exc
        }
        // 5. Let trap be ? GetMethod(handler, "preventExtensions").
        if !GetMethod(env, t, PeHandler, PeTrap, "preventExtensions") {
            return word.Exc
        }
        // 6. If trap is undefined, return ? target.[[PreventExtensions]]().
        if word.IsUndefined(t.Load(&*env.vs, PeTrap)) {
            if IsProxy(&*env, t.Load(&*env.vs, PeTarget)) {
                t.Store(mut *env.vs, PeProxy, t.Load(&*env.vs, PeTarget))
                continue
            }
            return runtime.PreventExtensions(env, word.RefIndex(t.Load(&*env.vs, PeTarget)))
        }
        // 7. Let booleanTrapResult be ToBoolean(? Call(trap, handler, « target »)).
        raw := DispatchCall(env, t.Load(&*env.vs, PeTrap), t.Load(&*env.vs, PeHandler), [t.Load(&*env.vs, PeTarget)][..])
        if word.IsSentinel(raw) {
            return raw
        }
        if runtime.ToBoolean(env, raw) == word.False {
            return word.False
        }
        // 8. If booleanTrapResult is true: a. Let extensibleTarget be ? IsExtensible(target). b. If true, throw TypeError.
        ext := DispatchIsExtensible(env, t.Load(&*env.vs, PeTarget))
        if word.IsSentinel(ext) {
            return ext
        }
        if ext == word.True {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "'preventExtensions' on proxy: trap returned truthy but target is extensible")
        }
        // 9. Return booleanTrapResult.
        return word.True
    }
}

// ============================================================================
// 10.5.5 [[GetOwnProperty]]
// ============================================================================

const GoProxy: u64 = 0
const GoKeyWord: u64 = 1
const GoKeyJs: u64 = 2
const GoTarget: u64 = 3
const GoHandler: u64 = 4
const GoTrap: u64 = 5
const GoTrapRes: u64 = 6
const GoTgtDescBlock: u64 = 7
const GoResDescBlock: u64 = 11
const GoCells: u64 = 15

// ECMA-262 10.5.5 [[GetOwnProperty]] (sec-proxy-object-internal-methods-and-internal-slots-getownproperty-p)
/// Implements Proxy `[[GetOwnProperty]]` with full invariant enforcement.
/// On `Found`, descriptor values are copied into `caller_t` at `out_desc_block`.
export ProxyGetOwnProperty(
    env: mut runtime.Env,
    caller_t: &runtime.Temps,
    out_desc_block: u64,
    proxy: word.Value,
    key: prop.PropertyKey,
): OwnPropResult {
    kw := object.KeyWord(key)
    init := [
        proxy,
        kw,
        word.Undefined,
        word.Undefined,
        word.Undefined,
        word.Undefined,
        word.Undefined,
        word.Undefined,
        word.Undefined,
        word.Undefined,
        word.Undefined,
        word.Undefined,
        word.Undefined,
        word.Undefined,
        word.Undefined,
    ]
    t := runtime.ReserveTopWith(env, init[..]) else {
        return OwnPropResult(outcome: OwnPropOutcome.Threw, meta: EmptyDescMeta)
    }
    defer runtime.Release(env, t)
    res := ProxyGetOwnPropertyIn(env, &t)
    if res.outcome == OwnPropOutcome.Found {
        caller_t.Store(mut *env.vs, out_desc_block +% object.BlockValue, t.Load(&*env.vs, GoResDescBlock +% object.BlockValue))
        caller_t.Store(mut *env.vs, out_desc_block +% object.BlockGet, t.Load(&*env.vs, GoResDescBlock +% object.BlockGet))
        caller_t.Store(mut *env.vs, out_desc_block +% object.BlockSet, t.Load(&*env.vs, GoResDescBlock +% object.BlockSet))
    }
    return res
}

ProxyGetOwnPropertyIn(env: mut runtime.Env, t: &runtime.Temps): OwnPropResult {
    for {
        // 2-5. ValidateNonRevokedProxy.
        if !ValidateNonRevokedProxy(env, t.Load(&*env.vs, GoProxy), t, GoTarget, GoHandler) {
            return OwnPropResult(outcome: OwnPropOutcome.Threw, meta: EmptyDescMeta)
        }
        // 6. Let trap be ? GetMethod(handler, "getOwnPropertyDescriptor").
        if !GetMethod(env, t, GoHandler, GoTrap, "getOwnPropertyDescriptor") {
            return OwnPropResult(outcome: OwnPropOutcome.Threw, meta: EmptyDescMeta)
        }
        // 7. If trap is undefined, return ? target.[[GetOwnProperty]](P).
        if word.IsUndefined(t.Load(&*env.vs, GoTrap)) {
            if IsProxy(&*env, t.Load(&*env.vs, GoTarget)) {
                t.Store(mut *env.vs, GoProxy, t.Load(&*env.vs, GoTarget))
                continue
            }
            return DispatchGetOwnPropertyIn(env, t, GoResDescBlock, GoTarget, object.KeyIn(&*env, t, GoKeyWord))
        }
        key_js := KeyToJsValue(env, object.KeyIn(&*env, t, GoKeyWord))
        if word.IsSentinel(key_js) {
            return OwnPropResult(outcome: OwnPropOutcome.Threw, meta: EmptyDescMeta)
        }
        t.Store(mut *env.vs, GoKeyJs, key_js)
        // 8. Let trapResultObj be ? Call(trap, handler, « target, P »).
        trap_res := DispatchCall(env, t.Load(&*env.vs, GoTrap), t.Load(&*env.vs, GoHandler), [t.Load(&*env.vs, GoTarget), t.Load(&*env.vs, GoKeyJs)][..])
        if word.IsSentinel(trap_res) {
            return OwnPropResult(outcome: OwnPropOutcome.Threw, meta: EmptyDescMeta)
        }
        t.Store(mut *env.vs, GoTrapRes, trap_res)
        // 9. If trapResultObj is neither Object nor undefined, throw a TypeError exception.
        if !word.IsObject(t.Load(&*env.vs, GoTrapRes)) && !word.IsUndefined(t.Load(&*env.vs, GoTrapRes)) {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "'getOwnPropertyDescriptor' on proxy: trap returned neither object nor undefined")
            return OwnPropResult(outcome: OwnPropOutcome.Threw, meta: EmptyDescMeta)
        }
        // 10. Let targetDesc be ? target.[[GetOwnProperty]](P).
        tgt_res := DispatchGetOwnPropertyIn(env, t, GoTgtDescBlock, GoTarget, object.KeyIn(&*env, t, GoKeyWord))
        if tgt_res.outcome == OwnPropOutcome.Threw {
            return OwnPropResult(outcome: OwnPropOutcome.Threw, meta: EmptyDescMeta)
        }
        tgt_found := tgt_res.outcome == OwnPropOutcome.Found
        // 11. If trapResultObj is undefined:
        if word.IsUndefined(t.Load(&*env.vs, GoTrapRes)) {
            if !tgt_found {
                return OwnPropResult(outcome: OwnPropOutcome.Absent, meta: EmptyDescMeta)
            }
            if (tgt_res.meta.attrs & shape.AttrConfigurable) == 0 {
                _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "'getOwnPropertyDescriptor' on proxy: trap returned undefined for non-configurable property")
                return OwnPropResult(outcome: OwnPropOutcome.Threw, meta: EmptyDescMeta)
            }
            ext := DispatchIsExtensible(env, t.Load(&*env.vs, GoTarget))
            if word.IsSentinel(ext) {
                return OwnPropResult(outcome: OwnPropOutcome.Threw, meta: EmptyDescMeta)
            }
            if ext == word.False {
                _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "'getOwnPropertyDescriptor' on proxy: trap returned undefined for property on non-extensible target")
                return OwnPropResult(outcome: OwnPropOutcome.Threw, meta: EmptyDescMeta)
            }
            return OwnPropResult(outcome: OwnPropOutcome.Absent, meta: EmptyDescMeta)
        }
        // 12. Let extensibleTarget be ? IsExtensible(target).
        ext := DispatchIsExtensible(env, t.Load(&*env.vs, GoTarget))
        if word.IsSentinel(ext) {
            return OwnPropResult(outcome: OwnPropOutcome.Threw, meta: EmptyDescMeta)
        }
        extensible := ext == word.True
        // 13. Let resultDesc be ? ToPropertyDescriptor(trapResultObj).
        t.Store(mut *env.vs, GoResDescBlock +% object.BlockObj, t.Load(&*env.vs, GoTrapRes))
        parsed := ProxyToPropertyDescriptor(env, t, GoResDescBlock) else {
            return OwnPropResult(outcome: OwnPropOutcome.Threw, meta: EmptyDescMeta)
        }
        // 14. Perform CompletePropertyDescriptor(resultDesc).
        completed := CompleteDescriptorMeta(parsed)
        // 15. Let valid be IsCompatiblePropertyDescriptor(extensibleTarget, resultDesc, targetDesc).
        valid := IsCompatibleDescriptor(env, extensible, t, GoResDescBlock, &completed, tgt_found, GoTgtDescBlock, &tgt_res.meta) else {
            return OwnPropResult(outcome: OwnPropOutcome.Threw, meta: EmptyDescMeta)
        }
        // 16. If valid is false, throw a TypeError exception.
        if !valid {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "'getOwnPropertyDescriptor' on proxy: trap returned incompatible descriptor")
            return OwnPropResult(outcome: OwnPropOutcome.Threw, meta: EmptyDescMeta)
        }
        // 17. If resultDesc.[[Configurable]] is false:
        if (completed.attrs & shape.AttrConfigurable) == 0 {
            if !tgt_found || (tgt_res.meta.attrs & shape.AttrConfigurable) != 0 {
                _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "'getOwnPropertyDescriptor' on proxy: cannot report non-configurable property that does not exist or is configurable on target")
                return OwnPropResult(outcome: OwnPropOutcome.Threw, meta: EmptyDescMeta)
            }
            if completed.Has(runtime.DescWritable) && (completed.attrs & shape.AttrWritable) == 0 {
                if (tgt_res.meta.attrs & shape.AttrWritable) != 0 {
                    _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "'getOwnPropertyDescriptor' on proxy: cannot report non-configurable writable property as non-writable")
                    return OwnPropResult(outcome: OwnPropOutcome.Threw, meta: EmptyDescMeta)
                }
            }
        }
        // 18. Return resultDesc.
        return OwnPropResult(outcome: OwnPropOutcome.Found, meta: completed)
    }
}

// ============================================================================
// 10.5.6 [[DefineOwnProperty]]
// ============================================================================

const DpProxy: u64 = 0
const DpKeyWord: u64 = 1
const DpKeyJs: u64 = 2
const DpTarget: u64 = 3
const DpHandler: u64 = 4
const DpTrap: u64 = 5
const DpDescBlock: u64 = 6
const DpTgtDescBlock: u64 = 10
const DpCells: u64 = 14

// ECMA-262 10.5.6 [[DefineOwnProperty]] (sec-proxy-object-internal-methods-and-internal-slots-defineownproperty-p-desc)
/// Implements Proxy `[[DefineOwnProperty]]` with full invariant enforcement.
export ProxyDefineOwnProperty(
    env: mut runtime.Env,
    caller_t: &runtime.Temps,
    in_desc_block: u64,
    proxy: word.Value,
    key: prop.PropertyKey,
    desc_meta: &runtime.PropertyDescriptor,
): word.Value {
    kw := object.KeyWord(key)
    dv := caller_t.Load(&*env.vs, in_desc_block +% object.BlockValue)
    dg := caller_t.Load(&*env.vs, in_desc_block +% object.BlockGet)
    ds := caller_t.Load(&*env.vs, in_desc_block +% object.BlockSet)
    init := [
        proxy,
        kw,
        word.Undefined,
        word.Undefined,
        word.Undefined,
        word.Undefined,
        word.Undefined,
        dv,
        dg,
        ds,
        word.Undefined,
        word.Undefined,
        word.Undefined,
        word.Undefined,
    ]
    t := runtime.ReserveTopWith(env, init[..]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return ProxyDefineOwnPropertyIn(env, &t, desc_meta)
}

ProxyDefineOwnPropertyIn(env: mut runtime.Env, t: &runtime.Temps, desc_meta: &runtime.PropertyDescriptor): word.Value {
    for {
        // 2-5. ValidateNonRevokedProxy.
        if !ValidateNonRevokedProxy(env, t.Load(&*env.vs, DpProxy), t, DpTarget, DpHandler) {
            return word.Exc
        }
        // 6. Let trap be ? GetMethod(handler, "defineProperty").
        if !GetMethod(env, t, DpHandler, DpTrap, "defineProperty") {
            return word.Exc
        }
        // 7. If trap is undefined, return ? target.[[DefineOwnProperty]](P, Desc).
        if word.IsUndefined(t.Load(&*env.vs, DpTrap)) {
            if IsProxy(&*env, t.Load(&*env.vs, DpTarget)) {
                t.Store(mut *env.vs, DpProxy, t.Load(&*env.vs, DpTarget))
                continue
            }
            d := object.Described(&*env, t, DpDescBlock, desc_meta)
            return runtime.DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, DpTarget)), object.KeyIn(&*env, t, DpKeyWord), &d)
        }
        // 8. Let descObj be FromPropertyDescriptor(Desc).
        d_cur := object.Described(&*env, t, DpDescBlock, desc_meta)
        desc_obj := object.FromPropertyDescriptor(env, t, DpDescBlock, &d_cur)
        if word.IsSentinel(desc_obj) {
            return desc_obj
        }
        key_js := KeyToJsValue(env, object.KeyIn(&*env, t, DpKeyWord))
        if word.IsSentinel(key_js) {
            return key_js
        }
        t.Store(mut *env.vs, DpKeyJs, key_js)
        // 9. Let booleanTrapResult be ToBoolean(? Call(trap, handler, « target, P, descObj »)).
        raw := DispatchCall(env, t.Load(&*env.vs, DpTrap), t.Load(&*env.vs, DpHandler), [t.Load(&*env.vs, DpTarget), t.Load(&*env.vs, DpKeyJs), t.Load(&*env.vs, DpDescBlock +% object.BlockObj)][..])
        if word.IsSentinel(raw) {
            return raw
        }
        // 10. If booleanTrapResult is false, return false.
        if runtime.ToBoolean(env, raw) == word.False {
            return word.False
        }
        // 11. Let targetDesc be ? target.[[GetOwnProperty]](P).
        tgt_res := DispatchGetOwnPropertyIn(env, t, DpTgtDescBlock, DpTarget, object.KeyIn(&*env, t, DpKeyWord))
        if tgt_res.outcome == OwnPropOutcome.Threw {
            return word.Exc
        }
        tgt_found := tgt_res.outcome == OwnPropOutcome.Found
        // 12. Let extensibleTarget be ? IsExtensible(target).
        ext := DispatchIsExtensible(env, t.Load(&*env.vs, DpTarget))
        if word.IsSentinel(ext) {
            return ext
        }
        extensible := ext == word.True
        // 13-14. Let settingConfigFalse be true if Desc has [[Configurable]] == false, else false.
        setting_config_false := desc_meta.Has(runtime.DescConfigurable) && (desc_meta.attrs & shape.AttrConfigurable) == 0
        if !tgt_found {
            // 15.a. If extensibleTarget is false, throw a TypeError exception.
            if !extensible {
                return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "'defineProperty' on proxy: trap returned truthy for defining non-existent property on non-extensible target")
            }
            // 15.b. If settingConfigFalse is true, throw a TypeError exception.
            if setting_config_false {
                return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "'defineProperty' on proxy: trap returned truthy for defining non-configurable property not on target")
            }
        } else {
            // 16.a. If IsCompatiblePropertyDescriptor(extensibleTarget, Desc, targetDesc) is false, throw TypeError.
            compat := IsCompatibleDescriptor(env, extensible, t, DpDescBlock, desc_meta, true, DpTgtDescBlock, &tgt_res.meta) else {
                return word.Exc
            }
            if !compat {
                return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "'defineProperty' on proxy: trap returned truthy for incompatible property descriptor")
            }
            // 16.b. If settingConfigFalse is true and targetDesc.[[Configurable]] is true, throw TypeError.
            if setting_config_false && (tgt_res.meta.attrs & shape.AttrConfigurable) != 0 {
                return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "'defineProperty' on proxy: cannot define configurable target property as non-configurable")
            }
            // 16.c. If targetDesc is non-configurable writable data and Desc.[[Writable]] is false, throw TypeError.
            if !runtime.IsAccessorDescriptor(&tgt_res.meta) && (tgt_res.meta.attrs & shape.AttrConfigurable) == 0 && (tgt_res.meta.attrs & shape.AttrWritable) != 0 {
                if desc_meta.Has(runtime.DescWritable) && (desc_meta.attrs & shape.AttrWritable) == 0 {
                    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "'defineProperty' on proxy: cannot define non-configurable writable target property as non-writable")
                }
            }
        }
        // 17. Return true.
        return word.True
    }
}
