// Why: Proxy internal methods 10.5.7-10.5.13 implement property lookup, mutation, deletion, ownKeys filtering, and call/construct forwarding.
//
// What: ProxyHasProperty, ProxyGet, ProxySet, ProxyDelete, ProxyOwnPropertyKeys, ProxyCall, ProxyCallWithArray, ProxyConstruct, and ProxyConstructWithArray.
//
// How: Split from traps.mk to keep modules concise; validates ownKeys types, duplicates, and non-configurable/non-extensible target invariants using scalar bitmaps and rooted Symbol lists.

import builtins.object
import oct_heap.word
import oct_object.prop
import oct_object.shape
import runtime

// ============================================================================
// 10.5.7 [[HasProperty]]
// ============================================================================

const HpProxy: u64 = 0
const HpKeyWord: u64 = 1
const HpKeyJs: u64 = 2
const HpTarget: u64 = 3
const HpHandler: u64 = 4
const HpTrap: u64 = 5
const HpTgtDescBlock: u64 = 6
const HpCells: u64 = 10

// ECMA-262 10.5.7 [[HasProperty]] (sec-proxy-object-internal-methods-and-internal-slots-hasproperty-p)
/// Implements Proxy `[[HasProperty]]` with invariant enforcement.
export ProxyHasProperty(env: mut runtime.Env, proxy: word.Value, key: prop.PropertyKey): word.Value {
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
    ]
    t := runtime.ReserveTopWith(env, init[..]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return ProxyHasPropertyIn(env, &t)
}

ProxyHasPropertyIn(env: mut runtime.Env, t: &runtime.Temps): word.Value {
    for {
        // 2-5. ValidateNonRevokedProxy.
        if !ValidateNonRevokedProxy(env, t.Load(&*env.vs, HpProxy), t, HpTarget, HpHandler) {
            return word.Exc
        }
        // 6. Let trap be ? GetMethod(handler, "has").
        if !GetMethod(env, t, HpHandler, HpTrap, "has") {
            return word.Exc
        }
        // 7. If trap is undefined, return ? target.[[HasProperty]](P).
        if word.IsUndefined(t.Load(&*env.vs, HpTrap)) {
            if IsProxy(&*env, t.Load(&*env.vs, HpTarget)) {
                t.Store(mut *env.vs, HpProxy, t.Load(&*env.vs, HpTarget))
                continue
            }
            return runtime.ObjectHasProperty(env, word.RefIndex(t.Load(&*env.vs, HpTarget)), object.KeyIn(&*env, t, HpKeyWord))
        }
        key_js := KeyToJsValue(env, object.KeyIn(&*env, t, HpKeyWord))
        if word.IsSentinel(key_js) {
            return key_js
        }
        t.Store(mut *env.vs, HpKeyJs, key_js)
        // 8. Let booleanTrapResult be ToBoolean(? Call(trap, handler, « target, P »)).
        raw := DispatchCall(env, t.Load(&*env.vs, HpTrap), t.Load(&*env.vs, HpHandler), [t.Load(&*env.vs, HpTarget), t.Load(&*env.vs, HpKeyJs)][..])
        if word.IsSentinel(raw) {
            return raw
        }
        if runtime.ToBoolean(env, raw) == word.True {
            return word.True
        }
        // 9. If booleanTrapResult is false: check target.[[GetOwnProperty]](P) invariants.
        tgt_res := DispatchGetOwnPropertyIn(env, t, HpTgtDescBlock, HpTarget, object.KeyIn(&*env, t, HpKeyWord))
        if tgt_res.outcome == OwnPropOutcome.Threw {
            return word.Exc
        }
        if tgt_res.outcome == OwnPropOutcome.Found {
            if (tgt_res.meta.attrs & shape.AttrConfigurable) == 0 {
                return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "'has' on proxy: trap returned falsy for non-configurable property")
            }
            ext := DispatchIsExtensible(env, t.Load(&*env.vs, HpTarget))
            if word.IsSentinel(ext) {
                return ext
            }
            if ext == word.False {
                return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "'has' on proxy: trap returned falsy for property on non-extensible target")
            }
        }
        // 10. Return booleanTrapResult (false).
        return word.False
    }
}

// ============================================================================
// 10.5.8 [[Get]]
// ============================================================================

const GetProxy: u64 = 0
const GetKeyWord: u64 = 1
const GetReceiver: u64 = 2
const GetKeyJs: u64 = 3
const GetTarget: u64 = 4
const GetHandler: u64 = 5
const GetTrap: u64 = 6
const GetTrapRes: u64 = 7
const GetTgtDescBlock: u64 = 8
const GetCells: u64 = 12

// ECMA-262 10.5.8 [[Get]] (sec-proxy-object-internal-methods-and-internal-slots-get-p-receiver)
/// Implements Proxy `[[Get]]` with invariant enforcement.
export ProxyGet(env: mut runtime.Env, proxy: word.Value, key: prop.PropertyKey, receiver: word.Value): word.Value {
    kw := object.KeyWord(key)
    init := [
        proxy,
        kw,
        receiver,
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
        return word.Exc
    }
    defer runtime.Release(env, t)
    return ProxyGetIn(env, &t)
}

ProxyGetIn(env: mut runtime.Env, t: &runtime.Temps): word.Value {
    for {
        // 2-5. ValidateNonRevokedProxy.
        if !ValidateNonRevokedProxy(env, t.Load(&*env.vs, GetProxy), t, GetTarget, GetHandler) {
            return word.Exc
        }
        // 6. Let trap be ? GetMethod(handler, "get").
        if !GetMethod(env, t, GetHandler, GetTrap, "get") {
            return word.Exc
        }
        // 7. If trap is undefined, return ? target.[[Get]](P, Receiver).
        if word.IsUndefined(t.Load(&*env.vs, GetTrap)) {
            if IsProxy(&*env, t.Load(&*env.vs, GetTarget)) {
                t.Store(mut *env.vs, GetProxy, t.Load(&*env.vs, GetTarget))
                continue
            }
            return runtime.GetProperty(env, word.RefIndex(t.Load(&*env.vs, GetTarget)), object.KeyIn(&*env, t, GetKeyWord), t.Load(&*env.vs, GetReceiver))
        }
        key_js := KeyToJsValue(env, object.KeyIn(&*env, t, GetKeyWord))
        if word.IsSentinel(key_js) {
            return key_js
        }
        t.Store(mut *env.vs, GetKeyJs, key_js)
        // 8. Let trapResult be ? Call(trap, handler, « target, P, Receiver »).
        res := DispatchCall(env, t.Load(&*env.vs, GetTrap), t.Load(&*env.vs, GetHandler), [t.Load(&*env.vs, GetTarget), t.Load(&*env.vs, GetKeyJs), t.Load(&*env.vs, GetReceiver)][..])
        if word.IsSentinel(res) {
            return res
        }
        t.Store(mut *env.vs, GetTrapRes, res)
        // 9. Let targetDesc be ? target.[[GetOwnProperty]](P).
        tgt_res := DispatchGetOwnPropertyIn(env, t, GetTgtDescBlock, GetTarget, object.KeyIn(&*env, t, GetKeyWord))
        if tgt_res.outcome == OwnPropOutcome.Threw {
            return word.Exc
        }
        // 10. If targetDesc is not undefined and targetDesc.[[Configurable]] is false:
        if tgt_res.outcome == OwnPropOutcome.Found && (tgt_res.meta.attrs & shape.AttrConfigurable) == 0 {
            if !runtime.IsAccessorDescriptor(&tgt_res.meta) && (tgt_res.meta.attrs & shape.AttrWritable) == 0 {
                // 10.a.i. If SameValue(trapResult, targetDesc.[[Value]]) is false, throw TypeError.
                same := runtime.SameValue(mut *env.s, t.Load(&*env.vs, GetTrapRes), t.Load(&*env.vs, GetTgtDescBlock +% object.BlockValue)) else {
                    return runtime.InternalIn(env)
                }
                if !same {
                    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "'get' on proxy: trap returned value different from non-configurable non-writable target property")
                }
            } else if runtime.IsAccessorDescriptor(&tgt_res.meta) && word.IsUndefined(t.Load(&*env.vs, GetTgtDescBlock +% object.BlockGet)) {
                // 10.b.i. If trapResult is not undefined, throw TypeError.
                if !word.IsUndefined(t.Load(&*env.vs, GetTrapRes)) {
                    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "'get' on proxy: trap returned non-undefined for non-configurable accessor property with undefined getter")
                }
            }
        }
        // 11. Return trapResult.
        return t.Load(&*env.vs, GetTrapRes)
    }
}

// ============================================================================
// 10.5.9 [[Set]]
// ============================================================================

const SetProxy: u64 = 0
const SetKeyWord: u64 = 1
const SetVal: u64 = 2
const SetReceiver: u64 = 3
const SetKeyJs: u64 = 4
const SetTarget: u64 = 5
const SetHandler: u64 = 6
const SetTrap: u64 = 7
const SetTgtDescBlock: u64 = 8
const SetCells: u64 = 12

// ECMA-262 10.5.9 [[Set]] (sec-proxy-object-internal-methods-and-internal-slots-set-p-v-receiver)
/// Implements Proxy `[[Set]]` with invariant enforcement.
export ProxySet(env: mut runtime.Env, proxy: word.Value, key: prop.PropertyKey, v: word.Value, receiver: word.Value): word.Value {
    kw := object.KeyWord(key)
    init := [
        proxy,
        kw,
        v,
        receiver,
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
        return word.Exc
    }
    defer runtime.Release(env, t)
    return ProxySetIn(env, &t)
}

ProxySetIn(env: mut runtime.Env, t: &runtime.Temps): word.Value {
    for {
        // 2-5. ValidateNonRevokedProxy.
        if !ValidateNonRevokedProxy(env, t.Load(&*env.vs, SetProxy), t, SetTarget, SetHandler) {
            return word.Exc
        }
        // 6. Let trap be ? GetMethod(handler, "set").
        if !GetMethod(env, t, SetHandler, SetTrap, "set") {
            return word.Exc
        }
        // 7. If trap is undefined, return ? target.[[Set]](P, V, Receiver).
        if word.IsUndefined(t.Load(&*env.vs, SetTrap)) {
            if IsProxy(&*env, t.Load(&*env.vs, SetTarget)) {
                t.Store(mut *env.vs, SetProxy, t.Load(&*env.vs, SetTarget))
                continue
            }
            return runtime.SetProperty(env, word.RefIndex(t.Load(&*env.vs, SetTarget)), object.KeyIn(&*env, t, SetKeyWord), t.Load(&*env.vs, SetVal), t.Load(&*env.vs, SetReceiver))
        }
        key_js := KeyToJsValue(env, object.KeyIn(&*env, t, SetKeyWord))
        if word.IsSentinel(key_js) {
            return key_js
        }
        t.Store(mut *env.vs, SetKeyJs, key_js)
        // 8. Let booleanTrapResult be ToBoolean(? Call(trap, handler, « target, P, V, Receiver »)).
        raw := DispatchCall(env, t.Load(&*env.vs, SetTrap), t.Load(&*env.vs, SetHandler), [t.Load(&*env.vs, SetTarget), t.Load(&*env.vs, SetKeyJs), t.Load(&*env.vs, SetVal), t.Load(&*env.vs, SetReceiver)][..])
        if word.IsSentinel(raw) {
            return raw
        }
        // 9. If booleanTrapResult is false, return false.
        if runtime.ToBoolean(env, raw) == word.False {
            return word.False
        }
        // 10. Let targetDesc be ? target.[[GetOwnProperty]](P).
        tgt_res := DispatchGetOwnPropertyIn(env, t, SetTgtDescBlock, SetTarget, object.KeyIn(&*env, t, SetKeyWord))
        if tgt_res.outcome == OwnPropOutcome.Threw {
            return word.Exc
        }
        // 11. If targetDesc is not undefined and targetDesc.[[Configurable]] is false:
        if tgt_res.outcome == OwnPropOutcome.Found && (tgt_res.meta.attrs & shape.AttrConfigurable) == 0 {
            if !runtime.IsAccessorDescriptor(&tgt_res.meta) && (tgt_res.meta.attrs & shape.AttrWritable) == 0 {
                // 11.a.i. If SameValue(V, targetDesc.[[Value]]) is false, throw TypeError.
                same := runtime.SameValue(mut *env.s, t.Load(&*env.vs, SetVal), t.Load(&*env.vs, SetTgtDescBlock +% object.BlockValue)) else {
                    return runtime.InternalIn(env)
                }
                if !same {
                    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "'set' on proxy: trap returned truthy for non-configurable non-writable target property with different value")
                }
            } else if runtime.IsAccessorDescriptor(&tgt_res.meta) && word.IsUndefined(t.Load(&*env.vs, SetTgtDescBlock +% object.BlockSet)) {
                // 11.b.i. If targetDesc.[[Set]] is undefined, throw TypeError.
                return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "'set' on proxy: trap returned truthy for non-configurable accessor property with undefined setter")
            }
        }
        // 12. Return true.
        return word.True
    }
}

// ============================================================================
// 10.5.10 [[Delete]]
// ============================================================================

const DelProxy: u64 = 0
const DelKeyWord: u64 = 1
const DelKeyJs: u64 = 2
const DelTarget: u64 = 3
const DelHandler: u64 = 4
const DelTrap: u64 = 5
const DelTgtDescBlock: u64 = 6
const DelCells: u64 = 10

// ECMA-262 10.5.10 [[Delete]] (sec-proxy-object-internal-methods-and-internal-slots-delete-p)
/// Implements Proxy `[[Delete]]` with invariant enforcement.
export ProxyDelete(env: mut runtime.Env, proxy: word.Value, key: prop.PropertyKey): word.Value {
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
    ]
    t := runtime.ReserveTopWith(env, init[..]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return ProxyDeleteIn(env, &t)
}

ProxyDeleteIn(env: mut runtime.Env, t: &runtime.Temps): word.Value {
    for {
        // 2-5. ValidateNonRevokedProxy.
        if !ValidateNonRevokedProxy(env, t.Load(&*env.vs, DelProxy), t, DelTarget, DelHandler) {
            return word.Exc
        }
        // 6. Let trap be ? GetMethod(handler, "deleteProperty").
        if !GetMethod(env, t, DelHandler, DelTrap, "deleteProperty") {
            return word.Exc
        }
        // 7. If trap is undefined, return ? target.[[Delete]](P).
        if word.IsUndefined(t.Load(&*env.vs, DelTrap)) {
            if IsProxy(&*env, t.Load(&*env.vs, DelTarget)) {
                t.Store(mut *env.vs, DelProxy, t.Load(&*env.vs, DelTarget))
                continue
            }
            return runtime.DeleteProperty(env, word.RefIndex(t.Load(&*env.vs, DelTarget)), object.KeyIn(&*env, t, DelKeyWord))
        }
        key_js := KeyToJsValue(env, object.KeyIn(&*env, t, DelKeyWord))
        if word.IsSentinel(key_js) {
            return key_js
        }
        t.Store(mut *env.vs, DelKeyJs, key_js)
        // 8. Let booleanTrapResult be ToBoolean(? Call(trap, handler, « target, P »)).
        raw := DispatchCall(env, t.Load(&*env.vs, DelTrap), t.Load(&*env.vs, DelHandler), [t.Load(&*env.vs, DelTarget), t.Load(&*env.vs, DelKeyJs)][..])
        if word.IsSentinel(raw) {
            return raw
        }
        // 9. If booleanTrapResult is false, return false.
        if runtime.ToBoolean(env, raw) == word.False {
            return word.False
        }
        // 10. Let targetDesc be ? target.[[GetOwnProperty]](P).
        tgt_res := DispatchGetOwnPropertyIn(env, t, DelTgtDescBlock, DelTarget, object.KeyIn(&*env, t, DelKeyWord))
        if tgt_res.outcome == OwnPropOutcome.Threw {
            return word.Exc
        }
        // 11. If targetDesc is undefined, return true.
        if tgt_res.outcome == OwnPropOutcome.Absent {
            return word.True
        }
        // 12. If targetDesc.[[Configurable]] is false, throw a TypeError exception.
        if (tgt_res.meta.attrs & shape.AttrConfigurable) == 0 {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "'deleteProperty' on proxy: trap returned truthy for non-configurable property")
        }
        // 13-14. Let extensibleTarget be ? IsExtensible(target). If false, throw a TypeError exception.
        ext := DispatchIsExtensible(env, t.Load(&*env.vs, DelTarget))
        if word.IsSentinel(ext) {
            return ext
        }
        if ext == word.False {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "'deleteProperty' on proxy: trap returned truthy for property on non-extensible target")
        }
        // 15. Return true.
        return word.True
    }
}

// ============================================================================
// 10.5.11 [[OwnPropertyKeys]]
// ============================================================================

const OkProxy: u64 = 0
const OkTarget: u64 = 1
const OkHandler: u64 = 2
const OkTrap: u64 = 3
const OkTrapArr: u64 = 4
const OkTrapList: u64 = 5
const OkTgtList: u64 = 6
const OkTgtDescBlock: u64 = 7
const OkCells: u64 = 11

// ECMA-262 10.5.11 [[OwnPropertyKeys]] (sec-proxy-object-internal-methods-and-internal-slots-ownpropertykeys)
/// Implements Proxy `[[OwnPropertyKeys]]` with O(N + M) hash-set duplicate, non-configurable, and non-extensible
/// invariant checks, preserving exact trap order in the returned JS Array (or `word.Exc`).
export ProxyOwnPropertyKeys(env: mut runtime.Env, proxy: word.Value): word.Value {
    init := [
        proxy,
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
        return word.Exc
    }
    defer runtime.Release(env, t)
    return ProxyOwnPropertyKeysIn(env, &t)
}

/// Writes non-Proxy `t[obj_slot]`'s own keys as a JS Array into `t[out_slot]`.
NonProxyOwnKeysInto(env: mut runtime.Env, t: &runtime.Temps, obj_slot: u64, out_slot: u64): bool {
    if !runtime.NewListIn(env, t, out_slot) {
        return false
    }
    var sc := env.scratch.Sub() else {
        _ = runtime.InternalIn(env)
        return false
    }
    defer sc.Free()
    obj_idx := word.RefIndex(t.Load(&*env.vs, obj_slot))
    keys := object.ReadOwnKeys(env, &sc, obj_idx) else {
        return false
    }
    for j in 0..keys.Len() {
        v := keys.Value(env, j)
        if word.IsSentinel(v) {
            return false
        }
        if !runtime.SetItemIn(env, t, out_slot, Trunc[u32](Cast[u64](j)), v) {
            return false
        }
    }
    return true
}

/// Encodes a canonical storage `PropertyKey` as a collision-free `u64` (tag 0 = array index, tag 1 = interned atom
/// cage index, tag 2 = pinned symbol cage index). Atoms and pinned symbols never move, and `OkTrapList` /
/// `OkTgtList` keep every referenced symbol alive across traps, so no raw heap words live in scratch.
CanonicalKeyId(pk: prop.PropertyKey): u64 {
    return match pk {
        prop.PropertyKey.Index(i) { Cast[u64](i) }
        prop.PropertyKey.Named(k) {
            tag: u64 = if word.IsSymbol(k.word) { 2 } else { 1 }
            (tag << 32) | Cast[u64](word.RefIndex(k.word))
        }
    }
}

ProxyOwnPropertyKeysIn(env: mut runtime.Env, t: &runtime.Temps): word.Value {
    for {
        // 1-4. ValidateNonRevokedProxy.
        if !ValidateNonRevokedProxy(env, t.Load(&*env.vs, OkProxy), t, OkTarget, OkHandler) {
            return word.Exc
        }
        // 5. Let trap be ? GetMethod(handler, "ownKeys").
        if !GetMethod(env, t, OkHandler, OkTrap, "ownKeys") {
            return word.Exc
        }
        // 6. If trap is undefined, return ? target.[[OwnPropertyKeys]]().
        if word.IsUndefined(t.Load(&*env.vs, OkTrap)) {
            if IsProxy(&*env, t.Load(&*env.vs, OkTarget)) {
                t.Store(mut *env.vs, OkProxy, t.Load(&*env.vs, OkTarget))
                continue
            }
            if !NonProxyOwnKeysInto(env, t, OkTarget, OkTrapList) {
                return word.Exc
            }
            return t.Load(&*env.vs, OkTrapList)
        }
        // 7. Let trapResultArray be ? Call(trap, handler, « target »).
        raw := DispatchCall(env, t.Load(&*env.vs, OkTrap), t.Load(&*env.vs, OkHandler), [t.Load(&*env.vs, OkTarget)][..])
        if word.IsSentinel(raw) {
            return raw
        }
        t.Store(mut *env.vs, OkTrapArr, raw)
        // 8. Let trapResult be ? CreateListFromArrayLike(trapResultArray, « String, Symbol »).
        if !CreateListFromArrayLikeInto(env, t, OkTrapArr, OkTrapList, true) {
            return word.Exc
        }
        m := ListLen(env, t, OkTrapList)
        // 9. If trapResult contains any duplicate entries, throw a TypeError exception (O(M) hash-set).
        var sc := env.scratch.Sub() else {
            return runtime.InternalIn(env)
        }
        defer sc.Free()
        var trap_set := Map[u64, u32].New(&sc)
        var i: u32 = 0
        for i < m {
            pk := WordToPropertyKey(env, runtime.ItemIn(env, t, OkTrapList, i)) else {
                return word.Exc
            }
            cid := CanonicalKeyId(pk)
            if trap_set.Has(&cid) {
                return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "'ownKeys' on proxy: trap returned duplicate keys")
            }
            trap_set.Set(cid, i) else {
                return runtime.InternalIn(env)
            }
            i = i +% 1
        }
        // 10. Let extensibleTarget be ? IsExtensible(target).
        ext := DispatchIsExtensible(env, t.Load(&*env.vs, OkTarget))
        if word.IsSentinel(ext) {
            return ext
        }
        extensible := ext == word.True
        // 11. Let targetKeys be ? target.[[OwnPropertyKeys]]().
        if IsProxy(&*env, t.Load(&*env.vs, OkTarget)) {
            tgt_keys := ProxyOwnPropertyKeys(env, t.Load(&*env.vs, OkTarget))
            if word.IsSentinel(tgt_keys) {
                return tgt_keys
            }
            t.Store(mut *env.vs, OkTgtList, tgt_keys)
        } else {
            if !NonProxyOwnKeysInto(env, t, OkTarget, OkTgtList) {
                return word.Exc
            }
        }
        n := ListLen(env, t, OkTgtList)
        // Scratch bitmaps and canonical key IDs (non-word scalars only, never raw heap words).
        var is_non_config := sc.Slice[bool](Cast[int](n)) else {
            return runtime.InternalIn(env)
        }
        var tgt_cids := sc.Slice[u64](Cast[int](n)) else {
            return runtime.InternalIn(env)
        }
        var matched := sc.Slice[bool](Cast[int](m)) else {
            return runtime.InternalIn(env)
        }
        for k_i in 0..Cast[int](m) {
            matched[k_i] = false
        }
        var has_non_config := false
        // 13-15. Partition targetKeys into non-configurable and configurable.
        var ti: u32 = 0
        for ti < n {
            pk := WordToPropertyKey(env, runtime.ItemIn(env, t, OkTgtList, ti)) else {
                return word.Exc
            }
            tgt_cids[Cast[int](ti)] = CanonicalKeyId(pk)
            desc := DispatchGetOwnPropertyIn(env, t, OkTgtDescBlock, OkTarget, pk)
            if desc.outcome == OwnPropOutcome.Threw {
                return word.Exc
            }
            nc := desc.outcome == OwnPropOutcome.Found && (desc.meta.attrs & shape.AttrConfigurable) == 0
            is_non_config[Cast[int](ti)] = nc
            if nc {
                has_non_config = true
            }
            ti = ti +% 1
        }
        // 16. If extensibleTarget is true and targetNonconfigurableKeys is empty, return trapResult.
        if extensible && !has_non_config {
            return t.Load(&*env.vs, OkTrapList)
        }
        // 18. For each key in targetNonconfigurableKeys: must appear in uncheckedResultKeys (O(N)).
        var matched_count: u32 = 0
        for idx in 0..Cast[int](n) {
            if !is_non_config[idx] {
                continue
            }
            cid := tgt_cids[idx]
            mi := *(trap_set.Get(&cid) else {
                return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "'ownKeys' on proxy: trap failed to include non-configurable property")
            })
            if matched[Cast[int](mi)] {
                return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "'ownKeys' on proxy: trap failed to include non-configurable property")
            }
            matched[Cast[int](mi)] = true
            matched_count = matched_count +% 1
        }
        // 19. If extensibleTarget is true, return trapResult.
        if extensible {
            return t.Load(&*env.vs, OkTrapList)
        }
        // 20. For each key in targetConfigurableKeys: must appear in uncheckedResultKeys (O(N)).
        for idx in 0..Cast[int](n) {
            if is_non_config[idx] {
                continue
            }
            cid := tgt_cids[idx]
            mi := *(trap_set.Get(&cid) else {
                return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "'ownKeys' on proxy: trap failed to include property of non-extensible target")
            })
            if matched[Cast[int](mi)] {
                return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "'ownKeys' on proxy: trap failed to include property of non-extensible target")
            }
            matched[Cast[int](mi)] = true
            matched_count = matched_count +% 1
        }
        // 21. If uncheckedResultKeys is not empty, throw a TypeError exception (O(1)).
        if matched_count != m {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "'ownKeys' on proxy: trap returned extra keys for non-extensible target")
        }
        // 22. Return trapResult (exact trap order preserved).
        return t.Load(&*env.vs, OkTrapList)
    }
}

// ============================================================================
// 10.5.12 [[Call]] & 10.5.13 [[Construct]]
// ============================================================================

const CallProxy: u64 = 0
const CallThis: u64 = 1
const CallTarget: u64 = 2
const CallHandler: u64 = 3
const CallTrap: u64 = 4
const CallArgsArr: u64 = 5
const CallCells: u64 = 6

// ECMA-262 10.5.12 [[Call]] (sec-proxy-object-internal-methods-and-internal-slots-call-thisargument-argumentslist)
/// Implements Proxy `[[Call]]` with argument rooting across trap lookup and array creation.
export ProxyCall(env: mut runtime.Env, proxy: word.Value, this: word.Value, args: []word.Value): word.Value {
    n := args.Len()
    if Cast[u64](n) + CallCells > runtime.MaxTemps {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Maximum call stack size exceeded")
    }
    init := [proxy, this, word.Undefined, word.Undefined, word.Undefined, word.Undefined]
    t := runtime.ReserveTopWith(env, init[..]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    args_t := runtime.ReserveTopWith(env, args) else {
        return word.Exc
    }
    defer runtime.Release(env, args_t)
    return ProxyCallIn(env, &t, &args_t, n)
}

/// Proxy `[[Call]]` when arguments are already rooted in `caller_t` as a JS Array at `arr_slot`.
export ProxyCallWithArray(env: mut runtime.Env, proxy: word.Value, this: word.Value, caller_t: &runtime.Temps, arr_slot: u64): word.Value {
    arr := caller_t.Load(&*env.vs, arr_slot)
    init := [proxy, this, word.Undefined, word.Undefined, word.Undefined, arr]
    t := runtime.ReserveTopWith(env, init[..]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return ProxyCallArrayIn(env, &t)
}

ProxyCallIn(env: mut runtime.Env, t: &runtime.Temps, args_t: &runtime.Temps, argc: int): word.Value {
    if !runtime.NewListIn(env, t, CallArgsArr) {
        return word.Exc
    }
    for j in 0..argc {
        if !runtime.SetItemIn(env, t, CallArgsArr, Trunc[u32](Cast[u64](j)), args_t.Load(&*env.vs, Cast[u64](j))) {
            return word.Exc
        }
    }
    return ProxyCallArrayIn(env, t)
}

ProxyCallArrayIn(env: mut runtime.Env, t: &runtime.Temps): word.Value {
    for {
        // 1-4. ValidateNonRevokedProxy.
        if !ValidateNonRevokedProxy(env, t.Load(&*env.vs, CallProxy), t, CallTarget, CallHandler) {
            return word.Exc
        }
        // 5. Let trap be ? GetMethod(handler, "apply").
        if !GetMethod(env, t, CallHandler, CallTrap, "apply") {
            return word.Exc
        }
        // 6. If trap is undefined, return ? Call(target, thisArgument, argumentsList).
        if word.IsUndefined(t.Load(&*env.vs, CallTrap)) {
            if IsProxy(&*env, t.Load(&*env.vs, CallTarget)) {
                t.Store(mut *env.vs, CallProxy, t.Load(&*env.vs, CallTarget))
                continue
            }
            return CallWithArrayArg(env, t, CallTarget, CallThis, CallArgsArr)
        }
        // 7-8. Return ? Call(trap, handler, « target, thisArgument, argArray »).
        // Clone args array so trap sees a fresh Array matching CreateArrayFromList(argumentsList).
        n := ListLen(env, t, CallArgsArr)
        if !runtime.NewListIn(env, t, CallProxy) {
            return word.Exc
        }
        var k: u32 = 0
        for k < n {
            if !runtime.SetItemIn(env, t, CallProxy, k, runtime.ItemIn(env, t, CallArgsArr, k)) {
                return word.Exc
            }
            k = k +% 1
        }
        return DispatchCall(env, t.Load(&*env.vs, CallTrap), t.Load(&*env.vs, CallHandler), [t.Load(&*env.vs, CallTarget), t.Load(&*env.vs, CallThis), t.Load(&*env.vs, CallProxy)][..])
    }
}

const CtorProxy: u64 = 0
const CtorNewTarget: u64 = 1
const CtorTarget: u64 = 2
const CtorHandler: u64 = 3
const CtorTrap: u64 = 4
const CtorArgsArr: u64 = 5
const CtorCells: u64 = 6

// ECMA-262 10.5.13 [[Construct]] (sec-proxy-object-internal-methods-and-internal-slots-construct-argumentslist-newtarget)
/// Implements Proxy `[[Construct]]` with argument rooting and non-Object return TypeError.
export ProxyConstruct(env: mut runtime.Env, proxy: word.Value, args: []word.Value, new_target: word.Value): word.Value {
    n := args.Len()
    if Cast[u64](n) + CtorCells > runtime.MaxTemps {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Maximum call stack size exceeded")
    }
    init := [proxy, new_target, word.Undefined, word.Undefined, word.Undefined, word.Undefined]
    t := runtime.ReserveTopWith(env, init[..]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    args_t := runtime.ReserveTopWith(env, args) else {
        return word.Exc
    }
    defer runtime.Release(env, args_t)
    return ProxyConstructIn(env, &t, &args_t, n)
}

/// Proxy `[[Construct]]` when arguments are already rooted in `caller_t` as a JS Array at `arr_slot`.
export ProxyConstructWithArray(env: mut runtime.Env, proxy: word.Value, caller_t: &runtime.Temps, arr_slot: u64, new_target: word.Value): word.Value {
    arr := caller_t.Load(&*env.vs, arr_slot)
    init := [proxy, new_target, word.Undefined, word.Undefined, word.Undefined, arr]
    t := runtime.ReserveTopWith(env, init[..]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return ProxyConstructArrayIn(env, &t)
}

ProxyConstructIn(env: mut runtime.Env, t: &runtime.Temps, args_t: &runtime.Temps, argc: int): word.Value {
    if !runtime.NewListIn(env, t, CtorArgsArr) {
        return word.Exc
    }
    for j in 0..argc {
        if !runtime.SetItemIn(env, t, CtorArgsArr, Trunc[u32](Cast[u64](j)), args_t.Load(&*env.vs, Cast[u64](j))) {
            return word.Exc
        }
    }
    return ProxyConstructArrayIn(env, t)
}

ProxyConstructArrayIn(env: mut runtime.Env, t: &runtime.Temps): word.Value {
    for {
        // 1-4. ValidateNonRevokedProxy.
        if !ValidateNonRevokedProxy(env, t.Load(&*env.vs, CtorProxy), t, CtorTarget, CtorHandler) {
            return word.Exc
        }
        // 5. Let trap be ? GetMethod(handler, "construct").
        if !GetMethod(env, t, CtorHandler, CtorTrap, "construct") {
            return word.Exc
        }
        // 6. If trap is undefined, return ? Construct(target, argumentsList, newTarget).
        if word.IsUndefined(t.Load(&*env.vs, CtorTrap)) {
            if IsProxy(&*env, t.Load(&*env.vs, CtorTarget)) {
                t.Store(mut *env.vs, CtorProxy, t.Load(&*env.vs, CtorTarget))
                continue
            }
            return ConstructWithArrayArg(env, t, CtorTarget, CtorArgsArr, CtorNewTarget)
        }
        // 7. Let argArray be CreateArrayFromList(argumentsList).
        n := ListLen(env, t, CtorArgsArr)
        if !runtime.NewListIn(env, t, CtorProxy) {
            return word.Exc
        }
        var k: u32 = 0
        for k < n {
            if !runtime.SetItemIn(env, t, CtorProxy, k, runtime.ItemIn(env, t, CtorArgsArr, k)) {
                return word.Exc
            }
            k = k +% 1
        }
        // 8. Let newObj be ? Call(trap, handler, « target, argArray, newTarget »).
        new_obj := DispatchCall(env, t.Load(&*env.vs, CtorTrap), t.Load(&*env.vs, CtorHandler), [t.Load(&*env.vs, CtorTarget), t.Load(&*env.vs, CtorProxy), t.Load(&*env.vs, CtorNewTarget)][..])
        if word.IsSentinel(new_obj) {
            return new_obj
        }
        // 9. If newObj is not an Object, throw a TypeError exception.
        if !word.IsObject(new_obj) {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "'construct' on proxy: trap returned non-object")
        }
        // 10. Return newObj.
        return new_obj
    }
}
