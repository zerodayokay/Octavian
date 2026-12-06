// Why: Proxy exotic objects store [[ProxyTarget]] and [[ProxyHandler]] in a GC-traced cell and support revocation and callable/constructor queries.
//
// What: OffProxyTarget, OffProxyHandler, ProxyFixedEnd, IsProxy, ProxyTarget, ProxyHandler, IsCallableValue, IsConstructorValue, ValidateNonRevokedProxy, ProxyCreate, ProxyCreateIn, RevokeProxy, ProxyRevokeNative, ProxyConstructor, ProxyRevocable, and CreateRevocableProxy.
//
// How: Allocates InstanceProxy cells with traced target/handler slots, walks Proxy target chains for IsCallable/IsConstructor, and clears slots to null on revocation.

import builtins.object
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.realm
import oct_object.shape
import runtime

/// Byte offset of [[ProxyTarget]] in an `InstanceProxy` cell.
export const OffProxyTarget: u64 = 16

/// Byte offset of [[ProxyHandler]] in an `InstanceProxy` cell.
export const OffProxyHandler: u64 = 24

/// Byte offset of the end of fixed internal words in an `InstanceProxy` cell.
export const ProxyFixedEnd: u64 = 32

/// Returns true iff `v` is an Object with instance type `cell.InstanceProxy`.
export IsProxy(env: &runtime.Env, v: word.Value): bool {
    if !word.IsObject(v) {
        return false
    }
    sid := env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(v), 16)
    return env.ss.GetShape(sid).instance_type == cell.InstanceProxy
}

/// Returns the byte size of Proxy cell `p` (accounts for any attached private fields).
ProxyCellSize(h: &elements.ObjectHeap, ss: &shape.ShapeSpace, p: u32): u64 {
    rec := ss.GetShape(h.ShapeId(p))
    return cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
}

/// Returns Proxy `p`'s [[ProxyTarget]] word (`word.Null` if revoked).
export ProxyTarget(h: &elements.ObjectHeap, ss: &shape.ShapeSpace, p: u32): word.Value {
    return h.LoadValue(p, ProxyCellSize(h, ss, p), OffProxyTarget)
}

/// Returns Proxy `p`'s [[ProxyHandler]] word (`word.Null` if revoked).
export ProxyHandler(h: &elements.ObjectHeap, ss: &shape.ShapeSpace, p: u32): word.Value {
    return h.LoadValue(p, ProxyCellSize(h, ss, p), OffProxyHandler)
}

/// Returns true iff `v` is callable (ECMA-262 7.2.3 IsCallable), checking Proxy target chains
/// when `shape.RootShapeKey` has not yet recorded non-constructor callability.
export IsCallableValue(env: mut runtime.Env, v: word.Value): bool {
    t := runtime.ReserveTopWith(env, [v][..]) else {
        return false
    }
    defer runtime.Release(env, t)
    for {
        cur := t.Load(&*env.vs, 0)
        if runtime.IsCallable(env, cur) {
            return true
        }
        cur2 := t.Load(&*env.vs, 0)
        if !IsProxy(&*env, cur2) {
            return false
        }
        p := word.RefIndex(cur2)
        var h := runtime.HeapOf(mut *env.s)
        tgt := ProxyTarget(&h, env.ss, p)
        if !word.IsObject(tgt) {
            return false
        }
        t.Store(mut *env.vs, 0, tgt)
    }
}

/// Returns true iff `v` is a constructor (ECMA-262 7.2.4 IsConstructor).
export IsConstructorValue(env: mut runtime.Env, v: word.Value): bool {
    return runtime.IsConstructor(env, v)
}

// ECMA-262 10.5.14 ValidateNonRevokedProxy (sec-validatenonrevokedproxy)
/// Validates that Proxy `proxy` is not revoked and stores its [[ProxyTarget]] and [[ProxyHandler]]
/// into `t` at `slot_target` and `slot_handler`. Returns `false` with a TypeError pending if revoked.
export ValidateNonRevokedProxy(
    env: mut runtime.Env,
    proxy: word.Value,
    t: &runtime.Temps,
    slot_target: u64,
    slot_handler: u64,
): bool {
    if !IsProxy(&*env, proxy) {
        _ = runtime.InternalIn(env)
        return false
    }
    p := word.RefIndex(proxy)
    var h := runtime.HeapOf(mut *env.s)
    size := ProxyCellSize(&h, env.ss, p)
    target := h.LoadValue(p, size, OffProxyTarget)
    // 1. If proxy.[[ProxyTarget]] is null, throw a TypeError exception.
    if word.IsNull(target) || !word.IsObject(target) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot perform operation on a Proxy that has been revoked")
        return false
    }
    handler := h.LoadValue(p, size, OffProxyHandler)
    // 2. Assert: proxy.[[ProxyHandler]] is not null.
    if word.IsNull(handler) || !word.IsObject(handler) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot perform operation on a Proxy that has been revoked")
        return false
    }
    t.Store(mut *env.vs, slot_target, target)
    t.Store(mut *env.vs, slot_handler, handler)
    // 3. Return unused.
    return true
}

// ECMA-262 10.5.15 ProxyCreate (sec-proxycreate)
/// Allocates a Proxy exotic object over `target` and `handler` (rooted in `t` at `target_slot` and `handler_slot`).
/// Returns the Proxy value word, or `word.Exc` with a TypeError or storage fault pending.
export ProxyCreate(env: mut runtime.Env, target: word.Value, handler: word.Value): word.Value {
    // 1. If target is not an Object, throw a TypeError exception.
    if !word.IsObject(target) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot create proxy with a non-object as target")
    }
    // 2. If handler is not an Object, throw a TypeError exception.
    if !word.IsObject(handler) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot create proxy with a non-object as handler")
    }
    t := runtime.ReserveTopWith(env, [target, handler][..]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return ProxyCreateIn(env, &t, 0, 1)
}

/// ProxyCreate with `target` and `handler` already validated as Objects and rooted in `t` at `target_slot` and `handler_slot`.
export ProxyCreateIn(env: mut runtime.Env, t: &runtime.Temps, target_slot: u64, handler_slot: u64): word.Value {
    // 1. If target is not an Object, throw a TypeError exception.
    if !word.IsObject(t.Load(&*env.vs, target_slot)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot create proxy with a non-object as target")
    }
    // 2. If handler is not an Object, throw a TypeError exception.
    if !word.IsObject(t.Load(&*env.vs, handler_slot)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot create proxy with a non-object as handler")
    }
    // 3-7. Let P be MakeBasicObject(« [[ProxyHandler]], [[ProxyTarget]] »).
    // Step 7.a: if IsCallable(target), P has [[Call]] (preserved even after revocation via ShapeFlagCallable).
    // Step 7.b: if IsConstructor(target), P also has [[Construct]] (ShapeFlagConstructor).
    var key := shape.MakeRootShapeKey(cell.InstanceProxy, realm.ProtoNull, 0, 2, env.realm.Subspace(), 0)
    if IsConstructorValue(env, t.Load(&*env.vs, target_slot)) {
        key = key.WithConstructorTarget()
    } else if IsCallableValue(env, t.Load(&*env.vs, target_slot)) {
        key = key.WithCallableTarget()
    }
    sid := env.ss.GetOrCreateRootShape(none, key) else err {
        _ = err
        return runtime.InternalIn(env)
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    // Allocate cell first; reload target/handler from `t` after allocation so GC cannot leave stale locals.
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, closure.NoSlots[..]) else err {
        _ = err
        return runtime.InternalIn(env)
    }
    // 8. Set P.[[ProxyTarget]] to target. 9. Set P.[[ProxyHandler]] to handler.
    if !h.InitValue(o.idx, o.size, OffProxyTarget, t.Load(&*env.vs, target_slot)) || !h.InitValue(o.idx, o.size, OffProxyHandler, t.Load(&*env.vs, handler_slot)) {
        return runtime.InternalIn(env)
    }
    // 10. Return P.
    return word.EncodeObject(o.idx) else {
        runtime.InternalIn(env)
    }
}

/// Revokes Proxy `proxy` by setting its [[ProxyTarget]] and [[ProxyHandler]] slots to `null` through the write barrier.
export RevokeProxy(env: mut runtime.Env, proxy: word.Value): bool {
    if !IsProxy(&*env, proxy) {
        return false
    }
    p := word.RefIndex(proxy)
    var h := runtime.HeapOf(mut *env.s)
    size := ProxyCellSize(&h, env.ss, p)
    return h.StoreValue(p, size, OffProxyTarget, word.Null) && h.StoreValue(p, size, OffProxyHandler, word.Null)
}

/// The native implementation of a Proxy revocation function created by `Proxy.revocable`
/// (ECMA-262 28.2.2.1 step 4, sec-proxy-revocation-functions).
export ProxyRevokeNative(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let F be the active function object.
    f := runtime.CalleeArg(&*env, fp)
    if !word.IsObject(f) {
        return runtime.InternalIn(env)
    }
    f_idx := word.RefIndex(f)
    var h := runtime.HeapOf(mut *env.s)
    k := closure.CaptureCount(&h, f_idx)
    if k < 1 {
        return runtime.InternalIn(env)
    }
    // 2. Let p be F.[[RevocableProxy]].
    p := closure.LoadCapture(&h, f_idx, k, 0)
    // 3. If p is null, return undefined.
    if word.IsNull(p) {
        return word.Undefined
    }
    t := runtime.ReserveTopWith(env, [p][..]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    // 4. Set F.[[RevocableProxy]] to null.
    var h2 := runtime.HeapOf(mut *env.s)
    rec := env.ss.GetShape(h2.ShapeId(f_idx))
    f_size := closure.FunctionCellSize(k, u32(rec.inline_cap))
    if !h2.StoreValue(f_idx, f_size, closure.CaptureOffset(0), word.Null) {
        return runtime.InternalIn(env)
    }
    // 5-7. Assert p is a Proxy; set p.[[ProxyTarget]] and p.[[ProxyHandler]] to null.
    if !RevokeProxy(env, t.Load(&*env.vs, 0)) {
        return runtime.InternalIn(env)
    }
    // 8. Return undefined.
    return word.Undefined
}

/// Finds the function index of `ProxyRevokeNative` via `realm.IntrinsicId.ProxyRevoke`, falling back to
/// capture 0 of `Proxy.revocable` in isolated unit tests that do not install the realm intrinsic table.
ProxyRevokeFnIndex(env: mut runtime.Env, fp: u64): ?u32 {
    if word.IsObject(env.realm.GetIntrinsic(realm.IntrinsicId.ProxyRevoke)) {
        var h := runtime.HeapOf(mut *env.s)
        f := env.realm.GetIntrinsic(realm.IntrinsicId.ProxyRevoke)
        return some(closure.FunctionIndex(&h, word.RefIndex(f)))
    }
    callee := runtime.CalleeArg(&*env, fp)
    if !word.IsObject(callee) {
        return none
    }
    c_idx := word.RefIndex(callee)
    var h := runtime.HeapOf(mut *env.s)
    k := closure.CaptureCount(&h, c_idx)
    if k >= 1 {
        cap0 := closure.LoadCapture(&h, c_idx, k, 0)
        if word.IsInt32(cap0) && word.UnboxInt32(cap0) >= 0 {
            return some(Cast[u32](word.UnboxInt32(cap0)))
        }
    }
    return none
}

// ECMA-262 28.2.1.1 Proxy (sec-proxy-target-handler)
/// Native implementation of `new Proxy(target, handler)`.
export ProxyConstructor(env: mut runtime.Env, fp: u64): word.Value {
    // 1. If NewTarget is undefined, throw a TypeError exception.
    if word.IsUndefined(runtime.NewTargetArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Constructor Proxy requires 'new'")
    }
    // 2. Return ? ProxyCreate(target, handler).
    return ProxyCreate(env, runtime.Arg(&*env, fp, 0), runtime.Arg(&*env, fp, 1))
}

/// Temporaries for `Proxy.revocable`.
const RevTarget: u64 = 0
const RevHandler: u64 = 1
const RevProxy: u64 = 0
const RevFn: u64 = 1
const RevResult: u64 = 2
const RevCells: u64 = 3

// ECMA-262 28.2.2.1 Proxy.revocable (sec-proxy.revocable)
/// Native implementation of `Proxy.revocable(target, handler)`.
export ProxyRevocable(env: mut runtime.Env, fp: u64): word.Value {
    rev_idx := ProxyRevokeFnIndex(env, fp)
    t := runtime.Reserve(env, fp, 2, RevCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, RevTarget, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, RevHandler, runtime.Arg(&*env, fp, 1))
    return ProxyRevocableIn(env, &t, rev_idx)
}

/// Proxy.revocable steps 1-9 over `t` (`RevTarget`, `RevHandler` initialized).
ProxyRevocableIn(env: mut runtime.Env, t: &runtime.Temps, rev_idx_opt: ?u32): word.Value {
    // 1. Let p be ? ProxyCreate(target, handler).
    p := ProxyCreateIn(env, t, RevTarget, RevHandler)
    if word.IsSentinel(p) {
        return p
    }
    t.Store(mut *env.vs, RevProxy, p)
    // 2-5. CreateBuiltinFunction(revocation, 0, "", « [[RevocableProxy]] ») with [[RevocableProxy]] = p.
    rev_idx := rev_idx_opt else {
        return runtime.InternalIn(env)
    }
    return BuildRevocableResult(env, t, rev_idx)
}

/// Creates a revocable `{ proxy, revoke }` object over `target` and `handler` using revocation native `revoke_fn_idx`.
export CreateRevocableProxy(env: mut runtime.Env, target: word.Value, handler: word.Value, revoke_fn_idx: u32): word.Value {
    t := runtime.ReserveTopWith(env, [target, handler, word.Undefined][..]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return ProxyRevocableIn(env, &t, some(revoke_fn_idx))
}

/// Builds `{ proxy, revoke }` with `t[RevProxy]` already created and `rev_idx` as the revocation native index.
BuildRevocableResult(env: mut runtime.Env, t: &runtime.Temps, rev_idx: u32): word.Value {
    rev := NewRevocationFunction(env, rev_idx, t, RevProxy)
    if word.IsSentinel(rev) {
        return rev
    }
    t.Store(mut *env.vs, RevFn, rev)
    // 6. Let result be OrdinaryObjectCreate(%Object.prototype%).
    res := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(res) {
        return res
    }
    t.Store(mut *env.vs, RevResult, res)
    // 7. Perform ! CreateDataPropertyOrThrow(result, "proxy", p).
    proxy_key := object.NamedKey(env, "proxy") else {
        return word.Exc
    }
    if !object.CreateDataPropertyOrThrow(env, t.Load(&*env.vs, RevResult), proxy_key, t.Load(&*env.vs, RevProxy)) {
        return word.Exc
    }
    // 8. Perform ! CreateDataPropertyOrThrow(result, "revoke", revoker).
    revoke_key := object.NamedKey(env, "revoke") else {
        return word.Exc
    }
    if !object.CreateDataPropertyOrThrow(env, t.Load(&*env.vs, RevResult), revoke_key, t.Load(&*env.vs, RevFn)) {
        return word.Exc
    }
    // 9. Return result.
    return t.Load(&*env.vs, RevResult)
}

/// Allocates a revocation function (length 0, name "", 1 capture holding `t[proxy_slot]`).
NewRevocationFunction(env: mut runtime.Env, fn_idx: u32, t: &runtime.Temps, proxy_slot: u64): word.Value {
    root := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceMethodFunction, realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto), 2, Trunc[u8](closure.FunctionInternalWords(1)), env.realm.Subspace(), 0)) else err {
        _ = err
        return runtime.InternalIn(env)
    }
    with_length := env.ss.AddDataProperty(root, env.names.length, shape.AttrConfigurable) else err {
        _ = err
        return runtime.InternalIn(env)
    }
    sid := env.ss.AddDataProperty(with_length, env.names.name, shape.AttrConfigurable) else err {
        _ = err
        return runtime.InternalIn(env)
    }
    rec := env.ss.GetShape(sid)
    undef := [word.Undefined]
    var h := runtime.HeapOf(mut *env.s)
    f := closure.NewFunction(mut h, sid, &rec, fn_idx, word.Undefined, undef[..]) else err {
        _ = err
        return runtime.InternalIn(env)
    }
    words := closure.FunctionInternalWords(1)
    size := closure.FunctionCellSize(1, 2)
    if !h.InitValue(f, size, cell.InlineSlotOffset(words, 0), word.BoxInt32(0)) {
        return runtime.InternalIn(env)
    }
    if !h.InitValue(f, size, cell.InlineSlotOffset(words, 1), word.EncodeStringUnchecked(env.names.empty)) {
        return runtime.InternalIn(env)
    }
    if !closure.InitCapture(mut h, f, size, 0, t.Load(&*env.vs, proxy_slot)) {
        return runtime.InternalIn(env)
    }
    return word.EncodeObject(f) else {
        runtime.InternalIn(env)
    }
}
