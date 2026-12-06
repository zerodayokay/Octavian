// Why: ShadowRealm and WrappedFunction need cell layout accessors, realm switching, cross-realm error construction, and GetFunctionRealm resolution.
//
// What: Layer, SwitchEnvRealm, RestoreEnvRealm, ThrowErrorInRealm, MakeErrorObjectInRealm, WrappedNativeIndex, GetFunctionRealmId, RootProtoShapeKey, CreateShadowRealmInstance, SetShadowRealmInstanceId, MatchShadowRealmId, RequireShadowRealmId, PrototypePropKey, and CopyStringText.
//
// How: Stores the secondary realm id in a tagged InstanceGenerator cell and ensures primary-realm intrinsics are attached before leaving subspace 0.

import builtins
import builtins.proxy
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.prop
import oct_object.realm
import oct_object.shape
import runtime

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + builtins.Layer()
}

/// Instance type backing `ShadowRealm` objects (same 3-internal-word layout as `DisposableStack`).
const ShadowRealmInstanceType: u16 = cell.InstanceGenerator

/// Fixed cell size in bytes with 0 inline slots (`16 + 3 * 8 = 40`).
const ShadowRealmCellBytes: u64 = 40

/// Byte offset of raw `MagicShadowRealm | realm_id` tag (internal word 0).
const OffShadowRealmTag: u64 = 16

/// Byte offset of unused traced internal word 1 (`word.Undefined`).
const OffShadowRealmVal: u64 = 24

/// Byte offset of unused internal word 2 low half.
const OffShadowRealmRef: u64 = 32

/// Byte offset of unused internal word 2 high half.
const OffShadowRealmAux32: u64 = 36

/// High 32-bit magic prefix for `ShadowRealm` instance cells (`"LXSR"`).
const MagicShadowRealm: u64 = 0x4C58_5352_0000_0000
const MagicMask: u64 = 0xFFFF_FFFF_0000_0000

/// Switches `env.realm` and `cx.realm` to `target_realm_id`, returning the previous
/// realm id or `none` if `target_realm_id` is not owned by this agent. Ensures `AttachPrimaryRealm`
/// captures primary intrinsics before leaving subspace 0.
export SwitchEnvRealm(env: mut runtime.Env, target_realm_id: u32): ?u32 {
    if env.realm.Id() == target_realm_id {
        runtime.SyncEnvGlobalObject(env)
        return some(target_realm_id)
    }
    if env.realm.Subspace() == 0 {
        runtime.AttachPrimaryRealm(env)
    }
    prev := env.realm.SwitchActiveRealm(target_realm_id) else {
        return none
    }
    env.s.agent_cx.realm = Trunc[uint](env.realm.RecordAddr())
    runtime.SyncEnvGlobalObject(env)
    return some(prev)
}

/// Restores `env.realm` and `cx.realm` back to `prev_realm_id`.
export RestoreEnvRealm(env: mut runtime.Env, prev_realm_id: u32) {
    if env.realm.Id() != prev_realm_id {
        _ = env.realm.SwitchActiveRealm(prev_realm_id)
        env.s.agent_cx.realm = Trunc[uint](env.realm.RecordAddr())
    }
    runtime.SyncEnvGlobalObject(env)
}

/// Allocates and throws an Error of `kind` in `target_realm_id` (`[[Prototype]]` = that realm's
/// error prototype), restoring `env.realm` on exit. Returns `word.Exc` (or `word.Term` if pending).
export ThrowErrorInRealm(env: mut runtime.Env, target_realm_id: u32, kind: runtime.ErrorKind, message: str): word.Value {
    if runtime.TermPending(&*env) {
        return word.Term
    }
    if !env.realm.HasRealm(target_realm_id) || env.realm.Id() == target_realm_id {
        return runtime.ThrowIn(env, kind, message)
    }
    prev := SwitchEnvRealm(env, target_realm_id) else {
        return runtime.ThrowIn(env, kind, message)
    }
    defer RestoreEnvRealm(env, prev)
    return runtime.ThrowIn(env, kind, message)
}

/// Builds a fresh Error object of `kind` inside `target_realm_id` without modifying `cx.pending`,
/// returning `word.Undefined` only if `env` ran out of memory (`out` holds placeholder or Error).
export MakeErrorObjectInRealm(env: mut runtime.Env, target_realm_id: u32, kind: runtime.ErrorKind, message: str): word.Value {
    prev_opt := if env.realm.HasRealm(target_realm_id) && env.realm.Id() != target_realm_id {
        SwitchEnvRealm(env, target_realm_id)
    } else {
        none
    }
    defer {
        if prev := prev_opt {
            RestoreEnvRealm(env, prev)
        }
    }
    if err_obj := runtime.NewError(env, kind, message.AsBytes()) else { none } {
        return err_obj
    }
    // Fallback: create a basic Error-like or undefined sentinel handled by caller.
    if fallback_err := runtime.NewError(env, runtime.ErrorKind.TypeError, "ShadowRealm error".AsBytes()) else { none } {
        return fallback_err
    }
    return word.Undefined
}

/// Returns the trusted `WrappedFunctionCall` native index for the currently active or primary realm,
/// or `none` when the `ShadowRealm` proposal is disabled / not installed.
export WrappedNativeIndex(env: mut runtime.Env): ?u32 {
    var wf_fn := env.realm.GetIntrinsic(realm.IntrinsicId.WrappedFunctionCall)
    if !word.IsObject(wf_fn) {
        if found := env.realm.GetIntrinsicIn(env.realm.PrimaryRealmId(), realm.IntrinsicId.WrappedFunctionCall) {
            wf_fn = found
        }
    }
    if !word.IsObject(wf_fn) {
        return none
    }
    wf_idx := word.RefIndex(wf_fn)
    var h := runtime.HeapOf(mut *env.s)
    return some(closure.FunctionIndex(&h, wf_idx))
}

InspectCallableShape(env: mut runtime.Env, idx: u32): (is_bound: bool, bound_target: word.Value, subspace: u16, fn_realm_id: u32) {
    var h := runtime.HeapOf(mut *env.s)
    sid := h.ShapeId(idx)
    rec := env.ss.GetShape(sid)
    if rec.instance_type == cell.InstanceBoundFunction {
        return (is_bound: true, bound_target: exotic.BoundTarget(&h, idx), subspace: 0, fn_realm_id: 0)
    }
    var fn_rid: u32 = 0
    if cell.IsFunctionType(rec.instance_type) {
        fn_rid = closure.FunctionRealmId(&h, idx)
    }
    return (is_bound: false, bound_target: word.Undefined, subspace: rec.realm_subspace, fn_realm_id: fn_rid)
}

/// ECMA-262 7.3.24 GetFunctionRealm (esid sec-getfunctionrealm), extended for WrappedFunction exotic objects.
/// Returns the target `realm_id` or `none` with `cx.pending` set (on revoked Proxy -> `TypeError` in `err_realm_id`,
/// or `word.Term` on termination).
export GetFunctionRealmId(env: mut runtime.Env, obj_val: word.Value, err_realm_id: u32): ?u32 {
    var cur := obj_val
    wf_idx_opt := WrappedNativeIndex(env)
    var steps: u32 = 0
    for word.IsObject(cur) {
        if runtime.TermPending(&*env) {
            return none
        }
        steps = steps +% 1
        if steps > 1024 {
            _ = ThrowErrorInRealm(env, err_realm_id, runtime.ErrorKind.RangeError, "Exceeded GetFunctionRealm proxy/bind depth")
            return none
        }
        idx := word.RefIndex(cur)
        if wf_idx := wf_idx_opt {
            var wh := runtime.HeapOf(mut *env.s)
            if exotic.IsWrappedFunction(&wh, env.ss, cur, wf_idx) {
                return some(exotic.WrappedCallerRealmId(&wh, idx))
            }
        }
        info := InspectCallableShape(env, idx)
        if info.is_bound {
            cur = info.bound_target
            continue
        }
        if proxy.IsProxy(&*env, cur) {
            var hp := runtime.HeapOf(mut *env.s)
            target := proxy.ProxyTarget(&hp, env.ss, idx)
            if !word.IsObject(target) {
                _ = ThrowErrorInRealm(env, err_realm_id, runtime.ErrorKind.TypeError, "Cannot get realm of a revoked Proxy")
                return none
            }
            cur = target
            continue
        }
        if info.fn_realm_id != 0 && env.realm.HasRealm(info.fn_realm_id) {
            return some(info.fn_realm_id)
        }
        rid := env.realm.SubspaceRealmId(info.subspace)
        if rid != realm.InvalidRealmId {
            return some(rid)
        }
        return some(env.realm.Id())
    }
    return some(err_realm_id)
}

/// Resolves root shape prototype key and owner agent id for `proto` in `t[proto_slot]` with fallback `fallback`.
export RootProtoShapeKey(env: mut runtime.Env, t: &runtime.Temps, proto_slot: u64, fallback: realm.IntrinsicId): (key: u64, owner: u32) {
    proto := t.Load(&*env.vs, proto_slot)
    if word.IsObject(proto) && proto != env.realm.GetIntrinsic(fallback) {
        proto_idx := word.RefIndex(proto)
        var h := runtime.HeapOf(mut *env.s)
        info := runtime.PrototypeKey(mut h, env.ss, proto_idx) else err {
            _ = err
            return (key: realm.EncodeIntrinsicProto(fallback), owner: 0)
        }
        owner := if info.private { env.realm.AgentId() } else { u32(0) }
        return (key: info.key, owner: owner)
    }
    return (key: realm.EncodeIntrinsicProto(fallback), owner: 0)
}

/// Allocates a `ShadowRealm` object cell with prototype `t[proto_slot]`, storing `realm_id` in its
/// internal `[[ShadowRealm]]` tag word and returning the object word in `t[out_slot]`.
export CreateShadowRealmInstance(env: mut runtime.Env, t: &runtime.Temps, proto_slot: u64, realm_id: u32, out_slot: u64): word.Value {
    pk := RootProtoShapeKey(env, t, proto_slot, realm.IntrinsicId.ShadowRealmProto)
    owner_agent := if pk.owner != 0 { env.agent } else { none }
    sid := env.ss.GetOrCreateRootShape(owner_agent, shape.MakeRootShapeKey(ShadowRealmInstanceType, pk.key, 0, 3, env.realm.Subspace(), pk.owner)) else {
        return runtime.InternalIn(env)
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, closure.NoSlots[..]) else {
        return runtime.InternalIn(env)
    }
    tag := MagicShadowRealm | u64(realm_id)
    if !h.StoreRaw64(o.idx, o.size, OffShadowRealmTag, tag) || !h.InitValue(o.idx, o.size, OffShadowRealmVal, word.Undefined) || !h.StoreRaw32(o.idx, o.size, OffShadowRealmRef, 0) || !h.StoreRaw32(o.idx, o.size, OffShadowRealmAux32, 0) {
        return runtime.InternalIn(env)
    }
    v := word.EncodeObjectUnchecked(o.idx)
    t.Store(mut *env.vs, out_slot, v)
    return v
}

/// Updates the `[[ShadowRealm]]` identifier stored on `t[obj_slot]` (used when initializing after alloc).
export SetShadowRealmInstanceId(env: mut runtime.Env, obj_val: word.Value, realm_id: u32) {
    if !word.IsObject(obj_val) {
        return
    }
    obj_idx := word.RefIndex(obj_val)
    var h := runtime.HeapOf(mut *env.s)
    _ = h.StoreRaw64(obj_idx, ShadowRealmCellBytes, OffShadowRealmTag, MagicShadowRealm | u64(realm_id))
}

/// Returns the `[[ShadowRealm]]` identifier if `v` is a `ShadowRealm` object, else `none`.
export MatchShadowRealmId(env: mut runtime.Env, v: word.Value): ?u32 {
    if !word.IsObject(v) {
        return none
    }
    idx := word.RefIndex(v)
    var h := runtime.HeapOf(mut *env.s)
    if env.ss.GetShape(h.ShapeId(idx)).instance_type != ShadowRealmInstanceType {
        return none
    }
    tag := h.LoadValue(idx, ShadowRealmCellBytes, OffShadowRealmTag)
    if (tag & MagicMask) != MagicShadowRealm {
        return none
    }
    return some(Trunc[u32](tag & 0xFFFF_FFFF))
}

/// Validates `[[ShadowRealm]]` on `v`, throwing a `TypeError` in `err_realm_id` if absent.
export RequireShadowRealmId(env: mut runtime.Env, v: word.Value, err_realm_id: u32): ?u32 {
    rid := MatchShadowRealmId(env, v) else {
        _ = ThrowErrorInRealm(env, err_realm_id, runtime.ErrorKind.TypeError, "Method called on incompatible ShadowRealm receiver")
        return none
    }
    return some(rid)
}

/// Extracts `PropertyKey` for `"prototype"` in `env`'s atom table.
export PrototypePropKey(env: &runtime.Env): prop.PropertyKey {
    return prop.AtomPropertyKey(env.s.Cells(), env.names.prototype)
}

/// Reads UTF-8/WTF-8 bytes of String value `s` into an owned slice from `a`.
/// Replaces any malformed UTF-8 sequences (lone surrogates) with U+FFFD so `str` invariants hold.
export CopyStringText(env: mut runtime.Env, a: &Arena, s: word.Value): ?str from a {
    if !word.IsString(s) {
        return none
    }
    flat := env.s.Flatten(word.RefIndex(s)) else {
        return none
    }
    cl := env.s.Cells()
    span := cl.SpanOf(flat) else {
        return none
    }
    n := Cast[int](span.len)
    if n == 0 {
        return some("")
    }
    var raw := a.Slice[u8](n) else {
        return none
    }
    cl.ReadBytes(span.idx, span.size, span.off, mut raw[..])
    var ok_utf8 := true
    text := str.From(raw[..]) else err {
        _ = err
        ok_utf8 = false
        ""
    }
    if ok_utf8 {
        return some(text)
    }
    // WTF-8 fallback: copy valid UTF-8 codepoints and substitute U+FFFD (EF BF BD) for lone surrogates.
    var out := List[u8].New(a)
    var i := 0
    for i < n {
        b := raw[i]
        if b < 0x80 {
            out.Push(b) else { return none }
            i += 1
        } else if (b & 0xE0) == 0xC0 && i + 1 < n && (raw[i + 1] & 0xC0) == 0x80 {
            out.Push(b) else { return none }
            out.Push(raw[i + 1]) else { return none }
            i += 2
        } else if (b & 0xF0) == 0xE0 && i + 2 < n && (raw[i + 1] & 0xC0) == 0x80 && (raw[i + 2] & 0xC0) == 0x80 {
            is_surrogate := b == 0xED && raw[i + 1] >= 0xA0
            if is_surrogate {
                out.Push(0xEF) else { return none }
                out.Push(0xBF) else { return none }
                out.Push(0xBD) else { return none }
            } else {
                out.Push(b) else { return none }
                out.Push(raw[i + 1]) else { return none }
                out.Push(raw[i + 2]) else { return none }
            }
            i += 3
        } else if (b & 0xF8) == 0xF0 && i + 3 < n && (raw[i + 1] & 0xC0) == 0x80 && (raw[i + 2] & 0xC0) == 0x80 && (raw[i + 3] & 0xC0) == 0x80 {
            out.Push(b) else { return none }
            out.Push(raw[i + 1]) else { return none }
            out.Push(raw[i + 2]) else { return none }
            out.Push(raw[i + 3]) else { return none }
            i += 4
        } else {
            out.Push(0xEF) else { return none }
            out.Push(0xBF) else { return none }
            out.Push(0xBD) else { return none }
            i += 1
        }
    }
    var copy_buf := a.Slice[u8](out.Len()) else {
        return none
    }
    (mut copy_buf[..]).CopyFrom(out.Items())
    res := str.From(copy_buf[..]) else {
        return none
    }
    return some(res)
}
