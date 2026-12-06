// Why: `"octavian:agents"` needs JS namespace objects, `Agent`/`self` handle builders, `call` payload packing, and incoming message delivery.
// What: PackCallRequest, PackNamedCallRequest, BuildAgentObject, ExtractAgentTarget, BuildOctAgentsNamespace, ExposeSelfGlobal, and DeliverDataToSelf.
// How: encodes call targets and shared/serialized arguments into wire buffers, stores agent identities in non-enumerable slots, and exposes `self` and module methods over registered HostNative offsets.

import oct_heap.halo
import oct_heap.word
import oct_object.closure
import oct_object.realm
import oct_object.shape
import runtime
import serialize

/// Packs a cross-agent `Agent.call` or `scope.run` invocation (function/name + args) into serialized wire buffers.
export PackCallRequest(
    env: mut runtime.Env,
    fn_val: word.Value,
    args: []word.Value,
    out_bytes: mut List[u8],
    out_refs: mut List[u64],
    out_blocks: mut List[u64],
): bool {
    var rsc := env.scratch.Sub() else {
        _ = runtime.InternalIn(env)
        return false
    }
    defer rsc.Free()
    var root_vals := List[word.Value].New(&rsc)
    root_vals.Push(fn_val) else { return false }
    for a in args {
        root_vals.Push(a) else { return false }
    }
    t := runtime.ReserveTopWith(env, root_vals.Items()) else { return false }
    defer runtime.Release(env, t)

    iso_fn := IsolateFunction(env, t.Load(&*env.vs, 0))
    if word.IsSentinel(iso_fn) {
        return false
    }
    if !word.IsObject(iso_fn) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "call target must be a function")
        return false
    }
    t.Store(mut *env.vs, 0, iso_fn)
    iso_w := t.Load(&*env.vs, 0)
    iso_pr := PublishToPublicRef(env, iso_w) else {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "failed to publish isolated call function")
        return false
    }
    if !WriteU8(out_bytes, CallTargetIsolatedFn) { return false }
    if !WriteU64(out_bytes, iso_pr.ToValue()) { return false }
    out_refs.Push(iso_pr.ToValue()) else { return false }
    var oh_fn := runtime.HeapOf(mut *env.s)
    iso_ref := word.RefIndex(t.Load(&*env.vs, 0))
    iso_fn_idx := closure.FunctionIndex(&oh_fn, iso_ref)
    if info := env.jobs.LookupFnBody(iso_fn_idx) {
        if !WriteU8(out_bytes, 1) { return false }
        if !WriteU32(out_bytes, info.body_id) { return false }
        sb := info.source.AsBytes()
        if !WriteU32(out_bytes, Trunc[u32](sb.Len())) { return false }
        if !WriteBytes(out_bytes, sb) { return false }
    } else {
        if !WriteU8(out_bytes, 0) { return false }
    }

    return PackCallArgs(env, &t, args.Len(), out_bytes, out_refs, out_blocks)
}

/// Encodes `(export_name, ...args)` into an `InboxRecordKind.Call` payload.
export PackNamedCallRequest(
    env: mut runtime.Env,
    name: str,
    args: []word.Value,
    out_bytes: mut List[u8],
    out_refs: mut List[u64],
    out_blocks: mut List[u64],
): bool {
    var rsc := env.scratch.Sub() else {
        _ = runtime.InternalIn(env)
        return false
    }
    defer rsc.Free()
    var root_vals := List[word.Value].New(&rsc)
    root_vals.Push(word.Undefined) else { return false }
    for a in args {
        root_vals.Push(a) else { return false }
    }
    t := runtime.ReserveTopWith(env, root_vals.Items()) else { return false }
    defer runtime.Release(env, t)

    if !WriteU8(out_bytes, CallTargetNamedExport) { return false }
    nb := name.AsBytes()
    if !WriteU32(out_bytes, Trunc[u32](nb.Len())) { return false }
    if !WriteBytes(out_bytes, nb) { return false }
    return PackCallArgs(env, &t, args.Len(), out_bytes, out_refs, out_blocks)
}

PackCallArgs(
    env: mut runtime.Env,
    t: &runtime.Temps,
    argc: int,
    out_bytes: mut List[u8],
    out_refs: mut List[u64],
    out_blocks: mut List[u64],
): bool {
    if !WriteU32(out_bytes, Trunc[u32](argc)) { return false }
    ctx := serialize.SerializeContext(
        allow_shared: true,
        allow_public_refs: true,
        cross_origin_isolated: none,
        html_cluster_key: env.realm.HtmlClusterKey(),
        target_html_cluster_key: none,
        target_oct_cluster_id: u64(env.s.c.ClusterId()),
        publish_fn: some(AgentsClusterPublish),
    )
    for i in 0..argc {
        av := t.Load(&*env.vs, Cast[u64](i + 1))
        if IsShared(&*env, av) {
            if pr := PublishToPublicRef(env, av) {
                if !WriteU8(out_bytes, CallArgPublicRef) { return false }
                if !WriteU64(out_bytes, pr.ToValue()) { return false }
                out_refs.Push(pr.ToValue()) else { return false }
                continue
            }
        }
        if !WriteU8(out_bytes, CallArgSerialized) { return false }
        var sc := env.scratch.Sub() else {
            _ = runtime.InternalIn(env)
            return false
        }
        var srec := serialize.StructuredSerializeForCluster(env, &sc, t.Load(&*env.vs, Cast[u64](i + 1)), word.Undefined, false, &ctx) else {
            sc.Free()
            return false
        }
        packed_ok := PackSerializedRecord(&*env, &srec, out_bytes, out_refs, out_blocks)
        if !packed_ok {
            srec.ReleaseSharedRefs(env)
        }
        sc.Free()
        if !packed_ok {
            return false
        }
    }
    return true
}

/// Constructs an `Agent` JS handle object pointing to `(cluster, slot, sig, name)`.
export BuildAgentObject(
    env: mut runtime.Env,
    cluster: u32,
    slot: u32,
    sig: u64,
    name: str,
): word.Value {
    obj := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(obj) {
        return obj
    }
    t := runtime.ReserveTopWith(env, [obj, word.Undefined, word.Undefined][..]) else { return word.Exc }
    defer runtime.Release(env, t)

    // Store target identity in non-enumerable, non-writable properties.
    _ = DefineDataProp(env, t.Load(&*env.vs, 0), "__oct_cluster", word.BoxInt32(Trunc[i32](cluster)), HiddenAttrs)
    _ = DefineDataProp(env, t.Load(&*env.vs, 0), "__oct_slot", word.BoxInt32(Trunc[i32](slot)), HiddenAttrs)
    _ = DefineDataProp(env, t.Load(&*env.vs, 0), "__oct_sig_lo", word.Box(U64ToF64(sig & 0xFFFF_FFFF)), HiddenAttrs)
    _ = DefineDataProp(env, t.Load(&*env.vs, 0), "__oct_sig_hi", word.Box(U64ToF64(sig >> 32)), HiddenAttrs)

    name_w := JsStr(env, name)
    if word.IsSentinel(name_w) { return name_w }
    _ = DefineDataProp(env, t.Load(&*env.vs, 0), "name", name_w, shape.AttrEnumerable)
    _ = DefineDataProp(env, t.Load(&*env.vs, 0), "id", word.Box(U64ToF64(sig)), shape.AttrEnumerable)

    f_post := MakeHostFn(env, OffsetAgentPost, "post", 2)
    if word.IsSentinel(f_post) { return f_post }
    _ = DefineDataProp(env, t.Load(&*env.vs, 0), "post", f_post, MethodAttrs)

    f_call := MakeHostFn(env, OffsetAgentCall, "call", 1)
    if word.IsSentinel(f_call) { return f_call }
    _ = DefineDataProp(env, t.Load(&*env.vs, 0), "call", f_call, MethodAttrs)

    f_term := MakeHostFn(env, OffsetAgentTerminate, "terminate", 0)
    if word.IsSentinel(f_term) { return f_term }
    _ = DefineDataProp(env, t.Load(&*env.vs, 0), "terminate", f_term, MethodAttrs)

    f_closed := MakeHostFn(env, OffsetAgentClosedGet, "get closed", 0)
    if word.IsSentinel(f_closed) { return f_closed }
    _ = DefineAccessorProp(env, t.Load(&*env.vs, 0), "closed", f_closed, word.Undefined)

    return t.Load(&*env.vs, 0)
}

U64ToF64(v: u64): f64 {
    lo := Trunc[i32](v & 0xFFFF_FFFF)
    hi := Trunc[i32](v >> 32)
    ulo := if lo < 0 { f64(lo) + 4294967296.0 } else { f64(lo) }
    uhi := if hi < 0 { f64(hi) + 4294967296.0 } else { f64(hi) }
    return uhi * 4294967296.0 + ulo
}

F64ToU64(v: f64): u64 {
    if v <= 0.0 {
        return 0
    }
    hi := Cast[u32](v / 4294967296.0)
    rem := v - f64(hi) * 4294967296.0
    lo := Cast[u32](rem)
    return (u64(hi) << 32) | u64(lo)
}

/// Reads `(cluster, slot, sig)` stored on an `Agent` JS object.
export ExtractAgentTarget(env: mut runtime.Env, obj: word.Value): ?AgentId {
    if !word.IsObject(obj) {
        return none
    }
    // Slots: 0=obj, 1=vc, 2=vs_, 3=vlo, 4=vhi
    t := runtime.ReserveTopWith(env, [obj, word.Undefined, word.Undefined, word.Undefined, word.Undefined][..]) else { return none }
    defer runtime.Release(env, t)

    ac := InternStr(env, "__oct_cluster") else { return none }
    as_ := InternStr(env, "__oct_slot") else { return none }
    alo := InternStr(env, "__oct_sig_lo") else { return none }
    ahi := InternStr(env, "__oct_sig_hi") else { return none }

    vc0 := runtime.GenericGetNamed(env, t.Load(&*env.vs, 0), ac)
    if !word.IsInt32(vc0) { return none }
    t.Store(mut *env.vs, 1, vc0)
    vs0 := runtime.GenericGetNamed(env, t.Load(&*env.vs, 0), as_)
    if !word.IsInt32(vs0) { return none }
    t.Store(mut *env.vs, 2, vs0)
    vlo0 := runtime.GenericGetNamed(env, t.Load(&*env.vs, 0), alo)
    if word.IsSentinel(vlo0) { return none }
    t.Store(mut *env.vs, 3, vlo0)
    vhi0 := runtime.GenericGetNamed(env, t.Load(&*env.vs, 0), ahi)
    if word.IsSentinel(vhi0) { return none }
    t.Store(mut *env.vs, 4, vhi0)

    vlo := t.Load(&*env.vs, 3)
    vhi := t.Load(&*env.vs, 4)
    lo_num := if word.IsInt32(vlo) { u64(Trunc[u32](word.UnboxInt32(vlo))) } else if word.IsDouble(vlo) { F64ToU64(word.UnboxDouble(vlo)) } else { return none }
    hi_num := if word.IsInt32(vhi) { u64(Trunc[u32](word.UnboxInt32(vhi))) } else if word.IsDouble(vhi) { F64ToU64(word.UnboxDouble(vhi)) } else { return none }

    vc := t.Load(&*env.vs, 1)
    vs_ := t.Load(&*env.vs, 2)
    sig := (hi_num << 32) | (lo_num & 0xFFFF_FFFF)
    return some(NewAgentId(Trunc[u32](word.UnboxInt32(vc)), Trunc[u32](word.UnboxInt32(vs_)), sig))
}

SelfNameJsStr(env: mut runtime.Env): word.Value {
    var nsc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer nsc.Free()
    var sname_buf := List[u8].New(&nsc)
    for b in env.jobs.SelfName().AsBytes() {
        sname_buf.Push(b) else { break }
    }
    sname_copy := str.From(sname_buf.Items()) else { "" }
    return JsStr(env, sname_copy)
}

/// Constructs the synthetic `"octavian:agents"` module namespace object.
export BuildOctAgentsNamespace(env: mut runtime.Env): word.Value {
    ns := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(ns) {
        return ns
    }
    // Temporaries: 0=ns, 1=Agent, 2=self_obj, 3=tmp_get, 4=tmp_set
    t := runtime.ReserveTopWith(env, [ns, word.Undefined, word.Undefined, word.Undefined, word.Undefined][..]) else { return word.Exc }
    defer runtime.Release(env, t)

    // 1. `Agent` object (`Agent.spawn(...)`).
    ag_ctor := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(ag_ctor) { return ag_ctor }
    t.Store(mut *env.vs, 1, ag_ctor)
    f_spawn := MakeHostFn(env, OffsetAgentSpawn, "spawn", 2)
    if word.IsSentinel(f_spawn) { return f_spawn }
    _ = DefineDataProp(env, t.Load(&*env.vs, 1), "spawn", f_spawn, MethodAttrs)
    _ = DefineDataProp(env, t.Load(&*env.vs, 0), "Agent", t.Load(&*env.vs, 1), ExportAttrs)

    // 2. `self` object (`id`, `name`, `onmessage` getter/setter, `close`).
    self_obj := if pin := env.jobs.SelfObjPin() {
        v := runtime.GetPinnedJobRoot(&*env, pin)
        if v != word.Undefined { v } else { runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto) }
    } else {
        runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    }
    if word.IsSentinel(self_obj) { return self_obj }
    t.Store(mut *env.vs, 2, self_obj)
    if env.jobs.SelfObjPin().IsNone() {
        if new_pin := runtime.PinJobRoot(env, t.Load(&*env.vs, 2)) {
            env.jobs.SetSelfObjPin(new_pin)
        }
    }

    sid := env.jobs.SelfId()
    _ = DefineDataProp(env, t.Load(&*env.vs, 2), "id", word.Box(U64ToF64(sid.sig)), shape.AttrEnumerable)
    sname := SelfNameJsStr(env)
    if word.IsSentinel(sname) { return sname }
    _ = DefineDataProp(env, t.Load(&*env.vs, 2), "name", sname, shape.AttrEnumerable)

    f_close := MakeHostFn(env, OffsetSelfClose, "close", 0)
    if word.IsSentinel(f_close) { return f_close }
    _ = DefineDataProp(env, t.Load(&*env.vs, 2), "close", f_close, MethodAttrs)

    f_om_get := MakeHostFn(env, OffsetSelfOnmessageGet, "get onmessage", 0)
    if word.IsSentinel(f_om_get) { return f_om_get }
    t.Store(mut *env.vs, 3, f_om_get)
    f_om_set := MakeHostFn(env, OffsetSelfOnmessageSet, "set onmessage", 1)
    if word.IsSentinel(f_om_set) { return f_om_set }
    t.Store(mut *env.vs, 4, f_om_set)
    _ = DefineAccessorProp(env, t.Load(&*env.vs, 2), "onmessage", t.Load(&*env.vs, 3), t.Load(&*env.vs, 4))
    _ = DefineDataProp(env, t.Load(&*env.vs, 0), "self", t.Load(&*env.vs, 2), ExportAttrs)

    // 3. `hardwareConcurrency`, `isShared`, `share`, `isolated`, `scope`.
    f_hc := MakeHostFn(env, OffsetHardwareConcurrency, "hardwareConcurrency", 0)
    if word.IsSentinel(f_hc) { return f_hc }
    _ = DefineDataProp(env, t.Load(&*env.vs, 0), "hardwareConcurrency", f_hc, ExportAttrs)

    f_ish := MakeHostFn(env, OffsetIsShared, "isShared", 1)
    if word.IsSentinel(f_ish) { return f_ish }
    _ = DefineDataProp(env, t.Load(&*env.vs, 0), "isShared", f_ish, ExportAttrs)

    f_sh := MakeHostFn(env, OffsetShare, "share", 1)
    if word.IsSentinel(f_sh) { return f_sh }
    _ = DefineDataProp(env, t.Load(&*env.vs, 0), "share", f_sh, ExportAttrs)

    f_iso := MakeHostFn(env, OffsetIsolated, "isolated", 1)
    if word.IsSentinel(f_iso) { return f_iso }
    _ = DefineDataProp(env, t.Load(&*env.vs, 0), "isolated", f_iso, ExportAttrs)

    f_sc := MakeHostFn(env, OffsetScope, "scope", 2)
    if word.IsSentinel(f_sc) { return f_sc }
    _ = DefineDataProp(env, t.Load(&*env.vs, 0), "scope", f_sc, ExportAttrs)

    return t.Load(&*env.vs, 0)
}

/// Builds (or retrieves) the `self` agent object and installs it as global `self` for `Agent.spawn` child scripts.
export ExposeSelfGlobal(env: mut runtime.Env): bool {
    ns := BuildOctAgentsNamespace(env)
    if word.IsSentinel(ns) {
        return false
    }
    pin := env.jobs.SelfObjPin() else { return false }
    self_val := runtime.GetPinnedJobRoot(&*env, pin)
    if !word.IsObject(self_val) {
        return false
    }
    t := runtime.ReserveTopWith(env, [self_val][..]) else { return false }
    defer runtime.Release(env, t)
    atom := InternStr(env, "self") else { return false }
    young := halo.NamesNursery(&*env.s.bt, t.Load(&*env.vs, 0))
    made := env.realm.DefineGlobalProperty(atom, t.Load(&*env.vs, 0), shape.AttrWritable | shape.AttrConfigurable, 0, 0) else {
        return false
    }
    cell_ref := made else { return false }
    if young {
        env.trusted_rem.Add(runtime.RangeGlobalDict, cell_ref.slot)
    }
    return true
}

/// Evaluates an incoming `InboxRecordKind.Data` message on `self.onmessage({ data })`.
export DeliverDataToSelf(env: mut runtime.Env, bytes: []u8): void {
    pin := env.jobs.OnmessagePin() else { return }
    handler := runtime.GetPinnedJobRoot(&*env, pin)
    t := runtime.ReserveTopWith(env, [handler, word.Undefined, word.Undefined][..]) else { return }
    defer runtime.Release(env, t)
    if !runtime.IsCallable(env, t.Load(&*env.vs, 0)) {
        return
    }

    val := DeserializePayload(env, bytes)
    if word.IsSentinel(val) {
        _ = runtime.TakePending(env)
        return
    }
    t.Store(mut *env.vs, 1, val)

    ev := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(ev) {
        _ = runtime.TakePending(env)
        return
    }
    t.Store(mut *env.vs, 2, ev)
    _ = DefineDataProp(env, t.Load(&*env.vs, 2), "data", t.Load(&*env.vs, 1), shape.AttrEnumerable | shape.AttrWritable | shape.AttrConfigurable)

    self_this := if spin := env.jobs.SelfObjPin() { runtime.GetPinnedJobRoot(&*env, spin) } else { word.Undefined }
    var args: [1]word.Value = [t.Load(&*env.vs, 2)]
    res := runtime.CallFunction(env, t.Load(&*env.vs, 0), self_this, args[..])
    if res == word.Exc {
        _ = runtime.TakePending(env)
    }
    runtime.DrainJobs(env) else {}
}

/// Result of executing an incoming `InboxRecordKind.Call` on the callee (`04 6`).
/// `immediate == true` means `reply_bytes`/`reply_refs`/`reply_blocks` hold the packed reply right away.
/// `immediate == false` means a Promise was returned and `.then` callbacks will send the reply asynchronously.
