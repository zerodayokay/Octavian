// Why: cross-agent RPC (`Agent.call`, `scope`, `scope.run`) and async reply/spawn/exit routing need GC-safe promise settlement on both caller and callee agents.
// What: CallExecResult, ExecuteCallPayload, ReadCallReplyMeta, SettleOutgoingCallReply, SettlePendingSpawn, ReadScopeId, TryFinishScope, NotifyScopeTaskSettled, HandleScopeThenSettled, JobRootTriple, JobRootQuad, PinJobRootSlot, PinPromiseTriple, PinPromiseQuad, StartScope, SettleAgentExitReply, and HandleInboxReplyRecord.
// How: compiles remote isolated functions locally per agent while sharing frozen public captures, pins Promise capability triples/quads in env.jobs across async turns, and routes reply bytes back via SvcPipe or inbox handlers.

import oct_front.lumen
import oct_front.prism
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.realm
import oct_object.shape
import runtime
import serialize

/// Outcome of executing a delivered `octavian:agents` `Agent.call` / `scope.run` request.
export struct CallExecResult {
    export immediate: bool
    export status: u8
}

/// Compiles a cross-agent `isolated(f)` source into this agent's local `CodeTable` (`env.code`) and returns a
/// local closure sharing `pub_fn`'s frozen public captures.
ResolveRemoteIsolatedTarget(env: mut runtime.Env, pub_fn: word.Value, body_id: u32, src_bytes: []u8): word.Value {
    if !word.IsObject(pub_fn) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "isolated call target is not an object")
    }
    t := runtime.ReserveTopWith(env, [pub_fn][..]) else { return word.Exc }
    defer runtime.Release(env, t)

    pub_idx0 := word.RefIndex(t.Load(&*env.vs, 0))
    var local_fn_idx: u32 = 0
    var found := false
    if cached := env.jobs.LookupRemoteIsolatedFn(pub_idx0) {
        local_fn_idx = cached
        found = true
    }
    if !found {
        var sc := env.scratch.Sub() else {
            return runtime.InternalIn(env)
        }
        defer sc.Free()
        var sbuf := sc.Slice[u8](src_bytes.Len()) else {
            return runtime.InternalIn(env)
        }
        for i in 0..src_bytes.Len() {
            sbuf[i] = src_bytes[i]
        }
        src_s := str.From(sbuf[..]) else {
            return runtime.InternalIn(env)
        }
        unit := prism.ParseScript(&sc, "<isolated>", src_s, prism.ParseOptions.Default()) else {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "isolated: failed to parse remote function source")
        }
        hs := env.script else {
            return runtime.InternalIn(env)
        }
        var no_imports: [0]lumen.ImportBindingMapEntry = []
        local_fn_idx = runtime.CompileIsolatedBody(env, &hs.code, &sc, &unit, body_id, no_imports[..]) else {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "isolated: failed to compile remote function bytecode")
        }
        env.jobs.CacheRemoteIsolatedFn(word.RefIndex(t.Load(&*env.vs, 0)), local_fn_idx)
    }

    var oh := runtime.HeapOf(mut *env.s)
    pub_idx := word.RefIndex(t.Load(&*env.vs, 0))
    psid := oh.ShapeId(pub_idx)
    prec := env.ss.GetShape(psid)
    k := Cast[int](closure.CaptureCount(&oh, pub_idx))
    if k < 0 || k > Cast[int](closure.MaxInlineCaptures) {
        return runtime.InternalIn(env)
    }
    var empty_caps: [64]word.Value = [word.Undefined; 64]
    new_idx := closure.NewFunction(mut oh, psid, &prec, local_fn_idx, word.Undefined, empty_caps[0..k]) else {
        return runtime.InternalIn(env)
    }

    // Reload public closure index after NewFunction and inside mutating loops so GC relocations stay valid.
    var oh2 := runtime.HeapOf(mut *env.s)
    p_size := closure.FunctionCellSize(Trunc[u32](k), u32(prec.inline_cap))
    in_words := u32(prec.internal_words)
    var slot_lim := u32(prec.prop_count)
    if slot_lim > u32(prec.inline_cap) {
        slot_lim = u32(prec.inline_cap)
    }
    var si: u32 = 0
    for si < slot_lim {
        off_s := cell.InlineSlotOffset(in_words, si)
        cur_p := word.RefIndex(t.Load(&*env.vs, 0))
        _ = oh2.InitValue(new_idx, p_size, off_s, oh2.LoadValue(cur_p, p_size, off_s))
        si = si +% 1
    }
    for j in 0..k {
        cur_p := word.RefIndex(t.Load(&*env.vs, 0))
        cv := closure.LoadCapture(&oh2, cur_p, Trunc[u32](k), Trunc[u32](j))
        _ = closure.InitCapture(mut oh2, new_idx, p_size, Trunc[u32](j), cv)
    }
    return word.EncodeObject(new_idx) else { runtime.InternalIn(env) }
}

/// Executes an incoming `InboxRecordKind.Call` payload (`(iso_fn, arg_count, args...)`) on the callee agent.
export ExecuteCallPayload(
    env: mut runtime.Env,
    sender: AgentId,
    call_id: u64,
    bytes: []u8,
    out_bytes: mut List[u8],
    out_refs: mut List[u64],
    out_blocks: mut List[u64],
): CallExecResult {
    var off := 0
    target_mode := BufReadU8(bytes, mut off) else {
        _ = WriteU8(out_bytes, CallReplyErr)
        return CallExecResult(immediate: true, status: CallReplyErr)
    }
    fn_root := runtime.ReserveTopWith(env, [word.Undefined][..]) else {
        _ = WriteU8(out_bytes, CallReplyErr)
        return CallExecResult(immediate: true, status: CallReplyErr)
    }
    defer runtime.Release(env, fn_root)
    if target_mode == CallTargetIsolatedFn {
        raw_fn := BufReadU64(bytes, mut off) else {
            _ = WriteU8(out_bytes, CallReplyErr)
            return CallExecResult(immediate: true, status: CallReplyErr)
        }
        fn_root.Store(mut *env.vs, 0, raw_fn)
        has_src := BufReadU8(bytes, mut off) else { u8(0) }
        if has_src != 0 {
            body_id := BufReadU32(bytes, mut off) else {
                _ = WriteU8(out_bytes, CallReplyErr)
                return CallExecResult(immediate: true, status: CallReplyErr)
            }
            slen := Cast[int](BufReadU32(bytes, mut off) else { u32(0) })
            if slen < 0 || off + slen > bytes.Len() {
                _ = WriteU8(out_bytes, CallReplyErr)
                return CallExecResult(immediate: true, status: CallReplyErr)
            }
            src_slice := bytes[off..(off + slen)]
            off += slen
            resolved_fn := ResolveRemoteIsolatedTarget(env, fn_root.Load(&*env.vs, 0), body_id, src_slice)
            if resolved_fn == word.Term {
                _ = WriteU8(out_bytes, CallReplyTerminated)
                return CallExecResult(immediate: true, status: CallReplyTerminated)
            }
            if word.IsSentinel(resolved_fn) {
                err_v := runtime.TakePending(env)
                et := runtime.ReserveTopWith(env, [err_v][..]) else {
                    _ = WriteU8(out_bytes, CallReplyErr)
                    return CallExecResult(immediate: true, status: CallReplyErr)
                }
                defer runtime.Release(env, et)
                _ = WriteU8(out_bytes, CallReplyErr)
                if !SerializeForPost(env, et.Load(&*env.vs, 0), word.Undefined, out_bytes, out_refs, out_blocks) {
                    _ = runtime.TakePending(env)
                }
                return CallExecResult(immediate: true, status: CallReplyErr)
            }
            fn_root.Store(mut *env.vs, 0, resolved_fn)
        }
    } else if target_mode == CallTargetNamedExport {
        nlen := Cast[int](BufReadU32(bytes, mut off) else {
            _ = WriteU8(out_bytes, CallReplyErr)
            return CallExecResult(immediate: true, status: CallReplyErr)
        })
        if nlen <= 0 || off + nlen > bytes.Len() {
            _ = WriteU8(out_bytes, CallReplyErr)
            return CallExecResult(immediate: true, status: CallReplyErr)
        }
        atom := env.s.InternBytes(env.atoms, bytes[off..(off + nlen)]) else {
            _ = WriteU8(out_bytes, CallReplyErr)
            return CallExecResult(immediate: true, status: CallReplyErr)
        }
        off += nlen
        gb := env.realm.GetGlobalBinding(atom)
        fn_root.Store(mut *env.vs, 0, gb.val)
        if !runtime.IsCallable(env, fn_root.Load(&*env.vs, 0)) {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "agent.call: export is not a function")
            err_v := runtime.TakePending(env)
            et := runtime.ReserveTopWith(env, [err_v][..]) else {
                _ = WriteU8(out_bytes, CallReplyErr)
                return CallExecResult(immediate: true, status: CallReplyErr)
            }
            defer runtime.Release(env, et)
            _ = WriteU8(out_bytes, CallReplyErr)
            if !SerializeForPost(env, et.Load(&*env.vs, 0), word.Undefined, out_bytes, out_refs, out_blocks) {
                _ = runtime.TakePending(env)
            }
            return CallExecResult(immediate: true, status: CallReplyErr)
        }
    } else {
        _ = WriteU8(out_bytes, CallReplyErr)
        return CallExecResult(immediate: true, status: CallReplyErr)
    }
    argc := Cast[int](BufReadU32(bytes, mut off) else { 0 })
    if argc < 0 || Cast[u64](argc) > Cast[u64](bytes.Len() - off) {
        _ = WriteU8(out_bytes, CallReplyErr)
        return CallExecResult(immediate: true, status: CallReplyErr)
    }

    // Reserve slots: 0=fn, 1=ret_or_err, 2=promise_cap_fn_tmp
    var esc := env.scratch.Sub() else {
        _ = WriteU8(out_bytes, CallReplyErr)
        return CallExecResult(immediate: true, status: CallReplyErr)
    }
    defer esc.Free()
    var init := List[word.Value].New(&esc)
    init.Push(fn_root.Load(&*env.vs, 0)) else {
        _ = WriteU8(out_bytes, CallReplyErr)
        return CallExecResult(immediate: true, status: CallReplyErr)
    }
    for _ in 0..(argc + 3) {
        init.Push(word.Undefined) else {
            _ = WriteU8(out_bytes, CallReplyErr)
            return CallExecResult(immediate: true, status: CallReplyErr)
        }
    }
    t := runtime.ReserveTopWith(env, init.Items()) else {
        _ = WriteU8(out_bytes, CallReplyErr)
        return CallExecResult(immediate: true, status: CallReplyErr)
    }
    defer runtime.Release(env, t)

    for i in 0..argc {
        kind := BufReadU8(bytes, mut off) else {
            _ = WriteU8(out_bytes, CallReplyErr)
            return CallExecResult(immediate: true, status: CallReplyErr)
        }
        if kind == CallArgPublicRef {
            pw := BufReadU64(bytes, mut off) else {
                _ = WriteU8(out_bytes, CallReplyErr)
                return CallExecResult(immediate: true, status: CallReplyErr)
            }
            t.Store(mut *env.vs, Cast[u64](1 + i), pw)
        } else {
            var dsc := env.scratch.Sub() else {
                _ = WriteU8(out_bytes, CallReplyErr)
                return CallExecResult(immediate: true, status: CallReplyErr)
            }
            var srec := UnpackSerializedRecord(&dsc, bytes, mut off) else {
                dsc.Free()
                _ = WriteU8(out_bytes, CallReplyErr)
                return CallExecResult(immediate: true, status: CallReplyErr)
            }
            ctx := serialize.SerializeContext(
                allow_shared: true,
                allow_public_refs: true,
                cross_origin_isolated: none,
                html_cluster_key: env.realm.HtmlClusterKey(),
                target_html_cluster_key: none,
                target_oct_cluster_id: u64(env.s.c.ClusterId()),
                publish_fn: some(AgentsClusterPublish),
            )
            t.Store(mut *env.vs, Cast[u64](1 + i), serialize.StructuredDeserializeWithTransferForCluster(env, &srec, &ctx).value)
            srec.ReleaseSharedRefs(env)
            dsc.Free()
            if word.IsSentinel(t.Load(&*env.vs, Cast[u64](1 + i))) {
                _ = runtime.TakePending(env)
                _ = WriteU8(out_bytes, CallReplyErr)
                return CallExecResult(immediate: true, status: CallReplyErr)
            }
        }
    }

    var arg_vals := List[word.Value].New(&esc)
    for i in 0..argc {
        arg_vals.Push(t.Load(&*env.vs, Cast[u64](1 + i))) else {
            _ = WriteU8(out_bytes, CallReplyErr)
            return CallExecResult(immediate: true, status: CallReplyErr)
        }
    }
    ret := runtime.CallFunction(env, t.Load(&*env.vs, 0), word.Undefined, arg_vals.Items())
    if ret == word.Term {
        _ = WriteU8(out_bytes, CallReplyTerminated)
        return CallExecResult(immediate: true, status: CallReplyTerminated)
    }
    if ret == word.Exc {
        err_v := runtime.TakePending(env)
        t.Store(mut *env.vs, 1, err_v)
        _ = WriteU8(out_bytes, CallReplyErr)
        if !SerializeForPost(env, t.Load(&*env.vs, 1), word.Undefined, out_bytes, out_refs, out_blocks) {
            _ = runtime.TakePending(env)
        }
        return CallExecResult(immediate: true, status: CallReplyErr)
    }

    t.Store(mut *env.vs, 1, ret)
    // If callee returned a Promise, attach async resolve/reject hooks and track for teardown step 6.
    if runtime.IsPromise(env, t.Load(&*env.vs, 1)) {
        // Reserve a small dedicated 6-slot Temps frame for PerformPromiseThen.
        pt := runtime.ReserveTop(env, 6) else {
            _ = WriteU8(out_bytes, CallReplyErr)
            return CallExecResult(immediate: true, status: CallReplyErr)
        }
        defer runtime.Release(env, pt)
        ret_w := t.Load(&*env.vs, 1)
        pt.Store(mut *env.vs, 0, ret_w)
        on_res := MakeHostFn(env, OffsetCallAsyncResolve, "callResolve", 1)
        if word.IsSentinel(on_res) {
            _ = WriteU8(out_bytes, CallReplyErr)
            return CallExecResult(immediate: true, status: CallReplyErr)
        }
        pt.Store(mut *env.vs, 1, on_res)
        AttachCallReplyMeta(env, pt.Load(&*env.vs, 1), sender, call_id)

        on_rej := MakeHostFn(env, OffsetCallAsyncReject, "callReject", 1)
        if word.IsSentinel(on_rej) {
            _ = WriteU8(out_bytes, CallReplyErr)
            return CallExecResult(immediate: true, status: CallReplyErr)
        }
        pt.Store(mut *env.vs, 2, on_rej)
        AttachCallReplyMeta(env, pt.Load(&*env.vs, 2), sender, call_id)

        pt.Store(mut *env.vs, 3, word.Undefined)
        pt.Store(mut *env.vs, 4, word.Undefined)
        pt.Store(mut *env.vs, 5, word.Undefined)
        _ = runtime.PerformPromiseThen(env, &pt, 0, 3)
        env.jobs.AddIncomingCall(runtime.IncomingCallMeta(
            call_id: call_id,
            caller_cluster: sender.cluster,
            caller_slot: sender.slot,
            caller_sig: sender.signifier,
            active: true,
        ))
        runtime.DrainJobs(env) else {}
        return CallExecResult(immediate: false, status: CallReplyOk)
    }

    _ = WriteU8(out_bytes, CallReplyOk)
    if !SerializeForPost(env, t.Load(&*env.vs, 1), word.Undefined, out_bytes, out_refs, out_blocks) {
        // Fallback: error reply if result was unserializable (DataCloneError).
        ReleasePackedBlockSharedRefs(env, out_blocks.Items())
        out_bytes.Clear()
        out_refs.Clear()
        out_blocks.Clear()
        _ = WriteU8(out_bytes, CallReplyErr)
        err_v := runtime.TakePending(env)
        if !word.IsSentinel(err_v) {
            t.Store(mut *env.vs, 1, err_v)
            if !SerializeForPost(env, t.Load(&*env.vs, 1), word.Undefined, out_bytes, out_refs, out_blocks) {
                _ = runtime.TakePending(env)
            }
        }
        return CallExecResult(immediate: true, status: CallReplyErr)
    }
    runtime.DrainJobs(env) else {}
    return CallExecResult(immediate: true, status: CallReplyOk)
}

AttachCallReplyMeta(env: mut runtime.Env, fn_obj: word.Value, sender: AgentId, call_id: u64) {
    t := runtime.ReserveTopWith(env, [fn_obj][..]) else { return }
    defer runtime.Release(env, t)
    _ = DefineDataProp(env, t.Load(&*env.vs, 0), "__c", word.BoxInt32(Trunc[i32](sender.cluster)), HiddenAttrs)
    _ = DefineDataProp(env, t.Load(&*env.vs, 0), "__s", word.BoxInt32(Trunc[i32](sender.slot)), HiddenAttrs)
    _ = DefineDataProp(env, t.Load(&*env.vs, 0), "__slo", word.Box(U64ToF64(sender.signifier & 0xFFFF_FFFF)), HiddenAttrs)
    _ = DefineDataProp(env, t.Load(&*env.vs, 0), "__shi", word.Box(U64ToF64(sender.signifier >> 32)), HiddenAttrs)
    _ = DefineDataProp(env, t.Load(&*env.vs, 0), "__cid_lo", word.Box(U64ToF64(call_id & 0xFFFF_FFFF)), HiddenAttrs)
    _ = DefineDataProp(env, t.Load(&*env.vs, 0), "__cid_hi", word.Box(U64ToF64(call_id >> 32)), HiddenAttrs)
}

/// Reads `(caller_agent_id, call_id)` attached to an async call reply callback.
export ReadCallReplyMeta(env: mut runtime.Env, fn_obj: word.Value): ?(caller: AgentId, call_id: u64) {
    if !word.IsObject(fn_obj) {
        return none
    }
    // Slots: 0=fn_obj, 1=vc, 2=vs_, 3=vslo, 4=vshi, 5=vclo, 6=vchi
    t := runtime.ReserveTopWith(env, [fn_obj, word.Undefined, word.Undefined, word.Undefined, word.Undefined, word.Undefined, word.Undefined][..]) else { return none }
    defer runtime.Release(env, t)
    c := InternStr(env, "__c") else { return none }
    s := InternStr(env, "__s") else { return none }
    slo := InternStr(env, "__slo") else { return none }
    shi := InternStr(env, "__shi") else { return none }
    clo := InternStr(env, "__cid_lo") else { return none }
    chi := InternStr(env, "__cid_hi") else { return none }

    vc0 := runtime.GenericGetNamed(env, t.Load(&*env.vs, 0), c)
    t.Store(mut *env.vs, 1, vc0)
    vs0 := runtime.GenericGetNamed(env, t.Load(&*env.vs, 0), s)
    t.Store(mut *env.vs, 2, vs0)
    if !word.IsInt32(t.Load(&*env.vs, 1)) || !word.IsInt32(t.Load(&*env.vs, 2)) { return none }
    vslo0 := runtime.GenericGetNamed(env, t.Load(&*env.vs, 0), slo)
    t.Store(mut *env.vs, 3, vslo0)
    vshi0 := runtime.GenericGetNamed(env, t.Load(&*env.vs, 0), shi)
    t.Store(mut *env.vs, 4, vshi0)
    vclo0 := runtime.GenericGetNamed(env, t.Load(&*env.vs, 0), clo)
    t.Store(mut *env.vs, 5, vclo0)
    vchi0 := runtime.GenericGetNamed(env, t.Load(&*env.vs, 0), chi)
    t.Store(mut *env.vs, 6, vchi0)

    vslo := t.Load(&*env.vs, 3)
    vshi := t.Load(&*env.vs, 4)
    vclo := t.Load(&*env.vs, 5)
    vchi := t.Load(&*env.vs, 6)
    val_slo := if word.IsInt32(vslo) { u64(Trunc[u32](word.UnboxInt32(vslo))) } else if word.IsDouble(vslo) { F64ToU64(word.UnboxDouble(vslo)) } else { return none }
    val_shi := if word.IsInt32(vshi) { u64(Trunc[u32](word.UnboxInt32(vshi))) } else if word.IsDouble(vshi) { F64ToU64(word.UnboxDouble(vshi)) } else { return none }
    val_clo := if word.IsInt32(vclo) { u64(Trunc[u32](word.UnboxInt32(vclo))) } else if word.IsDouble(vclo) { F64ToU64(word.UnboxDouble(vclo)) } else { return none }
    val_chi := if word.IsInt32(vchi) { u64(Trunc[u32](word.UnboxInt32(vchi))) } else if word.IsDouble(vchi) { F64ToU64(word.UnboxDouble(vchi)) } else { return none }

    vc := t.Load(&*env.vs, 1)
    vs_ := t.Load(&*env.vs, 2)
    caller := NewAgentId(Trunc[u32](word.UnboxInt32(vc)), Trunc[u32](word.UnboxInt32(vs_)), (val_shi << 32) | (val_slo & 0xFFFF_FFFF))
    cid := (val_chi << 32) | (val_clo & 0xFFFF_FFFF)
    return some((caller: caller, call_id: cid))
}

/// Settles a pending outgoing `agent.call` (or `scope.run`) Promise when `InboxRecordKind.Reply` arrives (`04 6`, `04 17 step 6`).
/// Returns `some(scope_id)` if this call belonged to a `scope`, or `none`.
export SettleOutgoingCallReply(env: mut runtime.Env, call_id: u64, bytes: []u8): ?u64 {
    meta := env.jobs.TakePendingCall(call_id) else { return none }
    p := runtime.GetPinnedJobRoot(&*env, meta.promise_pin)
    res_fn := runtime.GetPinnedJobRoot(&*env, meta.resolve_pin)
    rej_fn := runtime.GetPinnedJobRoot(&*env, meta.reject_pin)

    // Clear pinned slots right after loading into Temps so the Promise can be collected after settlement.
    t := runtime.ReserveTopWith(env, [p, res_fn, rej_fn, word.Undefined][..]) else {
        runtime.UnpinJobRoot(env, meta.promise_pin)
        runtime.UnpinJobRoot(env, meta.resolve_pin)
        runtime.UnpinJobRoot(env, meta.reject_pin)
        if meta.scope_id != 0 {
            NotifyScopeTaskSettled(env, meta.scope_id, false, word.Undefined)
            return some(meta.scope_id)
        }
        return none
    }
    defer runtime.Release(env, t)
    runtime.UnpinJobRoot(env, meta.promise_pin)
    runtime.UnpinJobRoot(env, meta.resolve_pin)
    runtime.UnpinJobRoot(env, meta.reject_pin)

    var off := 0
    status := BufReadU8(bytes, mut off) else { CallReplyErr }
    if status == CallReplyTerminated {
        err_v := CreateAgentTerminatedError(env)
        t.Store(mut *env.vs, 3, err_v)
        _ = runtime.CapReject(env, &t, 0, t.Load(&*env.vs, 3))
        if meta.scope_id != 0 {
            NotifyScopeTaskSettled(env, meta.scope_id, false, t.Load(&*env.vs, 3))
        }
        runtime.DrainJobs(env) else {}
        return if meta.scope_id != 0 { some(meta.scope_id) } else { none }
    }
    if off < bytes.Len() {
        val := DeserializePayload(env, bytes[off..])
        if word.IsSentinel(val) {
            err_v := runtime.TakePending(env)
            t.Store(mut *env.vs, 3, err_v)
            _ = runtime.CapReject(env, &t, 0, t.Load(&*env.vs, 3))
            if meta.scope_id != 0 {
                NotifyScopeTaskSettled(env, meta.scope_id, false, t.Load(&*env.vs, 3))
            }
            runtime.DrainJobs(env) else {}
            return if meta.scope_id != 0 { some(meta.scope_id) } else { none }
        }
        t.Store(mut *env.vs, 3, val)
    } else {
        t.Store(mut *env.vs, 3, word.Undefined)
    }
    var settled_ok := false
    if status == CallReplyOk {
        settled_ok = true
        _ = runtime.CapResolve(env, &t, 0, t.Load(&*env.vs, 3))
    } else {
        _ = runtime.CapReject(env, &t, 0, t.Load(&*env.vs, 3))
    }
    if meta.scope_id != 0 {
        NotifyScopeTaskSettled(env, meta.scope_id, settled_ok, t.Load(&*env.vs, 3))
    }
    runtime.DrainJobs(env) else {}
    return if meta.scope_id != 0 { some(meta.scope_id) } else { none }
}

/// Settles a pending `Agent.spawn` Promise when the spawned agent finishes initial evaluation (`04 6`).
export SettlePendingSpawn(env: mut runtime.Env, spawn_id: u64, ok: bool, err_type: str, err_text: str): void {
    meta := env.jobs.TakePendingSpawn(spawn_id) else { return }
    p := runtime.GetPinnedJobRoot(&*env, meta.promise_pin)
    res_fn := runtime.GetPinnedJobRoot(&*env, meta.resolve_pin)
    rej_fn := runtime.GetPinnedJobRoot(&*env, meta.reject_pin)
    ag_obj := runtime.GetPinnedJobRoot(&*env, meta.agent_obj_pin)

    t := runtime.ReserveTopWith(env, [p, res_fn, rej_fn, ag_obj, word.Undefined][..]) else {
        runtime.UnpinJobRoot(env, meta.promise_pin)
        runtime.UnpinJobRoot(env, meta.resolve_pin)
        runtime.UnpinJobRoot(env, meta.reject_pin)
        runtime.UnpinJobRoot(env, meta.agent_obj_pin)
        return
    }
    defer runtime.Release(env, t)
    runtime.UnpinJobRoot(env, meta.promise_pin)
    runtime.UnpinJobRoot(env, meta.resolve_pin)
    runtime.UnpinJobRoot(env, meta.reject_pin)
    runtime.UnpinJobRoot(env, meta.agent_obj_pin)

    if ok {
        _ = runtime.CapResolve(env, &t, 0, t.Load(&*env.vs, 3))
    } else {
        msg := if err_text.Len() > 0 { err_text } else { "Agent spawn evaluation failed" }
        kind := if err_type == "SyntaxError" {
            runtime.ErrorKind.SyntaxError
        } else if err_type == "ReferenceError" {
            runtime.ErrorKind.ReferenceError
        } else if err_type == "RangeError" {
            runtime.ErrorKind.RangeError
        } else if err_type == "URIError" {
            runtime.ErrorKind.UriError
        } else if err_type == "EvalError" {
            runtime.ErrorKind.EvalError
        } else {
            runtime.ErrorKind.TypeError
        }
        _ = runtime.ThrowIn(env, kind, msg)
        err_v := runtime.TakePending(env)
        t.Store(mut *env.vs, 4, err_v)
        if err_type.Len() > 0 && kind == runtime.ErrorKind.TypeError && err_type != "TypeError" && word.IsObject(t.Load(&*env.vs, 4)) {
            nw := JsStr(env, err_type)
            if !word.IsSentinel(nw) {
                _ = DefineDataProp(env, t.Load(&*env.vs, 4), "name", nw, shape.AttrWritable | shape.AttrConfigurable)
            }
        }
        _ = runtime.CapReject(env, &t, 0, t.Load(&*env.vs, 4))
    }
    runtime.DrainJobs(env) else {}
}

AttachScopeIdMeta(env: mut runtime.Env, obj: word.Value, scope_id: u64) {
    t := runtime.ReserveTopWith(env, [obj][..]) else { return }
    defer runtime.Release(env, t)
    _ = DefineDataProp(env, t.Load(&*env.vs, 0), "__oct_scope_lo", word.Box(U64ToF64(scope_id & 0xFFFF_FFFF)), HiddenAttrs)
    _ = DefineDataProp(env, t.Load(&*env.vs, 0), "__oct_scope_hi", word.Box(U64ToF64(scope_id >> 32)), HiddenAttrs)
}

/// Reads the hidden `__oct_scope_lo`/`__oct_scope_hi` identifier from a scope object or callback.
export ReadScopeId(env: mut runtime.Env, obj: word.Value): ?u64 {
    if !word.IsObject(obj) {
        return none
    }
    // Slots: 0=obj, 1=vlo, 2=vhi
    t := runtime.ReserveTopWith(env, [obj, word.Undefined, word.Undefined][..]) else { return none }
    defer runtime.Release(env, t)
    slo := InternStr(env, "__oct_scope_lo") else { return none }
    shi := InternStr(env, "__oct_scope_hi") else { return none }
    vlo0 := runtime.GenericGetNamed(env, t.Load(&*env.vs, 0), slo)
    t.Store(mut *env.vs, 1, vlo0)
    vhi0 := runtime.GenericGetNamed(env, t.Load(&*env.vs, 0), shi)
    t.Store(mut *env.vs, 2, vhi0)
    vlo := t.Load(&*env.vs, 1)
    vhi := t.Load(&*env.vs, 2)
    lo_num := if word.IsInt32(vlo) { u64(Trunc[u32](word.UnboxInt32(vlo))) } else if word.IsDouble(vlo) { F64ToU64(word.UnboxDouble(vlo)) } else { return none }
    hi_num := if word.IsInt32(vhi) { u64(Trunc[u32](word.UnboxInt32(vhi))) } else if word.IsDouble(vhi) { F64ToU64(word.UnboxDouble(vhi)) } else { return none }
    return some((hi_num << 32) | (lo_num & 0xFFFF_FFFF))
}

AbortScopeState(env: mut runtime.Env, sc_entry: mut runtime.ScopeEntry, reason: word.Value) {
    sig_r := runtime.GetPinnedJobRoot(&*env, sc_entry.signal_obj_pin)
    t := runtime.ReserveTopWith(env, [reason, sig_r][..]) else { return }
    defer runtime.Release(env, t)
    if !sc_entry.aborted {
        sc_entry.aborted = true
        if !sc_entry.has_reject_reason {
            if rpin := runtime.PinJobRoot(env, t.Load(&*env.vs, 0)) {
                sc_entry.reject_reason_pin = rpin
                sc_entry.has_reject_reason = true
            }
        }
        if word.IsObject(t.Load(&*env.vs, 1)) {
            _ = DefineDataProp(env, t.Load(&*env.vs, 1), "aborted", word.BoxBool(true), shape.AttrEnumerable | shape.AttrConfigurable)
            _ = DefineDataProp(env, t.Load(&*env.vs, 1), "reason", t.Load(&*env.vs, 0), shape.AttrEnumerable | shape.AttrConfigurable)
        }
        if pipe := env.jobs.ServicePipe() {
            var pkt := runtime.SvcPacket.Empty(pipe.HeapPtr(), runtime.SvcOpScopeAbort)
            pkt.u0 = sc_entry.scope_id
            _ = pipe.PushReq(pkt)
        }
    }
}

/// Checks if `scope_id` has completed both its callback and all `s.run` tasks, and settles its Promise (`04 6`).
export TryFinishScope(env: mut runtime.Env, scope_id: u64): void {
    var sc_entry := env.jobs.GetScope(scope_id) else { return }
    if !sc_entry.callback_done || sc_entry.settled_tasks < sc_entry.total_tasks {
        return
    }
    sc_entry.active = false
    p := runtime.GetPinnedJobRoot(&*env, sc_entry.outer_promise_pin)
    res_fn := runtime.GetPinnedJobRoot(&*env, sc_entry.outer_resolve_pin)
    rej_fn := runtime.GetPinnedJobRoot(&*env, sc_entry.outer_reject_pin)
    cb_val := if sc_entry.has_callback_val { runtime.GetPinnedJobRoot(&*env, sc_entry.callback_val_pin) } else { word.Undefined }
    rej_val := if sc_entry.has_reject_reason { runtime.GetPinnedJobRoot(&*env, sc_entry.reject_reason_pin) } else { word.Undefined }

    t := runtime.ReserveTopWith(env, [p, res_fn, rej_fn, cb_val, rej_val][..]) else {
        runtime.UnpinJobRoot(env, sc_entry.outer_promise_pin)
        runtime.UnpinJobRoot(env, sc_entry.outer_resolve_pin)
        runtime.UnpinJobRoot(env, sc_entry.outer_reject_pin)
        runtime.UnpinJobRoot(env, sc_entry.signal_obj_pin)
        if sc_entry.has_callback_val {
            runtime.UnpinJobRoot(env, sc_entry.callback_val_pin)
        }
        if sc_entry.has_reject_reason {
            runtime.UnpinJobRoot(env, sc_entry.reject_reason_pin)
        }
        env.jobs.UpdateScope(scope_id, sc_entry)
        env.jobs.DecActiveScopes()
        return
    }
    defer runtime.Release(env, t)

    runtime.UnpinJobRoot(env, sc_entry.outer_promise_pin)
    runtime.UnpinJobRoot(env, sc_entry.outer_resolve_pin)
    runtime.UnpinJobRoot(env, sc_entry.outer_reject_pin)
    runtime.UnpinJobRoot(env, sc_entry.signal_obj_pin)
    if sc_entry.has_callback_val {
        runtime.UnpinJobRoot(env, sc_entry.callback_val_pin)
    }
    if sc_entry.has_reject_reason {
        runtime.UnpinJobRoot(env, sc_entry.reject_reason_pin)
    }

    env.jobs.UpdateScope(scope_id, sc_entry)
    env.jobs.DecActiveScopes()

    if sc_entry.aborted || !sc_entry.callback_ok {
        reason := if sc_entry.has_reject_reason { t.Load(&*env.vs, 4) } else { t.Load(&*env.vs, 3) }
        _ = runtime.CapReject(env, &t, 0, reason)
    } else {
        _ = runtime.CapResolve(env, &t, 0, t.Load(&*env.vs, 3))
    }
    runtime.DrainJobs(env) else {}
}

/// Records settlement of one `s.run(...)` task inside `scope_id` (`04 6`).
export NotifyScopeTaskSettled(env: mut runtime.Env, scope_id: u64, ok: bool, val_or_err: word.Value): void {
    var sc_entry := env.jobs.GetScope(scope_id) else { return }
    sc_entry.settled_tasks = sc_entry.settled_tasks +% 1
    if !ok {
        AbortScopeState(env, mut sc_entry, val_or_err)
    }
    env.jobs.UpdateScope(scope_id, sc_entry)
    TryFinishScope(env, scope_id)
}

/// Records settlement of `scope(fn)`'s outer callback return value/Promise (`04 6`).
export HandleScopeThenSettled(env: mut runtime.Env, callee_fn: word.Value, ok: bool, val_or_err: word.Value): void {
    t := runtime.ReserveTopWith(env, [val_or_err, callee_fn][..]) else { return }
    defer runtime.Release(env, t)
    callee_w := t.Load(&*env.vs, 1)
    scope_id := ReadScopeId(env, callee_w) else { return }
    var sc_entry := env.jobs.GetScope(scope_id) else { return }
    sc_entry.callback_done = true
    sc_entry.callback_ok = ok
    if pin := runtime.PinJobRoot(env, t.Load(&*env.vs, 0)) {
        sc_entry.callback_val_pin = pin
        sc_entry.has_callback_val = true
    }
    if !ok {
        AbortScopeState(env, mut sc_entry, t.Load(&*env.vs, 0))
    }
    env.jobs.UpdateScope(scope_id, sc_entry)
    TryFinishScope(env, scope_id)
}

/// Pin index triple `(promise, resolve, reject)` returned by `PinPromiseTriple`.
export struct JobRootTriple {
    export p: u32
    export res: u32
    export rej: u32
}

/// Pin index quad `(promise, resolve, reject, extra)` returned by `PinPromiseQuad`.
export struct JobRootQuad {
    export p: u32
    export res: u32
    export rej: u32
    export extra: u32
}

/// Pins a single `Temps` slot into `env.jobs` without holding a raw `word.Value` across calls.
export PinJobRootSlot(env: mut runtime.Env, t: &runtime.Temps, slot: u64): ?u32 {
    return runtime.PinJobRoot(env, t.Load(&*env.vs, slot))
}

/// Pins a promise capability triple `(p, res, rej)` into `env.jobs`, unpinning earlier pins on failure.
export PinPromiseTriple(env: mut runtime.Env, t: &runtime.Temps, p_slot: u64, res_slot: u64, rej_slot: u64): ?JobRootTriple {
    p_pin := PinJobRootSlot(env, t, p_slot) else { return none }
    res_pin := PinJobRootSlot(env, t, res_slot) else {
        runtime.UnpinJobRoot(env, p_pin)
        return none
    }
    rej_pin := PinJobRootSlot(env, t, rej_slot) else {
        runtime.UnpinJobRoot(env, p_pin)
        runtime.UnpinJobRoot(env, res_pin)
        return none
    }
    return some(JobRootTriple(p: p_pin, res: res_pin, rej: rej_pin))
}

/// Pins a promise capability triple plus one extra slot into `env.jobs`, rolling back on failure.
export PinPromiseQuad(
    env: mut runtime.Env,
    t: &runtime.Temps,
    p_slot: u64,
    res_slot: u64,
    rej_slot: u64,
    extra_slot: u64,
): ?JobRootQuad {
    tr := PinPromiseTriple(env, t, p_slot, res_slot, rej_slot) else { return none }
    ex := PinJobRootSlot(env, t, extra_slot) else {
        runtime.UnpinJobRoot(env, tr.p)
        runtime.UnpinJobRoot(env, tr.res)
        runtime.UnpinJobRoot(env, tr.rej)
        return none
    }
    return some(JobRootQuad(p: tr.p, res: tr.res, rej: tr.rej, extra: ex))
}

/// Implements JS `scope(fn, options?)`.
export StartScope(env: mut runtime.Env, fn_val: word.Value, concurrency: u32): word.Value {
    // Temporaries: 0=fn_val, 1=outer_p, 2=outer_res, 3=outer_rej, 4=sig_obj, 5=s_obj, 6=ret
    u := word.Undefined
    var t := runtime.ReserveTopWith(env, [fn_val, u, u, u, u, u, u][..]) else { return word.Exc }
    defer runtime.Release(env, t)
    if !runtime.IsCallable(env, t.Load(&*env.vs, 0)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "scope: callback must be a function")
    }
    pctor := runtime.PromiseConstructorOf(&*env)
    t.Store(mut *env.vs, 1, pctor)
    cap_res := runtime.NewPromiseCapability(env, &t, 1, false)
    if word.IsSentinel(cap_res) {
        return cap_res
    }
    sig_obj := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(sig_obj) { return sig_obj }
    t.Store(mut *env.vs, 4, sig_obj)
    _ = DefineDataProp(env, t.Load(&*env.vs, 4), "aborted", word.BoxBool(false), shape.AttrEnumerable | shape.AttrConfigurable)
    _ = DefineDataProp(env, t.Load(&*env.vs, 4), "reason", word.Undefined, shape.AttrEnumerable | shape.AttrConfigurable)

    s_obj := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(s_obj) { return s_obj }
    t.Store(mut *env.vs, 5, s_obj)

    scope_id := env.jobs.NextScopeId()
    AttachScopeIdMeta(env, t.Load(&*env.vs, 5), scope_id)
    _ = DefineDataProp(env, t.Load(&*env.vs, 5), "signal", t.Load(&*env.vs, 4), shape.AttrEnumerable | shape.AttrConfigurable)

    f_run := MakeHostFn(env, OffsetScopeRun, "run", 1)
    if word.IsSentinel(f_run) { return f_run }
    _ = DefineDataProp(env, t.Load(&*env.vs, 5), "run", f_run, MethodAttrs)

    pins := PinPromiseQuad(env, &t, 1, 2, 3, 4) else {
        return runtime.InternalIn(env)
    }

    env.jobs.AddScope(runtime.ScopeEntry(
        scope_id: scope_id,
        outer_promise_pin: pins.p,
        outer_resolve_pin: pins.res,
        outer_reject_pin: pins.rej,
        signal_obj_pin: pins.extra,
        callback_val_pin: 0,
        has_callback_val: false,
        callback_done: false,
        callback_ok: true,
        aborted: false,
        reject_reason_pin: 0,
        has_reject_reason: false,
        concurrency: concurrency,
        total_tasks: 0,
        settled_tasks: 0,
        active: true,
    ))
    env.jobs.IncActiveScopes()

    var call_args: [1]word.Value = [t.Load(&*env.vs, 5)]
    ret := runtime.CallFunction(env, t.Load(&*env.vs, 0), word.Undefined, call_args[..])
    if ret == word.Term {
        if sc_opt := env.jobs.GetScope(scope_id) {
            var sc_e := sc_opt
            err_v := CreateAgentTerminatedError(env)
            sc_e.callback_done = true
            sc_e.callback_ok = false
            AbortScopeState(env, mut sc_e, err_v)
            env.jobs.UpdateScope(scope_id, sc_e)
            TryFinishScope(env, scope_id)
        }
        return word.Term
    }
    if ret == word.Exc {
        err_v := runtime.TakePending(env)
        if sc_opt := env.jobs.GetScope(scope_id) {
            var sc_e := sc_opt
            sc_e.callback_done = true
            sc_e.callback_ok = false
            AbortScopeState(env, mut sc_e, err_v)
            env.jobs.UpdateScope(scope_id, sc_e)
            TryFinishScope(env, scope_id)
        }
        return t.Load(&*env.vs, 1)
    }

    t.Store(mut *env.vs, 6, ret)
    if runtime.IsPromise(env, t.Load(&*env.vs, 6)) {
        pt := runtime.ReserveTop(env, 6) else {
            return t.Load(&*env.vs, 1)
        }
        defer runtime.Release(env, pt)
        ret_w := t.Load(&*env.vs, 6)
        pt.Store(mut *env.vs, 0, ret_w)
        on_res := MakeHostFn(env, OffsetScopeThenResolve, "scopeResolve", 1)
        if !word.IsSentinel(on_res) {
            pt.Store(mut *env.vs, 1, on_res)
            on_rej := MakeHostFn(env, OffsetScopeThenReject, "scopeReject", 1)
            if !word.IsSentinel(on_rej) {
                pt.Store(mut *env.vs, 2, on_rej)
                AttachScopeIdMeta(env, pt.Load(&*env.vs, 1), scope_id)
                AttachScopeIdMeta(env, pt.Load(&*env.vs, 2), scope_id)
                _ = runtime.PerformPromiseThen(env, &pt, 0, 3)
                runtime.DrainJobs(env) else {}
                return t.Load(&*env.vs, 1)
            }
        }
    }

    if sc_opt := env.jobs.GetScope(scope_id) {
        var sc_e := sc_opt
        sc_e.callback_done = true
        sc_e.callback_ok = true
        if pin := runtime.PinJobRoot(env, t.Load(&*env.vs, 6)) {
            sc_e.callback_val_pin = pin
            sc_e.has_callback_val = true
        }
        env.jobs.UpdateScope(scope_id, sc_e)
        TryFinishScope(env, scope_id)
    }
    return t.Load(&*env.vs, 1)
}

/// Settles `agent.terminate()` or `agent.closed` Promise (`[ReplyAgentExitByte, with_obj_u8, reason_code_u8, held_locks_u8]`).
export SettleAgentExitReply(env: mut runtime.Env, call_id: u64, with_exit_record: bool, reason_code: u32, held_locks: bool): void {
    meta := env.jobs.TakePendingCall(call_id) else { return }
    p := runtime.GetPinnedJobRoot(&*env, meta.promise_pin)
    res_fn := runtime.GetPinnedJobRoot(&*env, meta.resolve_pin)
    rej_fn := runtime.GetPinnedJobRoot(&*env, meta.reject_pin)

    t := runtime.ReserveTopWith(env, [p, res_fn, rej_fn, word.Undefined][..]) else {
        runtime.UnpinJobRoot(env, meta.promise_pin)
        runtime.UnpinJobRoot(env, meta.resolve_pin)
        runtime.UnpinJobRoot(env, meta.reject_pin)
        return
    }
    defer runtime.Release(env, t)
    runtime.UnpinJobRoot(env, meta.promise_pin)
    runtime.UnpinJobRoot(env, meta.resolve_pin)
    runtime.UnpinJobRoot(env, meta.reject_pin)

    if !with_exit_record {
        _ = runtime.CapResolve(env, &t, 0, word.Undefined)
        runtime.DrainJobs(env) else {}
        return
    }
    obj := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if !word.IsSentinel(obj) {
        t.Store(mut *env.vs, 3, obj)
        reason_str := if reason_code == ExitReasonCode(ExitReason.Returned) {
            "returned"
        } else if reason_code == ExitReasonCode(ExitReason.Terminated) {
            "terminated"
        } else if reason_code == ExitReasonCode(ExitReason.Deadline) {
            "deadline"
        } else if reason_code == ExitReasonCode(ExitReason.Memory) {
            "memory"
        } else {
            "host"
        }
        r_w := JsStr(env, reason_str)
        if !word.IsSentinel(r_w) {
            _ = DefineDataProp(env, t.Load(&*env.vs, 3), "reason", r_w, shape.AttrEnumerable | shape.AttrWritable | shape.AttrConfigurable)
        }
        _ = DefineDataProp(env, t.Load(&*env.vs, 3), "value", word.Undefined, shape.AttrEnumerable | shape.AttrWritable | shape.AttrConfigurable)
        _ = DefineDataProp(env, t.Load(&*env.vs, 3), "held_locks", word.BoxBool(held_locks), shape.AttrEnumerable | shape.AttrWritable | shape.AttrConfigurable)
    }
    _ = runtime.CapResolve(env, &t, 0, t.Load(&*env.vs, 3))
    runtime.DrainJobs(env) else {}
}

/// Dispatches an `InboxRecordKind.Reply` payload (`Call`, `SpawnDone`, or `AgentExit`), returning `some(scope_id)` if a `scope` call finished.
export HandleInboxReplyRecord(env: mut runtime.Env, call_id: u64, bytes: []u8): ?u64 {
    if bytes.Len() == 0 {
        return SettleOutgoingCallReply(env, call_id, bytes)
    }
    tag := bytes[0]
    if tag == ReplySpawnDoneByte {
        var off := 1
        ok := (BufReadU8(bytes, mut off) else { 0 }) != 0
        tlen := Cast[int](BufReadU32(bytes, mut off) else { 0 })
        err_t := if tlen > 0 && off + tlen <= bytes.Len() {
            s := str.From(bytes[off..(off + tlen)]) else { "" }
            off += tlen
            s
        } else {
            ""
        }
        elen := Cast[int](BufReadU32(bytes, mut off) else { 0 })
        err_s := if elen > 0 && off + elen <= bytes.Len() {
            str.From(bytes[off..(off + elen)]) else { "" }
        } else {
            ""
        }
        SettlePendingSpawn(env, call_id, ok, err_t, err_s)
        return none
    }
    if tag == ReplyAgentExitByte {
        with_obj := if bytes.Len() >= 2 { bytes[1] != 0 } else { false }
        rcode := if bytes.Len() >= 3 { u32(bytes[2]) } else { ExitReasonCode(ExitReason.Terminated) }
        held_locks := if bytes.Len() >= 4 { bytes[3] != 0 } else { false }
        SettleAgentExitReply(env, call_id, with_obj, rcode, held_locks)
        return none
    }
    return SettleOutgoingCallReply(env, call_id, bytes)
}
