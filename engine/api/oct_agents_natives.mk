// Why: JS scripts using octavian:agents need native implementations for spawn, post, call, terminate, share, isolated, and scope.
// What: HostOctAgents* natives, SendAsyncCallReply, and HandleOctAgentsSessionRecord.
// How: forwards agent lifecycle and messaging calls over SvcPipe to RunAgentSvcLoop and settles returned JS Promises asynchronously.

import oct_exec.agents
import oct_exec.runtime
import oct_heap.word
import std.atomic
import stdrt = std.runtime

struct SvcReply {
    ok: bool
    status: u32
    cluster: u32
    slot: u32
    sig: u64
    u0: u64
}

/// Checks whether a live `ServicePipe` is attached to `env.jobs` without holding a loan on `*env.jobs`.
HasServicePipe(env: &runtime.Env): bool {
    pipe := env.jobs.ServicePipe() else { return false }
    // acquire; pairs with Release store in SvcPipe.RequestClose
    return pipe.closed.Load(atomic.Acquire) == 0
}

/// Sends a synchronous RPC (carrying optional `refs` and `blocks`) over `env.jobs.ServicePipe` and awaits `rep_q`.
SvcTransactParts(
    env: mut runtime.Env,
    op: u32,
    target: agents.AgentId,
    u0: u64,
    u1: u64,
    u2: u64,
    flag: bool,
    bytes: []u8,
    extra: []u8,
    refs: []u64,
    blocks: []u64,
): SvcReply {
    fail_rep := SvcReply(ok: false, status: runtime.SvcStatusClosed, cluster: 0, slot: 0, sig: 0, u0: 0)
    pipe := env.jobs.ServicePipe() else { return fail_rep }
    // acquire; pairs with Release store in SvcPipe.RequestClose
    if pipe.closed.Load(atomic.Acquire) != 0 {
        return fail_rep
    }
    h := pipe.HeapPtr()
    alloc := h.Alloc()
    var pkt := runtime.SvcPacket.Empty(h, op)
    pkt.target_cluster = target.cluster
    pkt.target_slot = target.slot
    pkt.target_sig = target.signifier
    pkt.u0 = u0
    pkt.u1 = u1
    pkt.u2 = u2
    pkt.flag = flag
    if bytes.Len() > 0 {
        pkt.bytes.Extend(alloc, bytes) else {
            pkt.Free()
            return SvcReply(ok: false, status: runtime.SvcStatusOutOfMemory, cluster: 0, slot: 0, sig: 0, u0: 0)
        }
    }
    if extra.Len() > 0 {
        pkt.extra.Extend(alloc, extra) else {
            pkt.Free()
            return SvcReply(ok: false, status: runtime.SvcStatusOutOfMemory, cluster: 0, slot: 0, sig: 0, u0: 0)
        }
    }
    if refs.Len() > 0 {
        pkt.refs.Extend(alloc, refs) else {
            pkt.Free()
            return SvcReply(ok: false, status: runtime.SvcStatusOutOfMemory, cluster: 0, slot: 0, sig: 0, u0: 0)
        }
    }
    if blocks.Len() > 0 {
        pkt.blocks.Extend(alloc, blocks) else {
            pkt.Free()
            return SvcReply(ok: false, status: runtime.SvcStatusOutOfMemory, cluster: 0, slot: 0, sig: 0, u0: 0)
        }
    }
    if !pipe.PushReq(pkt) {
        return SvcReply(ok: false, status: runtime.SvcStatusOutOfMemory, cluster: 0, slot: 0, sig: 0, u0: 0)
    }
    io := stdrt.TaskIo() else { return fail_rep }
    for {
        // acquire; pairs with AcqRel FetchAdd in SvcPipe.PushRep and RequestClose
        seq := pipe.rep_seq.Load(atomic.Acquire)
        match pipe.rep_q.Pop() {
            .Item(val: rep) {
                out := SvcReply(
                    ok: true,
                    status: rep.status,
                    cluster: rep.target_cluster,
                    slot: rep.target_slot,
                    sig: rep.target_sig,
                    u0: rep.u0,
                )
                rep.Free()
                return out
            }
            .InProgress {
                atomic.Pause()
                continue
            }
            .Empty {}
        }
        // acquire; pairs with Release store in SvcPipe.RequestClose
        if pipe.closed.Load(atomic.Acquire) != 0 {
            return fail_rep
        }
        pipe.rep_seq.Wait(io, seq) else { return fail_rep }
    }
}

SvcTransactRaw(
    env: mut runtime.Env,
    op: u32,
    target: agents.AgentId,
    u0: u64,
    u1: u64,
    u2: u64,
    flag: bool,
    bytes: []u8,
    extra: []u8,
): SvcReply {
    var no_u64: [0]u64 = []
    return SvcTransactParts(env, op, target, u0, u1, u2, flag, bytes, extra, &no_u64, &no_u64)
}

/// Sends a fire-and-forget request carrying `bytes`, `refs`, and `blocks` over `env.jobs.ServicePipe`.
SvcPushParts(
    env: mut runtime.Env,
    op: u32,
    target: agents.AgentId,
    u0: u64,
    bytes: []u8,
    refs: []u64,
    blocks: []u64,
): bool {
    pipe := env.jobs.ServicePipe() else { return false }
    // acquire; pairs with Release store in SvcPipe.RequestClose
    if pipe.closed.Load(atomic.Acquire) != 0 {
        return false
    }
    h := pipe.HeapPtr()
    alloc := h.Alloc()
    var pkt := runtime.SvcPacket.Empty(h, op)
    pkt.target_cluster = target.cluster
    pkt.target_slot = target.slot
    pkt.target_sig = target.signifier
    pkt.u0 = u0
    if bytes.Len() > 0 {
        pkt.bytes.Extend(alloc, bytes) else {
            pkt.Free()
            return false
        }
    }
    if refs.Len() > 0 {
        pkt.refs.Extend(alloc, refs) else {
            pkt.Free()
            return false
        }
    }
    if blocks.Len() > 0 {
        pkt.blocks.Extend(alloc, blocks) else {
            pkt.Free()
            return false
        }
    }
    return pipe.PushReq(pkt)
}

ReadOptBool(env: mut runtime.Env, opt_t: &runtime.Temps, opt_slot: u64, key: str, default_v: bool): (ok: bool, val: bool) {
    if !word.IsObject(opt_t.Load(&*env.vs, opt_slot)) {
        return (ok: true, val: default_v)
    }
    atom := env.s.InternBytes(env.atoms, key.AsBytes()) else { return (ok: false, val: default_v) }
    v := runtime.GenericGetNamed(env, opt_t.Load(&*env.vs, opt_slot), atom)
    if word.IsSentinel(v) {
        return (ok: false, val: default_v)
    }
    if v == word.Undefined {
        return (ok: true, val: default_v)
    }
    bv := runtime.ToBoolean(env, v)
    if word.IsSentinel(bv) {
        return (ok: false, val: default_v)
    }
    return (ok: true, val: bv == word.True)
}

ReadOptU64(env: mut runtime.Env, opt_t: &runtime.Temps, opt_slot: u64, key: str, default_v: u64): (ok: bool, val: u64) {
    if !word.IsObject(opt_t.Load(&*env.vs, opt_slot)) {
        return (ok: true, val: default_v)
    }
    atom := env.s.InternBytes(env.atoms, key.AsBytes()) else { return (ok: false, val: default_v) }
    v := runtime.GenericGetNamed(env, opt_t.Load(&*env.vs, opt_slot), atom)
    if word.IsSentinel(v) {
        return (ok: false, val: default_v)
    }
    if v == word.Undefined {
        return (ok: true, val: default_v)
    }
    if word.IsInt32(v) {
        iv := word.UnboxInt32(v)
        return (ok: true, val: if iv <= 0 { u64(0) } else { Cast[u64](iv) })
    }
    if word.IsDouble(v) {
        d := word.UnboxDouble(v)
        return (ok: true, val: if d <= 0.0 { u64(0) } else { Cast[u64](d) })
    }
    return (ok: true, val: default_v)
}

ReadOptStr(env: mut runtime.Env, opt_t: &runtime.Temps, opt_slot: u64, key: str, a: &Arena, default_v: str): (ok: bool, val: str) from a, default_v {
    if !word.IsObject(opt_t.Load(&*env.vs, opt_slot)) {
        return (ok: true, val: default_v)
    }
    atom := env.s.InternBytes(env.atoms, key.AsBytes()) else { return (ok: false, val: default_v) }
    v := runtime.GenericGetNamed(env, opt_t.Load(&*env.vs, opt_slot), atom)
    if word.IsSentinel(v) {
        return (ok: false, val: default_v)
    }
    if !word.IsString(v) {
        return (ok: true, val: default_v)
    }
    s := agents.ReadUtf8(env, a, v) else { return (ok: true, val: default_v) }
    return (ok: true, val: s)
}

RejectPendingOrTerm(env: mut runtime.Env, t: &runtime.Temps, p_slot: u64, tmp_slot: u64): word.Value {
    if runtime.TermPending(&*env) {
        return word.Term
    }
    err_v := runtime.TakePending(env)
    t.Store(mut *env.vs, tmp_slot, err_v)
    _ = runtime.CapReject(env, t, p_slot, t.Load(&*env.vs, tmp_slot))
    return t.Load(&*env.vs, p_slot)
}

/// JS `Agent.spawn(source, options?)` (`04 6`).
HostOctAgentsSpawn(env: mut runtime.Env, fp: u64): word.Value {
    argc := runtime.ArgCount(&*env, fp)
    if argc < 1 {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Agent.spawn requires a script argument")
    }
    src_v := runtime.Arg(&*env, fp, 0)
    opts_v := if argc >= 2 { runtime.Arg(&*env, fp, 1) } else { word.Undefined }

    var t := runtime.ReserveTopWith(env, &[src_v, opts_v, word.Undefined, word.Undefined, word.Undefined, word.Undefined]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    pctor := runtime.PromiseConstructorOf(&*env)
    t.Store(mut *env.vs, 2, pctor)

    cap_res := runtime.NewPromiseCapability(env, &t, 2, false)
    if word.IsSentinel(cap_res) {
        return cap_res
    }

    if !word.IsString(t.Load(&*env.vs, 0)) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Agent.spawn expects a string script")
        return RejectPendingOrTerm(env, &t, 2, 5)
    }

    if !HasServicePipe(&*env) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Agent.spawn requires a cluster supervisor")
        return RejectPendingOrTerm(env, &t, 2, 5)
    }

    var sc := env.scratch.Sub() else {
        _ = runtime.InternalIn(env)
        return RejectPendingOrTerm(env, &t, 2, 5)
    }
    defer sc.Free()

    src_w := t.Load(&*env.vs, 0)
    src_str := agents.ReadUtf8(env, &sc, src_w) else {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Agent.spawn: invalid string")
        return RejectPendingOrTerm(env, &t, 2, 5)
    }
    r_cb := ReadOptBool(env, &t, 1, "canBlock", true)
    if !r_cb.ok { return RejectPendingOrTerm(env, &t, 2, 5) }
    can_block := r_cb.val

    r_ka := ReadOptBool(env, &t, 1, "keepAlive", false)
    if !r_ka.ok { return RejectPendingOrTerm(env, &t, 2, 5) }
    keep_alive := r_ka.val

    r_ml := ReadOptU64(env, &t, 1, "memoryLimit", 0)
    if !r_ml.ok { return RejectPendingOrTerm(env, &t, 2, 5) }
    mem_limit := r_ml.val

    r_ql := ReadOptU64(env, &t, 1, "queueLimit", agents.DefaultQueueLimit)
    if !r_ql.ok { return RejectPendingOrTerm(env, &t, 2, 5) }
    queue_limit := r_ql.val

    r_nm := ReadOptStr(env, &t, 1, "name", &sc, "")
    if !r_nm.ok { return RejectPendingOrTerm(env, &t, 2, 5) }
    name_str := r_nm.val

    spawn_id := env.jobs.NextCallId()
    rep := SvcTransactRaw(
        env,
        runtime.SvcOpSpawn,
        agents.NewAgentId(if keep_alive { u32(1) } else { u32(0) }, 0, 0),
        spawn_id,
        mem_limit,
        queue_limit,
        can_block,
        src_str.AsBytes(),
        name_str.AsBytes(),
    )
    if !rep.ok {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Agent.spawn: supervisor unavailable")
        return RejectPendingOrTerm(env, &t, 2, 5)
    }

    if rep.status != runtime.SvcStatusOk {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Agent.spawn: no slot or stack available")
        return RejectPendingOrTerm(env, &t, 2, 5)
    }

    ag_obj := agents.BuildAgentObject(env, rep.cluster, rep.slot, rep.sig, name_str)
    if word.IsSentinel(ag_obj) {
        return ag_obj
    }
    t.Store(mut *env.vs, 5, ag_obj)
    pins := agents.PinPromiseQuad(env, &t, 2, 3, 4, 5) else {
        return runtime.InternalIn(env)
    }
    env.jobs.AddPendingSpawn(runtime.PendingSpawnMeta(
        spawn_id: spawn_id,
        child_cluster: rep.cluster,
        child_slot: rep.slot,
        child_sig: rep.sig,
        agent_obj_pin: pins.extra,
        promise_pin: pins.p,
        resolve_pin: pins.res,
        reject_pin: pins.rej,
        active: true,
    ))
    return t.Load(&*env.vs, 2)
}

/// JS `agent.post(value, transfer?)` (`04 6`, A16SZ8).
HostOctAgentsPost(env: mut runtime.Env, fp: u64): word.Value {
    this_v := runtime.ThisArg(&*env, fp)
    target := agents.ExtractAgentTarget(env, this_v) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Agent.prototype.post called on incompatible receiver")
    }
    argc := runtime.ArgCount(&*env, fp)
    val := if argc >= 1 { runtime.Arg(&*env, fp, 0) } else { word.Undefined }
    tr := if argc >= 2 { runtime.Arg(&*env, fp, 1) } else { word.Undefined }
    t := runtime.ReserveTopWith(env, &[val, tr]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)

    if !HasServicePipe(&*env) {
        return agents.ThrowAgentTerminatedError(env)
    }

    var no_b: [0]u8 = []
    pre := SvcTransactRaw(env, runtime.SvcOpPostPreflight, target, 0, 0, 0, false, &no_b, &no_b)
    if !pre.ok || pre.status == runtime.SvcStatusClosed {
        return agents.ThrowAgentTerminatedError(env)
    }
    if pre.status == runtime.SvcStatusWouldBlock {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Agent inbox queueLimit exceeded")
    }
    if agents.PostTransferExceedsBudget(env, &t, 0, 1, pre.u0) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Agent inbox queueLimit exceeded")
    }

    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    var pay := List[u8].New(&sc)
    var refs := List[u64].New(&sc)
    var blocks := List[u64].New(&sc)

    if !agents.SerializeForPost(env, t.Load(&*env.vs, 0), t.Load(&*env.vs, 1), mut pay, mut refs, mut blocks) {
        agents.ReleasePackedBlockSharedRefs(env, blocks.Items())
        if runtime.TermPending(&*env) {
            return word.Term
        }
        if word.IsUndefined(env.s.agent_cx.pending) {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "DataCloneError: value cannot be cloned for post")
        }
        return word.Exc
    }
    rep := SvcTransactParts(env, runtime.SvcOpPost, target, 0, 0, 0, false, pay.Items(), &no_b, refs.Items(), blocks.Items())
    if !rep.ok {
        agents.ReleasePackedBlockSharedRefs(env, blocks.Items())
        return agents.ThrowAgentTerminatedError(env)
    }
    if rep.status == runtime.SvcStatusOk {
        return word.Undefined
    }
    agents.ReleasePackedBlockSharedRefs(env, blocks.Items())
    if rep.status == runtime.SvcStatusWouldBlock {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Agent inbox queueLimit exceeded")
    }
    if rep.status == runtime.SvcStatusClosed {
        return agents.ThrowAgentTerminatedError(env)
    }
    return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Out of memory posting message to agent")
}

/// JS `agent.call(fnOrExportName...args)` (`04 6`).
HostOctAgentsCall(env: mut runtime.Env, fp: u64): word.Value {
    this_v := runtime.ThisArg(&*env, fp)
    target := agents.ExtractAgentTarget(env, this_v) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Agent.prototype.call called on incompatible receiver")
    }
    argc := runtime.ArgCount(&*env, fp)
    if argc < 1 {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Agent.prototype.call requires a function or export name")
    }
    // Slots: 0=fn_or_name, 1=promise, 2=resolve, 3=reject, 4=tmp_err, 5..(4+argc-2)=call_args
    var t := runtime.ReserveTop(env, Cast[u64](argc + 4)) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    fn_or_name := runtime.Arg(&*env, fp, 0)
    t.Store(mut *env.vs, 0, fn_or_name)
    pctor := runtime.PromiseConstructorOf(&*env)
    t.Store(mut *env.vs, 1, pctor)
    var ai: u32 = 1
    for ai < argc {
        av := runtime.Arg(&*env, fp, ai)
        t.Store(mut *env.vs, Cast[u64](4 + ai), av)
        ai = ai +% 1
    }

    cap_res := runtime.NewPromiseCapability(env, &t, 1, false)
    if word.IsSentinel(cap_res) {
        return cap_res
    }

    if !HasServicePipe(&*env) {
        err_v := agents.CreateAgentTerminatedError(env)
        t.Store(mut *env.vs, 4, err_v)
        _ = runtime.CapReject(env, &t, 1, t.Load(&*env.vs, 4))
        return t.Load(&*env.vs, 1)
    }
    call_id := env.jobs.NextCallId()
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()

    var pay := List[u8].New(&sc)
    var refs := List[u64].New(&sc)
    var blocks := List[u64].New(&sc)

    var packed := false
    var call_args := List[word.Value].New(&sc)
    var ki: u32 = 1
    for ki < argc {
        call_args.Push(t.Load(&*env.vs, Cast[u64](4 + ki))) else { return runtime.InternalIn(env) }
        ki = ki +% 1
    }
    if word.IsString(t.Load(&*env.vs, 0)) {
        name_w := t.Load(&*env.vs, 0)
        name := agents.ReadUtf8(env, &sc, name_w) else { "" }
        packed = agents.PackNamedCallRequest(env, name, call_args.Items(), mut pay, mut refs, mut blocks)
    } else {
        packed = agents.PackCallRequest(env, t.Load(&*env.vs, 0), call_args.Items(), mut pay, mut refs, mut blocks)
    }
    if !packed {
        agents.ReleasePackedBlockSharedRefs(env, blocks.Items())
        return RejectPendingOrTerm(env, &t, 1, 4)
    }

    pins := agents.PinPromiseTriple(env, &t, 1, 2, 3) else {
        agents.ReleasePackedBlockSharedRefs(env, blocks.Items())
        return runtime.InternalIn(env)
    }
    env.jobs.AddPendingCall(runtime.PendingCallMeta(
        call_id: call_id,
        target_cluster: target.cluster,
        target_slot: target.slot,
        target_sig: target.signifier,
        promise_pin: pins.p,
        resolve_pin: pins.res,
        reject_pin: pins.rej,
        scope_id: 0,
        active: true,
    ))

    var empty_extra: [0]u8 = []
    rep := SvcTransactParts(env, runtime.SvcOpCall, target, call_id, 0, 0, false, pay.Items(), &empty_extra, refs.Items(), blocks.Items())
    if !rep.ok {
        agents.ReleasePackedBlockSharedRefs(env, blocks.Items())
        var term_b: [1]u8 = [agents.CallReplyTerminated]
        _ = agents.SettleOutgoingCallReply(env, call_id, &term_b)
        return t.Load(&*env.vs, 1)
    }
    if rep.status != runtime.SvcStatusOk {
        agents.ReleasePackedBlockSharedRefs(env, blocks.Items())
        var fail_b: [1]u8 = [if rep.status == runtime.SvcStatusClosed { agents.CallReplyTerminated } else { agents.CallReplyErr }]
        _ = agents.SettleOutgoingCallReply(env, call_id, &fail_b)
    }
    return t.Load(&*env.vs, 1)
}

/// JS `agent.terminate(reason?)` (`04 6`, `04 17`).
HostOctAgentsTerminate(env: mut runtime.Env, fp: u64): word.Value {
    this_v := runtime.ThisArg(&*env, fp)
    target := agents.ExtractAgentTarget(env, this_v) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Agent.prototype.terminate called on incompatible receiver")
    }
    var t := runtime.ReserveTop(env, 3) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    pctor := runtime.PromiseConstructorOf(&*env)
    t.Store(mut *env.vs, 0, pctor)
    cap_res := runtime.NewPromiseCapability(env, &t, 0, false)
    if word.IsSentinel(cap_res) {
        return cap_res
    }
    if !HasServicePipe(&*env) {
        _ = runtime.CapResolve(env, &t, 0, word.Undefined)
        return t.Load(&*env.vs, 0)
    }
    call_id := env.jobs.NextCallId()
    pins := agents.PinPromiseTriple(env, &t, 0, 1, 2) else { return runtime.InternalIn(env) }
    env.jobs.AddPendingCall(runtime.PendingCallMeta(
        call_id: call_id,
        target_cluster: target.cluster,
        target_slot: target.slot,
        target_sig: target.signifier,
        promise_pin: pins.p,
        resolve_pin: pins.res,
        reject_pin: pins.rej,
        scope_id: 0,
        active: true,
    ))
    var empty_b: [0]u8 = []
    rep := SvcTransactRaw(env, runtime.SvcOpTerminate, target, call_id, 0, 0, false, &empty_b, &empty_b)
    if !rep.ok {
        agents.SettleAgentExitReply(env, call_id, false, 0, false)
    }
    return t.Load(&*env.vs, 0)
}

/// JS `agent.closed` getter (`04 6`).
HostOctAgentsClosedGet(env: mut runtime.Env, fp: u64): word.Value {
    this_v := runtime.ThisArg(&*env, fp)
    target := agents.ExtractAgentTarget(env, this_v) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "get Agent.prototype.closed called on incompatible receiver")
    }
    var t := runtime.ReserveTop(env, 3) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    pctor := runtime.PromiseConstructorOf(&*env)
    t.Store(mut *env.vs, 0, pctor)
    cap_res := runtime.NewPromiseCapability(env, &t, 0, false)
    if word.IsSentinel(cap_res) {
        return cap_res
    }
    call_id := env.jobs.NextCallId()
    pins := agents.PinPromiseTriple(env, &t, 0, 1, 2) else { return runtime.InternalIn(env) }
    env.jobs.AddPendingCall(runtime.PendingCallMeta(
        call_id: call_id,
        target_cluster: target.cluster,
        target_slot: target.slot,
        target_sig: target.signifier,
        promise_pin: pins.p,
        resolve_pin: pins.res,
        reject_pin: pins.rej,
        scope_id: 0,
        active: true,
    ))
    if !HasServicePipe(&*env) {
        agents.SettleAgentExitReply(env, call_id, true, agents.ExitReasonCode(agents.ExitReason.Terminated), false)
        return t.Load(&*env.vs, 0)
    }
    var empty_b: [0]u8 = []
    rep := SvcTransactRaw(env, runtime.SvcOpAwaitExit, target, call_id, 0, 0, false, &empty_b, &empty_b)
    if !rep.ok {
        agents.SettleAgentExitReply(env, call_id, true, agents.ExitReasonCode(agents.ExitReason.Terminated), false)
    }
    return t.Load(&*env.vs, 0)
}

HostOctAgentsSelfClose(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    env.jobs.SetSelfClosed(true)
    return word.Undefined
}

HostOctAgentsSelfOnmessageGet(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    if pin := env.jobs.OnmessagePin() {
        return runtime.GetPinnedJobRoot(&*env, pin)
    }
    return word.Null
}

HostOctAgentsSelfOnmessageSet(env: mut runtime.Env, fp: u64): word.Value {
    val := if runtime.ArgCount(&*env, fp) >= 1 { runtime.Arg(&*env, fp, 0) } else { word.Null }
    t := runtime.ReserveTopWith(env, &[val]) else { return word.Exc }
    defer runtime.Release(env, t)
    if runtime.IsCallable(env, t.Load(&*env.vs, 0)) {
        if pin := env.jobs.OnmessagePin() {
            runtime.SetPinnedJobRoot(env, pin, t.Load(&*env.vs, 0))
        } else if npin := runtime.PinJobRoot(env, t.Load(&*env.vs, 0)) {
            env.jobs.SetOnmessagePin(some(npin))
        }
        env.jobs.SetHasOnmessage(true)
    } else {
        if pin := env.jobs.OnmessagePin() {
            runtime.UnpinJobRoot(env, pin)
            env.jobs.SetOnmessagePin(none)
        }
        env.jobs.SetHasOnmessage(false)
    }
    return word.Undefined
}

HostOctAgentsHardwareConcurrency(env: mut runtime.Env, fp: u64): word.Value {
    _ = env
    _ = fp
    return word.BoxInt32(Trunc[i32](stdrt.Processors()))
}

HostOctAgentsIsShared(env: mut runtime.Env, fp: u64): word.Value {
    val := if runtime.ArgCount(&*env, fp) >= 1 { runtime.Arg(&*env, fp, 0) } else { word.Undefined }
    return word.BoxBool(agents.IsShared(&*env, val))
}

HostOctAgentsShare(env: mut runtime.Env, fp: u64): word.Value {
    val := if runtime.ArgCount(&*env, fp) >= 1 { runtime.Arg(&*env, fp, 0) } else { word.Undefined }
    return agents.ShareValue(env, val)
}

HostOctAgentsIsolated(env: mut runtime.Env, fp: u64): word.Value {
    val := if runtime.ArgCount(&*env, fp) >= 1 { runtime.Arg(&*env, fp, 0) } else { word.Undefined }
    return agents.IsolateFunction(env, val)
}

HostOctAgentsScope(env: mut runtime.Env, fp: u64): word.Value {
    argc := runtime.ArgCount(&*env, fp)
    if argc < 1 {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "scope requires a callback function")
    }
    t := runtime.ReserveTop(env, 2) else { return word.Exc }
    defer runtime.Release(env, t)
    fn_val := runtime.Arg(&*env, fp, 0)
    t.Store(mut *env.vs, 0, fn_val)
    opts_val := if argc >= 2 { runtime.Arg(&*env, fp, 1) } else { word.Undefined }
    t.Store(mut *env.vs, 1, opts_val)
    r_conc := ReadOptU64(env, &t, 1, "concurrency", 0)
    if !r_conc.ok {
        return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
    }
    conc := Trunc[u32](r_conc.val)
    return agents.StartScope(env, t.Load(&*env.vs, 0), conc)
}

HostOctAgentsScopeRun(env: mut runtime.Env, fp: u64): word.Value {
    this_v := runtime.ThisArg(&*env, fp)
    scope_id := agents.ReadScopeId(env, this_v) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "scope.run called on invalid scope object")
    }
    argc := runtime.ArgCount(&*env, fp)
    if argc < 1 {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "scope.run requires a function")
    }
    // Slots: 0=fn_val, 1=promise, 2=resolve, 3=reject, 4=tmp_err, 5..(4+argc-1)=call_args
    var t := runtime.ReserveTop(env, Cast[u64](argc + 4)) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    fn_val := runtime.Arg(&*env, fp, 0)
    t.Store(mut *env.vs, 0, fn_val)
    pctor := runtime.PromiseConstructorOf(&*env)
    t.Store(mut *env.vs, 1, pctor)
    var ai: u32 = 1
    for ai < argc {
        av := runtime.Arg(&*env, fp, ai)
        t.Store(mut *env.vs, Cast[u64](4 + ai), av)
        ai = ai +% 1
    }

    cap_res := runtime.NewPromiseCapability(env, &t, 1, false)
    if word.IsSentinel(cap_res) {
        return cap_res
    }

    if !HasServicePipe(&*env) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "scope.run requires a cluster supervisor")
        return RejectPendingOrTerm(env, &t, 1, 4)
    }

    call_id := env.jobs.NextCallId()
    var sc_conc: u32 = 0
    if sc_opt := env.jobs.GetScope(scope_id) {
        var sc_e := sc_opt
        sc_conc = sc_e.concurrency
        sc_e.total_tasks = sc_e.total_tasks +% 1
        env.jobs.UpdateScope(scope_id, sc_e)
    }
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()

    var call_args := List[word.Value].New(&sc)
    var ki: u32 = 1
    for ki < argc {
        call_args.Push(t.Load(&*env.vs, Cast[u64](4 + ki))) else { return runtime.InternalIn(env) }
        ki = ki +% 1
    }
    var pay := List[u8].New(&sc)
    var refs := List[u64].New(&sc)
    var blocks := List[u64].New(&sc)

    if !agents.PackCallRequest(env, t.Load(&*env.vs, 0), call_args.Items(), mut pay, mut refs, mut blocks) {
        agents.ReleasePackedBlockSharedRefs(env, blocks.Items())
        t.Store(mut *env.vs, 0, RejectPendingOrTerm(env, &t, 1, 4))
        agents.NotifyScopeTaskSettled(env, scope_id, false, t.Load(&*env.vs, 4))
        return t.Load(&*env.vs, 0)
    }

    pins := agents.PinPromiseTriple(env, &t, 1, 2, 3) else {
        agents.ReleasePackedBlockSharedRefs(env, blocks.Items())
        return runtime.InternalIn(env)
    }
    env.jobs.AddPendingCall(runtime.PendingCallMeta(
        call_id: call_id,
        target_cluster: 0,
        target_slot: 0,
        target_sig: 0,
        promise_pin: pins.p,
        resolve_pin: pins.res,
        reject_pin: pins.rej,
        scope_id: scope_id,
        active: true,
    ))

    var empty_extra: [0]u8 = []
    rep := SvcTransactParts(
        env,
        runtime.SvcOpScopeRun,
        agents.NewAgentId(0, 0, 0),
        call_id,
        scope_id,
        Cast[u64](sc_conc),
        false,
        pay.Items(),
        &empty_extra,
        refs.Items(),
        blocks.Items(),
    )
    if !rep.ok || rep.status != runtime.SvcStatusOk {
        agents.ReleasePackedBlockSharedRefs(env, blocks.Items())
        var fail_b: [1]u8 = [if !rep.ok || rep.status == runtime.SvcStatusClosed { agents.CallReplyTerminated } else { agents.CallReplyErr }]
        _ = agents.SettleOutgoingCallReply(env, call_id, &fail_b)
    }
    return t.Load(&*env.vs, 1)
}

SendAsyncCallReply(env: mut runtime.Env, fp: u64, is_ok: bool): word.Value {
    callee := runtime.CalleeArg(&*env, fp)
    meta := agents.ReadCallReplyMeta(env, callee) else { return word.Undefined }
    env.jobs.ClearIncomingCall(meta.call_id)
    if !HasServicePipe(&*env) {
        return word.Undefined
    }
    val := if runtime.ArgCount(&*env, fp) >= 1 { runtime.Arg(&*env, fp, 0) } else { word.Undefined }
    t := runtime.ReserveTopWith(env, &[val]) else { return word.Undefined }
    defer runtime.Release(env, t)

    var sc := env.scratch.Sub() else {
        return word.Undefined
    }
    defer sc.Free()
    var pay := List[u8].New(&sc)
    var refs := List[u64].New(&sc)
    var blocks := List[u64].New(&sc)

    pay.Push(if is_ok { agents.CallReplyOk } else { agents.CallReplyErr }) else { return word.Undefined }
    if !agents.SerializeForPost(env, t.Load(&*env.vs, 0), word.Undefined, mut pay, mut refs, mut blocks) {
        agents.ReleasePackedBlockSharedRefs(env, blocks.Items())
        if !runtime.TermPending(&*env) {
            err_v := runtime.TakePending(env)
            t.Store(mut *env.vs, 0, err_v)
            pay.Clear()
            refs.Clear()
            blocks.Clear()
            pay.Push(agents.CallReplyErr) else { return word.Undefined }
            if !agents.SerializeForPost(env, t.Load(&*env.vs, 0), word.Undefined, mut pay, mut refs, mut blocks) {
                agents.ReleasePackedBlockSharedRefs(env, blocks.Items())
                _ = runtime.TakePending(env)
                pay.Clear()
                refs.Clear()
                blocks.Clear()
                pay.Push(agents.CallReplyErr) else { return word.Undefined }
            }
        } else {
            pay.Clear()
            refs.Clear()
            blocks.Clear()
            pay.Push(agents.CallReplyErr) else { return word.Undefined }
        }
    }
    if !SvcPushParts(env, runtime.SvcOpCallReply, meta.caller, meta.call_id, pay.Items(), refs.Items(), blocks.Items()) {
        agents.ReleasePackedBlockSharedRefs(env, blocks.Items())
    }
    return word.Undefined
}

HostOctAgentsCallAsyncResolve(env: mut runtime.Env, fp: u64): word.Value {
    return SendAsyncCallReply(env, fp, true)
}

HostOctAgentsCallAsyncReject(env: mut runtime.Env, fp: u64): word.Value {
    return SendAsyncCallReply(env, fp, false)
}

HostOctAgentsScopeThenResolve(env: mut runtime.Env, fp: u64): word.Value {
    val := if runtime.ArgCount(&*env, fp) >= 1 { runtime.Arg(&*env, fp, 0) } else { word.Undefined }
    agents.HandleScopeThenSettled(env, runtime.CalleeArg(&*env, fp), true, val)
    return word.Undefined
}

HostOctAgentsScopeThenReject(env: mut runtime.Env, fp: u64): word.Value {
    val := if runtime.ArgCount(&*env, fp) >= 1 { runtime.Arg(&*env, fp, 0) } else { word.Undefined }
    agents.HandleScopeThenSettled(env, runtime.CalleeArg(&*env, fp), false, val)
    return word.Undefined
}

HostOctAgentsScopeRunDone(env: mut runtime.Env, fp: u64): word.Value {
    _ = env
    _ = fp
    return word.Undefined
}

/// Handles incoming `InboxRecord`s for JS `octavian:agents` (`Data`, `Call`, `Reply`, `RoomAvailable`) inside `DrainInbox`.
HandleOctAgentsSessionRecord(sess: mut SpawnAgentSession, w: mut Inside, rec: &agents.InboxRecord) {
    if rec.kind == agents.InboxRecordKind.Data {
        if sess.BeginJob() {
            agents.DeliverDataToSelf(mut w.env, rec.Bytes())
            _ = sess.EndJob(&*w)
        }
        return
    }
    if rec.kind == agents.InboxRecordKind.Call {
        if sess.BeginJob() {
            {
                var sc := w.env.scratch.Sub() else {
                    _ = sess.EndJob(&*w)
                    return
                }
                defer sc.Free()
                var rep_bytes := List[u8].New(&sc)
                var rep_refs := List[u64].New(&sc)
                var rep_blocks := List[u64].New(&sc)
                exec_res := agents.ExecuteCallPayload(
                    mut w.env,
                    rec.sender,
                    rec.call_id,
                    rec.Bytes(),
                    mut rep_bytes,
                    mut rep_refs,
                    mut rep_blocks,
                )
                if exec_res.immediate {
                    if !SendReplyToCallerWithParts(sess.sup, sess.id, rec.sender, rec.call_id, rep_bytes.Items(), rep_refs.Items(), rep_blocks.Items()) {
                        agents.ReleasePackedBlockSharedRefs(mut w.env, rep_blocks.Items())
                    }
                } else {
                    agents.ReleasePackedBlockSharedRefs(mut w.env, rep_blocks.Items())
                }
            }
            w.MicrotaskCheckpoint() else {}
            _ = sess.EndJob(&*w)
        }
        return
    }
    if rec.kind == agents.InboxRecordKind.Reply {
        if sess.BeginJob() {
            if sc_id := agents.HandleInboxReplyRecord(mut w.env, rec.call_id, rec.Bytes()) {
                _ = sc_id
                if pipe := w.env.jobs.ServicePipe() {
                    var dpkt := runtime.SvcPacket.Empty(sess.sup.heap, runtime.SvcOpScopeWorkerDone)
                    dpkt.u0 = rec.call_id
                    _ = pipe.PushReq(dpkt)
                }
            }
            w.MicrotaskCheckpoint() else {}
            _ = sess.EndJob(&*w)
        }
        return
    }
    if rec.kind == agents.InboxRecordKind.RoomAvailable {
        if pipe := w.env.jobs.ServicePipe() {
            var rpkt := runtime.SvcPacket.Empty(sess.sup.heap, runtime.SvcOpRoomAvailable)
            rpkt.target_cluster = rec.room_from.cluster
            rpkt.target_slot = rec.room_from.slot
            rpkt.target_sig = rec.room_from.signifier
            _ = pipe.PushReq(rpkt)
        }
        return
    }
    if rec.kind == agents.InboxRecordKind.WaitAsyncResolve {
        if sess.BeginJob() {
            HandleWaitAsyncResolveRecord(mut w.env, rec)
            w.MicrotaskCheckpoint() else {}
            _ = sess.EndJob(&*w)
        }
        return
    }
}
