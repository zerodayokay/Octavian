// Why: Atomics.wait, waitAsync, notify, and pause require host-level WaiterTable parking, async timers, and inbox resolution.
// What: InstallAtomicsWaitHost and HostAtomicsWait, HostAtomicsWaitAsync, HostAtomicsNotify, and HostAtomicsPause natives.
// How: coordinates shared backing-store waiter queues via SvcPipe RPCs, parks synchronous waiters in AgentState.Blocked while servicing GC, and spawns async timeout tasks.

import oct_base.bits
import oct_base.sync
import oct_exec.agents
import oct_exec.builtins.atomics
import oct_exec.builtins.bigint
import oct_exec.builtins.buffer
import oct_exec.builtins.object
import oct_exec.builtins.typedarray
import oct_exec.runtime
import oct_heap.shared_mem
import oct_heap.trusted
import oct_heap.word
import oct_object.realm
import oct_object.value
import oct_platform.native
import oct_platform.vm
import std.atomic
import std.math
import std.time

// cluster `WaiterTable` + `SvcPipe` + `InboxRecordKind.WaitAsyncResolve` (with single-agent `Cluster.Enter` fallback).

const AwSlotTa: u64 = 0
const AwSlotObj: u64 = 1
const AwSlotProm: u64 = 2
const AwSlotRes: u64 = 3
const AwSlotRej: u64 = 4
const AwSlotTmp: u64 = 5

const AwStatusOk: u32 = 0
const AwStatusNotEqual: u32 = 1
const AwStatusTimedOut: u32 = 2
const AwStatusTerm: u32 = 3
const AwStatusFull: u32 = 5

const AwTimeoutPresentBit: u64 = u64(1) << 63
const AwTimeoutMask: u64 = 0x7FFF_FFFF_FFFF_FFFF

// Shared-store SeqCst load matching `Atomics.wait` / `Atomics.waitAsync`.
LoadSharedWaitVal(env: &runtime.Env, abs_off: u64, is_i64: bool): i64 {
    if is_i64 {
        return Trunc[i64](shared_mem.LoadSeqCst64(env.s.c, abs_off))
    }
    return i64(bits.U32AsI32(shared_mem.LoadSeqCst32(env.s.c, abs_off)))
}

// Clamps a finite non-negative `f64` nanosecond timeout to `u64` (<= 2^62 ns ~ 146 years).
ClampTimeoutNs(ns_f: f64): u64 {
    if ns_f <= 0.0 {
        return 0
    }
    if ns_f >= 4_611_686_018_427_387_904.0 {
        return 4_611_686_018_427_387_904
    }
    return Cast[u64](ns_f)
}

// Builds `{ async, value }` ordinary result object for `Atomics.waitAsync` (ECMA-262 25.4.3.14).
MakeWaitAsyncResultObj(env: mut runtime.Env, t: &runtime.Temps, is_async: bool, val: word.Value): word.Value {
    t.Store(mut *env.vs, AwSlotTmp, val)
    res_obj := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(res_obj) {
        return res_obj
    }
    t.Store(mut *env.vs, AwSlotObj, res_obj)
    a_async := env.s.InternBytes(env.atoms, "async".AsBytes()) else { return runtime.InternalIn(env) }
    if word.IsSentinel(runtime.GenericDefineNamed(env, t.Load(&*env.vs, AwSlotObj), a_async, word.BoxBool(is_async))) {
        return word.Exc
    }
    a_val := env.s.InternBytes(env.atoms, "value".AsBytes()) else { return runtime.InternalIn(env) }
    if word.IsSentinel(runtime.GenericDefineNamed(env, t.Load(&*env.vs, AwSlotObj), a_val, t.Load(&*env.vs, AwSlotTmp))) {
        return word.Exc
    }
    return t.Load(&*env.vs, AwSlotObj)
}

// Sends a synchronous `Atomics.wait` / `notify` / `waitAsync` packet over `SvcPipe`, servicing `GC`, `TERM`, `SOFT` while waiting.
AtomicsWaitSvcTransact(
    env: mut runtime.Env,
    op: u32,
    store_raw: u32,
    store_gen: u32,
    abs_off: u64,
    u0: u64,
    u1: u64,
    u2: u64,
    flag: bool,
    status_in: u32,
    cancellable_wait: bool,
): (ok: bool, term: bool, soft_exc: bool, status: u32, u0: u64, u1: u64, u2: u64, flag: bool) {
    var seq: u32 = 0
    if pipe := env.jobs.ServicePipe() {
        // acquire; pairs with release closed store in SvcPipe.RequestClose
        if pipe.closed.Load(atomic.Acquire) != 0 {
            MarkBlockingTerminated(env)
            return (ok: false, term: true, soft_exc: false, status: AwStatusTerm, u0: 0, u1: 0, u2: 0, flag: false)
        }
        var pkt := runtime.SvcPacket.Empty(pipe.HeapPtr(), op)
        pkt.target_cluster = store_raw
        pkt.target_slot = store_gen
        pkt.target_sig = abs_off
        pkt.u0 = u0
        pkt.u1 = u1
        pkt.u2 = u2
        pkt.flag = flag
        pkt.status = status_in
        // acquire; pairs with release FetchAdd on rep_seq in SvcPipe.PushRep
        seq = pipe.rep_seq.Load(atomic.Acquire)
        if !pipe.PushReq(pkt) {
            return (ok: false, term: false, soft_exc: false, status: runtime.SvcStatusClosed, u0: 0, u1: 0, u2: 0, flag: false)
        }
    } else {
        return (ok: false, term: false, soft_exc: false, status: runtime.SvcStatusClosed, u0: 0, u1: 0, u2: 0, flag: false)
    }

    var cancel_sent := false
    var saw_term := false
    var saw_soft := false
    for {
        if pipe := env.jobs.ServicePipe() {
            match pipe.rep_q.Pop() {
                .Item(val: rep) {
                    st := rep.status
                    ru0 := rep.u0
                    ru1 := rep.u1
                    ru2 := rep.u2
                    rflag := rep.flag
                    rep.Free()
                    if saw_term {
                        return (ok: false, term: true, soft_exc: false, status: AwStatusTerm, u0: 0, u1: 0, u2: 0, flag: false)
                    }
                    if saw_soft && st != AwStatusOk {
                        return (ok: false, term: false, soft_exc: true, status: st, u0: ru0, u1: ru1, u2: ru2, flag: rflag)
                    }
                    return (ok: true, term: false, soft_exc: false, status: st, u0: ru0, u1: ru1, u2: ru2, flag: rflag)
                }
                .InProgress {
                    atomic.Pause()
                    continue
                }
                .Empty {}
            }
            // acquire; pairs with release closed store in SvcPipe.RequestClose
            if pipe.closed.Load(atomic.Acquire) != 0 {
                MarkBlockingTerminated(env)
                return (ok: false, term: true, soft_exc: false, status: AwStatusTerm, u0: 0, u1: 0, u2: 0, flag: false)
            }
        } else {
            return (ok: false, term: false, soft_exc: false, status: runtime.SvcStatusClosed, u0: 0, u1: 0, u2: 0, flag: false)
        }

        if cancellable_wait {
            polled := PollInterruptsWhileParked(env)
            if polled == ParkInterruptOutcome.Term {
                saw_term = true
                if !cancel_sent {
                    cancel_sent = true
                    if pipe := env.jobs.ServicePipe() {
                        cpkt := runtime.SvcPacket.Empty(pipe.HeapPtr(), agents.SvcOpAtomicsWaitCancel)
                        _ = pipe.PushReq(cpkt)
                    }
                }
                continue
            }
            if polled == ParkInterruptOutcome.SoftExc {
                saw_soft = true
                if !cancel_sent {
                    cancel_sent = true
                    if pipe := env.jobs.ServicePipe() {
                        cpkt := runtime.SvcPacket.Empty(pipe.HeapPtr(), agents.SvcOpAtomicsWaitCancel)
                        _ = pipe.PushReq(cpkt)
                    }
                }
                continue
            }
        } else if env.pk.Has(agents.InterruptGcBit) || env.cycle.Due(&*env.s.old, env.s.agent_cx.stress) {
            if !ServiceGcWhileBlocked(env) {
                return (ok: false, term: true, soft_exc: false, status: AwStatusTerm, u0: 0, u1: 0, u2: 0, flag: false)
            }
            continue
        }

        if pipe := env.jobs.ServicePipe() {
            // acquire; pairs with release FetchAdd on rep_seq in SvcPipe.PushRep
            seq = pipe.rep_seq.Load(atomic.Acquire)
            match pipe.rep_q.Pop() {
                .Item(val: rep2) {
                    st := rep2.status
                    ru0 := rep2.u0
                    ru1 := rep2.u1
                    ru2 := rep2.u2
                    rflag := rep2.flag
                    rep2.Free()
                    if saw_term {
                        return (ok: false, term: true, soft_exc: false, status: AwStatusTerm, u0: 0, u1: 0, u2: 0, flag: false)
                    }
                    if saw_soft && st != AwStatusOk {
                        return (ok: false, term: false, soft_exc: true, status: st, u0: ru0, u1: ru1, u2: ru2, flag: rflag)
                    }
                    return (ok: true, term: false, soft_exc: false, status: st, u0: ru0, u1: ru1, u2: ru2, flag: rflag)
                }
                .InProgress {
                    atomic.Pause()
                    continue
                }
                .Empty {}
            }
            _ = agents.WaitAtomicEq(&pipe.rep_seq, seq)
        } else {
            return (ok: false, term: false, soft_exc: false, status: runtime.SvcStatusClosed, u0: 0, u1: 0, u2: 0, flag: false)
        }
    }
}

// Shared `DoWait` implementation for `HostAtomicsWait` and `HostAtomicsWaitAsync` (ECMA-262 25.4.3.14).
HostDoWaitIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, is_async: bool): word.Value {
    // 1. ValidateIntegerTypedArray(typedArray, true).
    t.Store(mut *env.vs, AwSlotTa, runtime.Arg(&*env, fp, 0))
    w0 := atomics.ValidateIntegerTypedArray(env, t.Load(&*env.vs, AwSlotTa), true) else {
        return word.Exc
    }
    // 2-3. Require SharedArrayBuffer.
    if !atomics.IsSharedBufferObj(&*env, typedarray.TypedArrayBufferOf(&*env, w0.ta_idx)) {
        msg := if is_async { "Atomics.waitAsync requires a SharedArrayBuffer" } else { "Atomics.wait requires a SharedArrayBuffer" }
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, msg)
    }
    // 4. ValidateAtomicAccess(taRecord, index).
    is_i64 := w0.kind == typedarray.TypedArrayKind.BigInt64
    byte_idx := atomics.ValidateAtomicAccessArg(env, &w0, fp, 1) else {
        return word.Exc
    }
    // 5-6. Coerce expected value.
    var expected: i64 = 0
    if is_i64 {
        u := bigint.ToBigUint64(env, runtime.Arg(&*env, fp, 2)) else {
            return word.Exc
        }
        expected = Trunc[i64](u)
    } else {
        n := object.ToNumber(env, runtime.Arg(&*env, fp, 2)) else {
            return word.Exc
        }
        expected = i64(object.Int32Of(n))
    }
    // 7. Coerce timeout.
    q := object.ToNumber(env, runtime.Arg(&*env, fp, 3)) else {
        return word.Exc
    }
    var has_timeout := false
    var timeout_ns_u64: u64 = 0
    if !math.IsNan(q) {
        if q <= 0.0 {
            has_timeout = true
            timeout_ns_u64 = 0
        } else if !math.IsInf(q) {
            has_timeout = true
            timeout_ns_u64 = ClampTimeoutNs(q * 1_000_000.0)
        }
    }
    // 8. For synchronous `Atomics.wait`, enforce `AgentCanSuspend` (`can_block`, ECMA-262 25.4.3.14 step 11).
    if !is_async && !env.jobs.CanBlock() {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Atomics.wait cannot be called in this context")
    }
    // 9. Revalidate typed array after user-observable coercions.
    w := atomics.RevalidateAtomicAccess(env, t.Load(&*env.vs, AwSlotTa), byte_idx) else {
        return word.Exc
    }
    store_idx := buffer.SharedBufferStoreIdx(&*env, w.buf_idx)
    sv := env.realm.SharedStoreView(store_idx)
    store_gen := env.realm.SharedStoreGeneration(store_idx)
    abs_off := sv.offset +% byte_idx

    // Fast path for zero timeout (`timeout <= 0`): SeqCst load only, zero waiter table traffic.
    if has_timeout && timeout_ns_u64 == 0 {
        actual := LoadSharedWaitVal(&*env, abs_off, is_i64)
        res_str := if actual != expected { "not-equal" } else { "timed-out" }
        str_w := object.AtomString(env, res_str)
        if word.IsSentinel(str_w) {
            return str_w
        }
        if is_async {
            return MakeWaitAsyncResultObj(env, t, false, str_w)
        }
        return str_w
    }

    if is_async {
        return HostDoWaitAsyncCore(env, t, store_idx, store_gen, byte_idx, abs_off, is_i64, expected, has_timeout, timeout_ns_u64)
    }

    // Synchronous `Atomics.wait` over cluster `SvcPipe`.
    if SvcPipeHasPipe(&*env) {
        packed_to := if has_timeout { AwTimeoutPresentBit | (timeout_ns_u64 & AwTimeoutMask) } else { u64(0) }
        rep := AtomicsWaitSvcTransact(
            env,
            agents.SvcOpAtomicsWaitPrepare,
            store_idx.raw,
            store_gen,
            abs_off,
            byte_idx,
            Trunc[u64](expected),
            packed_to,
            is_i64,
            0,
            true,
        )
        if rep.term {
            return word.Term
        }
        if rep.soft_exc {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "soft deadline passed")
        }
        if !rep.ok {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Atomics.wait failed")
        }
        return match rep.status {
            AwStatusOk { object.AtomString(env, "ok") }
            AwStatusNotEqual { object.AtomString(env, "not-equal") }
            AwStatusTimedOut { object.AtomString(env, "timed-out") }
            AwStatusTerm { word.Term }
            _ { runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Atomics.wait queue limit reached") }
        }
    }

    // Single-agent fallback (`Cluster.Enter`, no `SvcPipe`): check value then wait out timeout polling interrupts.
    actual := LoadSharedWaitVal(&*env, abs_off, is_i64)
    if actual != expected {
        return object.AtomString(env, "not-equal")
    }
    deadline := if has_timeout { native.MonotonicNowNs() +% timeout_ns_u64 } else { u64(0) }
    hooks := agents.SchedulerHooks.Default()
    for {
        polled := PollInterruptsWhileParked(env)
        if polled == ParkInterruptOutcome.Term {
            return word.Term
        }
        if polled == ParkInterruptOutcome.SoftExc {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "soft deadline passed")
        }
        if has_timeout && native.MonotonicNowNs() >= deadline {
            return object.AtomString(env, "timed-out")
        }
        hooks.yield_fn(hooks.ctx)
    }
}

HostDoWaitAsyncCore(
    env: mut runtime.Env,
    t: &runtime.Temps,
    store_idx: trusted.StoreIndex,
    store_gen: u32,
    byte_idx: u64,
    abs_off: u64,
    is_i64: bool,
    expected: i64,
    has_timeout: bool,
    timeout_ns_u64: u64,
): word.Value {
    // Quick unlocked pre-check avoids allocating a Promise when already not-equal.
    if LoadSharedWaitVal(&*env, abs_off, is_i64) != expected {
        ne := object.AtomString(env, "not-equal")
        if word.IsSentinel(ne) {
            return ne
        }
        return MakeWaitAsyncResultObj(env, t, false, ne)
    }

    // Allocate Promise capability (slots 2=promise, 3=resolve, 4=reject).
    pctor := runtime.PromiseConstructorOf(&*env)
    t.Store(mut *env.vs, AwSlotProm, pctor)
    cap_res := runtime.NewPromiseCapability(env, t, AwSlotProm, false)
    if word.IsSentinel(cap_res) {
        return cap_res
    }

    // Retain shared backing store while the async waiter is registered.
    if !env.realm.RetainSharedStore(store_idx) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "SharedArrayBuffer store is no longer live")
    }

    call_id := env.jobs.NextCallId()
    var ticket := Trunc[u32](call_id & 0xFFFF_FFFF)
    if ticket == 0 {
        ticket = 1
    }

    if SvcPipeHasPipe(&*env) {
        packed_to := if has_timeout { AwTimeoutPresentBit | (timeout_ns_u64 & AwTimeoutMask) } else { u64(0) }
        rep := AtomicsWaitSvcTransact(
            env,
            agents.SvcOpAtomicsWaitAsyncPrepare,
            store_idx.raw,
            store_gen,
            abs_off,
            byte_idx,
            Trunc[u64](expected),
            packed_to,
            is_i64,
            ticket,
            false,
        )
        if rep.term {
            _ = env.realm.ReleaseSharedStore(env.s.c, env.s.tbl, store_idx)
            return word.Term
        }
        if !rep.ok || rep.status == AwStatusNotEqual {
            _ = env.realm.ReleaseSharedStore(env.s.c, env.s.tbl, store_idx)
            ne := object.AtomString(env, "not-equal")
            if word.IsSentinel(ne) {
                return ne
            }
            return MakeWaitAsyncResultObj(env, t, false, ne)
        }
        if rep.status != AwStatusOk {
            _ = env.realm.ReleaseSharedStore(env.s.c, env.s.tbl, store_idx)
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Atomics.waitAsync queue limit reached")
        }
    } else {
        // Re-check after Promise creation in single-agent mode.
        if LoadSharedWaitVal(&*env, abs_off, is_i64) != expected {
            _ = env.realm.ReleaseSharedStore(env.s.c, env.s.tbl, store_idx)
            ne := object.AtomString(env, "not-equal")
            if word.IsSentinel(ne) {
                return ne
            }
            return MakeWaitAsyncResultObj(env, t, false, ne)
        }
    }

    pin_tr := agents.PinPromiseTriple(env, t, AwSlotProm, AwSlotRes, AwSlotRej) else {
        _ = env.realm.ReleaseSharedStore(env.s.c, env.s.tbl, store_idx)
        return runtime.InternalIn(env)
    }
    env.jobs.AddPendingCall(runtime.PendingCallMeta(
        call_id: u64(ticket),
        target_cluster: agents.WaitAsyncCallMarker,
        target_slot: store_idx.raw,
        target_sig: byte_idx,
        promise_pin: pin_tr.p,
        resolve_pin: pin_tr.res,
        reject_pin: pin_tr.rej,
        scope_id: 0,
        active: true,
    ))
    return MakeWaitAsyncResultObj(env, t, true, t.Load(&*env.vs, AwSlotProm))
}

HostDoWaitSyncIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return HostDoWaitIn(env, fp, t, false)
}

HostDoWaitAsyncIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return HostDoWaitIn(env, fp, t, true)
}

/// Host native for `Atomics.wait(typedArray, index, value, timeout)`.
HostAtomicsWait(env: mut runtime.Env, fp: u64): word.Value {
    if env.realm.AtomicsHooks().wait.IsSome() {
        return atomics.AtomicsWait(env, fp)
    }
    return runtime.WithTemps(env, fp, 4, 6, HostDoWaitSyncIn)
}

/// Host native for `Atomics.waitAsync(typedArray, index, value, timeout)`.
HostAtomicsWaitAsync(env: mut runtime.Env, fp: u64): word.Value {
    if env.realm.AtomicsHooks().wait_async.IsSome() {
        return atomics.AtomicsWaitAsync(env, fp)
    }
    return runtime.WithTemps(env, fp, 4, 6, HostDoWaitAsyncIn)
}

HostNotifyIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. ValidateIntegerTypedArray(typedArray, true).
    t.Store(mut *env.vs, AwSlotTa, runtime.Arg(&*env, fp, 0))
    w := atomics.ValidateIntegerTypedArray(env, t.Load(&*env.vs, AwSlotTa), true) else {
        return word.Exc
    }
    // 2. ValidateAtomicAccess(taRecord, index).
    idx_arg := runtime.Arg(&*env, fp, 1)
    byte_idx := atomics.ValidateAtomicAccess(env, &w, idx_arg) else {
        return word.Exc
    }
    // 3-4. Count coercion.
    var count_u64: u64 = 0xFFFF_FFFF
    c_arg := runtime.Arg(&*env, fp, 2)
    if !word.IsUndefined(c_arg) {
        c := runtime.ToIntegerOrInfinity(env, c_arg) else {
            return word.Exc
        }
        if c <= 0.0 {
            count_u64 = 0
        } else if !math.IsInf(c) && c < 4_294_967_295.0 {
            count_u64 = Cast[u64](c)
        }
    }
    // 5-6. Non-shared ArrayBuffer returns +0 (ECMA-262 25.4.10 step 6).
    ta_idx := word.RefIndex(t.Load(&*env.vs, AwSlotTa))
    if !atomics.IsSharedBufferObj(&*env, typedarray.TypedArrayBufferOf(&*env, ta_idx)) {
        return word.BoxInt32(0)
    }
    w_cur := atomics.RevalidateAtomicAccess(env, t.Load(&*env.vs, AwSlotTa), byte_idx) else {
        return word.Exc
    }
    if count_u64 == 0 {
        return word.BoxInt32(0)
    }
    store_idx := buffer.SharedBufferStoreIdx(&*env, w_cur.buf_idx)
    store_gen := env.realm.SharedStoreGeneration(store_idx)

    if SvcPipeHasPipe(&*env) {
        rep := AtomicsWaitSvcTransact(
            env,
            agents.SvcOpAtomicsNotify,
            store_idx.raw,
            store_gen,
            0,
            byte_idx,
            count_u64,
            0,
            false,
            0,
            false,
        )
        if rep.term {
            return word.Term
        }
        if !rep.ok {
            return word.BoxInt32(0)
        }
        return value.FromNumber(Cast[f64](rep.u0))
    }

    // Single-agent `Cluster.Enter` fallback: resolve matching same-agent `waitAsync` promises in FIFO order.
    var woken: u32 = 0
    max_wake := Trunc[u32](count_u64)
    var candidate_ids := List[u64].New(env.scratch)
    var id_probe: u64 = 1
    // Scan pending calls in insertion order via `TakePendingCall` on matching waitAsync entries.
    _ = id_probe
    // Resolve up to `max_wake` pending local waitAsync entries matching (store_idx.raw, byte_idx).
    var next_id: u64 = 1
    for woken < max_wake && next_id < 65536 {
        if pc := env.jobs.TakePendingCall(next_id) {
            if pc.target_cluster == agents.WaitAsyncCallMarker && pc.target_slot == store_idx.raw && pc.target_sig == byte_idx {
                _ = candidate_ids.Push(pc.call_id) else {}
                ResolveWaitAsyncPendingCall(env, pc, false)
                woken = woken +% 1
            } else {
                env.jobs.AddPendingCall(pc)
            }
        }
        next_id = next_id +% 1
    }
    return value.FromNumber(Cast[f64](woken))
}

/// Host native for `Atomics.notify(typedArray, index, count)`.
HostAtomicsNotify(env: mut runtime.Env, fp: u64): word.Value {
    if env.realm.AtomicsHooks().notify.IsSome() {
        return atomics.AtomicsNotify(env, fp)
    }
    return runtime.WithTemps(env, fp, 3, 6, HostNotifyIn)
}

/// Host native for `Atomics.pause([N])` (`ECMA-262 25.4.12`).
HostAtomicsPause(env: mut runtime.Env, fp: u64): word.Value {
    argc := runtime.ArgCount(&*env, fp)
    var reps: i64 = 1
    if argc >= 1 {
        arg0 := runtime.Arg(&*env, fp, 0)
        if !word.IsUndefined(arg0) {
            if word.IsInt32(arg0) {
                iv := word.UnboxInt32(arg0)
                if iv > 0 {
                    reps = i64(iv)
                } else {
                    reps = 0
                }
            } else if word.IsDouble(arg0) {
                d := word.UnboxDouble(arg0)
                if math.IsNan(d) || math.IsInf(d) || math.Floor(d) != d {
                    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Atomics.pause hint must be an integral number")
                }
                if d > 64.0 {
                    reps = 64
                } else if d > 0.0 {
                    reps = Cast[i64](d)
                } else {
                    reps = 0
                }
            } else {
                return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Atomics.pause hint must be an integral number")
            }
        }
    }
    if reps > 64 {
        reps = 64
    }
    env.realm.AtomicsHooksMut().SetPauseFlag(true)
    var i: i64 = 0
    for i < reps {
        atomic.Pause()
        i += 1
    }
    return word.Undefined
}

/// Resolves a taken `PendingCallMeta` for `Atomics.waitAsync`, releases its retained shared store ref,
/// and unpins its Promise/resolve/reject roots.
ResolveWaitAsyncPendingCall(env: mut runtime.Env, pc: runtime.PendingCallMeta, timed_out: bool) {
    _ = env.realm.ReleaseSharedStore(env.s.c, env.s.tbl, trusted.StoreIndex(raw: pc.target_slot))
    p := runtime.GetPinnedJobRoot(&*env, pc.promise_pin)
    res_fn := runtime.GetPinnedJobRoot(&*env, pc.resolve_pin)
    rej_fn := runtime.GetPinnedJobRoot(&*env, pc.reject_pin)
    t := runtime.ReserveTopWith(env, &[p, res_fn, rej_fn, word.Undefined]) else {
        runtime.UnpinJobRoot(env, pc.promise_pin)
        runtime.UnpinJobRoot(env, pc.resolve_pin)
        runtime.UnpinJobRoot(env, pc.reject_pin)
        return
    }
    defer runtime.Release(env, t)
    runtime.UnpinJobRoot(env, pc.promise_pin)
    runtime.UnpinJobRoot(env, pc.resolve_pin)
    runtime.UnpinJobRoot(env, pc.reject_pin)
    str_val := object.AtomString(env, if timed_out { "timed-out" } else { "ok" })
    if word.IsSentinel(str_val) {
        return
    }
    t.Store(mut *env.vs, 3, str_val)
    _ = runtime.CapResolve(env, &t, 0, t.Load(&*env.vs, 3))
    runtime.DrainJobs(env) else {}
}

/// Handles an incoming `InboxRecordKind.WaitAsyncResolve` on the target agent's task.
HandleWaitAsyncResolveRecord(env: mut runtime.Env, rec: &agents.InboxRecord) {
    ticket := u64(rec.wait_ticket)
    timed_out := rec.Bytes().Len() > 0 && rec.Bytes()[0] == agents.WaitAsyncResultTimedOut
    if pc := env.jobs.TakePendingCall(ticket) {
        if pc.target_cluster == agents.WaitAsyncCallMarker {
            ResolveWaitAsyncPendingCall(env, pc, timed_out)
            return
        }
        // Not ours: put back (defensive).
        env.jobs.AddPendingCall(pc)
        return
    }
    // Promise already dropped or agent tearing down: release the retained shared store ref.
    if rec.wait_block.index != 0 {
        _ = env.realm.ReleaseSharedStore(env.s.c, env.s.tbl, trusted.StoreIndex(raw: rec.wait_block.index))
    }
}

// Positions in HostNatives and declared argument counts for the Atomics hooks.
const WaitNative: u32 = 32
const NotifyNative: u32 = 33
const WaitAsyncNative: u32 = 34
const PauseNative: u32 = 35
const WaitLength: u32 = 4
const NotifyLength: u32 = 3

// The builtin installer has already defined these writable, non-enumerable
// methods. Replace just their values without changing the descriptors.
ReplaceAtomicsMethod(env: mut runtime.Env, t: &runtime.Temps, name: str, index: u32, length: u32): vm.Error!void {
    atom := try Atom(env, name)
    f := try HostFunction(env, index, atom, length)
    if word.IsSentinel(runtime.GenericSetNamed(env, t.Load(&*env.vs, 0), atom, f, true)) {
        fail vm.RangeError
    }
}

/// Installs `HostAtomicsWait`, `HostAtomicsNotify`, `HostAtomicsWaitAsync`, and `HostAtomicsPause` onto `%Atomics%`.
InstallAtomicsWaitHost(env: mut runtime.Env): vm.Error!void {
    atomics_obj := env.realm.GetIntrinsic(realm.IntrinsicId.Atomics)
    if !word.IsObject(atomics_obj) {
        return
    }
    t := runtime.ReserveTopWith(env, &[atomics_obj]) else {
        fail OutOfMemory
    }
    defer runtime.Release(env, t)
    try ReplaceAtomicsMethod(env, &t, "wait", WaitNative, WaitLength)
    try ReplaceAtomicsMethod(env, &t, "notify", NotifyNative, NotifyLength)
    try ReplaceAtomicsMethod(env, &t, "waitAsync", WaitAsyncNative, WaitLength)
    try ReplaceAtomicsMethod(env, &t, "pause", PauseNative, 0)
}

// ---- Supervisor-side `SvcPipe` handlers for `Atomics.wait`, `Atomics.notify`, `Atomics.waitAsync` ----

view struct ClusterAtomicsNotifyTarget {
    sup: &ClusterSupervisorShared
    sender_id: agents.AgentId
}

impl agents.NotifyAgentGuard for ClusterAtomicsNotifyTarget {
    TryAcquireAgent(&self, agent_sig: u64): bool {
        slot_idx := agents.SignifierSlot(agent_sig)
        sl := self.sup.reg.Slot(slot_idx) else { return false }
        uc := sl.TryAcquireUser(agent_sig) else { return false }
        uc.Release()
        return true
    }

    ReleaseAgent(&self, agent_sig: u64) {
        _ = agent_sig
    }
}

impl agents.AtomicsNotifyTarget[sync.EngineSync] for ClusterAtomicsNotifyTarget {
    CompleteAndWakeSync(mut self, s: mut sync.EngineSync, agent_sig: u64, ticket: u32, status: agents.WaitStatus) {
        slot_idx := agents.SignifierSlot(agent_sig)
        sl := self.sup.reg.Slot(slot_idx) else { return }
        uc := sl.TryAcquireUser(agent_sig) else { return }
        _ = sl.CompleteWaitWith(s, ticket, status)
        sl.WakePark()
        uc.Release()
    }

    DeliverAsyncResolve(mut self, s: mut sync.EngineSync, caller_sig: u64, entry: agents.WaiterEntry) {
        _ = s
        _ = caller_sig
        slot_idx := agents.SignifierSlot(entry.agent)
        target_id := agents.NewAgentId(self.sup.c_id, slot_idx, entry.agent)
        var delivered := false
        if ib := self.sup.inboxes {
            if rec := (some(agents.InboxRecord.NewWaitAsyncResolve(self.sup.heap, self.sender_id, entry.ticket, entry.block, false) else {
                if entry.block.index != 0 {
                    _ = self.sup.stores.ReleaseShared(self.sup.cage_val, self.sup.tbl, trusted.StoreIndex(raw: entry.block.index))
                }
                return
            })) {
                st := ib.PushRecord(self.sup.reg, target_id, rec, false)
                delivered = st == agents.InboxPushStatus.Ok
            }
        }
        if !delivered && entry.block.index != 0 {
            _ = self.sup.stores.ReleaseShared(self.sup.cage_val, self.sup.tbl, trusted.StoreIndex(raw: entry.block.index))
        }
    }
}

/// Watcher task spawned in `svc_sub` for one blocked `Atomics.wait`: wakes on notify, timeout, cancel, or interrupt.
RunAtomicsWaitWatcher(
    io: Io,
    sup: &ClusterSupervisorShared,
    self_id: agents.AgentId,
    slot: &agents.AgentSlot,
    pipe: &runtime.SvcPipe,
    ticket: u32,
    wref: agents.AgentWaiterRef,
    has_timeout: bool,
    timeout_ns: u64,
    cancel_flag: &atomic.Atomic[u32],
) {
    deadline_ns := if has_timeout { native.MonotonicNowNs() +% timeout_ns } else { u64(0) }
    var eng := sync.EngineSync.New()
    for {
        w := slot.ReadWait()
        if w.seq == ticket && w.status != agents.WaitStatus.Waiting {
            RestoreAgentRunningAfterBlocking(slot)
            var rep := runtime.SvcPacket.Empty(sup.heap, agents.SvcOpAtomicsWaitPrepare)
            rep.status = if w.status == agents.WaitStatus.Ok { AwStatusOk } else { AwStatusTimedOut }
            _ = pipe.PushRep(rep)
            return
        }
        // acquire; pairs with release stores in HandleAtomicsWaitSvcRequest cancel and RequestClose
        if cancel_flag.Load(atomic.Acquire) != 0 || pipe.closed.Load(atomic.Acquire) != 0 {
            _ = agents.AtomicsWaitRemoveOrCheckWith(mut eng, sup.waiters, wref, self_id.signifier)
            RestoreAgentRunningAfterBlocking(slot)
            var rep := runtime.SvcPacket.Empty(sup.heap, agents.SvcOpAtomicsWaitPrepare)
            rep.status = AwStatusTerm
            _ = pipe.PushRep(rep)
            return
        }
        if has_timeout {
            now := native.MonotonicNowNs()
            if now >= deadline_ns {
                removed := agents.AtomicsWaitRemoveOrCheckWith(mut eng, sup.waiters, wref, self_id.signifier)
                if removed {
                    RestoreAgentRunningAfterBlocking(slot)
                    var rep := runtime.SvcPacket.Empty(sup.heap, agents.SvcOpAtomicsWaitPrepare)
                    rep.status = AwStatusTimedOut
                    _ = pipe.PushRep(rep)
                    return
                }
                // Notify won the race right as timeout fired: wait briefly for CompleteWait to publish Ok.
                var spins := 0
                var cur := slot.ReadWait()
                for cur.seq == ticket && cur.status == agents.WaitStatus.Waiting && spins < 128 {
                    atomic.Pause()
                    cur = slot.ReadWait()
                    spins += 1
                }
                RestoreAgentRunningAfterBlocking(slot)
                var rep := runtime.SvcPacket.Empty(sup.heap, agents.SvcOpAtomicsWaitPrepare)
                rep.status = AwStatusOk
                _ = pipe.PushRep(rep)
                return
            }
            rem := deadline_ns -% now
            capped := if rem > 0x7FFF_FFFF_FFFF_FFFF { 0x7FFF_FFFF_FFFF_FFFF } else { rem }
            scope ws := io.Scope() {
                ws.CancelAfter(time.Nanos(Cast[i64](capped)))
                _ = slot.ParkWaker().Wait(io) else {}
            }
        } else {
            _ = slot.ParkWaker().Wait(io) else {
                _ = agents.AtomicsWaitRemoveOrCheckWith(mut eng, sup.waiters, wref, self_id.signifier)
                RestoreAgentRunningAfterBlocking(slot)
                var rep := runtime.SvcPacket.Empty(sup.heap, agents.SvcOpAtomicsWaitPrepare)
                rep.status = AwStatusTerm
                _ = pipe.PushRep(rep)
                return
            }
        }
        // If `ParkWaker` woke due to GC/TERM/SOFT while wait is still Waiting, nudge JS thread's `pipe.rep_seq`.
        w2 := slot.ReadWait()
        if w2.seq == ticket && w2.status == agents.WaitStatus.Waiting {
            // acq_rel; pairs with acquire load in AtomicsWaitSvcTransact
            _ = pipe.rep_seq.FetchAdd(1, atomic.AcqRel)
            pipe.rep_seq.Wake(true)
        }
    }
}

/// Timer task spawned in `svc_sub` for a timed `Atomics.waitAsync` entry.
RunWaitAsyncTimerTask(
    io: Io,
    sup: &ClusterSupervisorShared,
    self_id: agents.AgentId,
    wref: agents.AgentWaiterRef,
    ticket: u32,
    block: agents.BlockRef,
    timeout_ns: u64,
) {
    capped := if timeout_ns > 0x7FFF_FFFF_FFFF_FFFF { 0x7FFF_FFFF_FFFF_FFFF } else { timeout_ns }
    io.Sleep(time.Nanos(Cast[i64](capped))) else { return }
    var eng := sync.EngineSync.New()
    removed := agents.AtomicsWaitRemoveOrCheckWith(mut eng, sup.waiters, wref, self_id.signifier)
    if !removed {
        // Already notified by `Atomics.notify` or cleared on teardown.
        return
    }
    var delivered := false
    if ib := sup.inboxes {
        rec := agents.InboxRecord.NewWaitAsyncResolve(sup.heap, self_id, ticket, block, true) else {
            if block.index != 0 {
                _ = sup.stores.ReleaseShared(sup.cage_val, sup.tbl, trusted.StoreIndex(raw: block.index))
            }
            return
        }
        st := ib.PushRecord(sup.reg, self_id, rec, false)
        delivered = st == agents.InboxPushStatus.Ok
    }
    if !delivered && block.index != 0 {
        _ = sup.stores.ReleaseShared(sup.cage_val, sup.tbl, trusted.StoreIndex(raw: block.index))
    }
}
