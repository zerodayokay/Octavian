// Why: Promise operations need a clean seam to the agent's job queue, host rejection
// tracker, AsyncContext hooks, realm %Promise%, and property atoms.
// What: PromiseConstructorOf, PromiseAtom, and internal EnqueuePromiseJob / TrackRejection.
// How: captures active AsyncContext tokens and notifies HostEventLoopHooks on enqueue,
// and forwards rejection events through realm.NotifyPromiseRejection.

import oct_heap.word
import oct_object.closure
import oct_object.realm

/// HostEnqueuePromiseJob(job, realm) (ECMA-262 9.5.5): `job` (a job record, promise_jobs.mk) goes on the agent's
/// microtask queue, capturing any active host AsyncContext token and notifying `HostEventLoopHooks`.
EnqueuePromiseJob(env: mut Env, job: word.Value): word.Value {
    return QueueMicrotask(env, job, false)
}

QueueMicrotask(env: mut Env, job: word.Value, reaction: bool): word.Value {
    var async_tok: u64 = 0
    if hel := env.host_event_loop {
        async_tok = hel.SnapshotAsyncContext()
    }
    host := PromiseHost.Default()
    host.Enqueue(env, job) else err {
        return Fault(env, err)
    }
    pos := env.jobs.job_meta.Len() - 1
    env.jobs.job_meta.ItemsMut()[pos].token = async_tok
    if reaction { env.jobs.job_meta.ItemsMut()[pos].kind = JobKind.Reaction }
    if hel := env.host_event_loop {
        hel.OnEnqueueMicrotask()
        hel.Wake()
    }
    return word.Undefined
}

/// HostPromiseRejectionTracker(promise, operation) (ECMA-262 27.5.1.9) wired to `env.realm.NotifyPromiseRejection`.
TrackRejection(env: mut Env, promise: word.Value, op: RejectionOp) {
    op_u8 := match op {
        RejectionOp.Reject { realm.RejectionOpReject }
        RejectionOp.Handle { realm.RejectionOpHandle }
    }
    env.realm.NotifyPromiseRejection(promise, op_u8)
}

/// The function index of PromiseInternalNative (promise_internal.mk), which every function the promise operations
/// make names; none when the realm has none (the caller fails with an internal error, G1).
PromiseInternalIndex(env: &Env): ?u32 {
    f := env.realm.GetIntrinsic(realm.IntrinsicId.PromiseInternal)
    if !word.IsObject(f) { return none }
    return some(env.s.bt.CellLoadRef32(env.s.c, word.RefIndex(f), closure.OffCaptureCount, closure.OffFunctionIndex))
}

/// %Promise.prototype% as a root shape's prototype, or none in a realm without the Promise intrinsics.
PromiseProtoKey(env: &Env): ?u64 {
    return if word.IsObject(PromiseProtoObject(env)) { some(realm.EncodeIntrinsicProto(realm.IntrinsicId.PromiseProto)) } else { none }
}

/// Returns the `%Promise%` constructor from `env`'s current realm (`ECMA-262 27.2.3`).
export PromiseConstructorOf(env: &Env): word.Value {
    return env.realm.GetIntrinsic(realm.IntrinsicId.Promise)
}

PromiseProtoObject(env: &Env): word.Value {
    return env.realm.GetIntrinsic(realm.IntrinsicId.PromiseProto)
}

/// The atom of `name`, a property 27.5 reads or defines (`then`, `resolve`, `promise`, `reject`, `status`, `value`,
/// `reason`, `errors`): none when interning it fails (out of memory).
/// OCT: interned at each use until `Names` carries them (a coordinator delta, status "Coordinator deltas").
export PromiseAtom(env: mut Env, name: str): ?u32 {
    a := env.s.InternBytes(env.atoms, name.AsBytes()) else {
        return none
    }
    return some(a)
}
