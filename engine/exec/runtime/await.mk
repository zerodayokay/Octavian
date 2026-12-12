// Why: An invocation has at most one active await. Its two callbacks
// share the same target and differ only in how they resume the frame.
// What: Reuse one internal reaction record for the life of that invocation.
// How: Keep the job in a traced field, use the normal pending list and
// microtask queue, and consume the link before entering the continuation.

import oct_heap.cage
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.prop
import oct_object.realm

const AwaitGenerator: u32 = 2

// The absence of "then" must cover the entire prototype chain. Only
// ordinary records with null or the realm's original Object prototype
// qualify. All other objects go through Get, including promise subclasses.
DefinitelyNoThen(env: &Env, v: word.Value): bool {
    if !word.IsObject(v) { return true }
    key := match prop.AtomPropertyKey(env.s.Cells(), env.names.promise_then) {
        .Named(k) { k }
        .Index(i: _) { return false }
    }
    sid := env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(v), cage.ObjectHeaderBytes)
    rec := env.ss.GetShape(sid)
    if rec.instance_type != cell.InstanceOrdinary || !IsPlainRayIcShape(&rec) ||
        rec.realm_subspace != env.realm.Subspace() ||
        env.ss.LookupOwn(sid, &rec, key.Index(), key.hash).found.IsSome() {
        return false
    }
    if rec.prototype == realm.ProtoNull { return true }
    if rec.prototype != realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto) { return false }
    proto := env.realm.GetIntrinsic(realm.IntrinsicId.ObjectProto)
    if !word.IsObject(proto) { return false }
    psid := env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(proto), cage.ObjectHeaderBytes)
    pr := env.ss.GetShape(psid)
    return pr.instance_type == cell.InstanceOrdinary && IsPlainRayIcShape(&pr) &&
        pr.prototype == realm.ProtoNull && env.ss.LookupOwn(psid, &pr, key.Index(), key.hash).found.IsNone()
}

// ECMA-262 27.7.5.3 Await (sec-await). PromiseResolve can call script and
// throw synchronously. Complete that step before saving the frame.
PrepareAwait(env: mut Env, t: &Temps, direct: bool): word.Value {
    if !direct {
        p := PromiseResolve(env, t, 1)
        if word.IsSentinel(p) { return p }
        t.Store(mut *env.vs, 1, p)
    }
    var job := env.s.bt.CellLoadValue(env.s.c, TempIndex(&*env, t, 0), GenCellBytes, OffGenAwaitJob)
    if !word.IsObject(job) {
        job = NewPromiseRecord(env, KindAwaitPromise, ReactionCaptures) else err {
            return Fault(env, err)
        }
        var h := HeapOf(mut *env.s)
        if !closure.InitCapture(mut h, word.RefIndex(job), ReactionBytes(), AwaitGenerator, t.Load(&*env.vs, 0)) ||
            !h.StoreValue(word.RefIndex(t.Load(&*env.vs, 0)), GenCellBytes, OffGenAwaitJob, job) {
            return InternalIn(env)
        }
    }
    t.Store(mut *env.vs, 2, job)
    return word.Undefined
}

// For non-thenables, only the single fulfillment job is observable.
// A real promise can have earlier reactions or a pending rejection hook.
LinkAwait(env: mut Env, t: &Temps, direct: bool): word.Value {
    var state := PromiseFulfilled
    if !direct {
        p := TempIndex(&*env, t, 1)
        state = PromiseStateOf(env, p)
        if state == PromiseRejected && !PromiseIsHandled(env, p) {
            TrackRejection(env, t.Load(&*env.vs, 1), RejectionOp.Handle)
        }
    }
    job := t.Load(&*env.vs, 2)
    kind := if direct { KindAwaitValue } else { KindAwaitPromise }
    if !env.s.bt.CellStoreValue(env.s.c, word.RefIndex(job), ReactionBytes(), CaptureOff(0), word.BoxInt32(kind)) {
        return InternalIn(env)
    }
    if state == PromisePending {
        if !AppendReaction(env, TempIndex(&*env, t, 1), job) { return InternalIn(env) }
    } else {
        value := t.Load(&*env.vs, if direct { 4 } else { 1 })
        var h := HeapOf(mut *env.s)
        if !h.StoreValue(word.RefIndex(job), ReactionBytes(), CaptureOff(ReactionLink), value) {
            return InternalIn(env)
        }
        r := QueueMicrotask(env, job, true)
        if word.IsSentinel(r) { return r }
    }
    if !direct && !MarkHandled(env, TempIndex(&*env, t, 1)) { return InternalIn(env) }
    return word.Undefined
}

RunAwaitJob(env: mut Env, job: word.Value, direct: bool): word.Value {
    j := word.RefIndex(job)
    record := env.s.bt.ReadCell(env.s.c, j, ReactionBytes()) else { return InternalIn(env) }
    generator := record.Value(CaptureOff(AwaitGenerator))
    link := record.Value(CaptureOff(ReactionLink))
    var arg := link
    var reject := false
    if !direct {
        if !word.IsObject(link) { return InternalIn(env) }
        p := word.RefIndex(link)
        reject = PromiseStateOf(env, p) == PromiseRejected
        arg = PromiseResultOf(env, p)
    }
    // Releasing the old link is essential. The next await may immediately
    // append this same record to an unrelated pending promise.
    var h := HeapOf(mut *env.s)
    if !h.StoreValue(j, ReactionBytes(), CaptureOff(ReactionLink), word.Undefined) {
        return InternalIn(env)
    }
    return AsyncResume(env, generator, arg, reject)
}
