// A fulfilled await needs just its generator and the value to deliver.
// The queue traces both until the callback returns. Debuggers and crossed
// realms require the ordinary callable, which can be built at handoff.

import oct_heap.word
import oct_object.closure

/// True when no host microtask hook requires materialized job closures or host-owned queue draining.
HostAllowsFastQueue(env: &Env): bool {
    if hel := env.host_event_loop {
        if hel.drain_microtasks.IsSome() || hel.on_enqueue_microtask.IsSome() {
            return false
        }
    }
    return true
}

CanQueueAwait(env: &Env): bool {
    return HostAllowsFastQueue(env) && env.realm.SecondaryRealmCount() == 0 && !env.pk.Has(InterruptStepBit)
}

PushFastJob(env: mut Env, job: word.Value, kind: JobKind, handler: word.Value, derived: word.Value): OutOfMemory!void {
    var tok: u64 = 0
    if hel := env.host_event_loop {
        tok = hel.SnapshotAsyncContext()
    }
    entry := JobMeta(token: tok, kind: kind, handler: handler, derived: derived)
    try PushJob(env, job, entry)
    if hel := env.host_event_loop {
        hel.Wake()
    }
}

QueueAwait(env: mut Env, generator: word.Value, value: word.Value): word.Value {
    PushFastJob(env, generator, JobKind.AwaitValue, value, word.Undefined) else err {
        return Fault(env, err)
    }
    return word.Undefined
}

MaterializeAwait(env: mut Env, i: int): word.Value {
    t := ReserveTop(env, 1) else { return word.Exc }
    defer Release(env, t)
    job := NewPromiseRecord(env, KindAwaitValue, ReactionCaptures) else err {
        return Fault(env, err)
    }
    t.Store(mut *env.vs, 0, job)
    var h := HeapOf(mut *env.s)
    if !closure.InitCapture(mut h, word.RefIndex(t.Load(&*env.vs, 0)), ReactionBytes(), AwaitGenerator, env.jobs.jobs.Items()[i]) ||
        !closure.InitCapture(mut h, word.RefIndex(t.Load(&*env.vs, 0)), ReactionBytes(), ReactionLink, env.jobs.job_meta.Items()[i].handler) {
        return InternalIn(env)
    }
    token := env.jobs.job_meta.Items()[i].token
    env.jobs.jobs.ItemsMut()[i] = t.Load(&*env.vs, 0)
    env.jobs.job_meta.ItemsMut()[i] = JobMeta(token: token, kind: JobKind.Reaction, handler: word.Undefined, derived: word.Undefined)
    RememberJobRoots(env, Trunc[u32](i))
    return word.Undefined
}

DispatchAwait(env: mut Env, i: int, cache: mut ?RayFrameCache): word.Value {
    if !CanQueueAwait(&*env) {
        rebuilt := MaterializeAwait(env, i)
        if word.IsSentinel(rebuilt) { return rebuilt }
        return CallFunction(env, env.jobs.jobs.Items()[i], word.Undefined, &[])
    }
    init := [env.jobs.jobs.Items()[i], env.jobs.job_meta.Items()[i].handler, word.Undefined, word.Undefined]
    t := ReserveTopWith(env, &init) else { return word.Exc }
    defer Release(env, t)
    if batch := mut *cache { return AsyncResume(env, t, false, some(mut *batch)) }
    return AsyncResume(env, t, false, none)
}

// With only an await reaction, the fulfilled value is the continuation's
// input. An ordinary then callback or a linked successor needs the full
// reaction list walk.
SingleAwait(env: &Env, head: u32): ?word.Value {
    record := env.s.bt.ReadCell(env.s.c, head, ReactionBytes()) else { return none }
    if ReactionField(&record, 0) != word.BoxInt32(KindAwaitPromise) ||
        ReactionField(&record, ReactionLink) != word.Undefined || !CanQueueAwait(env) { return none }
    return some(ReactionField(&record, AwaitGenerator))
}

// Keep the record reachable from the promise until the continuation
// has its own root in the microtask queue. A successful queue push and
// the final barrier invoke neither user code nor a collection.
FulfillAwait(env: mut Env, p: u32, generator: word.Value, value: word.Value): word.Value {
    next := QueueAwait(env, generator, value)
    if word.IsSentinel(next) { return next }
    var h := HeapOf(mut *env.s)
    return if h.StoreRef32(p, PromiseCellBytes(), OffPromiseHeadRef, 0) { word.Undefined } else { InternalIn(env) }
}
