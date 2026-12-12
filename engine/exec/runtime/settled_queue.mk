// Why: A settled promise will never need another reaction list node.
// What: Store its selected handler and intrinsic child in the job queue.
// How: Trace them with the parent, then reload the child after callback
// code. Custom capabilities and host or debugger jobs keep full records.

import oct_heap.word

CanQueueSettled(env: &Env, t: &Temps, cap: u64): bool {
    return env.host_event_loop.IsNone() && env.realm.SecondaryRealmCount() == 0 &&
        !env.pk.Has(InterruptStepBit) && word.IsObject(t.Load(&*env.vs, cap)) &&
        t.Load(&*env.vs, cap +% 1) == word.Undefined && t.Load(&*env.vs, cap +% 2) == word.Undefined
}

// ECMA-262 PerformPromiseThen steps 10 to 14. The state is immutable.
QueueSettled(env: mut Env, t: &Temps, base: u64, cap: u64, state: u32): word.Value {
    h := if state == PromiseFulfilled { base +% 1 } else { base +% 2 }
    entry := JobMeta(token: 0, kind: JobKind.Settled, handler: t.Load(&*env.vs, h), derived: t.Load(&*env.vs, cap))
    PushJob(env, t.Load(&*env.vs, base), entry) else err {
        return Fault(env, err)
    }
    if !MarkHandled(env, TempIndex(&*env, t, base)) { return InternalIn(env) }
    return t.Load(&*env.vs, cap)
}

// The debugger requests a callable before starting its own turn. If
// stepping began after enqueue, rebuild the closure while all three
// values are still traced in the queue.
MaterializeReaction(env: mut Env, i: int): word.Value {
    entry := env.jobs.job_meta.Items()[i]
    init := [env.jobs.jobs.Items()[i], entry.handler, entry.handler, entry.derived, word.Undefined, word.Undefined]
    t := ReserveTopWith(env, &init) else { return word.Exc }
    defer Release(env, t)
    job := NewReactionRecord(env, &t, 3, 1, some(0))
    if word.IsSentinel(job) { return job }
    env.jobs.jobs.ItemsMut()[i] = job
    env.jobs.job_meta.ItemsMut()[i] = JobMeta(token: entry.token, kind: JobKind.Reaction, handler: word.Undefined, derived: word.Undefined)
    RememberJobRoots(env, Trunc[u32](i))
    return word.Undefined
}

// ECMA-262 NewPromiseReactionJob. The handler may trigger a moving
// collection, run another checkpoint or cause the queue to grow.
DispatchSettled(env: mut Env, i: int): word.Value {
    if env.pk.Has(InterruptStepBit) || env.realm.SecondaryRealmCount() != 0 {
        rebuilt := MaterializeReaction(env, i)
        if word.IsSentinel(rebuilt) { return rebuilt }
        fn_value := env.jobs.jobs.Items()[i]
        return CallFunction(env, fn_value, word.Undefined, &[])
    }
    parent := SettledResult(&*env, env.jobs.jobs.Items()[i]) else {
        return InternalIn(env)
    }
    handler := env.jobs.job_meta.Items()[i].handler
    if handler == word.Undefined {
        child := env.jobs.job_meta.Items()[i].derived
        return SettleCapability(env, child, word.Undefined, parent.rejected, parent.value)
    }
    result := CallFunction(env, handler, word.Undefined, &[parent.value])
    if result == word.Term { return result }
    if result == word.Exc {
        reason := TakePending(env)
        return RejectPromise(env, word.RefIndex(env.jobs.job_meta.Items()[i].derived), reason)
    }
    return ResolvePromise(env, word.RefIndex(env.jobs.job_meta.Items()[i].derived), result)
}

/// ECMA-262 Promise.prototype.then on an already fulfilled intrinsic
/// promise, called with one handler. All observable property reads and
/// realm changes must go through the ordinary call. A miss never allocates.
export TryFulfilledThen(env: mut Env, parent: word.Value, handler: word.Value): ?word.Value {
    if env.host_event_loop.IsSome() || env.realm.SecondaryRealmCount() != 0 ||
        env.pk.Pending() || !HasIntrinsicPromiseConstructor(&*env, parent) ||
        !HasPromiseSpeciesGetter(&*env) || !CallableTarget(&*env, handler) {
        return none
    }
    bits := env.s.bt.CellLoadRef32(env.s.c, word.RefIndex(parent), PromiseCellBytes(), OffPromiseState)
    if (bits & PromiseStateMask) != PromiseFulfilled { return none }
    handled := (bits & PromiseHandledBit) != 0
    // A successful nursery bump cannot run script or collect, so the
    // queue can take the two arguments without a temporary scope frame.
    sid := env.jobs.builtin_shapes.promise
    if fresh := TryFreshObject(env.s.c, &*env.s.bt, mut *env.s.nursery, mut *env.s.agent_cx, sid, &PendingBody) {
        if word.IsSentinel(fresh) { return some(fresh) }
        return some(PushFulfilled(env, parent, handler, fresh, handled))
    }
    init := [parent, handler]
    t := ReserveTopWith(env, &init) else { return some(word.Exc) }
    defer Release(env, t)
    child := NewPromiseValue(env, word.Undefined)
    if word.IsSentinel(child) { return some(child) }
    return some(PushFulfilled(env, t.Load(&*env.vs, 0), t.Load(&*env.vs, 1), child, handled))
}

PushFulfilled(env: mut Env, parent: word.Value, handler: word.Value, child: word.Value, handled: bool): word.Value {
    entry := JobMeta(token: 0, kind: JobKind.Settled, handler: handler, derived: child)
    PushJob(env, parent, entry) else err {
        return Fault(env, err)
    }
    i := env.jobs.job_meta.Len() - 1
    if !handled && !MarkHandled(env, word.RefIndex(env.jobs.jobs.Items()[i])) {
        return InternalIn(env)
    }
    return env.jobs.job_meta.Items()[i].derived
}
