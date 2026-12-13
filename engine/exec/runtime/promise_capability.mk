// Why: Promise builtins, async functions, and module evaluation create capabilities,
// resolve values, attach reactions, and look up @@species constructors.
// What: NewPromiseCapability, CapResolve, CapReject, PromiseResolve, PerformPromiseThen,
// and PromiseSpeciesConstructor.
// How: stores each capability across three consecutive Temps slots and skips allocating
// resolving closures for direct internal %Promise% capabilities.

import oct_heap.word
import oct_object.closure

// ECMA-262 27.5.1.5 NewPromiseCapability (sec-newpromisecapability)
/// The capability of constructor C, which temporary `at` of `t` holds on entry, in temporaries `at` to `at + 2` on
/// return: a direct one for the realm's %Promise% unless `exposed` (its resolving functions reach script: the
/// combinators pass them to `then`, withResolvers returns them). Undefined, or EXC or TERM with an error pending.
export NewPromiseCapability(env: mut Env, t: &Temps, at: u64, exposed: bool): word.Value {
    // 1. If IsConstructor(C) is false, throw a TypeError exception.
    if !IsConstructor(env, t.Load(&*env.vs, at)) {
        return ThrowIn(env, ErrorKind.TypeError, "Promise resolver is not a constructor")
    }
    // The realm's %Promise%: steps 3 to 9 with nothing observable (its `prototype` is a fixed data property, and the
    // executor is the engine's), so the promise is made directly and its capability is direct.
    if t.Load(&*env.vs, at) == PromiseConstructorOf(&*env) {
        p := NewPromiseValue(env, word.Undefined)
        if word.IsSentinel(p) {
            return p
        }
        t.Store(mut *env.vs, at, p)
        t.Store(mut *env.vs, at +% 1, word.Undefined)
        t.Store(mut *env.vs, at +% 2, word.Undefined)
        // Exposed: the resolving functions the Promise constructor would hand the executor (27.5.3.1 step 8).
        return if exposed { CreateResolvingFunctions(env, t, at, at +% 1) } else { word.Undefined }
    }
    // 2. NOTE. 3. Let resolvingFunctions be the Record { [[Resolve]]: undefined, [[Reject]]: undefined }. 4-5. Let
    // executor be CreateBuiltinFunction(executorClosure, 2, "", « »): the record is the executor's captures 1 and 2.
    t.Store(mut *env.vs, at +% 1, word.Undefined)
    t.Store(mut *env.vs, at +% 2, word.Undefined)
    executor := NewPromiseFunction(env, KindExecutor, 2, 3, t, at +% 1)
    if word.IsSentinel(executor) {
        return executor
    }
    t.Store(mut *env.vs, at +% 1, executor)
    // 6. Let promise be ? Construct(C, « executor »).
    promise := Construct(env, t.Load(&*env.vs, at), &[t.Load(&*env.vs, at +% 1)], t.Load(&*env.vs, at))
    if word.IsSentinel(promise) {
        return promise
    }
    t.Store(mut *env.vs, at, promise)
    ExecutorSlots(env, t, at +% 1)
    // 7. If IsCallable(resolvingFunctions.[[Resolve]]) is false, throw a TypeError exception.
    // 8. If IsCallable(resolvingFunctions.[[Reject]]) is false, throw a TypeError exception.
    if !IsCallable(env, t.Load(&*env.vs, at +% 1)) || !IsCallable(env, t.Load(&*env.vs, at +% 2)) {
        return ThrowIn(env, ErrorKind.TypeError, "Promise resolve or reject function is not callable")
    }
    // 9. Return the PromiseCapability Record { [[Promise]]: promise, [[Resolve]], [[Reject]] }.
    return word.Undefined
}

// Replaces the executor in temporary `at` of `t` by the [[Resolve]] it recorded, and writes its [[Reject]] to `at + 1`.
ExecutorSlots(env: mut Env, t: &Temps, at: u64) {
    var h := HeapOf(mut *env.s)
    f := word.RefIndex(t.Load(&*env.vs, at))
    t.Store(mut *env.vs, at, closure.LoadCapture(&h, f, 3, 1))
    t.Store(mut *env.vs, at +% 1, closure.LoadCapture(&h, f, 3, 2))
}

/// Resolves the capability in temporaries `at` to `at + 2` of `t` with `v` (`Call(capability.[[Resolve]],
/// undefined, « v »)`). Undefined, or EXC or TERM with an error pending.
export CapResolve(env: mut Env, t: &Temps, at: u64, v: word.Value): word.Value {
    return SettleCapability(env, t.Load(&*env.vs, at), t.Load(&*env.vs, at +% 1), false, v)
}

/// Rejects the capability in temporaries `at` to `at + 2` of `t` with `v` (`Call(capability.[[Reject]], undefined,
/// « v »)`). Undefined, or EXC or TERM with an error pending.
export CapReject(env: mut Env, t: &Temps, at: u64, v: word.Value): word.Value {
    return SettleCapability(env, t.Load(&*env.vs, at), t.Load(&*env.vs, at +% 2), true, v)
}

// ECMA-262 27.5.4.7.1 PromiseResolve (sec-promise-resolve)
/// PromiseResolve with C in temporary `at` of `t` and x in `at + 3`; the capability it makes takes `at` to `at + 2`.
/// The promise, or EXC or TERM with an error pending.
export PromiseResolve(env: mut Env, t: &Temps, at: u64): word.Value {
    // 1. If IsPromise(x) is true, then
    if IsPromise(env, t.Load(&*env.vs, at +% 3)) {
        if t.Load(&*env.vs, at) == PromiseConstructorOf(&*env) &&
            HasIntrinsicPromiseConstructor(&*env, t.Load(&*env.vs, at +% 3)) {
            return t.Load(&*env.vs, at +% 3)
        }
        // a. Let xConstructor be ? Get(x, "constructor").
        xc := GenericGetNamed(env, t.Load(&*env.vs, at +% 3), env.names.constructor)
        if word.IsSentinel(xc) {
            return xc
        }
        // b. If SameValue(xConstructor, C) is true, return x (C is an object, so SameValue is identity).
        if xc == t.Load(&*env.vs, at) {
            return t.Load(&*env.vs, at +% 3)
        }
    }
    // 2. Let promiseCapability be ? NewPromiseCapability(C).
    made := NewPromiseCapability(env, t, at, false)
    if word.IsSentinel(made) {
        return made
    }
    // 3. Perform ? Call(promiseCapability.[[Resolve]], undefined, « x »).
    done := CapResolve(env, t, at, t.Load(&*env.vs, at +% 3))
    if word.IsSentinel(done) {
        return done
    }
    // 4. Return promiseCapability.[[Promise]].
    return t.Load(&*env.vs, at)
}

// ECMA-262 27.5.5.4.1 PerformPromiseThen (sec-performpromisethen)
/// PerformPromiseThen over the promise in temporary `base` of `t`, the handlers in `base + 1` and `base + 2`, and the
/// capability in `cap` to `cap + 2` (all `undefined` when there is none). One reaction record, whose job is enqueued
/// at once when the promise is settled. The capability's promise (`undefined` for none), or EXC with an error pending.
export PerformPromiseThen(env: mut Env, t: &Temps, base: u64, cap: u64): word.Value {
    // 1. Assert: IsPromise(promise) is true. 2. If resultCapability is not present, it is undefined (all undefined).
    // The promise's index is read from its temporary at each use (TempIndex).
    // 3-6. A handler that is not callable is empty; HostMakeJobCallback is the function itself (06 6.1).
    for i in 1..3 {
        if !IsCallable(env, t.Load(&*env.vs, base +% Cast[u64](i))) {
            t.Store(mut *env.vs, base +% Cast[u64](i), word.Undefined)
        }
    }
    state := PromiseStateOf(env, TempIndex(&*env, t, base))
    // 11.c. If promise.[[PromiseIsHandled]] is false, perform HostPromiseRejectionTracker(promise, "handle"): before
    // the job is made, as in the specification's order.
    if state == PromiseRejected && !PromiseIsHandled(env, TempIndex(&*env, t, base)) {
        TrackRejection(env, t.Load(&*env.vs, base), RejectionOp.Handle)
    }
    // 7-8. The fulfil and reject reactions: one record holding both handlers, armed as the job of `p` when settled.
    var settled: ?u64 = none
    if state != PromisePending {
        settled = some(base)
    }
    if state != PromisePending && CanQueueSettled(&*env, t, cap) {
        return QueueSettled(env, t, base, cap, state)
    }
    r := NewReactionRecord(env, t, cap, base +% 1, settled)
    if word.IsSentinel(r) {
        return r
    }
    t.Store(mut *env.vs, base +% 1, r)
    // 9. If promise.[[PromiseState]] is pending, append the reactions to its lists. 10-11. Else the reaction's job
    // with the result as its argument (b-c. NewPromiseReactionJob), and d-e. HostEnqueuePromiseJob(job.[[Job]],
    // job.[[Realm]]) (which fails only on a storage fault).
    if state == PromisePending {
        if !AppendReaction(env, TempIndex(&*env, t, base), t.Load(&*env.vs, base +% 1)) {
            return InternalIn(env)
        }
    } else {
        queued := QueueMicrotask(env, t.Load(&*env.vs, base +% 1), true)
        if word.IsSentinel(queued) {
            return queued
        }
    }
    // 12. Set promise.[[PromiseIsHandled]] to true.
    if !MarkHandled(env, TempIndex(&*env, t, base)) {
        return InternalIn(env)
    }
    // 13. If resultCapability is undefined, return undefined. 14. Else, return resultCapability.[[Promise]].
    return t.Load(&*env.vs, cap)
}

// ECMA-262 7.3.22 SpeciesConstructor (sec-speciesconstructor)
// For the promise prototype's methods (`Promise.prototype.then`, `Promise.prototype.finally`).
/// The constructor `then` and `finally` derive their promise with, for the promise in temporary `at` of `t`: the
/// constructor, or EXC or TERM with an error pending. `default` is the realm's %Promise%.
export PromiseSpeciesConstructor(env: mut Env, t: &Temps, at: u64): word.Value {
    if HasIntrinsicPromiseConstructor(&*env, t.Load(&*env.vs, at)) && HasPromiseSpeciesGetter(&*env) {
        return PromiseConstructorOf(&*env)
    }
    // 1. Let C be ? Get(O, "constructor").
    c := GenericGetNamed(env, t.Load(&*env.vs, at), env.names.constructor)
    if word.IsSentinel(c) {
        return c
    }
    // 2. If C is undefined, return defaultConstructor.
    if c == word.Undefined {
        return PromiseConstructorOf(&*env)
    }
    // 3. If C is not an Object, throw a TypeError exception.
    if !word.IsObject(c) {
        return ThrowIn(env, ErrorKind.TypeError, "object.constructor is not an object")
    }
    st := ReserveTopWith(env, &[c]) else {
        return word.Exc
    }
    defer Release(env, st)
    // 4. Let S be ? Get(C, %Symbol.species%).
    if env.names.species != 0 {
        s := GenericGetKeyed(env, st.Load(&*env.vs, 0), word.EncodeSymbolUnchecked(env.names.species))
        if word.IsSentinel(s) {
            return s
        }
        // 5. If S is either undefined or null, return defaultConstructor.
        if word.IsUndefinedOrNull(s) {
            return PromiseConstructorOf(&*env)
        }
        st.Store(mut *env.vs, 0, s)
    }
    // 6. If IsConstructor(S) is true, return S.
    if IsConstructor(env, st.Load(&*env.vs, 0)) {
        return st.Load(&*env.vs, 0)
    }
    // 7. Throw a TypeError exception.
    return ThrowIn(env, ErrorKind.TypeError, "Promise species is not a constructor")
}
