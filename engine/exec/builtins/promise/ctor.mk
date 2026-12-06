// Why: Constructing a Promise allocates the promise cell and runs its executor synchronously with bound resolve/reject functions.
//
// What: PromiseConstructor.
//
// How: Validates NewTarget and callable executor up front, reserves frame temporaries for the promise and resolving pair, and catches executor throws to reject the promise.

import oct_heap.word
import runtime

// ECMA-262 27.5.3.1 Promise (sec-promise-executor)
/// %Promise%: a new promise of NewTarget, whose executor is called at once with its resolving functions; a throw of
/// the executor rejects it.
export PromiseConstructor(env: mut runtime.Env, fp: u64): word.Value {
    // 1. If NewTarget is undefined, throw a TypeError exception.
    if runtime.NewTargetArg(&*env, fp) == word.Undefined {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Promise constructor cannot be invoked without 'new'")
    }
    // 2. If IsCallable(executor) is false, throw a TypeError exception.
    if !runtime.IsCallable(env, runtime.Arg(&*env, fp, 0)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Promise resolver is not a function")
    }
    // Temporaries: 0 the promise, 1 and 2 its resolving functions.
    t := runtime.Reserve(env, fp, 1, 3) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return ConstructIn(env, fp, &t)
}

// The constructor's steps 3 to 11 over its temporaries `t`.
ConstructIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 3-7. Let promise be ? OrdinaryCreateFromConstructor(NewTarget, "%Promise.prototype%", ...), pending, no
    // reactions, not handled.
    t.Store(mut *env.vs, 0, runtime.NewTargetArg(&*env, fp))
    p := runtime.NewPromiseFrom(env, t, 0)
    if word.IsSentinel(p) {
        return p
    }
    t.Store(mut *env.vs, 0, p)
    // 8. Let resolvingFunctions be CreateResolvingFunctions(promise).
    made := runtime.CreateResolvingFunctions(env, t, 0, 1)
    if word.IsSentinel(made) {
        return made
    }
    // 9. Let completion be Completion(Call(executor, undefined, « resolvingFunctions.[[Resolve]],
    // resolvingFunctions.[[Reject]] »)).
    res := runtime.Call(env, runtime.Arg(&*env, fp, 0), word.Undefined, [t.Load(&*env.vs, 1), t.Load(&*env.vs, 2)][..])
    if res == word.Term {
        return res
    }
    if res == word.Exc {
        // 10. If completion is an abrupt completion, then a. Perform ? Call(resolvingFunctions.[[Reject]], undefined,
        // « completion.[[Value]] »).
        rejected := runtime.Call(env, t.Load(&*env.vs, 2), word.Undefined, [runtime.TakePending(env)][..])
        if word.IsSentinel(rejected) {
            return rejected
        }
    }
    // 11. Return promise.
    return t.Load(&*env.vs, 0)
}
