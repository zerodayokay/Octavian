// Why: Static Promise helpers wrap values, reject immediately, expose external resolvers, or invoke callbacks safely.
//
// What: PromiseResolveStatic, PromiseRejectStatic, PromiseWithResolvers, PromiseTry, and PromiseSpecies.
//
// How: Reserves capability temporaries below caller arguments for Promise.try and copies rest arguments via a stack buffer or scratch sub-arena before calling.

import oct_heap.word
import oct_object.realm
import runtime

// ECMA-262 27.5.4.7 Promise.resolve (sec-promise.resolve)
/// Promise.resolve: x itself when it is a promise of this constructor, else a new promise resolved with it.
export PromiseResolveStatic(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let C be the this value. 2. If C is not an Object, throw a TypeError exception.
    if ThisObject(&*env, fp).IsNone() {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Promise.resolve called on a non-object")
    }
    // Temporaries: 0 to 2 the capability (C first), 3 x.
    t := runtime.Reserve(env, fp, 1, 4) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 3, runtime.Arg(&*env, fp, 0))
    // 3. Return ? PromiseResolve(C, x).
    return runtime.PromiseResolve(env, &t, 0)
}

// ECMA-262 27.5.4.6 Promise.reject (sec-promise.reject)
/// Promise.reject: a new promise of this constructor rejected with r.
export PromiseRejectStatic(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let C be the this value.
    t := runtime.Reserve(env, fp, 1, 3) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    // 2. Let promiseCapability be ? NewPromiseCapability(C).
    made := runtime.NewPromiseCapability(env, &t, 0, false)
    if word.IsSentinel(made) {
        return made
    }
    // 3. Perform ? Call(promiseCapability.[[Reject]], undefined, « r »).
    done := runtime.CapReject(env, &t, 0, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(done) {
        return done
    }
    // 4. Return promiseCapability.[[Promise]].
    return t.Load(&*env.vs, 0)
}

// ECMA-262 27.5.4.9 Promise.withResolvers (sec-promise.withResolvers)
/// Promise.withResolvers: an object holding a new promise and its resolve and reject functions.
export PromiseWithResolvers(env: mut runtime.Env, fp: u64): word.Value {
    // Temporaries: 0 to 2 the capability (C first), 3 the result object.
    t := runtime.Reserve(env, fp, 0, 4) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    // 1. Let C be the this value. 2. Let promiseCapability be ? NewPromiseCapability(C): its functions are returned.
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    made := runtime.NewPromiseCapability(env, &t, 0, true)
    if word.IsSentinel(made) {
        return made
    }
    // 3. Let obj be OrdinaryObjectCreate(%Object.prototype%).
    obj := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(obj) {
        return obj
    }
    t.Store(mut *env.vs, 3, obj)
    // 4. Perform ! CreateDataPropertyOrThrow(obj, "promise", promiseCapability.[[Promise]]). 5. "resolve",
    // [[Resolve]]. 6. "reject", [[Reject]].
    names := ["promise", "resolve", "reject"]
    for i in 0..3 {
        atom := runtime.PromiseAtom(env, names[i]) else {
            return runtime.InternalIn(env)
        }
        if word.IsSentinel(runtime.GenericDefineNamed(env, t.Load(&*env.vs, 3), atom, t.Load(&*env.vs, Cast[u64](i)))) {
            return word.Exc
        }
    }
    // 7. Return obj.
    return t.Load(&*env.vs, 3)
}

// ECMA-262 27.5.4.8 Promise.try (sec-promise.try)
/// Promise.try: a new promise settled by calling callback with args now.
export PromiseTry(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let C be the this value. 2. If C is not an Object, throw a TypeError exception.
    if ThisObject(&*env, fp).IsNone() {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Promise.try called on a non-object")
    }
    // The arguments stay readable below the capability's temporaries (arity: all of them, at least the callback's, so
    // that `Promise.try()` reads its callback as undefined, not a temporary).
    argc := runtime.ArgCount(&*env, fp)
    arity := if argc > 0 { argc } else { 1 }
    t := runtime.Reserve(env, fp, arity, 3) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    return TryIn(env, fp, &t, argc)
}

// try's steps 3 to 7 over its temporaries `t`, with the frame's `argc` arguments.
TryIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, argc: u32): word.Value {
    // 3. Let promiseCapability be ? NewPromiseCapability(C).
    made := runtime.NewPromiseCapability(env, t, 0, false)
    if word.IsSentinel(made) {
        return made
    }
    // 4. Let status be Completion(Call(callback, undefined, args)).
    status := CallWithRest(env, fp, argc)
    if status == word.Term {
        return status
    }
    // 5. If status is an abrupt completion, perform ? Call(promiseCapability.[[Reject]], undefined,
    // « status.[[Value]] »). 6. Else, perform ? Call(promiseCapability.[[Resolve]], undefined, « status.[[Value]] »).
    if status == word.Exc {
        done := runtime.CapReject(env, t, 0, runtime.TakePending(env))
        return Settled(&*env, t, done)
    }
    done := runtime.CapResolve(env, t, 0, status)
    return Settled(&*env, t, done)
}

/// 7. Return promiseCapability.[[Promise]] (temporary 0 of `t`) once its settling `done` returned normally; else
/// `done`, a sentinel.
Settled(env: &runtime.Env, t: &runtime.Temps, done: word.Value): word.Value {
    return if word.IsSentinel(done) { done } else { t.Load(&*env.vs, 0) }
}

/// Calls argument 0 of the frame at `fp` with `this` undefined and arguments 1 to `argc - 1`, copied out of the frame
/// just before the call (nothing between collects).
CallWithRest(env: mut runtime.Env, fp: u64, argc: u32): word.Value {
    n := if argc > 1 { Cast[int](argc) - 1 } else { 0 }
    if n <= RestStackArgs {
        var buf: [RestStackArgs]word.Value = [word.Undefined; RestStackArgs]
        for i in 0..n {
            buf[i] = runtime.Arg(&*env, fp, Trunc[u32](i + 1))
        }
        return runtime.Call(env, runtime.Arg(&*env, fp, 0), word.Undefined, buf[0..n])
    }
    // Use a fresh sub-arena per call instead of mark/release on the agent's scratch arena.
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    var list := sc.Slice[word.Value](n) else {
        return runtime.InternalIn(env)
    }
    for i in 0..n {
        list[i] = runtime.Arg(&*env, fp, Trunc[u32](i + 1))
    }
    return runtime.Call(env, runtime.Arg(&*env, fp, 0), word.Undefined, list[..])
}

// ECMA-262 27.5.4.10 get Promise [ %Symbol.species% ] (sec-get-promise-%symbol.species%)
/// `get Promise[Symbol.species]`: returns `this`.
export PromiseSpecies(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.ThisArg(&*env, fp)
}

/// The most rest arguments `try` passes from a stack buffer (a target); more go through a scratch list.
const RestStackArgs: int = 16
