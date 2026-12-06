// Why: Promise instances attach settlement handlers, catch rejections, and run cleanup callbacks via Promise.prototype.
//
// What: PromiseThen, PromiseCatch, and PromiseFinally.
//
// How: Resolves species constructors and allocates reaction records or finally wrapper closures while keeping the promise and handlers rooted in frame temporaries.

import oct_heap.word
import runtime

// ECMA-262 27.5.5.4 Promise.prototype.then (sec-promise.prototype.then)
/// then: a derived promise of the species constructor, settled by the handler of this promise's outcome. With the
/// realm's %Promise% it allocates the derived promise and one reaction record, and nothing else.
export PromiseThen(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let promise be the this value. 2. If IsPromise(promise) is false, throw a TypeError exception.
    if !runtime.IsPromise(env, runtime.ThisArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Promise.prototype.then called on a non-promise")
    }
    // Temporaries: 0 the promise, 1 and 2 the handlers, 3 to 5 the capability (C first).
    t := runtime.Reserve(env, fp, 2, 6) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return ThenIn(env, fp, &t)
}

// then's steps 3 to 5 over its temporaries `t`.
ThenIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, 2, runtime.Arg(&*env, fp, 1))
    // 3. Let C be ? SpeciesConstructor(promise, %Promise%).
    c := runtime.PromiseSpeciesConstructor(env, t, 0)
    if word.IsSentinel(c) {
        return c
    }
    t.Store(mut *env.vs, 3, c)
    // 4. Let resultCapability be ? NewPromiseCapability(C).
    made := runtime.NewPromiseCapability(env, t, 3, false)
    if word.IsSentinel(made) {
        return made
    }
    // 5. Return PerformPromiseThen(promise, onFulfilled, onRejected, resultCapability).
    return runtime.PerformPromiseThen(env, t, 0, 3)
}

// ECMA-262 27.5.5.1 Promise.prototype.catch (sec-promise.prototype.catch)
/// catch: `then` with no fulfilment handler, looked up and called on the this value (it need not be a promise).
export PromiseCatch(env: mut runtime.Env, fp: u64): word.Value {
    // Temporaries: 0 the this value, 1 undefined, 2 onRejected.
    t := runtime.Reserve(env, fp, 1, 3) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 2, runtime.Arg(&*env, fp, 0))
    // 1. Let promise be the this value. 2. Return ? Invoke(promise, "then", « undefined, onRejected »).
    return runtime.InvokeThen(env, &t, 0, 1)
}

// ECMA-262 27.5.5.3 Promise.prototype.finally (sec-promise.prototype.finally)
/// finally: `then` with functions that call onFinally and pass the outcome through.
export PromiseFinally(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let promise be the this value. 2. If promise is not an Object, throw a TypeError exception.
    if !word.IsObject(runtime.ThisArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Promise.prototype.finally called on a non-object")
    }
    // Temporaries: 0 the promise, 1 onFinally, 2 C, 3 thenFinally, 4 catchFinally.
    t := runtime.Reserve(env, fp, 1, 5) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return FinallyIn(env, fp, &t)
}

// finally's steps 3 to 7 over its temporaries `t`.
FinallyIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 0))
    // 3. Let C be ? SpeciesConstructor(promise, %Promise%). 4. Assert: IsConstructor(C) is true.
    c := runtime.PromiseSpeciesConstructor(env, t, 0)
    if word.IsSentinel(c) {
        return c
    }
    t.Store(mut *env.vs, 2, c)
    if !runtime.IsCallable(env, t.Load(&*env.vs, 1)) {
        // 5. If IsCallable(onFinally) is false, then a. Let thenFinally be onFinally. b. Let catchFinally be onFinally.
        t.Store(mut *env.vs, 3, t.Load(&*env.vs, 1))
        t.Store(mut *env.vs, 4, t.Load(&*env.vs, 1))
    } else {
        // 6.a-b. Let thenFinally be CreateBuiltinFunction(thenFinallyClosure, 1, "", « »).
        tf := runtime.NewPromiseFunction(env, runtime.KindThenFinally, 1, runtime.FinallyCaptures, t, 1)
        if word.IsSentinel(tf) {
            return tf
        }
        t.Store(mut *env.vs, 3, tf)
        // 6.c-d. Let catchFinally be CreateBuiltinFunction(catchFinallyClosure, 1, "", « »).
        cf := runtime.NewPromiseFunction(env, runtime.KindCatchFinally, 1, runtime.FinallyCaptures, t, 1)
        if word.IsSentinel(cf) {
            return cf
        }
        t.Store(mut *env.vs, 4, cf)
    }
    // 7. Return ? Invoke(promise, "then", « thenFinally, catchFinally »).
    return runtime.InvokeThen(env, t, 0, 3)
}
