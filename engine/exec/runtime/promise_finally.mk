// Why: Promise.prototype.finally wraps fulfillment and rejection callbacks so onFinally
// runs before propagating the original value or throwing the original reason.
// What: FinallyCaptures constant and internal FinallyFunction handler.
// How: stores onFinally and constructor C in captures 1-2, invokes onFinally, resolves its
// result via PromiseResolve, and chains a one-capture value thunk or thrower.

import oct_heap.word

/// Captures of thenFinally and catchFinally.
export const FinallyCaptures: u32 = 3

// The temporaries of a finally function: 0 to 2 PromiseResolve's capability (C first), 3 its x (onFinally's result),
// 4 the value or reason (the thunk's capture), 5 the promise and then the thunk.
const FinCells: u64 = 6

// ECMA-262 27.5.5.3 Promise.prototype.finally ( onFinally ), step 6.a's thenFinallyClosure and 6.c's
// catchFinallyClosure
/// The finally function running at `fp` (catchFinally when `catch`): calls onFinally, waits for its result through
/// PromiseResolve(C, result), then passes on the value (or throws the reason) by `then` with a thunk.
FinallyFunction(env: mut Env, fp: u64, catch: bool): word.Value {
    t := Reserve(env, fp, 1, FinCells) else {
        return word.Exc
    }
    defer Release(env, t)
    return FinallyIn(env, fp, &t, catch)
}

// FinallyFunction's steps over its temporaries `t` (FinCells).
FinallyIn(env: mut Env, fp: u64, t: &Temps, catch: bool): word.Value {
    // i. Let result be ? Call(onFinally, undefined).
    result := CallFunction(env, PromiseSlot(env, fp, 1), word.Undefined, NoArgs[..])
    if word.IsSentinel(result) {
        return result
    }
    t.Store(mut *env.vs, 3, result)
    // ii. Let p be ? PromiseResolve(C, result).
    t.Store(mut *env.vs, 0, PromiseSlot(env, fp, 2))
    p := PromiseResolve(env, t, 0)
    if word.IsSentinel(p) {
        return p
    }
    t.Store(mut *env.vs, 5, p)
    // iii-iv. Let returnValue (throwReason) be an Abstract Closure that returns value (throws reason); let valueThunk
    // (thrower) be CreateBuiltinFunction(returnValue, 0, "", « »).
    t.Store(mut *env.vs, 4, Arg(&*env, fp, 0))
    thunk := NewPromiseFunction(env, if catch { KindThrower } else { KindValueThunk }, 0, 2, t, 4)
    if word.IsSentinel(thunk) {
        return thunk
    }
    t.Store(mut *env.vs, 4, thunk)
    // v. Return ? Invoke(p, "then", « valueThunk ») (« thrower »).
    then_atom := PromiseAtom(env, "then") else {
        return InternalIn(env)
    }
    f := GenericGetNamed(env, t.Load(&*env.vs, 5), then_atom)
    if word.IsSentinel(f) {
        return f
    }
    return CallFunction(env, f, t.Load(&*env.vs, 5), [t.Load(&*env.vs, 4)][..])
}
