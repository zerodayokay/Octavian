// Why: Adapting a synchronous iterator requires closing it exactly once on
// certain rejected values. Async disposal must await return() and discard its value.
// What: AsyncFromSyncIteratorContinuation and AsyncIterator async disposal.
// How: Share one rooted promise capability and a second consecutive group of
// cells for PromiseResolve followed by PerformPromiseThen.

import oct_heap.word

const KindAsyncFromSyncClose: i32 = 40
const KindAsyncIteratorDispose: i32 = 41

// Keep the capability at the slots RejectAbrupt expects. The original iterator
// stays live beside the PromiseResolve workspace, even when a getter collects.
const AsyncCap: u64 = 0
const AsyncSource: u64 = 3
const AsyncWrapper: u64 = 4
const AsyncFulfilled: u64 = AsyncWrapper + 1
const AsyncRejected: u64 = AsyncWrapper + 2
const AsyncValue: u64 = AsyncRejected + 1
const AsyncSlots: u64 = AsyncValue + 1
const AsyncCaptureCount: u32 = 2

// ECMA-262 27.1.4.4 AsyncFromSyncIteratorContinuation (sec-asyncfromsynciteratorcontinuation)
AsyncFromSyncContinuation(env: mut Env, t: &Temps, close_on_rejection: bool): word.Value {
    // 1-4. A throwing done or value getter rejects without closing the source.
    done_atom := IterInternAtom(env, "done") else {
        return word.Exc
    }
    done_v := GenericGetNamed(env, t.Load(&*env.vs, AsyncValue), done_atom)
    if word.IsSentinel(done_v) {
        return RejectAbrupt(env, t, done_v)
    }
    truth := ToBoolean(env, done_v)
    done := truth == word.True
    value_atom := IterInternAtom(env, "value") else {
        return word.Exc
    }
    val := GenericGetNamed(env, t.Load(&*env.vs, AsyncValue), value_atom)
    if word.IsSentinel(val) {
        return RejectAbrupt(env, t, val)
    }
    t.Store(mut *env.vs, AsyncValue, val)
    // 5-14. Close on rejection only for next and throw, before exhaustion.
    return AwaitIteratorValue(env, t, done, !done && close_on_rejection, false)
}

AwaitIteratorValue(env: mut Env, t: &Temps, done: bool, close: bool, dispose: bool): word.Value {
    t.Store(mut *env.vs, AsyncWrapper, PromiseConstructorOf(&*env))
    wrapped := PromiseResolve(env, t, AsyncWrapper)
    if word.IsSentinel(wrapped) {
        if close {
            // A poisoned Promise.constructor can throw synchronously.
            failure := IfAbruptCloseIterator(env, t, AsyncSource, AsyncFulfilled, AsyncRejected, wrapped)
            return RejectAbrupt(env, t, failure)
        }
        return RejectAbrupt(env, t, wrapped)
    }
    t.Store(mut *env.vs, AsyncWrapper, wrapped)
    t.Store(mut *env.vs, AsyncValue, if dispose { word.Undefined } else { word.BoxBool(done) })
    kind := if dispose { KindValueThunk } else { KindAsyncFromSyncUnwrap }
    unwrap := NewPromiseFunction(env, kind, 1, AsyncCaptureCount, t, AsyncValue)
    if word.IsSentinel(unwrap) {
        return unwrap
    }
    t.Store(mut *env.vs, AsyncFulfilled, unwrap)
    t.Store(mut *env.vs, AsyncRejected, word.Undefined)
    if close {
        reject := NewPromiseFunction(env, KindAsyncFromSyncClose, 1, AsyncCaptureCount, t, AsyncSource)
        if word.IsSentinel(reject) {
            return reject
        }
        t.Store(mut *env.vs, AsyncRejected, reject)
    }
    return PerformPromiseThen(env, t, AsyncWrapper, AsyncCap)
}

/// Close after rejection, preserving the original thrown value even if the
/// return getter or method throws. IteratorClose takes ownership of pending.
AsyncFromSyncCloseNative(env: mut Env, fp: u64): word.Value {
    initial := [PromiseSlot(env, fp, 1), word.Undefined, word.Undefined]
    t := ReserveTopWith(env, &initial) else {
        return word.Exc
    }
    defer Release(env, t)
    env.s.agent_cx.pending = Arg(&*env, fp, 0)
    return IteratorClose(env, &t, 0, 1, 2, true, word.Undefined)
}

// ECMA-262 27.1.3.1 AsyncIteratorPrototype [ @@asyncDispose ] (sec-%asynciteratorprototype%-%symbol.asyncdispose%)
AsyncIteratorDisposeNative(env: mut Env, fp: u64): word.Value {
    // 1-2. Generic method. Create the result promise before reading return.
    t := ReserveTop(env, AsyncSlots) else {
        return word.Exc
    }
    defer Release(env, t)
    t.Store(mut *env.vs, AsyncSource, ThisArg(&*env, fp))
    t.Store(mut *env.vs, AsyncCap, PromiseConstructorOf(&*env))
    made := NewPromiseCapability(env, &t, AsyncCap, false)
    if word.IsSentinel(made) {
        return made
    }
    // 3-5. A missing return method completes immediately.
    atom := IterInternAtom(env, "return") else {
        return word.Exc
    }
    method := GenericGetNamed(env, t.Load(&*env.vs, AsyncSource), atom)
    if word.IsSentinel(method) {
        return RejectAbrupt(env, &t, method)
    }
    if word.IsUndefinedOrNull(method) {
        settled := CapResolve(env, &t, AsyncCap, word.Undefined)
        if word.IsSentinel(settled) {
            return settled
        }
        return t.Load(&*env.vs, AsyncCap)
    }
    // 6-7. Call without arguments and await the result, discarding fulfillment.
    result := Call0(env, method, t.Load(&*env.vs, AsyncSource))
    if word.IsSentinel(result) {
        return RejectAbrupt(env, &t, result)
    }
    t.Store(mut *env.vs, AsyncValue, result)
    return AwaitIteratorValue(env, &t, true, false, true)
}
