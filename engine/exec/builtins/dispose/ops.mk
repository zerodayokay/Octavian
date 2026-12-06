// Why: Implements ECMA-262 Clause 7.5 resource creation/disposal (`CreateDisposableResource`, `AddDisposableResource`, `GetDisposeMethod`, `DisposeResources`), async disposal continuation state machine, and `DisposeInternalNative`.
// What: `CreateDisposableResource`, `AddDisposableResource`, `GetDisposeMethod`, `DisposeResources`, `StartAsyncDisposeResources`, `DisposeInternalNative`.
// How: Executes sync disposal in LIFO order with `SuppressedError` chaining and interrupt polling, and steps async disposal through `Promise` reactions over GC-traced closure capture records.

import oct_heap.word
import oct_object.realm
import runtime

/// Scratch temporaries for `AsyncDisposeStep` and its continuations.
const ASState: u64 = 0
const ASVal: u64 = 1
const ASMethod: u64 = 2
const ASList: u64 = 3
const ASResolveCap: u64 = 4
const ASResolveX: u64 = 7
const ASErr: u64 = 10
const ASOldErr: u64 = 11
const ASProto: u64 = 12
const ASSupOut: u64 = 13
const ASSupScratch: u64 = 14
const ASKind: u64 = 15
const ASCells: u64 = 16

/// Result of attempting `Await(value)` in `AsyncDisposeStep`.
enum AwaitOutcome {
    Suspended
    Throw
    Term
}

/// Resolves a DisposableResource's `(value, method)` into `t[out_val_slot]` and `t[out_method_slot]`:
/// `word.True` if a resource record should be appended, `word.False` if skipped (`null`/`undefined` sync),
/// or a sentinel (`word.Exc` / `word.Term`).
export CreateDisposableResource(
    env: mut runtime.Env,
    t: &runtime.Temps,
    val_slot: u64,
    kind: i32,
    method_slot: ?u64,
    out_val_slot: u64,
    out_method_slot: u64,
): word.Value {
    // 1. If method is present, then
    if ms := method_slot {
        // 1.a. Assert: value is undefined.
        // 1.b. Let resource be { [[ResourceValue]]: undefined, [[Kind]]: kind, [[DisposeMethod]]: method }.
        t.Store(mut *env.vs, out_val_slot, word.Undefined)
        t.Store(mut *env.vs, out_method_slot, t.Load(&*env.vs, ms))
        return word.True
    }
    // 2. Else if value is either null or undefined, then
    val := t.Load(&*env.vs, val_slot)
    if word.IsUndefinedOrNull(val) {
        // 2.a. If kind is ~sync-dispose~, return unused.
        if kind == KindSyncDispose {
            return word.False
        }
        // 2.b-c. Let resource be { [[ResourceValue]]: undefined, [[Kind]]: ~async-dispose~, [[DisposeMethod]]: undefined }.
        t.Store(mut *env.vs, out_val_slot, word.Undefined)
        t.Store(mut *env.vs, out_method_slot, word.Undefined)
        return word.True
    }
    // 3. Else,
    // 3.a. Set method to ? GetDisposeMethod(value, kind).
    m := GetDisposeMethod(env, t, val_slot, kind, out_method_slot)
    if word.IsSentinel(m) {
        return m
    }
    // 3.b. If method is undefined, throw a TypeError exception.
    if word.IsUndefined(m) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Object is not disposable")
    }
    // 3.c. Let resource be { [[ResourceValue]]: value, [[Kind]]: kind, [[DisposeMethod]]: method }.
    t.Store(mut *env.vs, out_val_slot, t.Load(&*env.vs, val_slot))
    t.Store(mut *env.vs, out_method_slot, m)
    return word.True
}

// ECMA-262 7.5.2 AddDisposableResource (sec-adddisposableresource)
/// Creates a DisposableResource record for `t[val_slot]` (or explicit `t[method_slot]`) with `kind` and appends it to
/// the resource list in `t[list_slot]`: `word.Undefined`, or sentinel on abrupt completion.
export AddDisposableResource(
    env: mut runtime.Env,
    t: &runtime.Temps,
    list_slot: u64,
    val_slot: u64,
    kind: i32,
    method_slot: ?u64,
    out_val_slot: u64,
    out_method_slot: u64,
): word.Value {
    created := CreateDisposableResource(env, t, val_slot, kind, method_slot, out_val_slot, out_method_slot)
    if word.IsSentinel(created) {
        return created
    }
    if created == word.False {
        return word.Undefined
    }
    // 4. Append resource to disposableResourceStack.
    if !AppendResource(env, t, list_slot, out_val_slot, kind, out_method_slot) {
        return runtime.InternalIn(env)
    }
    // 5. Return unused.
    return word.Undefined
}

// ECMA-262 7.5.3 GetDisposeMethod (sec-getdisposemethod)
/// Looks up `%Symbol.dispose%` (or `%Symbol.asyncDispose%` falling back to `%Symbol.dispose%` wrapped in a sync-to-async
/// promise adapter) on `t[val_slot]`, using `t[out_slot]` as GC root.
export GetDisposeMethod(
    env: mut runtime.Env,
    t: &runtime.Temps,
    val_slot: u64,
    kind: i32,
    out_slot: u64,
): word.Value {
    // 1. If value is not an Object, throw a TypeError exception.
    if !word.IsObject(t.Load(&*env.vs, val_slot)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Disposable resource is not an object")
    }
    // 2. If kind is ~sync-dispose~, return ? GetMethod(value, %Symbol.dispose%).
    if kind == KindSyncDispose {
        sym_idx := SymbolDisposeIndex(env) else {
            return word.Undefined
        }
        return GetMethodSymbolOnObject(env, t, val_slot, sym_idx, out_slot)
    }
    // 3. Assert: kind is ~async-dispose~.
    // 4. Let asyncMethod be ? GetMethod(value, %Symbol.asyncDispose%).
    if async_sym := SymbolAsyncDisposeIndex(env) {
        async_m := GetMethodSymbolOnObject(env, t, val_slot, async_sym, out_slot)
        if word.IsSentinel(async_m) {
            return async_m
        }
        // 5. If asyncMethod is not undefined, return asyncMethod.
        if !word.IsUndefined(async_m) {
            return async_m
        }
    }
    // 6. Let syncMethod be ? GetMethod(value, %Symbol.dispose%).
    sync_sym := SymbolDisposeIndex(env) else {
        return word.Undefined
    }
    sync_m := GetMethodSymbolOnObject(env, t, val_slot, sync_sym, out_slot)
    if word.IsSentinel(sync_m) {
        return sync_m
    }
    // 7. If syncMethod is undefined, return undefined.
    if word.IsUndefined(sync_m) {
        return word.Undefined
    }
    // 8-10. Let closure be a new Abstract Closure capturing syncMethod; return CreateBuiltinFunction(closure, 0, "", « »).
    t.Store(mut *env.vs, out_slot, sync_m)
    wrapped := NewDisposeClosure(env, ClosureAsyncSyncWrap, 2, true, t, out_slot)
    if word.IsSentinel(wrapped) {
        return wrapped
    }
    t.Store(mut *env.vs, out_slot, wrapped)
    return wrapped
}

// ECMA-262 7.5.4 DisposeResources (sec-disposeresources)
/// Synchronously disposes all resources in `t[list_slot]` in LIFO reverse order, chaining multiple thrown errors into
/// `SuppressedError(error: newErr, suppressed: prevErr)`.
export DisposeResources(
    env: mut runtime.Env,
    t: &runtime.Temps,
    list_slot: u64,
    val_slot: u64,
    method_slot: u64,
    err_slot: u64,
    new_err_slot: u64,
    scratch_a: u64,
    scratch_b: u64,
    has_error_in: bool,
): word.Value {
    // 1-3. Let needsAwait = false, hasAwaited = false, outputCompletion = completion.
    var has_error := has_error_in
    var idx := ResourceCount(env, t, list_slot)
    var poll_i: u64 = 0
    // 4. For each element resource of disposableResourceStack, in reverse List order, do
    for idx > 0 {
        // Poll interrupt word at least every 4,096 iterations.
        poll := Poll(env, poll_i)
        if word.IsSentinel(poll) {
            return poll
        }
        poll_i = poll_i +% 1
        idx = idx -% 1
        // 4.a-c. Let value = resource.[[ResourceValue]], kind = resource.[[Kind]], method = resource.[[DisposeMethod]].
        _ = LoadResource(env, t, list_slot, idx, val_slot, method_slot)
        // 4.e. If method is not undefined, then
        if !word.IsUndefined(t.Load(&*env.vs, method_slot)) {
            // 4.e.i. Let result be Completion(Call(method, value)).
            res := runtime.Call0(env, t.Load(&*env.vs, method_slot), t.Load(&*env.vs, val_slot))
            if res == word.Term {
                return res
            }
            // 4.e.iii. If result is a throw completion, then
            if res == word.Exc {
                if has_error {
                    // 4.e.iii.1.a-f. Chain SuppressedError with `error: result` and `suppressed: outputCompletion`.
                    t.Store(mut *env.vs, new_err_slot, runtime.TakePending(env))
                    se := CreateInternalSuppressedError(env, t, new_err_slot, err_slot, val_slot, scratch_a, scratch_b)
                    if se == word.Term {
                        return se
                    }
                    if se == word.Exc {
                        return se
                    }
                    t.Store(mut *env.vs, err_slot, se)
                } else {
                    // 4.e.iii.2. Else, set outputCompletion to result.
                    has_error = true
                    t.Store(mut *env.vs, err_slot, runtime.TakePending(env))
                }
            }
        }
    }
    // 6-7. Return ? outputCompletion.
    if has_error {
        env.s.agent_cx.pending = t.Load(&*env.vs, err_slot)
        return word.Exc
    }
    return word.Undefined
}

/// Starts asynchronous `DisposeResources` over `t[list_slot]` and capability `t[cap_slot..cap_slot+2]`,
/// returning `t[cap_slot]` (`promise`).
export StartAsyncDisposeResources(
    env: mut runtime.Env,
    t: &runtime.Temps,
    list_slot: u64,
    cap_slot: u64,
    state_slot: u64,
): word.Value {
    count := ResourceCount(env, t, list_slot)
    if count == 0 {
        res := runtime.CapResolve(env, t, cap_slot, word.Undefined)
        if word.IsSentinel(res) {
            return res
        }
        return t.Load(&*env.vs, cap_slot)
    }
    st := runtime.ReserveTop(env, ASCells) else {
        return word.Exc
    }
    defer runtime.Release(env, st)
    // Populate initial state record captures: 1 list, 2 count, 3 flags(0), 4 err(undef), 5..7 capability.
    st.Store(mut *env.vs, 1, t.Load(&*env.vs, list_slot))
    st.Store(mut *env.vs, 2, word.BoxInt32(Cast[i32](count)))
    st.Store(mut *env.vs, 3, word.BoxInt32(0))
    st.Store(mut *env.vs, 4, word.Undefined)
    st.Store(mut *env.vs, 5, t.Load(&*env.vs, cap_slot))
    st.Store(mut *env.vs, 6, t.Load(&*env.vs, cap_slot +% 1))
    st.Store(mut *env.vs, 7, t.Load(&*env.vs, cap_slot +% 2))
    rec := NewDisposeClosure(env, RecordAsyncDisposeState, AsyncStateCaptures, false, &st, 1)
    if word.IsSentinel(rec) {
        return rec
    }
    _ = state_slot
    st.Store(mut *env.vs, ASState, rec)
    return AsyncDisposeStep(env, &st)
}

/// Records `t[ASErr]` into `ASState`'s error capture, chaining a `SuppressedError` if an error was already pending.
ChainAsyncError(env: mut runtime.Env, t: &runtime.Temps): word.Value {
    if (word.UnboxInt32(RecordCapture(env, t, ASState, StateCapFlags)) & FlagHasError) != 0 {
        t.Store(mut *env.vs, ASOldErr, RecordCapture(env, t, ASState, StateCapError))
        se := CreateInternalSuppressedError(env, t, ASErr, ASOldErr, ASProto, ASSupOut, ASSupScratch)
        if word.IsSentinel(se) {
            return se
        }
        t.Store(mut *env.vs, ASSupOut, se)
        if !StoreRecordCaptureFrom(env, t, ASState, StateCapError, ASSupOut) {
            return runtime.InternalIn(env)
        }
        return word.Undefined
    }
    if !StoreRecordCaptureFrom(env, t, ASState, StateCapError, ASErr) {
        return runtime.InternalIn(env)
    }
    flags := word.UnboxInt32(RecordCapture(env, t, ASState, StateCapFlags))
    if !StoreRecordCaptureInt(env, t, ASState, StateCapFlags, flags | FlagHasError) {
        return runtime.InternalIn(env)
    }
    return word.Undefined
}

/// Suspends async disposal by awaiting `t[ASResolveX]` via `PromiseResolve` and `PerformPromiseThen`.
AwaitValue(env: mut runtime.Env, t: &runtime.Temps): AwaitOutcome {
    p_ctor := env.realm.GetIntrinsic(realm.IntrinsicId.Promise)
    if !word.IsObject(p_ctor) {
        _ = runtime.InternalIn(env)
        return AwaitOutcome.Throw
    }
    t.Store(mut *env.vs, ASResolveCap, p_ctor)
    p := runtime.PromiseResolve(env, t, ASResolveCap)
    if p == word.Term {
        return AwaitOutcome.Term
    }
    if p == word.Exc {
        return AwaitOutcome.Throw
    }
    t.Store(mut *env.vs, ASResolveCap, p)
    on_ful := NewDisposeClosure(env, ClosureAsyncResumeFulfill, 2, true, t, ASState)
    if on_ful == word.Term {
        return AwaitOutcome.Term
    }
    if on_ful == word.Exc {
        return AwaitOutcome.Throw
    }
    t.Store(mut *env.vs, ASResolveCap +% 1, on_ful)
    on_rej := NewDisposeClosure(env, ClosureAsyncResumeReject, 2, true, t, ASState)
    if on_rej == word.Term {
        return AwaitOutcome.Term
    }
    if on_rej == word.Exc {
        return AwaitOutcome.Throw
    }
    t.Store(mut *env.vs, ASResolveCap +% 2, on_rej)
    t.Store(mut *env.vs, ASResolveX, word.Undefined)
    t.Store(mut *env.vs, ASResolveX +% 1, word.Undefined)
    t.Store(mut *env.vs, ASResolveX +% 2, word.Undefined)
    res := runtime.PerformPromiseThen(env, t, ASResolveCap, ASResolveX)
    if res == word.Term {
        return AwaitOutcome.Term
    }
    if res == word.Exc {
        return AwaitOutcome.Throw
    }
    return AwaitOutcome.Suspended
}

/// Runs async `DisposeResources` steps from `t[ASState]` until completion or next `Await` suspension.
AsyncDisposeStep(env: mut runtime.Env, t: &runtime.Temps): word.Value {
    var poll_i: u64 = 0
    for {
        // Poll interrupt word at least every 4,096 iterations.
        poll := Poll(env, poll_i)
        if word.IsSentinel(poll) {
            return poll
        }
        poll_i = poll_i +% 1

        if word.UnboxInt32(RecordCapture(env, t, ASState, StateCapIndex)) <= 0 {
            // 5. If needsAwait is true and hasAwaited is false, then perform ! Await(undefined).
            if (word.UnboxInt32(RecordCapture(env, t, ASState, StateCapFlags)) & (FlagNeedsAwait | FlagHasAwaited)) == FlagNeedsAwait {
                flags_done := word.UnboxInt32(RecordCapture(env, t, ASState, StateCapFlags))
                _ = StoreRecordCaptureInt(env, t, ASState, StateCapFlags, flags_done | FlagHasAwaited)
                t.Store(mut *env.vs, ASResolveX, word.Undefined)
                out := AwaitValue(env, t)
                if out == AwaitOutcome.Suspended {
                    return RecordCapture(env, t, ASState, StateCapPromise)
                }
                if out == AwaitOutcome.Term {
                    return word.Term
                }
                t.Store(mut *env.vs, ASErr, runtime.TakePending(env))
                ce := ChainAsyncError(env, t)
                if word.IsSentinel(ce) {
                    return ce
                }
                continue
            }
            // 6-7. Disposal complete: settle outer PromiseCapability and clear list/error references.
            t.Store(mut *env.vs, ASResolveCap, RecordCapture(env, t, ASState, StateCapPromise))
            t.Store(mut *env.vs, ASResolveCap +% 1, RecordCapture(env, t, ASState, StateCapResolve))
            t.Store(mut *env.vs, ASResolveCap +% 2, RecordCapture(env, t, ASState, StateCapReject))
            if (word.UnboxInt32(RecordCapture(env, t, ASState, StateCapFlags)) & FlagHasError) != 0 {
                t.Store(mut *env.vs, ASErr, RecordCapture(env, t, ASState, StateCapError))
            }
            _ = ClearRecordCapture(env, t, ASState, StateCapList)
            _ = ClearRecordCapture(env, t, ASState, StateCapError)
            if (word.UnboxInt32(RecordCapture(env, t, ASState, StateCapFlags)) & FlagHasError) != 0 {
                rej := runtime.CapReject(env, t, ASResolveCap, t.Load(&*env.vs, ASErr))
                if word.IsSentinel(rej) {
                    return rej
                }
            } else {
                res := runtime.CapResolve(env, t, ASResolveCap, word.Undefined)
                if word.IsSentinel(res) {
                    return res
                }
            }
            return t.Load(&*env.vs, ASResolveCap)
        }

        t.Store(mut *env.vs, ASList, RecordCapture(env, t, ASState, StateCapList))
        next_idx := word.UnboxInt32(RecordCapture(env, t, ASState, StateCapIndex)) -% 1
        t.Store(mut *env.vs, ASKind, word.BoxInt32(LoadResource(env, t, ASList, Cast[u32](next_idx), ASVal, ASMethod)))
        // 4.d. If kind is ~sync-dispose~, needsAwait is true, and hasAwaited is false, then
        if word.UnboxInt32(t.Load(&*env.vs, ASKind)) == KindSyncDispose && (word.UnboxInt32(RecordCapture(env, t, ASState, StateCapFlags)) & (FlagNeedsAwait | FlagHasAwaited)) == FlagNeedsAwait {
            // 4.d.i-ii. Perform ! Await(undefined). Set needsAwait to false.
            flags_sync := word.UnboxInt32(RecordCapture(env, t, ASState, StateCapFlags))
            _ = StoreRecordCaptureInt(env, t, ASState, StateCapFlags, flags_sync & ~FlagNeedsAwait)
            t.Store(mut *env.vs, ASResolveX, word.Undefined)
            out := AwaitValue(env, t)
            if out == AwaitOutcome.Suspended {
                return RecordCapture(env, t, ASState, StateCapPromise)
            }
            if out == AwaitOutcome.Term {
                return word.Term
            }
            t.Store(mut *env.vs, ASErr, runtime.TakePending(env))
            ce := ChainAsyncError(env, t)
            if word.IsSentinel(ce) {
                return ce
            }
            continue
        }

        // Advance index before executing resource disposal.
        next_i := word.UnboxInt32(RecordCapture(env, t, ASState, StateCapIndex)) -% 1
        _ = StoreRecordCaptureInt(env, t, ASState, StateCapIndex, next_i)

        // 4.e. If method is not undefined, then
        if !word.IsUndefined(t.Load(&*env.vs, ASMethod)) {
            // 4.e.i. Let result be Completion(Call(method, value)).
            t.Store(mut *env.vs, ASResolveX, runtime.Call0(env, t.Load(&*env.vs, ASMethod), t.Load(&*env.vs, ASVal)))
            if t.Load(&*env.vs, ASResolveX) == word.Term {
                return word.Term
            }
            if t.Load(&*env.vs, ASResolveX) == word.Exc {
                // 4.e.iii. Throw completion.
                t.Store(mut *env.vs, ASErr, runtime.TakePending(env))
                ce := ChainAsyncError(env, t)
                if word.IsSentinel(ce) {
                    return ce
                }
                continue
            }
            // 4.e.ii. If result is a normal completion and kind is ~async-dispose~, then
            if word.UnboxInt32(t.Load(&*env.vs, ASKind)) == KindAsyncDispose {
                // 4.e.ii.1-2. Set result to Completion(Await(result.[[Value]])). Set hasAwaited to true.
                flags_await := word.UnboxInt32(RecordCapture(env, t, ASState, StateCapFlags))
                _ = StoreRecordCaptureInt(env, t, ASState, StateCapFlags, flags_await | FlagHasAwaited)
                out := AwaitValue(env, t)
                if out == AwaitOutcome.Suspended {
                    return RecordCapture(env, t, ASState, StateCapPromise)
                }
                if out == AwaitOutcome.Term {
                    return word.Term
                }
                t.Store(mut *env.vs, ASErr, runtime.TakePending(env))
                ce := ChainAsyncError(env, t)
                if word.IsSentinel(ce) {
                    return ce
                }
                continue
            }
        } else {
            // 4.f. Else, set needsAwait to true.
            flags_na := word.UnboxInt32(RecordCapture(env, t, ASState, StateCapFlags))
            _ = StoreRecordCaptureInt(env, t, ASState, StateCapFlags, flags_na | FlagNeedsAwait)
        }
    }
}

/// Shared native dispatcher for `adopt` closures, `GetDisposeMethod` sync-to-async wrappers, and async disposal
/// `Await` continuations.
export DisposeInternalNative(env: mut runtime.Env, fp: u64): word.Value {
    kind := ReadCalleeKind(env, fp) else {
        return word.Exc
    }
    if !word.IsInt32(kind) {
        return runtime.InternalIn(env)
    }
    return match word.UnboxInt32(kind) {
        ClosureAdopt { RunAdoptClosure(env, fp) }
        ClosureAsyncSyncWrap { RunAsyncSyncWrap(env, fp) }
        ClosureAsyncResumeFulfill { RunAsyncResume(env, fp, false) }
        ClosureAsyncResumeReject { RunAsyncResume(env, fp, true) }
        _ { runtime.InternalIn(env) }
    }
}

/// Reads dispatch capture `0` from the current `DisposeInternalNative` callee using a temporary root slot.
ReadCalleeKind(env: mut runtime.Env, fp: u64): ?word.Value {
    t := runtime.Reserve(env, fp, 0, 1) else {
        return none
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.CalleeArg(&*env, fp))
    return some(CalleeCaptureSlot(env, &t, 0, 0))
}

/// Executes `adopt`'s closure: `Call(onDispose, undefined, « value »)`.
RunAdoptClosure(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, 3) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 2, runtime.CalleeArg(&*env, fp))
    t.Store(mut *env.vs, 0, CalleeCaptureSlot(env, &t, 2, 1))
    t.Store(mut *env.vs, 1, CalleeCaptureSlot(env, &t, 2, 2))
    return runtime.Call(env, t.Load(&*env.vs, 1), word.Undefined, [t.Load(&*env.vs, 0)][..])
}

/// Executes `GetDisposeMethod` (`~async-dispose~` fallback to `%Symbol.dispose%`) closure: calls `syncMethod` with
/// `this`, resolving a new `%Promise%` capability with `undefined` or rejecting with any thrown error.
RunAsyncSyncWrap(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, 4) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    p_ctor := env.realm.GetIntrinsic(realm.IntrinsicId.Promise)
    if !word.IsObject(p_ctor) {
        return runtime.InternalIn(env)
    }
    t.Store(mut *env.vs, 0, p_ctor)
    made := runtime.NewPromiseCapability(env, &t, 0, false)
    if word.IsSentinel(made) {
        return made
    }
    t.Store(mut *env.vs, 3, runtime.CalleeArg(&*env, fp))
    t.Store(mut *env.vs, 3, CalleeCaptureSlot(env, &t, 3, 1))
    res := runtime.Call0(env, t.Load(&*env.vs, 3), runtime.ThisArg(&*env, fp))
    if res == word.Term {
        return res
    }
    if res == word.Exc {
        rej := runtime.CapReject(env, &t, 0, runtime.TakePending(env))
        if word.IsSentinel(rej) {
            return rej
        }
        return t.Load(&*env.vs, 0)
    }
    ok := runtime.CapResolve(env, &t, 0, word.Undefined)
    if word.IsSentinel(ok) {
        return ok
    }
    return t.Load(&*env.vs, 0)
}

/// Resumes `AsyncDisposeStep` after `Await` settles (`rejected = true` chains `Arg(0)` into `StateCapError`).
RunAsyncResume(env: mut runtime.Env, fp: u64, rejected: bool): word.Value {
    t := runtime.Reserve(env, fp, 1, ASCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, ASState, runtime.CalleeArg(&*env, fp))
    t.Store(mut *env.vs, ASState, CalleeCaptureSlot(env, &t, ASState, 1))
    if rejected {
        t.Store(mut *env.vs, ASErr, runtime.Arg(&*env, fp, 0))
        ce := ChainAsyncError(env, &t)
        if word.IsSentinel(ce) {
            return ce
        }
    }
    res := AsyncDisposeStep(env, &t)
    if res == word.Term {
        return word.Term
    }
    return word.Undefined
}
