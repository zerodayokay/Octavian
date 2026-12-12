// Why: Implements the `AsyncDisposableStack` constructor and `%AsyncDisposableStack.prototype%` methods and `disposed` getter per ECMA-262 27.4.
// What: `AsyncDisposableStack`, `AsyncDisposableStackConstructor`, `AsyncDisposableStackProtoAdopt`, `AsyncDisposableStackProtoDefer`, `AsyncDisposableStackProtoDisposeAsync`, `AsyncDisposableStackProtoDisposedGet`, `AsyncDisposableStackProtoMove`, `AsyncDisposableStackProtoUse`.
// How: Validates `[[AsyncDisposableState]]`, queues sync or async disposable resources onto the stack's `InstanceArray` list, and returns a `Promise` driving LIFO async disposal via `StartAsyncDisposeResources` while rooting values in `runtime.Temps`.

import builtins.object
import oct_heap.word
import oct_object.realm
import runtime

/// Temporaries for `AsyncDisposableStack` constructor.
const ACProto: u64 = 0
const ACOut: u64 = 1
const ACList: u64 = 2
const ACCells: u64 = 3

// ECMA-262 27.4.1.1 AsyncDisposableStack (sec-asyncdisposablestack)
/// `new AsyncDisposableStack()`: creates a pending `AsyncDisposableStack`; throws `TypeError` when called without `new`.
export AsyncDisposableStack(env: mut runtime.Env, fp: u64): word.Value {
    // 1. If NewTarget is undefined, throw a TypeError exception.
    nt := runtime.NewTargetArg(&*env, fp)
    if word.IsUndefined(nt) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Constructor AsyncDisposableStack requires 'new'")
    }
    return runtime.WithTemps(env, fp, 0, ACCells, AsyncDisposableStackIn)
}

AsyncDisposableStackIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 2. Let asyncDisposableStack be ? OrdinaryCreateFromConstructor(NewTarget, "%AsyncDisposableStack.prototype%", « [[AsyncDisposableState]], [[DisposableResourceStack]] »).
    if proto := object.PrototypeFrom(env, runtime.NewTargetArg(&*env, fp), realm.IntrinsicId.AsyncDisposableStackProto) {
        if word.IsSentinel(proto) {
            return proto
        }
        t.Store(mut *env.vs, ACProto, proto)
    } else {
        t.Store(mut *env.vs, ACProto, AsyncDisposableStackProtoObject(env))
    }
    // 3-5. Set [[AsyncDisposableState]] to ~pending~, [[DisposableResourceStack]] to new empty List, return asyncDisposableStack.
    return CreateStackInstance(env, t, ACProto, MagicAsyncStack, ACOut, ACList)
}

/// Exported alias for `AsyncDisposableStack` native table registration.
export AsyncDisposableStackConstructor(env: mut runtime.Env, fp: u64): word.Value {
    return AsyncDisposableStack(env, fp)
}

/// Temporaries for `AsyncDisposableStack.prototype.adopt`.
const AAThis: u64 = 0
const AAVal: u64 = 1
const AAOnDispose: u64 = 2
const AAFunc: u64 = 3
const AAList: u64 = 4
const AAOutVal: u64 = 5
const AAOutMethod: u64 = 6
const AACells: u64 = 7

// ECMA-262 27.4.3.1 AsyncDisposableStack.prototype.adopt (sec-asyncdisposablestack.prototype.adopt)
/// `AsyncDisposableStack.prototype.adopt(value, onDisposeAsync)`: registers `onDisposeAsync(value)` and returns `value`.
export AsyncDisposableStackProtoAdopt(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, AACells, AdoptAsyncIn)
}

AdoptAsyncIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let asyncDisposableStack be the this value. 2. Perform ? RequireInternalSlot(asyncDisposableStack, [[AsyncDisposableState]]).
    t.Store(mut *env.vs, AAThis, runtime.ThisArg(&*env, fp))
    tag := RequireStackSlot(env, t, AAThis, MagicAsyncStack) else {
        return word.Exc
    }
    // 3. If asyncDisposableStack.[[AsyncDisposableState]] is ~disposed~, throw a ReferenceError exception.
    if TagState(tag) == StateDisposed {
        return runtime.ThrowIn(env, runtime.ErrorKind.ReferenceError, "AsyncDisposableStack is already disposed")
    }
    // 4. If IsCallable(onDisposeAsync) is false, throw a TypeError exception.
    t.Store(mut *env.vs, AAVal, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, AAOnDispose, runtime.Arg(&*env, fp, 1))
    if !runtime.IsCallable(env, t.Load(&*env.vs, AAOnDispose)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "onDisposeAsync is not a function")
    }
    // 5-6. CreateBuiltinFunction(closure, 0, "", « ») capturing value and onDisposeAsync.
    func := NewDisposeClosure(env, ClosureAdopt, 3, true, t, AAVal)
    if word.IsSentinel(func) {
        return func
    }
    t.Store(mut *env.vs, AAFunc, func)
    t.Store(mut *env.vs, AAList, LoadStackList(env, t, AAThis))
    t.Store(mut *env.vs, AAOutVal, word.Undefined)
    // 7. Perform ! AddDisposableResource(asyncDisposableStack.[[DisposableResourceStack]], undefined, ~async-dispose~, func).
    added := AddDisposableResource(env, t, AAList, AAOutVal, KindAsyncDispose, some(AAFunc), AAOutVal, AAOutMethod)
    if word.IsSentinel(added) {
        return added
    }
    // 8. Return value.
    return t.Load(&*env.vs, AAVal)
}

/// Temporaries for `AsyncDisposableStack.prototype.defer`.
const ADThis: u64 = 0
const ADOnDispose: u64 = 1
const ADList: u64 = 2
const ADOutVal: u64 = 3
const ADOutMethod: u64 = 4
const ADCells: u64 = 5

// ECMA-262 27.4.3.3 AsyncDisposableStack.prototype.defer (sec-asyncdisposablestack.prototype.defer)
/// `AsyncDisposableStack.prototype.defer(onDisposeAsync)`: registers zero-arg callback `onDisposeAsync` and returns `undefined`.
export AsyncDisposableStackProtoDefer(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, ADCells, DeferAsyncIn)
}

DeferAsyncIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let asyncDisposableStack be the this value. 2. Perform ? RequireInternalSlot(asyncDisposableStack, [[AsyncDisposableState]]).
    t.Store(mut *env.vs, ADThis, runtime.ThisArg(&*env, fp))
    tag := RequireStackSlot(env, t, ADThis, MagicAsyncStack) else {
        return word.Exc
    }
    // 3. If asyncDisposableStack.[[AsyncDisposableState]] is ~disposed~, throw a ReferenceError exception.
    if TagState(tag) == StateDisposed {
        return runtime.ThrowIn(env, runtime.ErrorKind.ReferenceError, "AsyncDisposableStack is already disposed")
    }
    // 4. If IsCallable(onDisposeAsync) is false, throw a TypeError exception.
    t.Store(mut *env.vs, ADOnDispose, runtime.Arg(&*env, fp, 0))
    if !runtime.IsCallable(env, t.Load(&*env.vs, ADOnDispose)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "onDisposeAsync is not a function")
    }
    t.Store(mut *env.vs, ADList, LoadStackList(env, t, ADThis))
    t.Store(mut *env.vs, ADOutVal, word.Undefined)
    // 5. Perform ! AddDisposableResource(asyncDisposableStack.[[DisposableResourceStack]], undefined, ~async-dispose~, onDisposeAsync).
    added := AddDisposableResource(env, t, ADList, ADOutVal, KindAsyncDispose, some(ADOnDispose), ADOutVal, ADOutMethod)
    if word.IsSentinel(added) {
        return added
    }
    // 6. Return undefined.
    return word.Undefined
}

/// Temporaries for `AsyncDisposableStack.prototype.disposeAsync`.
const DACap: u64 = 0
const DAThis: u64 = 3
const DAList: u64 = 4
const DAState: u64 = 5
const DACells: u64 = 6

// ECMA-262 27.4.3.4 AsyncDisposableStack.prototype.disposeAsync (sec-asyncdisposablestack.prototype.disposeAsync)
// ECMA-262 27.4.3.8 AsyncDisposableStack.prototype [ %Symbol.asyncDispose% ] (sec-asyncdisposablestack.prototype-%symbol.asyncdispose%)
/// `AsyncDisposableStack.prototype.disposeAsync()`: async method returning a Promise that disposes resources in LIFO order.
export AsyncDisposableStackProtoDisposeAsync(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, DACells, DisposeAsyncIn)
}

DisposeAsyncIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // Async method: allocate outer PromiseCapability(%Promise%) first so RequireInternalSlot failure rejects it.
    p_ctor := env.realm.GetIntrinsic(realm.IntrinsicId.Promise)
    if !word.IsObject(p_ctor) {
        return runtime.InternalIn(env)
    }
    t.Store(mut *env.vs, DACap, p_ctor)
    made := runtime.NewPromiseCapability(env, t, DACap, false)
    if word.IsSentinel(made) {
        return made
    }
    // 1. Let asyncDisposableStack be the this value. 2. Perform ? RequireInternalSlot(asyncDisposableStack, [[AsyncDisposableState]]).
    t.Store(mut *env.vs, DAThis, runtime.ThisArg(&*env, fp))
    tag := MatchStackTag(env, t.Load(&*env.vs, DAThis), MagicAsyncStack) else {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Method AsyncDisposableStack.prototype.disposeAsync called on incompatible receiver")
        rej := runtime.CapReject(env, t, DACap, runtime.TakePending(env))
        if word.IsSentinel(rej) {
            return rej
        }
        return t.Load(&*env.vs, DACap)
    }
    // 3. If asyncDisposableStack.[[AsyncDisposableState]] is ~disposed~, return undefined (resolve promise with undefined).
    if TagState(tag) == StateDisposed {
        res := runtime.CapResolve(env, t, DACap, word.Undefined)
        if word.IsSentinel(res) {
            return res
        }
        return t.Load(&*env.vs, DACap)
    }
    // 4. Set asyncDisposableStack.[[AsyncDisposableState]] to ~disposed~.
    t.Store(mut *env.vs, DAList, LoadStackList(env, t, DAThis))
    SetStackDisposed(env, t, DAThis, MagicAsyncStack)
    _ = ClearStackList(env, t, DAThis)
    // 5. Return ? DisposeResources(asyncDisposableStack.[[DisposableResourceStack]], NormalCompletion(undefined)).
    return StartAsyncDisposeResources(env, t, DAList, DACap, DAState)
}

// ECMA-262 27.4.3.5 get AsyncDisposableStack.prototype.disposed (sec-get-asyncdisposablestack.prototype.disposed)
/// `get AsyncDisposableStack.prototype.disposed`: returns `true` when disposed, `false` when pending.
export AsyncDisposableStackProtoDisposedGet(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let asyncDisposableStack be the this value. 2. Perform ? RequireInternalSlot(asyncDisposableStack, [[AsyncDisposableState]]).
    tag := MatchStackTag(env, runtime.ThisArg(&*env, fp), MagicAsyncStack) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Method get AsyncDisposableStack.prototype.disposed called on incompatible receiver")
    }
    // 3. If asyncDisposableStack.[[AsyncDisposableState]] is ~disposed~, return true. 4. Return false.
    return word.BoxBool(TagState(tag) == StateDisposed)
}

/// Temporaries for `AsyncDisposableStack.prototype.move`.
const AMThis: u64 = 0
const AMProto: u64 = 1
const AMNew: u64 = 2
const AMOldList: u64 = 3
const AMFreshList: u64 = 4
const AMCells: u64 = 5

// ECMA-262 27.4.3.6 AsyncDisposableStack.prototype.move (sec-asyncdisposablestack.prototype.move)
/// `AsyncDisposableStack.prototype.move()`: transfers resources to a new pending `AsyncDisposableStack` and marks `this` disposed.
export AsyncDisposableStackProtoMove(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, AMCells, MoveAsyncIn)
}

MoveAsyncIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let asyncDisposableStack be the this value. 2. Perform ? RequireInternalSlot(asyncDisposableStack, [[AsyncDisposableState]]).
    t.Store(mut *env.vs, AMThis, runtime.ThisArg(&*env, fp))
    tag := RequireStackSlot(env, t, AMThis, MagicAsyncStack) else {
        return word.Exc
    }
    // 3. If asyncDisposableStack.[[AsyncDisposableState]] is ~disposed~, throw a ReferenceError exception.
    if TagState(tag) == StateDisposed {
        return runtime.ThrowIn(env, runtime.ErrorKind.ReferenceError, "AsyncDisposableStack is already disposed")
    }
    // 4-5. Let newAsyncDisposableStack be OrdinaryObjectCreate(%AsyncDisposableStack.prototype%, « [[AsyncDisposableState]], [[DisposableResourceStack]] ») with ~pending~.
    t.Store(mut *env.vs, AMProto, AsyncDisposableStackProtoObject(env))
    t.Store(mut *env.vs, AMOldList, LoadStackList(env, t, AMThis))
    made := CreateStackInstance(env, t, AMProto, MagicAsyncStack, AMNew, AMFreshList)
    if word.IsSentinel(made) {
        return made
    }
    // 6-8. Move resource list to newAsyncDisposableStack, reset old list to empty, set old state to ~disposed~.
    if !StoreStackList(env, t, AMNew, AMOldList) || !StoreStackList(env, t, AMThis, AMFreshList) {
        return runtime.InternalIn(env)
    }
    SetStackDisposed(env, t, AMThis, MagicAsyncStack)
    // 9. Return newAsyncDisposableStack.
    return t.Load(&*env.vs, AMNew)
}

/// Temporaries for `AsyncDisposableStack.prototype.use`.
const AUThis: u64 = 0
const AUVal: u64 = 1
const AUList: u64 = 2
const AUOutVal: u64 = 3
const AUOutMethod: u64 = 4
const AUCells: u64 = 5

// ECMA-262 27.4.3.7 AsyncDisposableStack.prototype.use (sec-asyncdisposablestack.prototype.use)
/// `AsyncDisposableStack.prototype.use(value)`: registers `value` via `AddDisposableResource(..., ~async-dispose~)` and returns `value`.
export AsyncDisposableStackProtoUse(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, AUCells, UseAsyncIn)
}

UseAsyncIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let asyncDisposableStack be the this value. 2. Perform ? RequireInternalSlot(asyncDisposableStack, [[AsyncDisposableState]]).
    t.Store(mut *env.vs, AUThis, runtime.ThisArg(&*env, fp))
    tag := RequireStackSlot(env, t, AUThis, MagicAsyncStack) else {
        return word.Exc
    }
    // 3. If asyncDisposableStack.[[AsyncDisposableState]] is ~disposed~, throw a ReferenceError exception.
    if TagState(tag) == StateDisposed {
        return runtime.ThrowIn(env, runtime.ErrorKind.ReferenceError, "AsyncDisposableStack is already disposed")
    }
    // 4. Perform ? AddDisposableResource(asyncDisposableStack.[[DisposableResourceStack]], value, ~async-dispose~).
    t.Store(mut *env.vs, AUVal, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, AUList, LoadStackList(env, t, AUThis))
    added := AddDisposableResource(env, t, AUList, AUVal, KindAsyncDispose, none, AUOutVal, AUOutMethod)
    if word.IsSentinel(added) {
        return added
    }
    // 5. Return value.
    return t.Load(&*env.vs, AUVal)
}
