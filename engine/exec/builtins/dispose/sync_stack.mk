// Why: Implements the `DisposableStack` constructor and `%DisposableStack.prototype%` methods and `disposed` getter per ECMA-262 27.3.
// What: `DisposableStack`, `DisposableStackConstructor`, `DisposableStackProtoAdopt`, `DisposableStackProtoDefer`, `DisposableStackProtoDispose`, `DisposableStackProtoDisposedGet`, `DisposableStackProtoMove`, `DisposableStackProtoUse`.
// How: Validates `[[DisposableState]]`, appends synchronous resources (`adopt`, `defer`, `use`), transfers ownership on `move`, and disposes resources in LIFO order via `DisposeResources` while rooting values in `runtime.Temps`.

import builtins.object
import oct_heap.word
import oct_object.realm
import runtime

/// Temporaries for `DisposableStack` constructor.
const SCProto: u64 = 0
const SCOut: u64 = 1
const SCList: u64 = 2
const SCCells: u64 = 3

// ECMA-262 27.3.1.1 DisposableStack (sec-disposablestack)
/// `new DisposableStack()`: creates a pending `DisposableStack` with an empty resource list; throws `TypeError` when
/// called without `new`.
export DisposableStack(env: mut runtime.Env, fp: u64): word.Value {
    // 1. If NewTarget is undefined, throw a TypeError exception.
    nt := runtime.NewTargetArg(&*env, fp)
    if word.IsUndefined(nt) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Constructor DisposableStack requires 'new'")
    }
    return runtime.WithTemps(env, fp, 0, SCCells, DisposableStackIn)
}

DisposableStackIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 2. Let disposableStack be ? OrdinaryCreateFromConstructor(NewTarget, "%DisposableStack.prototype%", « [[DisposableState]], [[DisposableResourceStack]] »).
    if proto := object.PrototypeFrom(env, runtime.NewTargetArg(&*env, fp), realm.IntrinsicId.DisposableStackProto) {
        if word.IsSentinel(proto) {
            return proto
        }
        t.Store(mut *env.vs, SCProto, proto)
    } else {
        t.Store(mut *env.vs, SCProto, DisposableStackProtoObject(env))
    }
    // 3-5. Set [[DisposableState]] to ~pending~, [[DisposableResourceStack]] to new empty List, return disposableStack.
    return CreateStackInstance(env, t, SCProto, MagicSyncStack, SCOut, SCList)
}

/// Exported alias for `DisposableStack` native table registration.
export DisposableStackConstructor(env: mut runtime.Env, fp: u64): word.Value {
    return DisposableStack(env, fp)
}

/// Temporaries for `DisposableStack.prototype.adopt`.
const SAThis: u64 = 0
const SAVal: u64 = 1
const SAOnDispose: u64 = 2
const SAFunc: u64 = 3
const SAList: u64 = 4
const SAOutVal: u64 = 5
const SAOutMethod: u64 = 6
const SACells: u64 = 7

// ECMA-262 27.3.3.1 DisposableStack.prototype.adopt (sec-disposablestack.prototype.adopt)
/// `DisposableStack.prototype.adopt(value, onDispose)`: registers `onDispose(value)` for disposal and returns `value`.
export DisposableStackProtoAdopt(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, SACells, AdoptSyncIn)
}

AdoptSyncIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let disposableStack be the this value. 2. Perform ? RequireInternalSlot(disposableStack, [[DisposableState]]).
    t.Store(mut *env.vs, SAThis, runtime.ThisArg(&*env, fp))
    tag := RequireStackSlot(env, t, SAThis, MagicSyncStack) else {
        return word.Exc
    }
    // 3. If disposableStack.[[DisposableState]] is ~disposed~, throw a ReferenceError exception.
    if TagState(tag) == StateDisposed {
        return runtime.ThrowIn(env, runtime.ErrorKind.ReferenceError, "DisposableStack is already disposed")
    }
    // 4. If IsCallable(onDispose) is false, throw a TypeError exception.
    t.Store(mut *env.vs, SAVal, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, SAOnDispose, runtime.Arg(&*env, fp, 1))
    if !runtime.IsCallable(env, t.Load(&*env.vs, SAOnDispose)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "onDispose is not a function")
    }
    // 5-6. CreateBuiltinFunction(closure, 0, "", « ») capturing value and onDispose.
    func := NewDisposeClosure(env, ClosureAdopt, 3, true, t, SAVal)
    if word.IsSentinel(func) {
        return func
    }
    t.Store(mut *env.vs, SAFunc, func)
    t.Store(mut *env.vs, SAList, LoadStackList(env, t, SAThis))
    t.Store(mut *env.vs, SAOutVal, word.Undefined)
    // 7. Perform ! AddDisposableResource(disposableStack.[[DisposableResourceStack]], undefined, ~sync-dispose~, func).
    added := AddDisposableResource(env, t, SAList, SAOutVal, KindSyncDispose, some(SAFunc), SAOutVal, SAOutMethod)
    if word.IsSentinel(added) {
        return added
    }
    // 8. Return value.
    return t.Load(&*env.vs, SAVal)
}

/// Temporaries for `DisposableStack.prototype.defer`.
const SDThis: u64 = 0
const SDOnDispose: u64 = 1
const SDList: u64 = 2
const SDOutVal: u64 = 3
const SDOutMethod: u64 = 4
const SDCells: u64 = 5

// ECMA-262 27.3.3.3 DisposableStack.prototype.defer (sec-disposablestack.prototype.defer)
/// `DisposableStack.prototype.defer(onDispose)`: registers zero-arg callback `onDispose` for disposal and returns `undefined`.
export DisposableStackProtoDefer(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, SDCells, DeferSyncIn)
}

DeferSyncIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let disposableStack be the this value. 2. Perform ? RequireInternalSlot(disposableStack, [[DisposableState]]).
    t.Store(mut *env.vs, SDThis, runtime.ThisArg(&*env, fp))
    tag := RequireStackSlot(env, t, SDThis, MagicSyncStack) else {
        return word.Exc
    }
    // 3. If disposableStack.[[DisposableState]] is ~disposed~, throw a ReferenceError exception.
    if TagState(tag) == StateDisposed {
        return runtime.ThrowIn(env, runtime.ErrorKind.ReferenceError, "DisposableStack is already disposed")
    }
    // 4. If IsCallable(onDispose) is false, throw a TypeError exception.
    t.Store(mut *env.vs, SDOnDispose, runtime.Arg(&*env, fp, 0))
    if !runtime.IsCallable(env, t.Load(&*env.vs, SDOnDispose)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "onDispose is not a function")
    }
    t.Store(mut *env.vs, SDList, LoadStackList(env, t, SDThis))
    t.Store(mut *env.vs, SDOutVal, word.Undefined)
    // 5. Perform ! AddDisposableResource(disposableStack.[[DisposableResourceStack]], undefined, ~sync-dispose~, onDispose).
    added := AddDisposableResource(env, t, SDList, SDOutVal, KindSyncDispose, some(SDOnDispose), SDOutVal, SDOutMethod)
    if word.IsSentinel(added) {
        return added
    }
    // 6. Return undefined.
    return word.Undefined
}

/// Temporaries for `DisposableStack.prototype.dispose`.
const SPThis: u64 = 0
const SPList: u64 = 1
const SPVal: u64 = 2
const SPMethod: u64 = 3
const SPErr: u64 = 4
const SPNewErr: u64 = 5
const SPScratchA: u64 = 6
const SPScratchB: u64 = 7
const SPCells: u64 = 8

// ECMA-262 27.3.3.4 DisposableStack.prototype.dispose (sec-disposablestack.prototype.dispose)
// ECMA-262 27.3.3.8 DisposableStack.prototype [ %Symbol.dispose% ] (sec-disposablestack.prototype-%symbol.dispose%)
/// `DisposableStack.prototype.dispose()`: synchronously disposes all registered resources in LIFO order.
export DisposableStackProtoDispose(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, SPCells, DisposeSyncIn)
}

DisposeSyncIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let disposableStack be the this value. 2. Perform ? RequireInternalSlot(disposableStack, [[DisposableState]]).
    t.Store(mut *env.vs, SPThis, runtime.ThisArg(&*env, fp))
    tag := RequireStackSlot(env, t, SPThis, MagicSyncStack) else {
        return word.Exc
    }
    // 3. If disposableStack.[[DisposableState]] is ~disposed~, return undefined.
    if TagState(tag) == StateDisposed {
        return word.Undefined
    }
    // 4. Set disposableStack.[[DisposableState]] to ~disposed~.
    t.Store(mut *env.vs, SPList, LoadStackList(env, t, SPThis))
    SetStackDisposed(env, t, SPThis, MagicSyncStack)
    _ = ClearStackList(env, t, SPThis)
    // 5. Return ? DisposeResources(disposableStack.[[DisposableResourceStack]], NormalCompletion(undefined)).
    return DisposeResources(env, t, SPList, SPVal, SPMethod, SPErr, SPNewErr, SPScratchA, SPScratchB, false)
}

// ECMA-262 27.3.3.5 get DisposableStack.prototype.disposed (sec-get-disposablestack.prototype.disposed)
/// `get DisposableStack.prototype.disposed`: returns `true` when disposed, `false` when pending.
export DisposableStackProtoDisposedGet(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let disposableStack be the this value. 2. Perform ? RequireInternalSlot(disposableStack, [[DisposableState]]).
    tag := MatchStackTag(env, runtime.ThisArg(&*env, fp), MagicSyncStack) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Method get DisposableStack.prototype.disposed called on incompatible receiver")
    }
    // 3. If disposableStack.[[DisposableState]] is ~disposed~, return true. 4. Return false.
    return word.BoxBool(TagState(tag) == StateDisposed)
}

/// Temporaries for `DisposableStack.prototype.move`.
const SMThis: u64 = 0
const SMProto: u64 = 1
const SMNew: u64 = 2
const SMOldList: u64 = 3
const SMFreshList: u64 = 4
const SMCells: u64 = 5

// ECMA-262 27.3.3.6 DisposableStack.prototype.move (sec-disposablestack.prototype.move)
/// `DisposableStack.prototype.move()`: transfers resources to a new pending `DisposableStack` and marks `this` disposed.
export DisposableStackProtoMove(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, SMCells, MoveSyncIn)
}

MoveSyncIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let disposableStack be the this value. 2. Perform ? RequireInternalSlot(disposableStack, [[DisposableState]]).
    t.Store(mut *env.vs, SMThis, runtime.ThisArg(&*env, fp))
    tag := RequireStackSlot(env, t, SMThis, MagicSyncStack) else {
        return word.Exc
    }
    // 3. If disposableStack.[[DisposableState]] is ~disposed~, throw a ReferenceError exception.
    if TagState(tag) == StateDisposed {
        return runtime.ThrowIn(env, runtime.ErrorKind.ReferenceError, "DisposableStack is already disposed")
    }
    // 4-5. Let newDisposableStack be OrdinaryObjectCreate(%DisposableStack.prototype%, « [[DisposableState]], [[DisposableResourceStack]] ») with ~pending~.
    t.Store(mut *env.vs, SMProto, DisposableStackProtoObject(env))
    t.Store(mut *env.vs, SMOldList, LoadStackList(env, t, SMThis))
    made := CreateStackInstance(env, t, SMProto, MagicSyncStack, SMNew, SMFreshList)
    if word.IsSentinel(made) {
        return made
    }
    // 6-8. Move resource list to newDisposableStack, reset old list to empty, set old state to ~disposed~.
    if !StoreStackList(env, t, SMNew, SMOldList) || !StoreStackList(env, t, SMThis, SMFreshList) {
        return runtime.InternalIn(env)
    }
    SetStackDisposed(env, t, SMThis, MagicSyncStack)
    // 9. Return newDisposableStack.
    return t.Load(&*env.vs, SMNew)
}

/// Temporaries for `DisposableStack.prototype.use`.
const SUThis: u64 = 0
const SUVal: u64 = 1
const SUList: u64 = 2
const SUOutVal: u64 = 3
const SUOutMethod: u64 = 4
const SUCells: u64 = 5

// ECMA-262 27.3.3.7 DisposableStack.prototype.use (sec-disposablestack.prototype.use)
/// `DisposableStack.prototype.use(value)`: registers `value` via `AddDisposableResource(..., ~sync-dispose~)` and returns `value`.
export DisposableStackProtoUse(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, SUCells, UseSyncIn)
}

UseSyncIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let disposableStack be the this value. 2. Perform ? RequireInternalSlot(disposableStack, [[DisposableState]]).
    t.Store(mut *env.vs, SUThis, runtime.ThisArg(&*env, fp))
    tag := RequireStackSlot(env, t, SUThis, MagicSyncStack) else {
        return word.Exc
    }
    // 3. If disposableStack.[[DisposableState]] is ~disposed~, throw a ReferenceError exception.
    if TagState(tag) == StateDisposed {
        return runtime.ThrowIn(env, runtime.ErrorKind.ReferenceError, "DisposableStack is already disposed")
    }
    // 4. Perform ? AddDisposableResource(disposableStack.[[DisposableResourceStack]], value, ~sync-dispose~).
    t.Store(mut *env.vs, SUVal, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, SUList, LoadStackList(env, t, SUThis))
    added := AddDisposableResource(env, t, SUList, SUVal, KindSyncDispose, none, SUOutVal, SUOutMethod)
    if word.IsSentinel(added) {
        return added
    }
    // 5. Return value.
    return t.Load(&*env.vs, SUVal)
}
