// Why: Promise resolving functions, executors, finally thunks, combinator callbacks,
// and reaction jobs need GC-traced internal slots without bespoke cell types.
// What: KindResolve..KindAnyReject constants, NewPromiseFunction, PromiseInternalNative,
// and CreateResolvingFunctions.
// How: builds lightweight closures dispatching on capture 0 through PromiseInternalNative
// while storing specification internal slots in remaining capture slots.

import oct_front.lumen
import oct_heap.stack
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.realm
import oct_object.shape
import oct_platform.vm

/// The kinds (capture 0, a boxed int32).
export const KindResolve: i32 = 1
/// A promise reject function (27.5.1.3.1).
export const KindReject: i32 = 2
/// NewPromiseCapability's executor (27.5.1.5 step 4).
export const KindExecutor: i32 = 3
/// A reaction record waiting on a pending promise (never called).
export const KindReaction: i32 = 4
/// A reaction job (27.5.2.1).
export const KindReactionJob: i32 = 5
/// A thenable job (27.5.2.2).
export const KindThenableJob: i32 = 6
/// finally's thenFinally (27.5.5.3 step 6.a).
export const KindThenFinally: i32 = 7
/// finally's catchFinally (27.5.5.3 step 6.c).
export const KindCatchFinally: i32 = 8
/// thenFinally's value thunk.
export const KindValueThunk: i32 = 9
/// catchFinally's thrower.
export const KindThrower: i32 = 10
/// A Promise.all resolve element function (27.5.4.1.3).
export const KindAllResolve: i32 = 11
/// A Promise.allSettled resolve element function (27.5.4.2.2).
export const KindAllSettledFulfill: i32 = 12
/// A Promise.allSettled reject element function (27.5.4.2.3).
export const KindAllSettledReject: i32 = 13
/// A Promise.any reject element function (27.5.4.3.2).
export const KindAnyReject: i32 = 14

/// The most captures a promise function has (a combinator's element function).
const MaxPromiseCaptures: u32 = 8

/// Capture `j` of the function running in the native frame at `fp`.
PromiseSlot(env: mut Env, fp: u64, j: u32): word.Value {
    idx := word.RefIndex(env.vs.ReadFrameCell(fp, stack.CellCallee))
    header := env.s.bt.ReadCell(env.s.c, idx, closure.OffHomeObject) else { return word.Undefined }
    count := header.U32(closure.OffCaptureCount)
    if j >= count { return word.Undefined }
    method := header.Resize(closure.CaptureOffset(count)) else { return word.Undefined }
    return method.Value(closure.CaptureOffset(j))
}

/// Capture `j` of the function running in the native frame at `fp`, over the heap view `h` and the VM stack `vs`.
SlotIn(h: &elements.ObjectHeap, vs: &stack.VmStack, fp: u64, j: u32): word.Value {
    f := word.RefIndex(vs.ReadFrameCell(fp, stack.CellCallee))
    return closure.LoadCapture(h, f, closure.CaptureCount(h, f), j)
}

/// Stores `v` as capture `j` of function `f`, a promise function of `inline` property slots and `k` captures (a
/// barriered store: the executor's and the element functions' mutable slots).
SetCapture(env: mut Env, f: word.Value, k: u32, inline: u32, j: u32, v: word.Value): bool {
    return StoreCapture(mut HeapOf(mut *env.s), word.RefIndex(f), closure.FunctionCellSize(k, inline), j, v)
}

// SetCapture over the heap view `h`, for function cell `f` of `size` bytes.
StoreCapture(h: mut elements.ObjectHeap, f: u32, size: u64, j: u32, v: word.Value): bool {
    return h.StoreValue(f, size, closure.CaptureOffset(j), v)
}

// The interned root shape of a promise function of `k` captures and `inline` property slots in the current realm.
PromiseFnRoot(env: mut Env, k: u32, inline: u8): vm.Error!u32 {
    key := shape.MakeRootShapeKey(cell.InstanceMethodFunction, realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto), inline, Trunc[u8](closure.FunctionInternalWords(k)), env.realm.Subspace(), 0)
    return try env.ss.GetOrCreateRootShape(none, key)
}

// Like `NewPromiseFunction`, using `cell.InstanceFunction` so the builtin is also constructible (`new AsyncFunction(...)`).
NewConstructiblePromiseFunction(env: mut Env, kind: i32, length: u32, k: u32, t: &Temps, from: u64): word.Value {
    root := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceFunction, realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto), 2, Trunc[u8](closure.FunctionInternalWords(k)), env.realm.Subspace(), 0)) else err {
        return Fault(env, err)
    }
    sid0 := env.ss.AddDataProperty(root, env.names.length, shape.AttrConfigurable) else err {
        return Fault(env, err)
    }
    sid := env.ss.AddDataProperty(sid0, env.names.name, shape.AttrConfigurable) else err {
        return Fault(env, err)
    }
    f := NewPromiseFnCell(env, sid, kind, k) else err {
        return Fault(env, err)
    }
    var h := HeapOf(mut *env.s)
    size := closure.FunctionCellSize(k, 2)
    words := closure.FunctionInternalWords(k)
    if !h.InitValue(f, size, cell.InlineSlotOffset(words, 0), word.BoxInt32(Trunc[i32](length))) ||
        !h.InitValue(f, size, cell.InlineSlotOffset(words, 1), AtomWord(env.names.empty)) {
        return InternalIn(env)
    }
    for j in 1..k {
        if !closure.InitCapture(mut h, f, size, j, t.Load(&*env.vs, from +% u64(j -% 1))) {
            return InternalIn(env)
        }
    }
    return word.EncodeObjectUnchecked(f)
}

// A promise function cell of shape `sid` with `k` captures: capture 0 `kind`, the others undefined until the caller
// installs them (closure.InitCapture, before its next allocation).
NewPromiseFnCell(env: mut Env, sid: u32, kind: i32, k: u32): vm.Error!u32 {
    idx := PromiseInternalIndex(&*env) else {
        fail vm.RangeError
    }
    if k == 0 || k > MaxPromiseCaptures {
        fail vm.RangeError
    }
    rec := env.ss.GetShape(sid)
    var undef: [MaxPromiseCaptures]word.Value = [word.Undefined; MaxPromiseCaptures]
    undef[0] = word.BoxInt32(kind)
    var h := HeapOf(mut *env.s)
    return try closure.NewFunction(mut h, sid, &rec, idx, word.Undefined, undef[0..Cast[int](k)])
}

/// A record of `kind` with `k` captures (promise_jobs.mk's layouts), no properties: the function word.
PromiseRecordShape(env: mut Env, k: u32): vm.Error!u32 {
    cache := k == ReactionCaptures && env.jobs.builtin_shapes.Prepare(env.realm.Id(), env.realm.Subspace(), env.cycle.PublicShapeEpoch())
    var sid := if cache { env.jobs.builtin_shapes.reaction } else { u32(0) }
    if sid == 0 {
        sid = try PromiseFnRoot(env, k, 0)
        if cache { env.jobs.builtin_shapes.reaction = sid }
    }
    return sid
}

NewPromiseRecord(env: mut Env, kind: i32, k: u32): vm.Error!word.Value {
    sid := try PromiseRecordShape(env, k)
    f := try NewPromiseFnCell(env, sid, kind, k)
    return word.EncodeObjectUnchecked(f)
}

// ECMA-262 10.3.4 CreateBuiltinFunction (sec-createbuiltinfunction)
// For the anonymous functions of 27.5.
/// A built-in function of `kind` with `length`, `name` "" and `k` captures, its captures 1 to k - 1 the
/// temporaries `from` to `from + k - 2` of `t`, read after the allocation: the function word, or EXC.
export NewPromiseFunction(env: mut Env, kind: i32, length: u32, k: u32, t: &Temps, from: u64): word.Value {
    f := NewPromiseFunctionCell(env, kind, length, k) else err {
        return Fault(env, err)
    }
    var h := HeapOf(mut *env.s)
    size := closure.FunctionCellSize(k, 2)
    for j in 1..k {
        if !closure.InitCapture(mut h, f, size, j, t.Load(&*env.vs, from +% u64(j -% 1))) {
            return InternalIn(env)
        }
    }
    return word.EncodeObjectUnchecked(f)
}

// NewPromiseFunction's cell: 8. SetFunctionLength(func, length). 9-11. SetFunctionName(func, ""), `length` first.
NewPromiseFunctionCell(env: mut Env, kind: i32, length: u32, k: u32): vm.Error!u32 {
    root := try PromiseFnRoot(env, k, 2)
    with_length := try env.ss.AddDataProperty(root, env.names.length, shape.AttrConfigurable)
    sid := try env.ss.AddDataProperty(with_length, env.names.name, shape.AttrConfigurable)
    f := try NewPromiseFnCell(env, sid, kind, k)
    words := closure.FunctionInternalWords(k)
    size := closure.FunctionCellSize(k, 2)
    var h := HeapOf(mut *env.s)
    if !h.InitValue(f, size, cell.InlineSlotOffset(words, 0), word.BoxInt32(Cast[i32](length))) || !h.InitValue(f, size, cell.InlineSlotOffset(words, 1), AtomWord(env.names.empty)) {
        fail vm.RangeError
    }
    return f
}

/// The native of every function the promise operations make (Q2's %PromiseInternal%): its kind picks the steps.
export PromiseInternalNative(env: mut Env, fp: u64): word.Value {
    kind := PromiseSlot(env, fp, 0)
    if !word.IsInt32(kind) {
        return InternalIn(env)
    }
    return match word.UnboxInt32(kind) {
        KindResolve { ResolveFunction(env, fp) }
        KindReject { RejectFunction(env, fp) }
        KindExecutor { ExecutorFunction(env, fp) }
        KindReactionJob { RunReactionJob(env, fp) }
        KindThenableJob { RunThenableJob(env, fp) }
        KindThenFinally { FinallyFunction(env, fp, false) }
        KindCatchFinally { FinallyFunction(env, fp, true) }
        KindValueThunk { PromiseSlot(env, fp, 1) }
        KindThrower { ThrowerFunction(env, fp) }
        KindAllResolve { AllResolveElement(env, fp) }
        KindAllSettledFulfill { AllSettledElement(env, fp, false) }
        KindAllSettledReject { AllSettledElement(env, fp, true) }
        KindAnyReject { AnyRejectElement(env, fp) }
        KindAsyncFromSyncNext { AsyncFromSyncNextNative(env, fp) }
        KindAsyncFromSyncReturn { AsyncFromSyncMethodNative(env, fp, true) }
        KindAsyncFromSyncThrow { AsyncFromSyncMethodNative(env, fp, false) }
        KindAsyncFromSyncUnwrap { AsyncFromSyncUnwrapNative(env, fp) }
        KindAsyncFromSyncClose { AsyncFromSyncCloseNative(env, fp) }
        KindAsyncIteratorDispose { AsyncIteratorDisposeNative(env, fp) }
        KindAsyncDisposeFulfill { AsyncDisposeContinuationNative(env, fp, false) }
        KindAsyncDisposeReject { AsyncDisposeContinuationNative(env, fp, true) }
        KindGenNext { GenProtoMethodNative(env, fp, lumen.ResumeNext) }
        KindGenReturn { GenProtoMethodNative(env, fp, lumen.ResumeReturn) }
        KindGenThrow { GenProtoMethodNative(env, fp, lumen.ResumeThrow) }
        KindAwaitPromise { RunAwaitJob(env, env.vs.ReadFrameCell(fp, stack.CellCallee), false) }
        KindAwaitValue { RunAwaitJob(env, env.vs.ReadFrameCell(fp, stack.CellCallee), true) }
        KindModuleReady { ModuleDependencySettled(env, fp, false) }
        KindModuleFailed { ModuleDependencySettled(env, fp, true) }
        KindModuleUnhandled { ReportModuleRejection(env, fp) }
        KindAsyncGenNext { AsyncGenProtoMethodNative(env, fp, lumen.ResumeNext) }
        KindAsyncGenReturn { AsyncGenProtoMethodNative(env, fp, lumen.ResumeReturn) }
        KindAsyncGenThrow { AsyncGenProtoMethodNative(env, fp, lumen.ResumeThrow) }
        KindAsyncGenReturnFulfill { AsyncGenAwaitReturnSettleNative(env, fp, false) }
        KindAsyncGenReturnReject { AsyncGenAwaitReturnSettleNative(env, fp, true) }
        KindReturnThis { IteratorSelfNative(env, fp) }
        KindAsyncFnCtor { DynamicSpecialFnNative(env, fp, 1) }
        KindGenFnCtor { DynamicSpecialFnNative(env, fp, 2) }
        KindAsyncGenFnCtor { DynamicSpecialFnNative(env, fp, 3) }
        _ { InternalIn(env) }
    }
}

// ECMA-262 27.5.1.3 CreateResolvingFunctions (sec-createresolvingfunctions)
/// The resolve and reject functions of the promise in temporary `at` of `t`, written to temporaries `out` and
/// `out + 1`. Undefined, or EXC with an error pending. Three allocations: the shared record and the two functions.
export CreateResolvingFunctions(env: mut Env, t: &Temps, at: u64, out: u64): word.Value {
    // 1. Let alreadyResolved be the Record { [[Value]]: false }: a cell holding the promise while it is false, and
    // `undefined` once true, so the functions need one capture each ([[Promise]] and [[AlreadyResolved]] in one).
    c := closure.NewCell(mut HeapOf(mut *env.s), word.Undefined) else err {
        return Fault(env, err)
    }
    if !closure.InitCell(mut HeapOf(mut *env.s), c, t.Load(&*env.vs, at)) {
        return InternalIn(env)
    }
    t.Store(mut *env.vs, out +% 1, closure.CellCapture(c))
    // 2-5. Let resolve be CreateBuiltinFunction(stepsResolve, 1, "", « [[Promise]], [[AlreadyResolved]] »).
    resolve := NewPromiseFunction(env, KindResolve, 1, 2, t, out +% 1)
    if word.IsSentinel(resolve) {
        return resolve
    }
    t.Store(mut *env.vs, out, resolve)
    // 6-9. Let reject be CreateBuiltinFunction(stepsReject, 1, "", « [[Promise]], [[AlreadyResolved]] »).
    reject := NewPromiseFunction(env, KindReject, 1, 2, t, out +% 1)
    if word.IsSentinel(reject) {
        return reject
    }
    t.Store(mut *env.vs, out +% 1, reject)
    // 10. Return the Record { [[Resolve]]: resolve, [[Reject]]: reject }.
    return word.Undefined
}

// The promise of the resolving function running at `fp`, its record set to "already resolved"; none when it was
// (27.5.1.3.1 and 27.5.1.3.2, steps 1 to 6).
ClaimResolution(env: mut Env, fp: u64): ?u32 {
    // 1. Let F be the active function object. 2-4. promise, alreadyResolved.
    var h := HeapOf(mut *env.s)
    c := closure.CaptureCell(SlotIn(&h, &*env.vs, fp, 1))
    promise := closure.LoadCell(&h, c)
    // 5. If alreadyResolved.[[Value]] is true, return undefined.
    if promise == word.Undefined {
        return none
    }
    pi := word.RefIndex(promise)
    // 6. Set alreadyResolved.[[Value]] to true.
    if !closure.StoreCell(mut h, c, word.Undefined) {
        return none
    }
    return some(pi)
}

// ECMA-262 27.5.1.3.2 Promise Resolve Functions (sec-promise-resolve-functions)
ResolveFunction(env: mut Env, fp: u64): word.Value {
    p := ClaimResolution(env, fp) else {
        return word.Undefined
    }
    // 7-16. ResolvePromise.
    res := ResolvePromise(env, p, Arg(&*env, fp, 0))
    return if word.IsSentinel(res) { res } else { word.Undefined }
}

// ECMA-262 27.5.1.3.1 Promise Reject Functions (sec-promise-reject-functions)
RejectFunction(env: mut Env, fp: u64): word.Value {
    p := ClaimResolution(env, fp) else {
        return word.Undefined
    }
    // 7. Perform RejectPromise(promise, reason). 8. Return undefined.
    res := RejectPromise(env, p, Arg(&*env, fp, 0))
    return if word.IsSentinel(res) { res } else { word.Undefined }
}

// ECMA-262 27.5.1.5 NewPromiseCapability ( C ) (sec-newpromisecapability), step 4's executorClosure
/// The executor: captures 1 and 2 are the capability's [[Resolve]] and [[Reject]], each set once.
ExecutorFunction(env: mut Env, fp: u64): word.Value {
    // a. If promiseCapability.[[Resolve]] is not undefined, throw a TypeError exception.
    // b. If promiseCapability.[[Reject]] is not undefined, throw a TypeError exception.
    if PromiseSlot(env, fp, 1) != word.Undefined || PromiseSlot(env, fp, 2) != word.Undefined {
        return ThrowIn(env, ErrorKind.TypeError, "Promise executor has already been invoked")
    }
    // c. Set promiseCapability.[[Resolve]] to resolve. d. Set promiseCapability.[[Reject]] to reject.
    if !SetCapture(env, CalleeArg(&*env, fp), 3, 2, 1, Arg(&*env, fp, 0)) || !SetCapture(env, CalleeArg(&*env, fp), 3, 2, 2, Arg(&*env, fp, 1)) {
        return InternalIn(env)
    }
    // e. Return undefined.
    return word.Undefined
}

// ECMA-262 27.5.5.3 Promise.prototype.finally, step 6.c's throwReason
ThrowerFunction(env: mut Env, fp: u64): word.Value {
    // i. Return ThrowCompletion(reason).
    env.s.agent_cx.pending = PromiseSlot(env, fp, 1)
    return word.Exc
}
