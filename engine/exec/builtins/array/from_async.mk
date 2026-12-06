// Why: Implements `Array.fromAsync` and the `Array[Symbol.species]` getter per ECMA-262 23.1.2.
// What: `ArraySpecies`, `ArrayFromAsync`.
// How: Drives async or sync iteration through promise-chained internal continuation closures backed by a GC-traced state array, closing iterators via `AsyncIteratorClose` on rejection or throw.

import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.realm
import oct_object.shape
import oct_object.value
import runtime

/// State Array slot indices for `Array.fromAsync`.
const StMode: u32 = 0
const StPhase: u32 = 1
const StCapProm: u32 = 2
const StCapRes: u32 = 3
const StCapRej: u32 = 4
const StArr: u32 = 5
const StSrc: u32 = 6
const StNext: u32 = 7
const StMapFn: u32 = 8
const StThisArg: u32 = 9
const StK: u32 = 10
const StLen: u32 = 11
const StSavedErr: u32 = 12
const StFnIdx: u32 = 13

/// Iteration modes stored in `st[StMode]`.
const ModeAsyncIter: i32 = 0
const ModeSyncIter: i32 = 1
const ModeArrayLike: i32 = 2

/// Continuation phases stored in `st[StPhase]`.
const PhaseIterNext: i32 = 0
const PhaseSyncVal: i32 = 1
const PhaseSyncDoneVal: i32 = 2
const PhaseArrayVal: i32 = 3
const PhaseMapVal: i32 = 4
const PhaseAsyncClose: i32 = 5

/// Internal continuation closure kinds (capture 0).
const KindFulfill: i32 = 1
const KindReject: i32 = 2

/// Temporaries for `Array.fromAsync` entry and drive steps.
const FaCap: u64 = 0
const FaSt: u64 = 3
const FaVal: u64 = 4
const FaTmpA: u64 = 5
const FaTmpB: u64 = 6
const FaResCap: u64 = 7
const FaResX: u64 = 10
const FaNullCap: u64 = 11
const FaCells: u64 = 14

// ECMA-262 23.1.2.6 get Array [ %Symbol.species% ] (sec-get-array-%symbol.species%)
/// `get Array[Symbol.species]`: returns `this`.
export ArraySpecies(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Return the this value.
    return runtime.ThisArg(&*env, fp)
}

/// Returns the capture count of the active callee in `fp` (no collecting call).
CalleeCaptureCount(env: &runtime.Env, fp: u64): u32 {
    callee := runtime.CalleeArg(env, fp)
    if !word.IsObject(callee) {
        return 0
    }
    c_idx := word.RefIndex(callee)
    return Trunc[u32](env.s.bt.CellLoadValue(env.s.c, c_idx, 32, 24) & 0xFFFF_FFFF)
}

/// Returns the function index of the active callee in `fp` (no collecting call).
CalleeFnIndex(env: &runtime.Env, fp: u64): u32 {
    callee := runtime.CalleeArg(env, fp)
    return Trunc[u32](env.s.bt.CellLoadValue(env.s.c, word.RefIndex(callee), 32, 16) & 0xFFFF_FFFF)
}

// ECMA-262 23.1.2.2 Array.fromAsync (sec-array.fromasync)
/// `Array.fromAsync(asyncItems [, mapfn [, thisArg]])`: also serves as the dual-entry native for its own internal
/// `Await` continuation closures (distinguished by `CalleeCaptureCount >= 2`, avoiding any extra `IntrinsicId`).
export ArrayFromAsync(env: mut runtime.Env, fp: u64): word.Value {
    if !word.IsObject(runtime.CalleeArg(&*env, fp)) {
        return runtime.InternalIn(env)
    }
    if CalleeCaptureCount(&*env, fp) >= 2 {
        return runtime.WithTemps(env, fp, 1, FaCells, FromAsyncResumeIn)
    }
    return runtime.WithTemps(env, fp, 3, FaCells, FromAsyncStartIn)
}

/// Loads `st[slot]` from the rooted state Array in `t[FaSt]`.
StGet(env: mut runtime.Env, t: &runtime.Temps, slot: u32): word.Value {
    return runtime.ItemIn(env, t, FaSt, slot)
}

/// Reads an `i32` scalar from `st[slot]` (returns scalar `i32`, never a heap word).
StInt(env: mut runtime.Env, t: &runtime.Temps, slot: u32): i32 {
    return word.UnboxInt32(runtime.ItemIn(env, t, FaSt, slot))
}

/// Reads a `u64` integer scalar from `st[slot]` (returns scalar `u64`, never a heap word).
StU64(env: mut runtime.Env, t: &runtime.Temps, slot: u32): u64 {
    return Cast[u64](value.NumberValue(runtime.ItemIn(env, t, FaSt, slot)))
}

/// Stores `v` into `st[slot]` of the rooted state Array in `t[FaSt]`.
StSet(env: mut runtime.Env, t: &runtime.Temps, slot: u32, v: word.Value): bool {
    return runtime.SetItemIn(env, t, FaSt, slot, v)
}

/// True when `t[slot]` is not `undefined` (shared `&Env` read, never collects).
SlotDefined(env: &runtime.Env, t: &runtime.Temps, slot: u64): bool {
    return !word.IsUndefined(t.Load(&*env.vs, slot))
}

/// Converts `v` to a boolean scalar via `runtime.ToBoolean`.
IsTruthy(env: mut runtime.Env, v: word.Value): bool {
    return runtime.ToBoolean(env, v) == word.True
}

/// Loads the outer promise capability from `st` into `t[FaCap..FaCap+3]` and resolves it with `v`.
ResolveOuter(env: mut runtime.Env, t: &runtime.Temps, v: word.Value): word.Value {
    t.Store(mut *env.vs, FaVal, v)
    t.Store(mut *env.vs, FaCap, StGet(env, t, StCapProm))
    t.Store(mut *env.vs, FaCap +% 1, StGet(env, t, StCapRes))
    t.Store(mut *env.vs, FaCap +% 2, StGet(env, t, StCapRej))
    done := runtime.CapResolve(env, t, FaCap, t.Load(&*env.vs, FaVal))
    if word.IsSentinel(done) {
        return done
    }
    return t.Load(&*env.vs, FaCap)
}

/// Loads the outer promise capability from `st` into `t[FaCap..FaCap+3]` and rejects it with `reason`.
RejectOuter(env: mut runtime.Env, t: &runtime.Temps, reason: word.Value): word.Value {
    t.Store(mut *env.vs, FaVal, reason)
    t.Store(mut *env.vs, FaCap, StGet(env, t, StCapProm))
    t.Store(mut *env.vs, FaCap +% 1, StGet(env, t, StCapRes))
    t.Store(mut *env.vs, FaCap +% 2, StGet(env, t, StCapRej))
    done := runtime.CapReject(env, t, FaCap, t.Load(&*env.vs, FaVal))
    if word.IsSentinel(done) {
        return done
    }
    return t.Load(&*env.vs, FaCap)
}

/// Rejects `t[FaCap]` directly during synchronous setup before `st` exists.
RejectSetup(env: mut runtime.Env, t: &runtime.Temps, thrown: word.Value): word.Value {
    if thrown == word.Term {
        return word.Term
    }
    done := runtime.CapReject(env, t, FaCap, runtime.TakePending(env))
    if word.IsSentinel(done) {
        return done
    }
    return t.Load(&*env.vs, FaCap)
}

/// `GetMethod(V, sym)` (ECMA-262 7.3.10): stores callable or `undefined` into `t[out_slot]`, returning `word.Undefined`
/// or a sentinel on throw.
GetSymMethodInto(env: mut runtime.Env, t: &runtime.Temps, v: word.Value, sym: u32, out_slot: u64): word.Value {
    if sym == 0 {
        t.Store(mut *env.vs, out_slot, word.Undefined)
        return word.Undefined
    }
    func := runtime.GenericGetKeyed(env, v, word.EncodeSymbolUnchecked(sym))
    if word.IsSentinel(func) {
        return func
    }
    if word.IsUndefinedOrNull(func) {
        t.Store(mut *env.vs, out_slot, word.Undefined)
        return word.Undefined
    }
    t.Store(mut *env.vs, out_slot, func)
    if !IsCallable(env, t.Load(&*env.vs, out_slot)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Iterator method is not callable")
    }
    return word.Undefined
}

/// `GetMethod(st[StSrc], "return")`: stores callable or `undefined` into `t[FaTmpA]`, returning `word.Undefined` or sentinel.
GetReturnMethodInto(env: mut runtime.Env, t: &runtime.Temps): word.Value {
    ret_atom := Atom(env, "return") else {
        return word.Exc
    }
    func := runtime.GenericGetNamed(env, StGet(env, t, StSrc), ret_atom)
    if word.IsSentinel(func) {
        return func
    }
    if word.IsUndefinedOrNull(func) {
        t.Store(mut *env.vs, FaTmpA, word.Undefined)
        return word.Undefined
    }
    t.Store(mut *env.vs, FaTmpA, func)
    if !IsCallable(env, t.Load(&*env.vs, FaTmpA)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Iterator return property is not callable")
    }
    return word.Undefined
}

/// Allocates the 2-capture closure cell with `fn_idx`, `sid`, and `kind`, populating `length`, `name`, and `st`.
AllocResumeCell(env: mut runtime.Env, t: &runtime.Temps, sid: u32, fn_idx: u32, kind: i32): word.Value {
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    caps := [word.BoxInt32(kind), word.Undefined]
    f := closure.NewFunction(mut h, sid, &rec, fn_idx, word.Undefined, caps[..]) else {
        return runtime.InternalIn(env)
    }
    size := closure.FunctionCellSize(2, 2)
    words := closure.FunctionInternalWords(2)
    if !h.InitValue(f, size, cell.InlineSlotOffset(words, 0), word.BoxInt32(1)) ||
        !h.InitValue(f, size, cell.InlineSlotOffset(words, 1), word.EncodeStringUnchecked(env.names.empty)) ||
        !closure.InitCapture(mut h, f, size, 1, t.Load(&*env.vs, FaSt)) {
        return runtime.InternalIn(env)
    }
    return word.EncodeObjectUnchecked(f)
}

/// Creates a 2-capture continuation closure invoking `ArrayFromAsync` with `(kind, st)`.
NewResumeClosure(env: mut runtime.Env, t: &runtime.Temps, kind: i32): word.Value {
    fn_idx := Cast[u32](StInt(env, t, StFnIdx))
    key := shape.MakeRootShapeKey(
        cell.InstanceMethodFunction,
        realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto),
        2,
        Trunc[u8](closure.FunctionInternalWords(2)),
        env.realm.Subspace(),
        0,
    )
    root := env.ss.GetOrCreateRootShape(none, key) else {
        return runtime.InternalIn(env)
    }
    with_len := env.ss.AddDataProperty(root, env.names.length, shape.AttrConfigurable) else {
        return runtime.InternalIn(env)
    }
    sid := env.ss.AddDataProperty(with_len, env.names.name, shape.AttrConfigurable) else {
        return runtime.InternalIn(env)
    }
    return AllocResumeCell(env, t, sid, fn_idx, kind)
}

/// Suspends `Array.fromAsync` by awaiting `t[FaResX]` and transitioning to `next_phase`.
AwaitNext(env: mut runtime.Env, t: &runtime.Temps, next_phase: i32): word.Value {
    if !StSet(env, t, StPhase, word.BoxInt32(next_phase)) {
        return word.Exc
    }
    p_ctor := env.realm.GetIntrinsic(realm.IntrinsicId.Promise)
    if !word.IsObject(p_ctor) {
        return runtime.InternalIn(env)
    }
    t.Store(mut *env.vs, FaResCap, p_ctor)
    p := runtime.PromiseResolve(env, t, FaResCap)
    if word.IsSentinel(p) {
        return p
    }
    t.Store(mut *env.vs, FaResCap, p)
    on_ful := NewResumeClosure(env, t, KindFulfill)
    if word.IsSentinel(on_ful) {
        return on_ful
    }
    t.Store(mut *env.vs, FaResCap +% 1, on_ful)
    on_rej := NewResumeClosure(env, t, KindReject)
    if word.IsSentinel(on_rej) {
        return on_rej
    }
    t.Store(mut *env.vs, FaResCap +% 2, on_rej)
    t.Store(mut *env.vs, FaNullCap, word.Undefined)
    t.Store(mut *env.vs, FaNullCap +% 1, word.Undefined)
    t.Store(mut *env.vs, FaNullCap +% 2, word.Undefined)
    res := runtime.PerformPromiseThen(env, t, FaResCap, FaNullCap)
    if word.IsSentinel(res) {
        return res
    }
    return StGet(env, t, StCapProm)
}

/// Closes the active iterator (if any) on abrupt completion `err_val`, then rejects the outer Promise with `err_val`.
CloseAndReject(env: mut runtime.Env, t: &runtime.Temps, err_val: word.Value): word.Value {
    t.Store(mut *env.vs, FaTmpB, err_val)
    mode := StInt(env, t, StMode)
    if mode == ModeArrayLike {
        return RejectOuter(env, t, t.Load(&*env.vs, FaTmpB))
    }
    got_ret := GetReturnMethodInto(env, t)
    if got_ret == word.Term {
        return word.Term
    }
    if got_ret == word.Exc {
        _ = runtime.TakePending(env)
        return RejectOuter(env, t, t.Load(&*env.vs, FaTmpB))
    }
    if !SlotDefined(&*env, t, FaTmpA) {
        return RejectOuter(env, t, t.Load(&*env.vs, FaTmpB))
    }
    inner := runtime.Call0(env, t.Load(&*env.vs, FaTmpA), StGet(env, t, StSrc))
    if inner == word.Term {
        return word.Term
    }
    if inner == word.Exc {
        _ = runtime.TakePending(env)
        return RejectOuter(env, t, t.Load(&*env.vs, FaTmpB))
    }
    if mode == ModeSyncIter {
        return RejectOuter(env, t, t.Load(&*env.vs, FaTmpB))
    }
    // ECMA-262 7.4.11 AsyncIteratorClose: await innerResult, then reject outer promise with original throw value.
    t.Store(mut *env.vs, FaResX, inner)
    if !StSet(env, t, StSavedErr, t.Load(&*env.vs, FaTmpB)) {
        return word.Exc
    }
    out := AwaitNext(env, t, PhaseAsyncClose)
    if out == word.Term {
        return word.Term
    }
    if out == word.Exc {
        _ = runtime.TakePending(env)
        return RejectOuter(env, t, StGet(env, t, StSavedErr))
    }
    return out
}

/// Entry path for `Array.fromAsync(asyncItems [, mapfn [, thisArg]])` (ECMA-262 23.1.2.2 steps 1-4).
FromAsyncStartIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 2. Let promiseCapability be ! NewPromiseCapability(%Promise%).
    p_ctor := env.realm.GetIntrinsic(realm.IntrinsicId.Promise)
    if !word.IsObject(p_ctor) {
        return runtime.InternalIn(env)
    }
    t.Store(mut *env.vs, FaCap, p_ctor)
    made := runtime.NewPromiseCapability(env, t, FaCap, false)
    if word.IsSentinel(made) {
        return made
    }
    fn_idx := CalleeFnIndex(&*env, fp)
    // 3.b-c. Validate mapfn (must be undefined or callable).
    mapfn := runtime.Arg(&*env, fp, 1)
    if !word.IsUndefined(mapfn) && !IsCallable(env, mapfn) {
        err := runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Array.fromAsync requires a callable mapfn")
        return RejectSetup(env, t, err)
    }
    // 3.d. Let usingAsyncIterator be ? GetMethod(asyncItems, %Symbol.asyncIterator%).
    st_async := GetSymMethodInto(env, t, runtime.Arg(&*env, fp, 0), env.names.async_iterator, FaTmpA)
    if word.IsSentinel(st_async) {
        return RejectSetup(env, t, st_async)
    }
    // 3.e. If usingAsyncIterator is undefined, let usingSyncIterator be ? GetMethod(asyncItems, %Symbol.iterator%).
    t.Store(mut *env.vs, FaTmpB, word.Undefined)
    if !SlotDefined(&*env, t, FaTmpA) {
        st_sync := GetSymMethodInto(env, t, runtime.Arg(&*env, fp, 0), env.names.iterator, FaTmpB)
        if word.IsSentinel(st_sync) {
            return RejectSetup(env, t, st_sync)
        }
    }
    // Allocate state Array `st` in `t[FaSt]`.
    if !runtime.NewListIn(env, t, FaSt) {
        return RejectSetup(env, t, word.Exc)
    }
    if !StSet(env, t, StCapProm, t.Load(&*env.vs, FaCap)) ||
        !StSet(env, t, StCapRes, t.Load(&*env.vs, FaCap +% 1)) ||
        !StSet(env, t, StCapRej, t.Load(&*env.vs, FaCap +% 2)) ||
        !StSet(env, t, StMapFn, runtime.Arg(&*env, fp, 1)) ||
        !StSet(env, t, StThisArg, runtime.Arg(&*env, fp, 2)) ||
        !StSet(env, t, StK, Num(0)) ||
        !StSet(env, t, StLen, Num(0)) ||
        !StSet(env, t, StSavedErr, word.Undefined) ||
        !StSet(env, t, StFnIdx, word.BoxInt32(Cast[i32](fn_idx))) {
        return RejectSetup(env, t, word.Exc)
    }
    // 3.f-h. GetIteratorFromMethod for async or sync iterator if present.
    has_async := SlotDefined(&*env, t, FaTmpA)
    has_sync := SlotDefined(&*env, t, FaTmpB)
    if has_async || has_sync {
        method := if has_async { t.Load(&*env.vs, FaTmpA) } else { t.Load(&*env.vs, FaTmpB) }
        iter := runtime.Call0(env, method, runtime.Arg(&*env, fp, 0))
        if word.IsSentinel(iter) {
            return RejectSetup(env, t, iter)
        }
        if !word.IsObject(iter) {
            return RejectSetup(env, t, runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Iterator is not an object"))
        }
        t.Store(mut *env.vs, FaVal, iter)
        next_atom := Atom(env, "next") else {
            return RejectSetup(env, t, word.Exc)
        }
        next_fn := runtime.GenericGetNamed(env, t.Load(&*env.vs, FaVal), next_atom)
        if word.IsSentinel(next_fn) {
            return RejectSetup(env, t, next_fn)
        }
        t.Store(mut *env.vs, FaTmpA, next_fn)
        // 3.j.i-ii. Construct(C) or ArrayCreate(0).
        arr := NewFromThisCtorEmpty(env, fp)
        if word.IsSentinel(arr) {
            return RejectSetup(env, t, arr)
        }
        t.Store(mut *env.vs, FaTmpB, arr)
        mode := if has_async { ModeAsyncIter } else { ModeSyncIter }
        if !StSet(env, t, StMode, word.BoxInt32(mode)) ||
            !StSet(env, t, StArr, t.Load(&*env.vs, FaTmpB)) ||
            !StSet(env, t, StSrc, t.Load(&*env.vs, FaVal)) ||
            !StSet(env, t, StNext, t.Load(&*env.vs, FaTmpA)) {
            return RejectSetup(env, t, word.Exc)
        }
        return FromAsyncDrive(env, t)
    }
    // 3.k. Array-like path: ToObject(asyncItems), LengthOfArrayLike, Construct(C, « len ») or ArrayCreate(len).
    arr_like := runtime.ToObject(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(arr_like) {
        return RejectSetup(env, t, arr_like)
    }
    t.Store(mut *env.vs, FaVal, arr_like)
    len := LengthOf(env, t.Load(&*env.vs, FaVal)) else {
        return RejectSetup(env, t, word.Exc)
    }
    if !StSet(env, t, StLen, Num(len)) {
        return RejectSetup(env, t, word.Exc)
    }
    arr := NewFromThisCtor(env, fp, StU64(env, t, StLen))
    if word.IsSentinel(arr) {
        return RejectSetup(env, t, arr)
    }
    t.Store(mut *env.vs, FaTmpB, arr)
    if !StSet(env, t, StMode, word.BoxInt32(ModeArrayLike)) ||
        !StSet(env, t, StArr, t.Load(&*env.vs, FaTmpB)) ||
        !StSet(env, t, StSrc, t.Load(&*env.vs, FaVal)) ||
        !StSet(env, t, StNext, word.Undefined) {
        return RejectSetup(env, t, word.Exc)
    }
    return FromAsyncDrive(env, t)
}

/// Drives the next step of `Array.fromAsync` from the rooted state Array `t[FaSt]`.
FromAsyncDrive(env: mut runtime.Env, t: &runtime.Temps): word.Value {
    mode := StInt(env, t, StMode)
    k := StU64(env, t, StK)
    if mode == ModeArrayLike {
        len := StU64(env, t, StLen)
        if k >= len {
            r := SetLength(env, StGet(env, t, StArr), len)
            if r == word.Term {
                return word.Term
            }
            if r == word.Exc {
                return RejectOuter(env, t, runtime.TakePending(env))
            }
            return ResolveOuter(env, t, StGet(env, t, StArr))
        }
        v := GetIndex(env, StGet(env, t, StSrc), k)
        if v == word.Term {
            return word.Term
        }
        if v == word.Exc {
            return RejectOuter(env, t, runtime.TakePending(env))
        }
        t.Store(mut *env.vs, FaResX, v)
        out := AwaitNext(env, t, PhaseArrayVal)
        if out == word.Term {
            return word.Term
        }
        if out == word.Exc {
            return RejectOuter(env, t, runtime.TakePending(env))
        }
        return out
    }
    // Iterator path (async or sync-to-async).
    if k >= MaxSafeLength {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Array.fromAsync length exceeds 2^53 - 1")
        return CloseAndReject(env, t, runtime.TakePending(env))
    }
    // Call iterator.next().
    next_res := runtime.Call0(env, StGet(env, t, StNext), StGet(env, t, StSrc))
    if next_res == word.Term {
        return word.Term
    }
    if next_res == word.Exc {
        return RejectOuter(env, t, runtime.TakePending(env))
    }
    if mode == ModeAsyncIter {
        t.Store(mut *env.vs, FaResX, next_res)
        out := AwaitNext(env, t, PhaseIterNext)
        if out == word.Term {
            return word.Term
        }
        if out == word.Exc {
            return RejectOuter(env, t, runtime.TakePending(env))
        }
        return out
    }
    // AsyncFromSyncIterator: check nextResult is Object, read done & value, then Await(value).
    if !word.IsObject(next_res) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Iterator result is not an object")
        return RejectOuter(env, t, runtime.TakePending(env))
    }
    t.Store(mut *env.vs, FaVal, next_res)
    done_atom := Atom(env, "done") else {
        return RejectOuter(env, t, runtime.TakePending(env))
    }
    done_w := runtime.GenericGetNamed(env, t.Load(&*env.vs, FaVal), done_atom)
    if done_w == word.Term {
        return word.Term
    }
    if done_w == word.Exc {
        return RejectOuter(env, t, runtime.TakePending(env))
    }
    is_done := IsTruthy(env, done_w)
    val_atom := Atom(env, "value") else {
        return RejectOuter(env, t, runtime.TakePending(env))
    }
    val_w := runtime.GenericGetNamed(env, t.Load(&*env.vs, FaVal), val_atom)
    if val_w == word.Term {
        return word.Term
    }
    if val_w == word.Exc {
        return RejectOuter(env, t, runtime.TakePending(env))
    }
    t.Store(mut *env.vs, FaResX, val_w)
    phase := if is_done { PhaseSyncDoneVal } else { PhaseSyncVal }
    out := AwaitNext(env, t, phase)
    if out == word.Term {
        return word.Term
    }
    if out == word.Exc {
        err := runtime.TakePending(env)
        if is_done {
            return RejectOuter(env, t, err)
        }
        return CloseAndReject(env, t, err)
    }
    return out
}

/// Applies optional `mapfn` (awaiting its result) or stores `t[FaVal]` into `A[k]` and advances to `k + 1`.
MapOrStore(env: mut runtime.Env, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, FaTmpA, StGet(env, t, StMapFn))
    k := StU64(env, t, StK)
    if SlotDefined(&*env, t, FaTmpA) {
        mapped := runtime.Call(env, t.Load(&*env.vs, FaTmpA), StGet(env, t, StThisArg), [t.Load(&*env.vs, FaVal), Num(k)][..])
        if mapped == word.Term {
            return word.Term
        }
        if mapped == word.Exc {
            return CloseAndReject(env, t, runtime.TakePending(env))
        }
        t.Store(mut *env.vs, FaResX, mapped)
        out := AwaitNext(env, t, PhaseMapVal)
        if out == word.Term {
            return word.Term
        }
        if out == word.Exc {
            return CloseAndReject(env, t, runtime.TakePending(env))
        }
        return out
    }
    return StoreAndAdvance(env, t)
}

/// Performs `CreateDataPropertyOrThrow(A, k, t[FaVal])`, increments `k`, and drives the next step.
StoreAndAdvance(env: mut runtime.Env, t: &runtime.Temps): word.Value {
    k := StU64(env, t, StK)
    r := CreateIndex(env, StGet(env, t, StArr), k, t.Load(&*env.vs, FaVal))
    if r == word.Term {
        return word.Term
    }
    if r == word.Exc {
        return CloseAndReject(env, t, runtime.TakePending(env))
    }
    if !StSet(env, t, StK, Num(k +% 1)) {
        return CloseAndReject(env, t, runtime.TakePending(env))
    }
    return FromAsyncDrive(env, t)
}

/// Loads `st` into `t[FaSt]` from closure cell `c_idx` and returns its `kind` (`KindFulfill` or `KindReject`).
LoadResumeFromCell(env: mut runtime.Env, c_idx: u32, t: &runtime.Temps): i32 {
    var h := runtime.HeapOf(mut *env.s)
    n := closure.CaptureCount(&h, c_idx)
    kind := word.UnboxInt32(closure.LoadCapture(&h, c_idx, n, 0))
    st := closure.LoadCapture(&h, c_idx, n, 1)
    t.Store(mut *env.vs, FaSt, st)
    return kind
}

/// Loads `st` into `t[FaSt]` from the resume closure's captures and returns its `kind` (`KindFulfill` or `KindReject`).
LoadResumeState(env: mut runtime.Env, fp: u64, t: &runtime.Temps): i32 {
    return LoadResumeFromCell(env, word.RefIndex(runtime.CalleeArg(&*env, fp)), t)
}

/// Resumes `Array.fromAsync` after an awaited Promise fulfills or rejects.
FromAsyncResumeIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    kind := LoadResumeState(env, fp, t)
    t.Store(mut *env.vs, FaVal, runtime.Arg(&*env, fp, 0))
    phase := StInt(env, t, StPhase)

    if phase == PhaseAsyncClose {
        // AsyncIteratorClose finished settling: reject outer promise with the saved error.
        _ = RejectOuter(env, t, StGet(env, t, StSavedErr))
        return word.Undefined
    }
    if kind == KindReject {
        if phase == PhaseSyncVal || phase == PhaseMapVal {
            _ = CloseAndReject(env, t, t.Load(&*env.vs, FaVal))
        } else {
            _ = RejectOuter(env, t, t.Load(&*env.vs, FaVal))
        }
        return word.Undefined
    }
    if phase == PhaseSyncDoneVal {
        k := StU64(env, t, StK)
        r := SetLength(env, StGet(env, t, StArr), k)
        if r == word.Term {
            return word.Term
        }
        if r == word.Exc {
            _ = RejectOuter(env, t, runtime.TakePending(env))
            return word.Undefined
        }
        _ = ResolveOuter(env, t, StGet(env, t, StArr))
        return word.Undefined
    }
    if phase == PhaseIterNext {
        if !word.IsObject(t.Load(&*env.vs, FaVal)) {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Iterator result is not an object")
            _ = RejectOuter(env, t, runtime.TakePending(env))
            return word.Undefined
        }
        done_atom := Atom(env, "done") else {
            _ = RejectOuter(env, t, runtime.TakePending(env))
            return word.Undefined
        }
        done_w := runtime.GenericGetNamed(env, t.Load(&*env.vs, FaVal), done_atom)
        if done_w == word.Term {
            return word.Term
        }
        if done_w == word.Exc {
            _ = RejectOuter(env, t, runtime.TakePending(env))
            return word.Undefined
        }
        if IsTruthy(env, done_w) {
            k := StU64(env, t, StK)
            r := SetLength(env, StGet(env, t, StArr), k)
            if r == word.Term {
                return word.Term
            }
            if r == word.Exc {
                _ = RejectOuter(env, t, runtime.TakePending(env))
                return word.Undefined
            }
            _ = ResolveOuter(env, t, StGet(env, t, StArr))
            return word.Undefined
        }
        val_atom := Atom(env, "value") else {
            _ = RejectOuter(env, t, runtime.TakePending(env))
            return word.Undefined
        }
        val_w := runtime.GenericGetNamed(env, t.Load(&*env.vs, FaVal), val_atom)
        if val_w == word.Term {
            return word.Term
        }
        if val_w == word.Exc {
            _ = RejectOuter(env, t, runtime.TakePending(env))
            return word.Undefined
        }
        t.Store(mut *env.vs, FaVal, val_w)
        out := MapOrStore(env, t)
        return if out == word.Term { word.Term } else { word.Undefined }
    }
    if phase == PhaseSyncVal || phase == PhaseArrayVal {
        out := MapOrStore(env, t)
        return if out == word.Term { word.Term } else { word.Undefined }
    }
    // PhaseMapVal: store mapped value and continue.
    out := StoreAndAdvance(env, t)
    return if out == word.Term { word.Term } else { word.Undefined }
}
