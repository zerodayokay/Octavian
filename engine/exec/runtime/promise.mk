// Why: ECMAScript Promises require compact cell storage, O(1) reaction appending, state
// transitions, and rejection-tracking notifications without leaking unrooted values.
// What: PromisePending, PromiseFulfilled, PromiseRejected, NewPromiseFrom, IsPromise,
// PromiseStateOf, PromiseIsHandled, PromiseResultOf, and TakePending.
// How: stores state/handled flags in raw word 0 and links pending reactions through
// words 1-2, rooting values in Temps across user script and host hook calls.

import oct_heap.barrier
import oct_heap.cage
import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.realm
import oct_object.shape
import oct_platform.vm

// Promise objects and their settling (13 15; ECMA-262 27.5.1, 27.5.6). A promise is a cell of instance type Promise
// (O10 43; cell.mk's row: one raw word, one value word, one ref32 pair, no inline slots):
// - word 0 (raw): [[PromiseState]] in bits 0-1 (PromisePending, PromiseFulfilled, PromiseRejected) and
//   [[PromiseIsHandled]] in bit 2;
// - word 1 (value): [[PromiseResult]] once settled, `undefined` while pending (always a legal JS Value, HV1 V7);
// - word 2 (ref32 pair): low 32 bits = head reaction `CaptureList` index (`0` when empty; drained by
//   `TriggerPromiseReactions` on settle), high 32 bits = tail reaction `CaptureList` index while pending (`0` after settle).
// The specification's [[PromiseFulfillReactions]] and [[PromiseRejectReactions]] always grow together (one entry each
// per PerformPromiseThen), so one list of records that each hold both handlers keeps their order, and the job picks
// the handler of the promise's state (promise_jobs.mk). Promises are made only by NewPromiseCell, so every promise
// cell has PromiseCellBytes' size whatever its shape, and reading a promise's fields loads no shape.
// Words needed after a call that may run script live in temporaries, including across host hooks.

/// [[PromiseState]] (27.5.6, Table 92).
export const PromisePending: u32 = 0
/// [[PromiseState]] fulfilled.
export const PromiseFulfilled: u32 = 1
/// [[PromiseState]] rejected.
export const PromiseRejected: u32 = 2

const PromiseStateMask: u32 = 3
const PromiseHandledBit: u32 = 4

const OffPromiseState: u64 = cage.ObjectHeaderBytes
const OffPromiseResult: u64 = cage.ObjectHeaderBytes +% 8
const OffPromiseHeadRef: u64 = cage.ObjectHeaderBytes +% 16
const OffPromiseTailRef: u64 = cage.ObjectHeaderBytes +% 20

/// A promise cell's internal words (cell.mk's Promise row).
const PromiseWords: u32 = 3
const PendingBody: [4]u64 = [0, u64(PromisePending), word.Undefined, 0]

/// The byte size of every promise cell: three internal words, no inline slots (an expando goes to the overflow store).
PromiseCellBytes(): u64 {
    return cell.ObjectCellSize(PromiseWords, 0)
}

// ECMA-262 27.5.3.1 Promise ( executor ) (sec-promise-executor), steps 3 to 7: the object side
/// A new pending promise of the current realm, its prototype %Promise.prototype% (the realm subspace's interned root,
/// S9): [[PromiseState]] pending, no reactions, [[PromiseIsHandled]] false. One allocation.
NewPromiseCell(env: mut Env, proto: word.Value): vm.Error!u32 {
    var key := PromiseProtoKey(&*env) else {
        fail vm.RangeError
    }
    var owner: u32 = 0
    if word.IsObject(proto) && proto != PromiseProtoObject(&*env) {
        idx := word.RefIndex(proto)
        info := try PrototypeKey(mut HeapOf(mut *env.s), env.ss, idx)
        key = info.key
        if info.private {
            owner = env.realm.AgentId()
        }
    }
    // 3. OrdinaryCreateFromConstructor(NewTarget, "%Promise.prototype%", the five slots): the realm's root shape.
    return try NewPromiseWithPrototype(env, key, owner)
}

// The promise layout is independent of its root shape's prototype.
NewPromiseWithPrototype(env: mut Env, key: u64, owner: u32): vm.Error!u32 {
    cache := owner == 0 && key == realm.EncodeIntrinsicProto(realm.IntrinsicId.PromiseProto) &&
        env.jobs.builtin_shapes.Prepare(env.realm.Id(), env.realm.Subspace(), env.cycle.PublicShapeEpoch())
    var sid := if cache { env.jobs.builtin_shapes.promise } else { u32(0) }
    if sid == 0 {
        sid = try env.ss.GetOrCreateRootShape(env.agent, shape.MakeRootShapeKey(cell.InstancePromise, key, 0, Trunc[u8](PromiseWords), env.realm.Subspace(), owner))
        if cache {
            guards := PromiseLocationsFor(&*env)
            env.jobs.builtin_shapes.promise = sid
            env.jobs.builtin_shapes.promise_locations = guards
        }
    }
    // The fixed layout has no inline properties. Initialize word 1,
    // the pending state, undefined result and empty list in a single
    // checked span. None of these fields points into the heap yet.
    size := PromiseCellBytes()
    var h := HeapOf(mut *env.s)
    idx := try h.Alloc(size, sid, elements.KindPackedInt32)
    if !h.Blocks().CellInitWords(h.Cage(), idx, size, cage.CellHeaderBytes, &PendingBody) {
        fail vm.RangeError
    }
    return idx
}

/// NewPromiseCell as a value word, or EXC with an internal error pending (G1).
NewPromiseValue(env: mut Env, proto: word.Value): word.Value {
    p := NewPromiseCell(env, proto) else err {
        return Fault(env, err)
    }
    return word.EncodeObjectUnchecked(p)
}

// ECMA-262 27.5.3.1 Promise (sec-promise-executor)
// Step 3.
/// OrdinaryCreateFromConstructor(NewTarget, "%Promise.prototype%", ...) with NewTarget in temporary `at` of `t`: a new
/// pending promise whose prototype is NewTarget's `prototype` when that is an object, else the realm's
/// %Promise.prototype%. The promise, or EXC or TERM (the getter's).
export NewPromiseFrom(env: mut Env, t: &Temps, at: u64): word.Value {
    // 10.1.14 GetPrototypeFromConstructor 3. Let proto be ? Get(constructor, "prototype").
    proto := ConstructorPrototype(env, t.Load(&*env.vs, at), realm.IntrinsicId.PromiseProto)
    if word.IsSentinel(proto) {
        return proto
    }
    // 4. If proto is not an Object, the realm's %Promise.prototype% (the root shape's) stays.
    return NewPromiseValue(env, proto)
}

// ECMA-262 27.5.1.6 IsPromise (sec-ispromise)
/// True when `x` is an object with a [[PromiseState]] slot: a Promise cell (one shape read).
export IsPromise(env: mut Env, x: word.Value): bool {
    // 1. If x is not an Object, return false.
    if !word.IsObject(x) {
        return false
    }
    // 2. If x does not have a [[PromiseState]] internal slot, return false. 3. Return true.
    xi := word.RefIndex(x)
    var h := HeapOf(mut *env.s)
    return env.ss.Table().Ref(h.ShapeId(xi)).Header().instance_type == cell.InstancePromise
}

// Word `off` of promise `p`.
PromiseWord(env: &Env, p: u32, off: u64): word.Value {
    return env.s.bt.CellLoadValue(env.s.c, p, PromiseCellBytes(), off)
}

// Promise `p`'s raw word 0, read as its low 32 bits (a raw field, so LoadU32, as closure.FunctionIndex reads one).
StateBits(env: mut Env, p: u32): u32 {
    var h := HeapOf(mut *env.s)
    return h.LoadU32(p, PromiseCellBytes(), OffPromiseState)
}

/// Promise `p`'s [[PromiseState]].
export PromiseStateOf(env: mut Env, p: u32): u32 {
    return StateBits(env, p) & PromiseStateMask
}

/// Promise `p`'s [[PromiseIsHandled]].
export PromiseIsHandled(env: mut Env, p: u32): bool {
    return (StateBits(env, p) & PromiseHandledBit) != 0
}

/// Promise `p`'s [[PromiseResult]] (`undefined` while pending).
export PromiseResultOf(env: mut Env, p: u32): word.Value {
    if PromiseStateOf(env, p) == PromisePending {
        return word.Undefined
    }
    return PromiseWord(&*env, p, OffPromiseResult)
}

// Sets [[PromiseIsHandled]] of `p` to true.
MarkHandled(env: mut Env, p: u32): bool {
    var h := HeapOf(mut *env.s)
    return h.StoreRaw32(p, PromiseCellBytes(), OffPromiseState, h.LoadU32(p, PromiseCellBytes(), OffPromiseState) | PromiseHandledBit)
}

// Appends reaction record `r` to pending promise `p`'s list (27.5.5.4.1 step 9): the previous last record's link, or
// the promise's first word, names it.
AppendReaction(env: mut Env, p: u32, r: word.Value): bool {
    ri := word.RefIndex(r)
    return AppendReactionIn(mut HeapOf(mut *env.s), p, ri)
}

// AppendReaction over the heap view `h`, for record `ri`.
AppendReactionIn(h: mut elements.ObjectHeap, p: u32, ri: u32): bool {
    size := PromiseCellBytes()
    tail := h.LoadU32(p, size, OffPromiseTailRef)
    linked := if tail == 0 {
        h.StoreRef32(p, size, OffPromiseHeadRef, ri)
    } else {
        h.StoreValue(tail, ReactionBytes(), CaptureOff(ReactionLink), word.EncodeObjectUnchecked(ri))
    }
    return linked && h.StoreRef32(p, size, OffPromiseTailRef, ri)
}

/// The cage index of the object in temporary `i` of `t`, read again at each use so that no index is held across a
/// collection point.
TempIndex(env: &Env, t: &Temps, i: u64): u32 {
    return word.RefIndex(t.Load(&*env.vs, i))
}

// Settles pending promise `p` with `state` and `result` (27.5.1.4 and 27.5.1.7, steps 2 to 6): head reactions stay
// in OffPromiseHeadRef for TriggerPromiseReactions to drain, OffPromiseTailRef clears to 0, and OffPromiseResult
// takes the settled JS result.
Settle(env: mut Env, p: u32, state: u32, result: word.Value): bool {
    return SettleIn(mut HeapOf(mut *env.s), p, state, result)
}

// Settle over the heap view `h`.
SettleIn(h: mut elements.ObjectHeap, p: u32, state: u32, result: word.Value): bool {
    size := PromiseCellBytes()
    if !h.StoreRef32(p, size, OffPromiseTailRef, 0) || !h.StoreValue(p, size, OffPromiseResult, result) {
        return false
    }
    handled := h.LoadU32(p, size, OffPromiseState) & PromiseHandledBit
    return h.StoreRaw32(p, size, OffPromiseState, handled | state)
}

// ECMA-262 27.5.1.4 FulfillPromise ( promise, value ) (sec-fulfillpromise)
/// Fulfills pending promise `p` with `value`, then enqueues a job for each of its reactions in order. Undefined, or
/// EXC with an error pending.
FulfillPromise(env: mut Env, p: u32, value: word.Value): word.Value {
    // 1. Assert: promise.[[PromiseState]] is pending (every caller holds a promise that is).
    // 2. Let reactions be promise.[[PromiseFulfillReactions]]. 3. Set promise.[[PromiseResult]] to value. 4-5. Set
    // both reaction lists to undefined. 6. Set promise.[[PromiseState]] to fulfilled.
    // 7. Perform TriggerPromiseReactions(reactions, value).
    return SettlePromise(env, p, PromiseFulfilled, value)
}

// ECMA-262 27.5.1.7 RejectPromise ( promise, reason ) (sec-rejectpromise)
/// Rejects pending promise `p` with `reason`, tells the host when no handler is attached, then enqueues a job for
/// each of its reactions in order. Undefined, or EXC with an error pending.
RejectPromise(env: mut Env, p: u32, reason: word.Value): word.Value {
    // 1. Assert: promise.[[PromiseState]] is pending. 2. Let reactions be promise.[[PromiseRejectReactions]].
    // 3. Set promise.[[PromiseResult]] to reason. 4-5. Both lists undefined. 6. State rejected.
    // 7. If promise.[[PromiseIsHandled]] is false, perform HostPromiseRejectionTracker(promise, "reject").
    // 8. Perform TriggerPromiseReactions(reactions, reason).
    return SettlePromise(env, p, PromiseRejected, reason)
}

StorePromiseResult(env: mut Env, p: u32, result: word.Value): bool {
    return barrier.WriteBarrierValue(env.s.c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx, p, PromiseCellBytes(), OffPromiseResult, result)
}

SettlePromise(env: mut Env, p: u32, state: u32, result: word.Value): word.Value {
    // A pending promise without a reaction has a zero tail and an
    // undefined result. Only write fields that change, preserving the
    // handled bit and the ordinary barrier on every result reference.
    size := PromiseCellBytes()
    promise := env.s.bt.ReadCell(env.s.c, p, size) else {
        return InternalIn(env)
    }
    head := promise.U32(OffPromiseHeadRef)
    if head == 0 {
        bits := (promise.U32(OffPromiseState) & PromiseHandledBit) | state
        if result != word.Undefined && !StorePromiseResult(env, p, result) {
            return InternalIn(env)
        }
        if !env.s.bt.CellStoreRef32(env.s.c, p, size, OffPromiseState, bits) {
            return InternalIn(env)
        }
        TrackSettled(env, p, state)
        return word.Undefined
    }
    if state == PromiseFulfilled && head == promise.U32(OffPromiseTailRef) && SingleAwait(&*env, head) {
        return FulfillAwait(env, p, head, result)
    }
    pw := word.EncodeObjectUnchecked(p)
    t := ReserveTopWith(env, &[pw, result]) else {
        return word.Exc
    }
    defer Release(env, t)
    return SettlePromiseIn(env, &t, state)
}

SettlePromiseIn(env: mut Env, t: &Temps, state: u32): word.Value {
    if !Settle(env, TempIndex(&*env, t, 0), state, t.Load(&*env.vs, 1)) {
        return InternalIn(env)
    }
    TrackSettled(env, TempIndex(&*env, t, 0), state)
    return TriggerPromiseReactions(env, t)
}

TrackSettled(env: mut Env, p: u32, state: u32) {
    if state == PromiseRejected && !PromiseIsHandled(env, p) {
        TrackRejection(env, word.EncodeObjectUnchecked(p), RejectionOp.Reject)
    }
}

// ECMA-262 27.5.1.8 TriggerPromiseReactions ( reactions, argument ) (sec-triggerpromisereactions)
/// Enqueues a job for each reaction record settled promise `p` holds in word 2, in the order they were added. Each
/// record becomes its own job (TakeReaction), so this allocates nothing. Undefined, or EXC with an error pending.
TriggerPromiseReactions(env: mut Env, t: &Temps): word.Value {
    // 1. For each element reaction of reactions, do
    for {
        // a. Let job be NewPromiseReactionJob(reaction, argument): the record itself, naming `p`, whose state and
        // result are the job's type and argument.
        job := TakeReaction(env, TempIndex(&*env, t, 0)) else err {
            return Fault(env, err)
        }
        if job == word.Undefined {
            // 2. Return unused.
            return word.Undefined
        }
        // b. Perform HostEnqueuePromiseJob(job.[[Job]], job.[[Realm]]).
        done := QueueMicrotask(env, job, true)
        if word.IsSentinel(done) {
            return done
        }
    }
}

// The next reaction record still to trigger of settled promise `p`, unlinked from OffPromiseHeadRef and turned into
// its job (ArmReaction), or undefined when none is left.
TakeReaction(env: mut Env, p: u32): vm.Error!word.Value {
    var h := HeapOf(mut *env.s)
    ri := h.LoadU32(p, PromiseCellBytes(), OffPromiseHeadRef)
    if ri == 0 {
        return word.Undefined
    }
    next := h.LoadValue(ri, ReactionBytes(), CaptureOff(ReactionLink))
    next_ref := if word.IsObject(next) { word.RefIndex(next) } else { u32(0) }
    if !h.StoreRef32(p, PromiseCellBytes(), OffPromiseHeadRef, next_ref) || !ArmReaction(mut h, ri, p) {
        fail vm.RangeError
    }
    return word.EncodeObjectUnchecked(ri)
}

// ECMA-262 27.5.1.3.2 Promise Resolve Functions (sec-promise-resolve-functions), steps 7 to 16
/// Resolves pending promise `p` with `resolution`: rejects it with a TypeError for itself, fulfills it with a value
/// that is no thenable, or enqueues the job that adopts a thenable's state. The resolve function's steps 1 to 6 (the
/// "already resolved" guard) are its caller's. Undefined, or EXC or TERM with an error pending.
ResolvePromise(env: mut Env, p: u32, resolution: word.Value): word.Value {
    // 7. If SameValue(resolution, promise) is true, then a. Let selfResolutionError be a newly created TypeError
    // object. b. Perform RejectPromise(promise, selfResolutionError). c. Return undefined.
    if resolution == word.EncodeObjectUnchecked(p) {
        return RejectSelf(env, p)
    }
    // 8. If resolution is not an Object, then a. Perform FulfillPromise(promise, resolution). b. Return undefined.
    if !word.IsObject(resolution) { return FulfillPromise(env, p, resolution) }
    if proof := NoThenForObject(&*env, resolution) {
        env.jobs.builtin_shapes.no_then = proof
        return FulfillPromise(env, p, resolution)
    }
    // Steps 9 to 16 run script (Get may call a getter): the promise, the resolution and `then` go in temporaries.
    pw := word.EncodeObjectUnchecked(p)
    t := ReserveTopWith(env, &[pw, resolution, word.Undefined]) else {
        return word.Exc
    }
    defer Release(env, t)
    return ResolveThenable(env, &t)
}

// ResolvePromise's steps 9 to 16 with the promise in temporary 0 of `t`, the resolution (an object) in 1, and room for
// `then` in 2: NewThenableJob's layout.
ResolveThenable(env: mut Env, t: &Temps): word.Value {
    then_atom := env.names.promise_then
    // 9. Let then be Completion(Get(resolution, "then")).
    then := GenericGetNamed(env, t.Load(&*env.vs, 1), then_atom)
    if then == word.Term {
        return then
    }
    if then == word.Exc {
        // 10. If then is an abrupt completion, then a. Perform RejectPromise(promise, then.[[Value]]). b. Return
        // undefined.
        return RejectPromise(env, word.RefIndex(t.Load(&*env.vs, 0)), TakePending(env))
    }
    // 11. Let thenAction be then.[[Value]].
    t.Store(mut *env.vs, 2, then)
    if !IsCallable(env, t.Load(&*env.vs, 2)) {
        // 12. If IsCallable(thenAction) is false, then a. Perform FulfillPromise(promise, resolution). b. Return
        // undefined.
        return FulfillPromise(env, word.RefIndex(t.Load(&*env.vs, 0)), t.Load(&*env.vs, 1))
    }
    // 13. Let thenJobCallback be HostMakeJobCallback(thenAction): the function itself (06 6.1: [[HostDefined]]
    // empty). 14. Let job be NewPromiseResolveThenableJob(promise, resolution, thenJobCallback).
    job := NewThenableJob(env, t)
    if word.IsSentinel(job) {
        return job
    }
    // 15. Perform HostEnqueuePromiseJob(job.[[Job]], job.[[Realm]]).
    done := EnqueuePromiseJob(env, job)
    if word.IsSentinel(done) {
        return done
    }
    // 16. Return undefined.
    return word.Undefined
}

/// Takes the pending exception: its value, `cx.pending` cleared (a Completion's [[Value]] for a throw).
export TakePending(env: mut Env): word.Value {
    v := env.s.agent_cx.pending
    env.s.agent_cx.pending = word.Undefined
    return v
}

// Steps 7.a-b: rejects pending promise `p` with a new TypeError; the promise waits in a temporary while the error is
// made (an allocation), and its index is read again after.
RejectSelf(env: mut Env, p: u32): word.Value {
    pw := word.EncodeObjectUnchecked(p)
    t := ReserveTopWith(env, &[pw]) else {
        return word.Exc
    }
    defer Release(env, t)
    _ = ThrowIn(env, ErrorKind.TypeError, "Chaining cycle detected for promise")
    return RejectPromise(env, TempIndex(&*env, &t, 0), TakePending(env))
}
