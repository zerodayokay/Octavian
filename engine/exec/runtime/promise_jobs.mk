// Why: Promise reactions and thenable jobs must transition cleanly from waiting lists to
// FIFO microtasks and support debugger inspection during reaction dispatch.
// What: ReactionLink, IsReactionJob, PreparedReactionJob, PrepareReactionJobDebug, and
// CompleteReactionJobDebug.
// How: repurposes reaction record closures from KindReaction to KindReactionJob upon
// settlement with zero allocation and extracts handler calls for debugger stepping.

import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements

// A reaction record (seven captures) is made by PerformPromiseThen and holds both handlers and the capability:
//   0 kind: KindReaction while it waits on a pending promise, KindReactionJob once it is a job;
//   1 link: the next record of the promise's list while waiting; the settled promise once it is a job, whose
//     [[PromiseState]] is the reaction's [[Type]] and whose [[PromiseResult]] is the job's argument;
//   2-4 the capability's [[Promise]], [[Resolve]] and [[Reject]] (all `undefined` for none; [[Resolve]] `undefined`
//     with a promise for a direct capability, promise_capability.mk);
//   5-6 the [[Handler]]s for fulfilment and rejection (`undefined` for empty).
// So a promise's settling turns each record into its own job with no allocation, and a job is one word on the queue
// (JobQueue's list, which H3b's root source visits). A thenable job (four captures): 0 KindThenableJob, 1 the
// promise to resolve, 2 the thenable, 3 its `then`.

/// A reaction record's link capture: the next record while waiting, the settled promise once a job.
export const ReactionLink: u32 = 1
const ReactionCapPromise: u32 = 2
const ReactionCapResolve: u32 = 3
const ReactionCapReject: u32 = 4
const ReactionOnFulfilled: u32 = 5
const ReactionOnRejected: u32 = 6

/// A reaction record's captures.
const ReactionCaptures: u32 = 7

/// A thenable job's captures.
const ThenableCaptures: u32 = 4

/// The byte size of a reaction record: seven captures, no properties.
ReactionBytes(): u64 {
    return closure.FunctionCellSize(ReactionCaptures, 0)
}

/// The byte offset of capture `j` of a promise function or record.
CaptureOff(j: u32): u64 {
    return closure.CaptureOffset(j)
}

// Turns reaction record `r` into the job of settled promise `p` (27.5.2.1 NewPromiseReactionJob): its kind and its
// link, which TakeReaction has read.
ArmReaction(h: mut elements.ObjectHeap, r: u32, p: u32): bool {
    // An await record already knows how to dispatch either outcome.
    if h.LoadValue(r, ReactionBytes(), CaptureOff(0)) != word.BoxInt32(KindAwaitPromise) &&
        !h.StoreValue(r, ReactionBytes(), CaptureOff(0), word.BoxInt32(KindReactionJob)) {
        return false
    }
    return h.StoreValue(r, ReactionBytes(), CaptureOff(ReactionLink), word.EncodeObjectUnchecked(p))
}

// ECMA-262 27.5.1.2 PromiseReaction Records (sec-promisereaction-records); 27.5.5.4.1 steps 3 to 8
/// A reaction record over the capability in temporaries `cap` to `cap + 2` of `t` (all `undefined` for none) and the
/// handlers in `handlers` and `handlers + 1` (each `undefined` when not callable: empty), waiting, or already the job
/// of the settled promise in temporary `settled` (27.5.5.4.1 steps 10-11's NewPromiseReactionJob), read after the
/// allocation. One allocation.
NewReactionRecord(env: mut Env, t: &Temps, cap: u64, handlers: u64, settled: ?u64): word.Value {
    kind := if settled.IsNone() { KindReaction } else { KindReactionJob }
    sid := PromiseRecordShape(env, ReactionCaptures) else err {
        return Fault(env, err)
    }
    idx := PromiseInternalIndex(&*env) else {
        return InternalIn(env)
    }
    rec := env.ss.GetShape(sid)
    // No safepoint between reading the roots and initializing this cell.
    // Avoid initializing the captures to undefined only to rewrite them.
    var h := HeapOf(mut *env.s)
    link := if sp := settled { t.Load(&*env.vs, sp) } else { word.Undefined }
    captures: [ReactionCaptures]word.Value = [
        word.BoxInt32(kind), link, t.Load(&*env.vs, cap), t.Load(&*env.vs, cap +% 1),
        t.Load(&*env.vs, cap +% 2), t.Load(&*env.vs, handlers), t.Load(&*env.vs, handlers +% 1),
    ]
    r := closure.NewFunction(mut h, sid, &rec, idx, word.Undefined, &captures) else err {
        return Fault(env, err)
    }
    return word.EncodeObjectUnchecked(r)
}

// ECMA-262 27.5.2.2 NewPromiseResolveThenableJob ( promiseToResolve, thenable, then ) (sec-newpromiseresolvethenablejob)
/// The job that calls `then` on `thenable` with resolving functions of the promise, from temporaries 0 (the promise),
/// 1 (the thenable) and 2 (`then`) of `t`. One allocation; the resolving functions are made when it runs.
/// OCT: the job's realm (step 2, GetFunctionRealm(then)) is the current realm until functions name their realm
/// (CT12.1), so the record carries none.
NewThenableJob(env: mut Env, t: &Temps): word.Value {
    r := NewPromiseRecord(env, KindThenableJob, ThenableCaptures) else err {
        return Fault(env, err)
    }
    ri := word.RefIndex(r)
    var h := HeapOf(mut *env.s)
    size := closure.FunctionCellSize(ThenableCaptures, 0)
    for j in 0..3 {
        if !closure.InitCapture(mut h, ri, size, 1 +% Trunc[u32](j), t.Load(&*env.vs, Cast[u64](j))) {
            return InternalIn(env)
        }
    }
    return word.EncodeObjectUnchecked(ri)
}

// ECMA-262 27.5.2.1 NewPromiseReactionJob ( reaction, argument ) (sec-newpromisereactionjob), step 1's Job Abstract
// Closure
/// Runs the reaction job that called PromiseInternalNative with frame `fp` (the record is its callee): calls the
/// handler of the settled promise's state with its result, then resolves or rejects the derived capability with what
/// the handler returned or threw. Undefined, or EXC or TERM with an error pending (the drain stops).
RunReactionJob(env: mut Env, fp: u64): word.Value {
    return React(env, ReactionRoot(index: -1, fp: fp))
}

// Index rather than an interior pointer: the callback may grow the queue
// or collect. RetireJob cannot compact an active outer turn.
struct ReactionRoot {
    index: int
    fp: u64
}

ReactionRoot.Load(&self, env: &Env): word.Value {
    if self.index >= 0 { return env.jobs.jobs.Items()[self.index] }
    return CalleeArg(env, self.fp)
}

DispatchReaction(env: mut Env, index: int): word.Value {
    job := env.jobs.jobs.Items()[index]
    kind := QueuedReactionKind(&*env, job)
    if kind == KindReactionJob {
        return React(env, ReactionRoot(index: index, fp: 0))
    }
    if kind == KindAwaitPromise || kind == KindAwaitValue {
        if word.IsSentinel(StackIn(env)) { return word.Exc }
        return RunAwaitJob(env, env.jobs.jobs.Items()[index], kind == KindAwaitValue)
    }
    return InternalIn(env)
}

QueuedReactionKind(env: &Env, job: word.Value): i32 {
    w := env.s.bt.CellLoadValue(env.s.c, word.RefIndex(job), ReactionBytes(), CaptureOff(0))
    return if word.IsInt32(w) { word.UnboxInt32(w) } else { -1 }
}

ReactionField(record: &trusted.CellReader, slot: u32): word.Value {
    return record.Value(CaptureOff(slot))
}

struct Settlement {
    rejected: bool
    value: word.Value
}

SettledResult(env: &Env, link: word.Value): ?Settlement {
    if !word.IsObject(link) { return none }
    p := env.s.bt.ReadCell(env.s.c, word.RefIndex(link), PromiseCellBytes()) else { return none }
    state := p.U32(OffPromiseState) & PromiseStateMask
    if state != PromiseFulfilled && state != PromiseRejected { return none }
    return some(Settlement(rejected: state == PromiseRejected, value: p.Value(OffPromiseResult)))
}

// Both the debugger's native entry and the regular queue keep the complete
// record rooted. Read the capability afresh once the callback has run.
React(env: mut Env, root: ReactionRoot): word.Value {
    record := env.s.bt.ReadCell(env.s.c, word.RefIndex(root.Load(&*env)), ReactionBytes()) else {
        return InternalIn(env)
    }
    p := SettledResult(&*env, ReactionField(&record, ReactionLink)) else {
        return InternalIn(env)
    }
    handler := ReactionField(&record, if p.rejected { ReactionOnRejected } else { ReactionOnFulfilled })
    var result := p.value
    var abrupt := p.rejected
    if handler != word.Undefined {
        v := CallFunction(env, handler, word.Undefined, &[result])
        if v == word.Term { return v }
        abrupt = v == word.Exc
        result = if abrupt { TakePending(env) } else { v }
    }
    fresh := env.s.bt.ReadCell(env.s.c, word.RefIndex(root.Load(&*env)), ReactionBytes()) else {
        return InternalIn(env)
    }
    promise := ReactionField(&fresh, ReactionCapPromise)
    if promise == word.Undefined {
        if abrupt {
            env.s.agent_cx.pending = result
            return word.Exc
        }
        return word.Undefined
    }
    f := ReactionField(&fresh, if abrupt { ReactionCapReject } else { ReactionCapResolve })
    return SettleCapability(env, promise, f, abrupt, result)
}

JobCaptureOf(env: mut Env, job: word.Value, j: u32): word.Value {
    ji := word.RefIndex(job)
    var h := HeapOf(mut *env.s)
    return closure.LoadCapture(&h, ji, closure.CaptureCount(&h, ji), j)
}

/// Returns true iff `job` is a `KindReactionJob` promise reaction record (`ECMA-262 27.5.2.1`).
export IsReactionJob(env: mut Env, job: word.Value): bool {
    if !word.IsObject(job) {
        return false
    }
    t := ReserveTopWith(env, &[job]) else {
        return false
    }
    defer Release(env, t)
    idx := PromiseInternalIndex(&*env) else {
        return false
    }
    var h := HeapOf(mut *env.s)
    ji := word.RefIndex(t.Load(&*env.vs, 0))
    ity := env.ss.Table().Ref(h.ShapeId(ji)).Header().instance_type
    if !cell.IsFunctionType(ity) {
        return false
    }
    if closure.FunctionIndex(&h, ji) != idx || closure.CaptureCount(&h, ji) != ReactionCaptures {
        return false
    }
    kind := closure.LoadCapture(&h, ji, ReactionCaptures, 0)
    return word.IsInt32(kind) && word.UnboxInt32(kind) == KindReactionJob
}

/// Result of preparing a `KindReactionJob` for debugger execution.
export struct PreparedReactionJob {
    /// Non-zero frame pointer when a `Kind.Ray` handler frame was pushed; `0` when handler was empty.
    export fp: u64
    /// True iff a `Kind.Ray` handler frame was pushed and awaits `RunInWithDebug`.
    export has_handler: bool
    /// True when handler was empty and the settled promise was rejected.
    export empty_abrupt: bool
}

/// Inspects the `KindReactionJob` rooted at `t[job_slot]` and pushes its `Kind.Ray` handler frame (if any).
/// Returns `none` if the handler is non-Ray (caller should run via `CallFunction` fallback).
/// On empty handler, stores the settled result into `t[val_slot]` with `has_handler: false`.
export PrepareReactionJobDebug(env: mut Env, t: &Temps, job_slot: u64, val_slot: u64): ?PreparedReactionJob {
    job := t.Load(&*env.vs, job_slot)
    if !IsReactionJob(env, job) {
        return none
    }
    p0 := word.RefIndex(JobCaptureOf(env, t.Load(&*env.vs, job_slot), ReactionLink))
    fulfilled := PromiseStateOf(env, p0) == PromiseFulfilled
    p1 := word.RefIndex(JobCaptureOf(env, t.Load(&*env.vs, job_slot), ReactionLink))
    arg := PromiseResultOf(env, p1)
    t.Store(mut *env.vs, val_slot, arg)
    handler := JobCaptureOf(env, t.Load(&*env.vs, job_slot), if fulfilled { ReactionOnFulfilled } else { ReactionOnRejected })
    if handler == word.Undefined {
        return some(PreparedReactionJob(fp: 0, has_handler: false, empty_abrupt: !fulfilled))
    }
    fp := TryPushRayCall(env, handler, word.Undefined, &[t.Load(&*env.vs, val_slot)]) else {
        return none
    }
    return some(PreparedReactionJob(fp: fp, has_handler: true, empty_abrupt: false))
}

/// Settles the capability of the `KindReactionJob` rooted at `t[job_slot]` using completion `(abrupt, t[val_slot])`.
export CompleteReactionJobDebug(env: mut Env, t: &Temps, job_slot: u64, val_slot: u64, abrupt: bool): word.Value {
    cap_p0 := JobCaptureOf(env, t.Load(&*env.vs, job_slot), ReactionCapPromise)
    if cap_p0 == word.Undefined {
        if abrupt {
            env.s.agent_cx.pending = t.Load(&*env.vs, val_slot)
            return word.Exc
        }
        return word.Undefined
    }
    t2 := ReserveTopWith(env, &[cap_p0]) else {
        return InternalIn(env)
    }
    defer Release(env, t2)
    cap_fn := JobCaptureOf(env, t.Load(&*env.vs, job_slot), if abrupt { ReactionCapReject } else { ReactionCapResolve })
    return SettleCapability(env, t2.Load(&*env.vs, 0), cap_fn, abrupt, t.Load(&*env.vs, val_slot))
}

/// Resolves (`reject` false) or rejects a capability with `v`: through `fn`, its [[Resolve]] or [[Reject]], or for a
/// direct capability (`fn` undefined) on its promise `promise` itself, which only this call settles. Undefined, or
/// EXC or TERM with an error pending.
SettleCapability(env: mut Env, promise: word.Value, f: word.Value, reject: bool, v: word.Value): word.Value {
    if f != word.Undefined {
        res := CallFunction(env, f, word.Undefined, &[v])
        return if word.IsSentinel(res) { res } else { word.Undefined }
    }
    p := word.RefIndex(promise)
    return if reject { RejectPromise(env, p, v) } else { ResolvePromise(env, p, v) }
}

// ECMA-262 27.5.2.2 NewPromiseResolveThenableJob, step 1's Job Abstract Closure
/// Runs the thenable job that called PromiseInternalNative with frame `fp`: calls the thenable's `then` with new
/// resolving functions of the promise, and rejects through them when `then` throws. Undefined, or EXC or TERM.
RunThenableJob(env: mut Env, fp: u64): word.Value {
    // Temporaries: 0 the promise to resolve, then 1 and 2 the resolving functions.
    t := Reserve(env, fp, 0, 3) else {
        return word.Exc
    }
    defer Release(env, t)
    t.Store(mut *env.vs, 0, PromiseSlot(env, fp, 1))
    // a. Let resolvingFunctions be CreateResolvingFunctions(promiseToResolve).
    made := CreateResolvingFunctions(env, &t, 0, 1)
    if word.IsSentinel(made) {
        return made
    }
    // b. Let thenCallResult be Completion(HostCallJobCallback(then, thenable, « resolve, reject »)).
    res := CallFunction(env, PromiseSlot(env, fp, 3), PromiseSlot(env, fp, 2), &[t.Load(&*env.vs, 1), t.Load(&*env.vs, 2)])
    if res != word.Exc {
        // d. Return ? thenCallResult.
        return res
    }
    // c. If thenCallResult is an abrupt completion, return ? Call(resolvingFunctions.[[Reject]], undefined,
    // « thenCallResult.[[Value]] »).
    return CallFunction(env, t.Load(&*env.vs, 2), word.Undefined, &[TakePending(env)])
}
