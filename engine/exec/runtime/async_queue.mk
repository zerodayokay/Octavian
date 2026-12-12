// Why: A consumer can keep an async generator busy without ever draining
// its pending requests. Advancing the head must release each argument.
// What: A bounded FIFO of (completion kind, argument, intrinsic promise).
// How: A traced capture list holds two tagged cursors and a circular array.
// Growth copies live entries in order before publishing the replacement.

import oct_front.lumen
import oct_heap.barrier
import oct_heap.cage
import oct_heap.cx
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.closure
import oct_object.elements

// AsyncGeneratorPrototype calls NewPromiseCapability(%Promise%) with an
// unexposed executor. The resolver and rejector are always implicit.
const AsyncReqStride: u32 = 3
const AsyncReqOffMode: u32 = 0
const AsyncReqOffVal: u32 = 1
const AsyncReqOffPromise: u32 = 2
const QueueHead: u32 = 0
const QueueCount: u32 = 1
const QueueHeader: u32 = 2
const InitialRequests: u32 = 4
const MaxAsyncRequests: u32 = 1_000_000

// Like a CellReader, valid only until a safepoint.
struct RequestQueue {
    idx: u32
    size: u64
    data: trusted.CellReader
    head: u32
    count: u32
    capacity: u32
}

// A request touches the queue at least twice (append, then pop). Keep
// it in the generator's traced field. The less frequent pending-await
// record belongs to the execution state and dies on completion.
ReadRequests(env: &Env, g: u32): ?RequestQueue {
    return ReadRequestList(env, env.s.bt.CellLoadValue(env.s.c, g, GenCellBytes, OffGenAsyncQueue))
}

ReadRequestList(env: &Env, q: word.Value): ?RequestQueue {
    if !word.IsObject(q) { return none }
    idx := word.RefIndex(q)
    hdr := env.s.bt.ReadCell(env.s.c, idx, closure.CaptureListBytes(QueueHeader)) else { return none }
    n := hdr.U32(closure.OffCaptureListCount)
    if n <= QueueHeader || n > QueueHeader + MaxAsyncRequests * AsyncReqStride { return none }
    capacity := (n - QueueHeader) / AsyncReqStride
    head := Trunc[u32](word.UnboxInt32(GenField(&hdr, QueueHead)))
    count := Trunc[u32](word.UnboxInt32(GenField(&hdr, QueueCount)))
    if count > capacity || head >= capacity { return none }
    size := closure.CaptureListBytes(n)
    data := hdr.Resize(size) else { return none }
    return some(RequestQueue(idx: idx, size: size, data: data, head: head, count: count, capacity: capacity))
}

RequestQueue.Base(&self, i: u32): u32 {
    pos := self.head +% i
    at := if pos >= self.capacity { pos -% self.capacity } else { pos }
    return QueueHeader +% at *% AsyncReqStride
}

// On failure the old queue is intact. Reload it after the only allocation.
GrowRequests(env: mut Env, t: &Temps, slot: u64, current: u32): word.Value {
    if current >= MaxAsyncRequests { return Fault(env, OutOfMemory) }
    doubled := if current == 0 { InitialRequests } else { current *% 2 }
    capacity := if doubled > MaxAsyncRequests { MaxAsyncRequests } else { doubled }
    n := QueueHeader +% capacity *% AsyncReqStride
    // Keep the replacement rooted until the generator owns it.
    next := ReserveTop(env, 1) else { return word.Exc }
    defer Release(env, next)
    var h := HeapOf(mut *env.s)
    idx := closure.EmptyCaptureList(mut h, n) else err {
        return Fault(env, err)
    }
    next.Store(mut *env.vs, 0, word.EncodeObjectUnchecked(idx))
    if current != 0 {
        old := ReadRequests(&*env, TempIndex(&*env, t, slot)) else {
            return InternalIn(env)
        }
        if old.count != current {
            return InternalIn(env)
        }
        var heap := HeapOf(mut *env.s)
        if !CopyRequests(mut heap, word.RefIndex(next.Load(&*env.vs, 0)), closure.CaptureListBytes(n), &old) {
            return InternalIn(env)
        }
    }
    g := TempIndex(&*env, t, slot)
    var out := HeapOf(mut *env.s)
    size := closure.CaptureListBytes(n)
    dest := word.RefIndex(next.Load(&*env.vs, 0))
    if !out.StoreValue(dest, size, closure.CaptureListBytes(QueueHead), word.BoxInt32(0)) ||
        !out.StoreValue(word.RefIndex(next.Load(&*env.vs, 0)), size, closure.CaptureListBytes(QueueCount), word.BoxInt32(Trunc[i32](current))) ||
        !out.StoreValue(g, GenCellBytes, OffGenAsyncQueue, next.Load(&*env.vs, 0)) {
        return InternalIn(env)
    }
    return word.Undefined
}

// Only barriered stores. No allocation or script between reading the old
// slots and publishing the completed replacement.
CopyRequests(h: mut elements.ObjectHeap, idx: u32, size: u64, old: &RequestQueue): bool {
    for i in 0..old.count {
        src := old.Base(i)
        dst := QueueHeader +% i *% AsyncReqStride
        for j in 0..AsyncReqStride {
            if !h.StoreValue(idx, size, closure.CaptureListBytes(dst +% j), GenField(&old.data, src +% j)) { return false }
        }
    }
    return true
}

AsyncGenEnqueue(env: mut Env, t: &Temps, gen_slot: u64, mode: i32, val_slot: u64, cap_base: u64): word.Value {
    var current: u32 = 0
    if q := ReadRequests(&*env, word.RefIndex(t.Load(&*env.vs, gen_slot))) {
        if q.count < q.capacity { return AppendRequest(env, &q, t, mode, val_slot, cap_base) }
        current = q.count
    }
    grown := GrowRequests(env, t, gen_slot, current)
    if word.IsSentinel(grown) { return grown }
    q := ReadRequests(&*env, word.RefIndex(t.Load(&*env.vs, gen_slot))) else { return InternalIn(env) }
    return AppendRequest(env, &q, t, mode, val_slot, cap_base)
}

AsyncRequestMode(callee: &trusted.CellReader): ?i32 {
    method := callee.Resize(closure.CaptureOffset(1)) else { return none }
    kind := method.Value(closure.CaptureOffset(0))
    if !word.IsInt32(kind) { return none }
    return match word.UnboxInt32(kind) {
        KindAsyncGenNext { some(lumen.ResumeNext) }
        KindAsyncGenReturn { some(lumen.ResumeReturn) }
        KindAsyncGenThrow { some(lumen.ResumeThrow) }
        _ { none }
    }
}

// Ray has already flushed the caller's registers. Check the actual
// function and its private operation tag, never the method name. A miss
// must happen before allocation or any change to the request queue.
TryAsyncRequestCall(
    env: mut Env, callee: &trusted.CellReader, fn_index: u32, receiver: word.Value,
    fp: u64, first: u32, argc: u32,
): ?word.Value {
    if !word.IsObject(receiver) || env.host_event_loop.IsSome() ||
        env.realm.SecondaryRealmCount() != 0 || env.pk.Pending() ||
        env.s.agent_cx.js_depth >= env.s.agent_cx.js_depth_limit ||
        stack.LumenFrameBytes(0, 0, u64(argc)) > Room(&*env.s.agent_cx, env.s.agent_cx.vm_sp) {
        return none
    }
    ray := env.ray else { return none }
    if ray.run_env.IsNone() { return none }
    mode := AsyncRequestMode(callee) else { return none }
    internal := PromiseInternalIndex(&*env) else { return none }
    if internal != fn_index { return none }
    argument := if argc == 0 { word.Undefined } else { env.vs.ReadReg(fp, first) }
    return TryRunningRequest(env, receiver, argument, mode)
}

// Validate the receiver and read the queue in a single noncollecting
// operation. No argument value is needed until these checks succeed.
RunningRequestQueue(env: &Env, receiver: word.Value): ?RequestQueue {
    if !PromiseLocationsValid(env) { return none }
    owner := GeneratorCell(env, receiver) else { return none }
    header := owner.Value(OffGenHeader)
    if GenKindOfHeader(header) != GenKindAsyncGen { return none }
    state := GenStateOfHeader(header)
    if state != GenStateExecuting && state != GenStateAwaitingReturn { return none }
    q := ReadRequestList(env, owner.Value(OffGenAsyncQueue)) else { return none }
    if q.count == q.capacity { return none }
    return some(q)
}

// Appending to a running generator cannot resume it. With room in both
// the FIFO and nursery the caller's live frame roots both operands until
// the last store. Nothing after the nursery bump can decline the call.
TryRunningRequest(env: mut Env, receiver: word.Value, argument: word.Value, mode: i32): ?word.Value {
    q := RunningRequestQueue(&*env, receiver) else { return none }
    sid := env.jobs.builtin_shapes.promise
    fresh := TryFreshObject(env.s.c, &*env.s.bt, mut *env.s.nursery, mut *env.s.agent_cx, sid, &PendingBody) else {
        return none
    }
    if word.IsSentinel(fresh) { return some(fresh) }
    if !StoreRequest(env.s.c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx, &q, mode, argument, fresh) {
        return some(InternalIn(env))
    }
    return some(fresh)
}

AppendRequest(env: mut Env, q: &RequestQueue, t: &Temps, mode: i32, val_slot: u64, cap_base: u64): word.Value {
    if !StoreRequest(env.s.c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx, q, mode, t.Load(&*env.vs, val_slot), t.Load(&*env.vs, cap_base)) {
        return InternalIn(env)
    }
    return word.Undefined
}

// These are the only capabilities required by the write barriers.
// Neither queue growth nor collection is possible while q is borrowed.
StoreRequest(
    c: &cage.Cage, bt: mut trusted.BlockTable, bctx: mut barrier.BarrierContext, agent: mut cx.Cx,
    q: &RequestQueue, mode: i32, value: word.Value, promise: word.Value,
): bool {
    base := q.Base(q.count)
    // Publish the length last. Unused value and promise slots hold undefined.
    if (!word.IsUndefined(value) && !barrier.WriteBarrierValue(c, bt, bctx, agent, q.idx, q.size, closure.CaptureListBytes(base +% AsyncReqOffVal), value)) ||
        !barrier.WriteBarrierValue(c, bt, bctx, agent, q.idx, q.size, closure.CaptureListBytes(base +% AsyncReqOffPromise), promise) {
        return false
    }
    // Only immediate numbers occupy the mode and length fields.
    offsets := [closure.CaptureListBytes(base +% AsyncReqOffMode), closure.CaptureListBytes(QueueCount)]
    values := [word.BoxInt32(mode), word.BoxInt32(Trunc[i32](q.count +% 1))]
    return bt.StoreRawFields(c, q.idx, q.size, &offsets, &values)
}

AsyncGenPeekOrPopInto(env: mut Env, gen_idx: u32, pop: bool, dst: &Temps, dst_base: u64): bool {
    q := ReadRequests(&*env, gen_idx) else { return false }
    if q.count == 0 { return false }
    base := q.Base(0)
    for i in 0..AsyncReqStride {
        dst.Store(mut *env.vs, dst_base +% u64(i), GenField(&q.data, base +% i))
    }
    return !pop || RemoveRequest(env, gen_idx, &q)
}

// Settlement owns the promise only. Dropping the argument before
// resolving matters when an inherited then getter runs user code.
PopRequestPromise(env: mut Env, gen_idx: u32, dst: &Temps, slot: u64): bool {
    q := ReadRequests(&*env, gen_idx) else { return false }
    if q.count == 0 { return false }
    dst.Store(mut *env.vs, slot, GenField(&q.data, q.Base(0) +% AsyncReqOffPromise))
    return RemoveRequest(env, gen_idx, &q)
}

RemoveRequest(env: mut Env, gen_idx: u32, q: &RequestQueue): bool {
    // Let a burst's oversized backing store die when the last request
    // leaves. A short queue can be reused even across a full drain.
    if q.count == 1 && q.capacity > InitialRequests {
        var h := HeapOf(mut *env.s)
        return h.StoreValue(gen_idx, GenCellBytes, OffGenAsyncQueue, word.Undefined)
    }
    return ShiftRequest(env.s.c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx, q)
}

ShiftRequest(
    c: &cage.Cage, bt: mut trusted.BlockTable, bctx: mut barrier.BarrierContext, agent: mut cx.Cx,
    q: &RequestQueue,
): bool {
    base := q.Base(0)
    // Discard references with barriers. Clear the immediate mode with the cursors.
    if !word.IsUndefined(GenField(&q.data, base +% AsyncReqOffVal)) &&
        !barrier.WriteBarrierValue(c, bt, bctx, agent, q.idx, q.size, closure.CaptureListBytes(base +% AsyncReqOffVal), word.Undefined) { return false }
    if !barrier.WriteBarrierValue(c, bt, bctx, agent, q.idx, q.size, closure.CaptureListBytes(base +% AsyncReqOffPromise), word.Undefined) { return false }
    next := if q.count == 1 || q.head +% 1 == q.capacity { u32(0) } else { q.head +% 1 }
    offsets := [closure.CaptureListBytes(base +% AsyncReqOffMode), closure.CaptureListBytes(QueueHead), closure.CaptureListBytes(QueueCount)]
    values := [word.Undefined, word.BoxInt32(Trunc[i32](next)), word.BoxInt32(Trunc[i32](q.count -% 1))]
    return bt.StoreRawFields(c, q.idx, q.size, &offsets, &values)
}

enum YieldAdvance {
    ResumeNext
    Done(status: word.Value)
}

// A plain iterator result cannot call script during resolution if its
// prototype still lacks "then". With no listeners or just one awaiting
// continuation, settlement only appends a job. In that case the next
// request cannot change between the pop and resume. All other cases
// reacquire the queue after resolution, including an inherited getter.
TryAdvanceYield(env: mut Env, t: Temps): ?YieldAdvance {
    if !CanQueueAwait(&*env) || !BuiltinShapesValid(&*env) { return none }
    q := ReadRequests(&*env, TempIndex(&*env, &t, 0)) else { return none }
    if q.count == 0 || (q.count == 1 && q.capacity > InitialRequests) { return none }
    sid := env.jobs.builtin_shapes.iter_result
    proof := NoThenForShape(&*env, sid) else { return none }
    p := GenField(&q.data, q.Base(0) +% AsyncReqOffPromise)
    if !word.IsObject(p) { return none }
    idx := word.RefIndex(p)
    promise := env.s.bt.ReadCell(env.s.c, idx, PromiseCellBytes()) else { return none }
    bits := promise.U32(OffPromiseState)
    if (bits & PromiseStateMask) != PromisePending { return none }
    head := promise.U32(OffPromiseHeadRef)
    if head != promise.U32(OffPromiseTailRef) { return none }
    recipient := if head == 0 { none } else { SingleAwait(&*env, head) }
    if head != 0 && recipient.IsNone() { return none }
    v := t.Load(&*env.vs, 1)
    if word.IsSentinel(v) || word.IsInternalSpecial(v) { return none }
    body := [u64(0), v, word.False]
    result := TryFreshObject(env.s.c, &*env.s.bt, mut *env.s.nursery, mut *env.s.agent_cx, sid, &body) else { return none }
    if word.IsSentinel(result) { return some(YieldAdvance.Done(status: result)) }

    // Neither the nursery bump nor these barriers can call or collect.
    // Keep the promise rooted until the next job owns its result.
    env.jobs.builtin_shapes.no_then = proof
    if q.count > 1 {
        next := q.Base(1)
        t.Store(mut *env.vs, 1, GenField(&q.data, next +% AsyncReqOffMode))
        t.Store(mut *env.vs, 2, GenField(&q.data, next +% AsyncReqOffVal))
    }
    t.Store(mut *env.vs, 3, p)
    settled := (bits & PromiseHandledBit) | PromiseFulfilled
    if !ShiftRequest(env.s.c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx, &q) ||
        !StoreSettled(env.s.c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx, idx, settled, result, head != 0) {
        return some(YieldAdvance.Done(status: InternalIn(env)))
    }
    if generator := recipient {
        status := FulfillAwait(env, idx, generator, result)
        if word.IsSentinel(status) { return some(YieldAdvance.Done(status: status)) }
    }
    if q.count == 1 { return some(YieldAdvance.Done(status: word.Undefined)) }
    t.Store(mut *env.vs, 3, word.Undefined)
    return some(YieldAdvance.ResumeNext)
}
