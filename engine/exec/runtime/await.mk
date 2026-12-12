// Why: An invocation has at most one active await. Its two callbacks
// share the same target and differ only in how they resume the frame.
// What: Reuse one internal reaction record for the life of that invocation.
// How: Keep the job in a traced field, use the normal pending list and
// microtask queue, and consume the link before entering the continuation.

import oct_front.spectrum.ops
import oct_heap.cage
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.prop
import oct_object.realm

const AwaitGenerator: u32 = 2

// The absence of "then" must cover the entire prototype chain. Only
// ordinary records with null or the realm's original Object prototype
// qualify. All other objects go through Get, including promise subclasses.
DefinitelyNoThen(env: &Env, v: word.Value): bool {
    if !word.IsObject(v) { return true }
    key := match prop.AtomPropertyKey(env.s.Cells(), env.names.promise_then) {
        .Named(k) { k }
        .Index(i: _) { return false }
    }
    sid := env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(v), cage.ObjectHeaderBytes)
    rec := env.ss.GetShape(sid)
    if rec.instance_type != cell.InstanceOrdinary || !IsPlainRayIcShape(&rec) ||
        rec.realm_subspace != env.realm.Subspace() ||
        env.ss.LookupOwn(sid, &rec, key.Index(), key.hash).found.IsSome() {
        return false
    }
    if rec.prototype == realm.ProtoNull { return true }
    if rec.prototype != realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto) { return false }
    proto := env.realm.GetIntrinsic(realm.IntrinsicId.ObjectProto)
    if !word.IsObject(proto) { return false }
    psid := env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(proto), cage.ObjectHeaderBytes)
    pr := env.ss.GetShape(psid)
    return pr.instance_type == cell.InstanceOrdinary && IsPlainRayIcShape(&pr) &&
        pr.prototype == realm.ProtoNull && env.ss.LookupOwn(psid, &pr, key.Index(), key.hash).found.IsNone()
}

AwaitPlainValue(env: &Env, t: &Temps): bool {
    return DefinitelyNoThen(env, t.Load(&*env.vs, 4))
}

// ECMA-262 27.7.5.3 Await (sec-await). PromiseResolve can call script and
// throw synchronously. Complete that step before saving the frame.
PrepareAwait(env: mut Env, t: &Temps, direct: bool): word.Value {
    if !direct {
        p := PromiseResolve(env, t, 1)
        if word.IsSentinel(p) { return p }
        t.Store(mut *env.vs, 1, p)
    }
    cached := env.s.bt.CellLoadValue(env.s.c, TempIndex(&*env, t, 0), GenCellBytes, OffGenAwaitJob)
    if word.IsObject(cached) {
        t.Store(mut *env.vs, 2, cached)
        return word.Undefined
    }
    job := NewPromiseRecord(env, KindAwaitPromise, ReactionCaptures) else err {
        return Fault(env, err)
    }
    t.Store(mut *env.vs, 2, job)
    var h := HeapOf(mut *env.s)
    if !closure.InitCapture(mut h, word.RefIndex(t.Load(&*env.vs, 2)), ReactionBytes(), AwaitGenerator, t.Load(&*env.vs, 0)) ||
        !h.StoreValue(word.RefIndex(t.Load(&*env.vs, 0)), GenCellBytes, OffGenAwaitJob, t.Load(&*env.vs, 2)) {
        return InternalIn(env)
    }
    return word.Undefined
}

// For non-thenables, only the single fulfillment job is observable.
// A real promise can have earlier reactions or a pending rejection hook.
LinkAwait(env: mut Env, t: &Temps, direct: bool): word.Value {
    var state := PromiseFulfilled
    if !direct {
        p := TempIndex(&*env, t, 1)
        state = PromiseStateOf(env, p)
        if state == PromiseRejected && !PromiseIsHandled(env, p) {
            TrackRejection(env, t.Load(&*env.vs, 1), RejectionOp.Handle)
        }
    }
    kind := if direct { KindAwaitValue } else { KindAwaitPromise }
    if !env.s.bt.CellStoreValue(env.s.c, TempIndex(&*env, t, 2), ReactionBytes(), CaptureOff(0), word.BoxInt32(kind)) {
        return InternalIn(env)
    }
    if state == PromisePending {
        if !AppendReaction(env, TempIndex(&*env, t, 1), t.Load(&*env.vs, 2)) { return InternalIn(env) }
    } else {
        var h := HeapOf(mut *env.s)
        value := t.Load(&*env.vs, if direct { 4 } else { 1 })
        if !h.StoreValue(word.RefIndex(t.Load(&*env.vs, 2)), ReactionBytes(), CaptureOff(ReactionLink), value) {
            return InternalIn(env)
        }
        r := QueueMicrotask(env, t.Load(&*env.vs, 2), true)
        if word.IsSentinel(r) { return r }
    }
    if !direct && !MarkHandled(env, TempIndex(&*env, t, 1)) { return InternalIn(env) }
    return word.Undefined
}

RunAwaitJob(env: mut Env, job: word.Value, direct: bool): word.Value {
    j := word.RefIndex(job)
    record := env.s.bt.ReadCell(env.s.c, j, ReactionBytes()) else {
        return InternalIn(env)
    }
    generator := ReactionField(&record, AwaitGenerator)
    link := ReactionField(&record, ReactionLink)
    var arg := link
    var reject := false
    if !direct {
        p := SettledResult(&*env, link) else {
            return InternalIn(env)
        }
        reject = p.rejected
        arg = p.value
    }
    if !IsGeneratorObj(&*env, generator) { return word.Undefined }
    t := ReserveTopWith(env, &[generator, arg, word.Undefined, word.Undefined]) else { return word.Exc }
    defer Release(env, t)
    // ReserveTopWith commits VM pages without collecting. Both words
    // are now rooted for the next await, which may reuse this record.
    var h := HeapOf(mut *env.s)
    if !h.StoreValue(j, ReactionBytes(), CaptureOff(ReactionLink), word.Undefined) {
        return InternalIn(env)
    }
    return AsyncResume(env, t, reject)
}

// The awaited value and generator stay in the native VM frame until the
// queue or promise owns them. Misses can still allocate, call user code
// or raise synchronously via the ordinary PromiseResolve path.
enum AwaitSource {
    Plain
    Fulfilled
    Pending
}

AwaitSourceOf(env: &Env, fp: u64, x: &Exited, owner: &FrameOwner): ?AwaitSource {
    if owner.saved == 0 || (GenFlagsOfHeader(owner.header) & GenFlagInitialReturned) == 0 ||
        !CanQueueAwait(env) || env.pk.Pending() { return none }
    input := In(env, fp, x, 1)
    if DefinitelyNoThen(env, input) { return some(AwaitSource.Plain) }
    if !HasIntrinsicPromiseConstructor(env, input) { return none }
    bits := env.s.bt.CellLoadRef32(env.s.c, word.RefIndex(input), PromiseCellBytes(), OffPromiseState)
    if (bits & PromiseStateMask) == PromiseFulfilled { return some(AwaitSource.Fulfilled) }
    if (bits & PromiseStateMask) != PromisePending { return none }
    g := word.RefIndex(env.vs.ReadReg(fp, owner.reg))
    cached := env.s.bt.CellLoadValue(env.s.c, g, GenCellBytes, OffGenAwaitJob)
    if !word.IsObject(cached) { return none }
    record := env.s.bt.ReadCell(env.s.c, word.RefIndex(cached), ReactionBytes()) else { return none }
    if ReactionField(&record, 0) != word.BoxInt32(KindAwaitPromise) ||
        ReactionField(&record, ReactionLink) != word.Undefined { return none }
    return some(AwaitSource.Pending)
}

LinkOwnedAwait(env: mut Env, fp: u64, x: &Exited, reg: u32, source: AwaitSource): word.Value {
    if source == AwaitSource.Plain {
        return QueueAwait(env, env.vs.ReadReg(fp, reg), In(&*env, fp, x, 1))
    }
    if source == AwaitSource.Fulfilled {
        p := word.RefIndex(In(&*env, fp, x, 1))
        queued := QueueAwait(env, env.vs.ReadReg(fp, reg), PromiseWord(&*env, p, OffPromiseResult))
        if word.IsSentinel(queued) { return queued }
    } else {
        g := word.RefIndex(env.vs.ReadReg(fp, reg))
        cached := env.s.bt.CellLoadValue(env.s.c, g, GenCellBytes, OffGenAwaitJob)
        if !AppendReaction(env, word.RefIndex(In(&*env, fp, x, 1)), cached) { return InternalIn(env) }
    }
    if !MarkHandled(env, word.RefIndex(In(&*env, fp, x, 1))) { return InternalIn(env) }
    return word.Undefined
}

// The compiler emits Await d,d followed immediately by Yield x,d for
// an async yield. For non-thenables the result cannot change. Save the
// Yield map now, and always defer settlement to a separate reaction job.
ForwardYield(env: mut Env, fp: u64, x: &Exited, kind: u32, flags: u32): ?Exited {
    if kind == GenKindAsyncGen && (flags & GenFlagInitialReturned) != 0 &&
        Reg(x, 0) == Reg(x, 1) && !env.pk.Pending() {
        if y := Decode(env, fp, x.next) {
            if y.ins.op == ops.Op.Yield && Reg(&y, 1) == Reg(x, 0) { return some(y) }
        }
    }
    return none
}

SuspendAwait(env: mut Env, fp: u64, x: &Exited, owner: &FrameOwner, source: AwaitSource): Resume {
    kind := GenKindOfHeader(owner.header)
    var flags := GenFlagsOfHeader(owner.header)
    var suspension := *x
    if source == AwaitSource.Plain {
        if y := ForwardYield(env, fp, x, kind, flags) {
            suspension = y
            flags = flags | GenFlagAwaitYield
        }
    }
    if !SaveOwnedFrame(env, fp, &suspension, owner) {
        return Resume(fp: fp, pc: x.ins.pc, raise: InternalIn(env))
    }
    result := LinkOwnedAwait(env, fp, x, owner.reg, source)
    if word.IsSentinel(result) {
        // Reporting an enqueue failure can collect. Recover the state index
        // from the live generator before restoring the active frame.
        idx := word.RefIndex(env.vs.ReadReg(fp, owner.reg))
        if st := GenStateListIdx(&*env, idx) {
            _ = env.s.bt.CellStoreValue(env.s.c, st, closure.CaptureListBytes(GenStateLen), closure.CaptureListBytes(GenSlotActiveFp), BoxU64Num(fp))
        }
        return Resume(fp: fp, pc: x.ins.pc, raise: result)
    }
    state := if kind == GenKindAsyncGen { GenStateExecuting } else { GenStateSuspendedYield }
    header := PackGenHeader(kind, state, flags)
    idx := word.RefIndex(env.vs.ReadReg(fp, owner.reg))
    if !env.s.bt.CellStoreValue(env.s.c, idx, GenCellBytes, OffGenHeader, header) {
        return Resume(fp: fp, pc: x.ins.pc, raise: InternalIn(env))
    }
    _ = PopFrame(mut *env.s.agent_cx, &*env.vs, fp)
    return Resume(fp: SuspendReturnFp, pc: 0, raise: word.Undefined)
}
