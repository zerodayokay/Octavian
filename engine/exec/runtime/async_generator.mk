// Why: Each async generator must settle requests in order, even across await.
// What: AsyncGenerator request storage, resumption, completion and return handling.
// How: Hold requests in traced slots and drain the queue as the generator advances.

import oct_front.lumen
import oct_heap.word
import oct_object.closure
import oct_object.elements
import oct_object.exotic

const AsyncGenMaxQueueSlots: u32 = 5_000_000

AsyncGenRollbackQueue(env: mut Env, rt_t: &Temps) {
    var h := HeapOf(mut *env.s)
    arr_idx := word.RefIndex(rt_t.Load(&*env.vs, 0))
    base_len := Trunc[u32](UnboxU64Num(rt_t.Load(&*env.vs, 1)))
    _ = exotic.ArraySetLength(mut h, arr_idx, base_len, none, true, 0) else {}
}

AsyncGenAppendSlot(env: mut Env, rt_t: &Temps, src_t: &Temps, src_slot: u64): word.Value {
    var h := HeapOf(mut *env.s)
    arr_idx := word.RefIndex(rt_t.Load(&*env.vs, 0))
    _ = exotic.ArraySetIndex(mut h, arr_idx, elements.ArrayLength(&h, arr_idx), src_t.Load(&*env.vs, src_slot), true) else err {
        AsyncGenRollbackQueue(env, rt_t)
        return Fault(env, err)
    }
    return word.Undefined
}

AsyncGenAppendI32(env: mut Env, rt_t: &Temps, n: i32): word.Value {
    var h := HeapOf(mut *env.s)
    arr_idx := word.RefIndex(rt_t.Load(&*env.vs, 0))
    _ = exotic.ArraySetIndex(mut h, arr_idx, elements.ArrayLength(&h, arr_idx), word.BoxInt32(n), true) else err {
        AsyncGenRollbackQueue(env, rt_t)
        return Fault(env, err)
    }
    return word.Undefined
}

// Appends a 5-element request `[mode_i32, val, promise, resolve, reject]` flat onto `gen`'s queue array
// (zero internal `CaptureList` cells inside JS Array `Place.Element`, HV1 V7-clean).
// Rolls back `qarr.length` to `base_len` on any write failure so `qarr.length % 5 == 0` is strictly preserved (B-5).
AsyncGenEnqueue(env: mut Env, t: &Temps, gen_slot: u64, mode: i32, val_slot: u64, cap_base: u64): word.Value {
    qcl_w := GenSlotGet(&*env, word.RefIndex(t.Load(&*env.vs, gen_slot)), GenSlotAsyncQueue)
    if !word.IsObject(qcl_w) {
        return InternalIn(env)
    }
    qarr_w := CaptureListAtIn(&*env, word.RefIndex(qcl_w), 2, 0)
    if !word.IsObject(qarr_w) {
        return InternalIn(env)
    }
    // Temps: 0=qarr, 1=boxed base_len for rollback.
    init_rt := [qarr_w, word.Undefined]
    rt_t := ReserveTopWith(env, &init_rt) else {
        return word.Exc
    }
    defer Release(env, rt_t)
    var h_init := HeapOf(mut *env.s)
    base_len := elements.ArrayLength(&h_init, word.RefIndex(rt_t.Load(&*env.vs, 0)))
    if base_len > AsyncGenMaxQueueSlots -% AsyncReqStride {
        return Fault(env, OutOfMemory)
    }
    // A live queue normally has room in a mixed-value store already.
    // Commit both lengths only after writing a whole request.
    arr := word.RefIndex(rt_t.Load(&*env.vs, 0))
    var sv := elements.ReadStore(&h_init, arr)
    if sv.kind == elements.KindPackedAny && sv.start == 0 && sv.len == base_len && base_len +% AsyncReqStride <= sv.cap {
        request := [word.BoxInt32(mode), t.Load(&*env.vs, val_slot), t.Load(&*env.vs, cap_base),
            t.Load(&*env.vs, cap_base +% 1), t.Load(&*env.vs, cap_base +% 2)]
        for i in 0..AsyncReqStride {
            if !elements.WriteSlot(mut h_init, &sv, base_len +% i, request[int(i)], false) {
                return InternalIn(env)
            }
        }
        len := sv.len +% AsyncReqStride
        if !elements.SetStoreLength(&h_init, mut sv, len) || !elements.SetArrayLengthField(mut h_init, word.RefIndex(rt_t.Load(&*env.vs, 0)), len) {
            return InternalIn(env)
        }
        return word.Undefined
    }
    rt_t.Store(mut *env.vs, 1, BoxU64Num(u64(base_len)))
    r0 := AsyncGenAppendI32(env, &rt_t, mode)
    if word.IsSentinel(r0) { return r0 }
    r1 := AsyncGenAppendSlot(env, &rt_t, t, val_slot)
    if word.IsSentinel(r1) { return r1 }
    r2 := AsyncGenAppendSlot(env, &rt_t, t, cap_base)
    if word.IsSentinel(r2) { return r2 }
    r3 := AsyncGenAppendSlot(env, &rt_t, t, cap_base +% 1)
    if word.IsSentinel(r3) { return r3 }
    return AsyncGenAppendSlot(env, &rt_t, t, cap_base +% 2)
}

// Queue backing arrays never escape and only contain dense, complete
// requests. Retire the prefix in batches when the move costs no more than
// the consumed requests. Keep a small empty store warm for the next read.
const AsyncPrefixSlots: u32 = u32(JobPrefixThreshold) * AsyncReqStride
const AsyncRetainSlots: u32 = AsyncPrefixSlots * 2
// The second capture follows the queue array reference.
const AsyncHeadOffset: u64 = closure.CaptureListBytes(1)

// No allocation or call to script while the store view is in use.
RepackAsyncRequests(h: mut elements.ObjectHeap, arr: u32, head: u32, len: u32): bool {
    var sv := elements.ReadStore(&*h, arr)
    if !elements.IsLatticeKind(sv.kind) || sv.len != len || sv.start > sv.cap || len > sv.cap -% sv.start || head > len {
        return false
    }
    if head == len && sv.cap > AsyncRetainSlots {
        // Let the regular array path release capacity after a large burst.
        return false
    }
    remaining := len -% head
    for i in 0..remaining {
        v := elements.ReadSlot(&*h, &sv, sv.start +% head +% i) else { return false }
        if !elements.WriteSlot(h, &sv, sv.start +% i, v, false) {
            return false
        }
    }
    // The old tail must stop retaining capability functions and their
    // closures. All overwrites use the ordinary SATB and nursery barriers.
    for i in remaining..len {
        if !elements.WriteHole(h, &sv, sv.start +% i) {
            return false
        }
    }
    return elements.SetStoreLength(&*h, mut sv, remaining) && elements.SetArrayLengthField(h, arr, remaining)
}

AsyncGenAdvanceOrCompactHead(env: mut Env, pt: &Temps) {
    var h := HeapOf(mut *env.s)
    arr := word.RefIndex(pt.Load(&*env.vs, 1))
    qlen := elements.ArrayLength(&h, arr)
    cur_head := Cast[u32](word.UnboxInt32(pt.Load(&*env.vs, 2)))
    var next_head := cur_head +% AsyncReqStride
    if next_head == qlen || (next_head >= AsyncPrefixSlots && next_head >= qlen -% next_head) {
        if RepackAsyncRequests(mut h, arr, next_head, qlen) {
            next_head = 0
        } else if next_head == qlen {
            _ = exotic.ArraySetLength(mut h, word.RefIndex(pt.Load(&*env.vs, 1)), 0, none, true, 0) else { return }
            next_head = 0
        }
    }
    _ = h.StoreValue(word.RefIndex(pt.Load(&*env.vs, 0)), closure.CaptureListBytes(2), AsyncHeadOffset, word.BoxInt32(Cast[i32](next_head)))
}

// Peeks head 5-slot request into `dst[dst_base..dst_base+5]` (returns false if empty); if `pop` is true, clears slots and advances/compacts queue.
AsyncGenPeekOrPopInto(env: mut Env, gen_idx: u32, pop: bool, dst: &Temps, dst_base: u64): bool {
    qcl_w := GenSlotGet(&*env, gen_idx, GenSlotAsyncQueue)
    if !word.IsObject(qcl_w) {
        return false
    }
    qcl_idx := word.RefIndex(qcl_w)
    qarr_w := CaptureListAtIn(&*env, qcl_idx, 2, 0)
    hi_w := CaptureListAtIn(&*env, qcl_idx, 2, 1)
    head_i := word.UnboxInt32(hi_w)
    if !word.IsObject(qarr_w) || head_i < 0 {
        return false
    }
    // Temps: 0=qcl, 1=qarr, 2=boxed head_i (kept rooted so CS38 sees zero raw ints across mut Env/Heap calls).
    init_pk := [qcl_w, qarr_w, hi_w]
    pt := ReserveTopWith(env, &init_pk) else {
        return false
    }
    defer Release(env, pt)
    if Cast[u32](word.UnboxInt32(pt.Load(&*env.vs, 2))) +% AsyncReqStride > ArrayLenIn(env, word.RefIndex(pt.Load(&*env.vs, 1))) {
        return false
    }
    var storage := HeapOf(mut *env.s)
    packed := elements.ReadStore(&storage, word.RefIndex(pt.Load(&*env.vs, 1)))
    head := Cast[u32](word.UnboxInt32(pt.Load(&*env.vs, 2)))
    if packed.kind == elements.KindPackedAny && packed.start == 0 && packed.len <= packed.cap && head +% AsyncReqStride <= packed.len {
        for i in 0..AsyncReqStride {
            v := elements.ReadSlot(&storage, &packed, head +% i) else { return false }
            dst.Store(mut *env.vs, dst_base +% u64(i), v)
            if pop && !elements.WriteSlot(mut storage, &packed, head +% i, word.Undefined, false) {
                return false
            }
        }
        if pop {
            AsyncGenAdvanceOrCompactHead(env, &pt)
        }
        return true
    }
    var k: u32 = 0
    for k < AsyncReqStride {
        idx := Cast[u32](word.UnboxInt32(pt.Load(&*env.vs, 2))) +% k
        v := ReadArrayElemIn(env, word.RefIndex(pt.Load(&*env.vs, 1)), idx)
        dst.Store(mut *env.vs, dst_base +% u64(k), v)
        k = k +% 1
    }
    if pop {
        var j: u32 = 0
        for j < AsyncReqStride {
            var h := HeapOf(mut *env.s)
            idx := Cast[u32](word.UnboxInt32(pt.Load(&*env.vs, 2))) +% j
            _ = exotic.ArraySetIndex(mut h, word.RefIndex(pt.Load(&*env.vs, 1)), idx, word.Undefined, false) else {
                false
            }
            j = j +% 1
        }
        AsyncGenAdvanceOrCompactHead(env, &pt)
    }
    return true
}

AsyncGenResolveHead(env: mut Env, t: &Temps, gen_slot: u64, val_slot: u64, done: bool): word.Value {
    // Temps: 0..4 = popped request [mode, val, promise, resolve, reject], 5 = iter_result.
    rt_t := ReserveTop(env, 6) else {
        return word.Exc
    }
    defer Release(env, rt_t)
    if !AsyncGenPeekOrPopInto(env, word.RefIndex(t.Load(&*env.vs, gen_slot)), true, &rt_t, 0) {
        return word.Undefined
    }
    ir := CreateIterResultObject(env, t.Load(&*env.vs, val_slot), done)
    if word.IsSentinel(ir) {
        return ir
    }
    rt_t.Store(mut *env.vs, 5, ir)
    p := rt_t.Load(&*env.vs, u64(AsyncReqOffPromise))
    res_fn := rt_t.Load(&*env.vs, u64(AsyncReqOffResolve))
    return SettleCapability(env, p, res_fn, false, rt_t.Load(&*env.vs, 5))
}

AsyncGenRejectHead(env: mut Env, t: &Temps, gen_slot: u64, err_slot: u64): word.Value {
    rt_t := ReserveTop(env, 5) else {
        return word.Exc
    }
    defer Release(env, rt_t)
    if !AsyncGenPeekOrPopInto(env, word.RefIndex(t.Load(&*env.vs, gen_slot)), true, &rt_t, 0) {
        return word.Undefined
    }
    p := rt_t.Load(&*env.vs, u64(AsyncReqOffPromise))
    rej_fn := rt_t.Load(&*env.vs, u64(AsyncReqOffReject))
    return SettleCapability(env, p, rej_fn, true, t.Load(&*env.vs, err_slot))
}

// ECMA-262 27.6.1.2-4 %AsyncGeneratorPrototype%.{next, throw, return} (ALWAYS returns a Promise!).
AsyncGenProtoMethodNative(env: mut Env, fp: u64, mode: i32): word.Value {
    this_v := env.vs.ReadReg(fp, 0)
    arg := Arg(&*env, fp, 0)
    // Temps: 0=this, 1=arg, 2=cap_p, 3=cap_res, 4=cap_rej.
    init_agp := [this_v, arg, PromiseConstructorOf(&*env), word.Undefined, word.Undefined]
    t := ReserveTopWith(env, &init_agp) else {
        return word.Exc
    }
    defer Release(env, t)
    made := NewPromiseCapability(env, &t, 2, false)
    if word.IsSentinel(made) {
        return made
    }
    if !IsGeneratorObj(&*env, t.Load(&*env.vs, 0)) || GenKindOfHeader(GenHeaderOf(&*env, word.RefIndex(t.Load(&*env.vs, 0)))) != GenKindAsyncGen {
        // ECMA-262 27.6.3.3 AsyncGeneratorValidate: reject returned promise with TypeError (never sync throw!).
        _ = ThrowIn(env, ErrorKind.TypeError, "Method AsyncGenerator.prototype method called on incompatible receiver")
        err_v := env.s.agent_cx.pending
        env.s.agent_cx.pending = word.Undefined
        sr := CapReject(env, &t, 2, err_v)
        if word.IsSentinel(sr) {
            return sr
        }
        return t.Load(&*env.vs, 2)
    }
    enq := AsyncGenEnqueue(env, &t, 0, mode, 1, 2)
    if word.IsSentinel(enq) {
        return enq
    }
    state := GenStateOfHeader(GenHeaderOf(&*env, word.RefIndex(t.Load(&*env.vs, 0))))
    if state != GenStateExecuting && state != GenStateAwaitingReturn {
        pump := AsyncGenResumeNext(env, t.Load(&*env.vs, 0))
        if word.IsSentinel(pump) {
            return pump
        }
    }
    return t.Load(&*env.vs, 2)
}

// ECMA-262 27.6.3.6 AsyncGeneratorResumeNext: drains queued requests one at a time.
AsyncGenResumeNext(env: mut Env, gen_w: word.Value): word.Value {
    // Temps: 0=gen, 1=unused, 2=val, 3..7=peeked request [mode, val, promise, resolve, reject].
    init_rn := [gen_w, word.Undefined, word.Undefined, word.Undefined, word.Undefined, word.Undefined, word.Undefined, word.Undefined]
    t := ReserveTopWith(env, &init_rn) else {
        return word.Exc
    }
    defer Release(env, t)
    for {
        hdr := GenHeaderOf(&*env, word.RefIndex(t.Load(&*env.vs, 0)))
        var state := GenStateOfHeader(hdr)
        flags := GenFlagsOfHeader(hdr)
        if state == GenStateExecuting || state == GenStateAwaitingReturn {
            return word.Undefined
        }
        if !AsyncGenPeekOrPopInto(env, word.RefIndex(t.Load(&*env.vs, 0)), false, &t, 3) {
            return word.Undefined
        }
        t.Store(mut *env.vs, 2, t.Load(&*env.vs, 3 +% u64(AsyncReqOffVal)))

        if state == GenStateSuspendedStart && word.UnboxInt32(t.Load(&*env.vs, 3 +% u64(AsyncReqOffMode))) != lumen.ResumeNext {
            _ = SetGenHeader(env, &t, 0, GenKindAsyncGen, GenStateCompleted, flags)
            DiscardGenExecution(env, &t)
            state = GenStateCompleted
        }
        if state == GenStateCompleted {
            if word.UnboxInt32(t.Load(&*env.vs, 3 +% u64(AsyncReqOffMode))) == lumen.ResumeNext {
                t.Store(mut *env.vs, 2, word.Undefined)
                r := AsyncGenResolveHead(env, &t, 0, 2, true)
                if word.IsSentinel(r) {
                    return r
                }
                continue
            }
            if word.UnboxInt32(t.Load(&*env.vs, 3 +% u64(AsyncReqOffMode))) == lumen.ResumeThrow {
                r := AsyncGenRejectHead(env, &t, 0, 2)
                if word.IsSentinel(r) {
                    return r
                }
                continue
            }
            // mode == ResumeReturn on Completed / SuspendedStart: AsyncGeneratorAwaitReturn (27.6.3.5).
            return AsyncGenAwaitReturn(env, &t, 0, 2)
        }

        // SuspendedStart (with Next) or SuspendedYield (with any mode): resume generator body!
        _ = GenSlotSetRaw(env, &t, 0, GenSlotResumeMode, t.Load(&*env.vs, 3 +% u64(AsyncReqOffMode)))
        _ = GenSlotSetFrom(env, &t, 0, GenSlotResumeVal, 2)
        _ = SetGenHeader(env, &t, 0, GenKindAsyncGen, GenStateExecuting, flags)

        callee := GenSlotGet(&*env, word.RefIndex(t.Load(&*env.vs, 0)), GenSlotCallee)
        prev_realm := SwitchEnvToCalleeRealm(env, callee)
        ray := env.ray else {
            RestoreEnvFromCalleeRealm(env, prev_realm)
            return InternalIn(env)
        }
        frame_fp := PushAndRestoreGenFrame(env, &t, 0) else {
            RestoreEnvFromCalleeRealm(env, prev_realm)
            return word.Exc
        }
        rpc_w := GenSlotGet(&*env, word.RefIndex(t.Load(&*env.vs, 0)), GenSlotResumePc)
        resume_pc := Trunc[u32](UnboxU64Num(rpc_w))
        res := ray.RunIn(env, frame_fp, resume_pc)
        is_term := res == word.Term
        RestoreEnvFromCalleeRealm(env, prev_realm)
        if is_term {
            return word.Term
        }
        return word.Undefined
    }
}

// ECMA-262 27.6.3.5 AsyncGeneratorAwaitReturn(generator): awaits return value before settling head request.
AsyncGenAwaitReturn(env: mut Env, t: &Temps, gen_slot: u64, val_slot: u64): word.Value {
    g0 := t.Load(&*env.vs, gen_slot)
    flags := GenFlagsOfHeader(GenHeaderOf(&*env, word.RefIndex(g0)))
    _ = SetGenHeader(env, t, gen_slot, GenKindAsyncGen, GenStateAwaitingReturn, flags)
    // Temps: 0=gen, 1=p_ctor/promise, 2=on_f, 3=on_r, 4=val, 5=u0, 6=u1, 7=u2.
    init_at := [t.Load(&*env.vs, gen_slot), PromiseConstructorOf(&*env), word.Undefined, word.Undefined, t.Load(&*env.vs, val_slot), word.Undefined, word.Undefined, word.Undefined]
    at := ReserveTopWith(env, &init_at) else {
        return word.Exc
    }
    defer Release(env, at)
    p := PromiseResolve(env, &at, 1)
    if word.IsSentinel(p) {
        if p == word.Term {
            return word.Term
        }
        MaterializePendingError(env)
        err_v := env.s.agent_cx.pending
        env.s.agent_cx.pending = word.Undefined
        at.Store(mut *env.vs, 4, err_v)
        _ = SetGenHeader(env, &at, 0, GenKindAsyncGen, GenStateCompleted, flags)
        r := AsyncGenRejectHead(env, &at, 0, 4)
        if word.IsSentinel(r) {
            return r
        }
        return AsyncGenResumeNext(env, at.Load(&*env.vs, 0))
    }
    at.Store(mut *env.vs, 1, p)
    on_f := NewPromiseFunction(env, KindAsyncGenReturnFulfill, 1, 2, &at, 0)
    if word.IsSentinel(on_f) {
        return on_f
    }
    at.Store(mut *env.vs, 2, on_f)
    on_r := NewPromiseFunction(env, KindAsyncGenReturnReject, 1, 2, &at, 0)
    if word.IsSentinel(on_r) {
        return on_r
    }
    at.Store(mut *env.vs, 3, on_r)
    return PerformPromiseThen(env, &at, 1, 5)
}

AsyncGenAwaitReturnSettleNative(env: mut Env, fp: u64, is_reject: bool): word.Value {
    gen_w := PromiseSlot(env, fp, 1)
    arg := Arg(&*env, fp, 0)
    if !IsGeneratorObj(&*env, gen_w) {
        return word.Undefined
    }
    init_as := [gen_w, arg]
    t := ReserveTopWith(env, &init_as) else {
        return word.Exc
    }
    defer Release(env, t)
    flags := GenFlagsOfHeader(GenHeaderOf(&*env, word.RefIndex(t.Load(&*env.vs, 0))))
    _ = SetGenHeader(env, &t, 0, GenKindAsyncGen, GenStateCompleted, flags)
    r := if is_reject { AsyncGenRejectHead(env, &t, 0, 1) } else { AsyncGenResolveHead(env, &t, 0, 1, true) }
    if word.IsSentinel(r) {
        return r
    }
    return AsyncGenResumeNext(env, t.Load(&*env.vs, 0))
}
