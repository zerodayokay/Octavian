// Why: Each async generator must settle requests in order, even across await.
// What: AsyncGenerator request storage, resumption, completion and return handling.
// How: Hold requests in traced slots and drain the queue as the generator advances.

import oct_front.lumen
import oct_heap.word

AsyncGenResolveHead(env: mut Env, t: &Temps, gen_slot: u64, val_slot: u64, done: bool): word.Value {
    // Temps: 0..2 hold the removed request across iterator result allocation.
    rt_t := ReserveTop(env, 3) else {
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
    p := rt_t.Load(&*env.vs, u64(AsyncReqOffPromise))
    return ResolvePromise(env, word.RefIndex(p), ir)
}

AsyncGenRejectHead(env: mut Env, t: &Temps, gen_slot: u64, err_slot: u64): word.Value {
    rt_t := ReserveTop(env, 3) else {
        return word.Exc
    }
    defer Release(env, rt_t)
    if !AsyncGenPeekOrPopInto(env, word.RefIndex(t.Load(&*env.vs, gen_slot)), true, &rt_t, 0) {
        return word.Undefined
    }
    p := rt_t.Load(&*env.vs, u64(AsyncReqOffPromise))
    return RejectPromise(env, word.RefIndex(p), t.Load(&*env.vs, err_slot))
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
    // Slot 0 holds the generator, slots 1 to 3 hold the head request.
    init_rn := [gen_w, word.Undefined, word.Undefined, word.Undefined]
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
        if !AsyncGenPeekOrPopInto(env, word.RefIndex(t.Load(&*env.vs, 0)), false, &t, 1) {
            return word.Undefined
        }

        if state == GenStateSuspendedStart && word.UnboxInt32(t.Load(&*env.vs, 1 +% u64(AsyncReqOffMode))) != lumen.ResumeNext {
            _ = SetGenHeader(env, &t, 0, GenKindAsyncGen, GenStateCompleted, flags)
            DiscardGenExecution(env, &t)
            state = GenStateCompleted
        }
        if state == GenStateCompleted {
            if word.UnboxInt32(t.Load(&*env.vs, 1 +% u64(AsyncReqOffMode))) == lumen.ResumeNext {
                t.Store(mut *env.vs, 2, word.Undefined)
                r := AsyncGenResolveHead(env, &t, 0, 2, true)
                if word.IsSentinel(r) {
                    return r
                }
                continue
            }
            if word.UnboxInt32(t.Load(&*env.vs, 1 +% u64(AsyncReqOffMode))) == lumen.ResumeThrow {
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
        _ = GenSlotSetRaw(env, &t, 0, GenSlotResumeMode, t.Load(&*env.vs, 1 +% u64(AsyncReqOffMode)))
        _ = GenSlotSetFrom(env, &t, 0, GenSlotResumeVal, 2)
        _ = SetGenHeader(env, &t, 0, GenKindAsyncGen, GenStateExecuting, flags)

        callee := GenSlotGet(&*env, word.RefIndex(t.Load(&*env.vs, 0)), GenSlotCallee)
        prev_realm := SwitchEnvToCalleeRealm(env, callee)
        ray := env.ray else {
            RestoreEnvFromCalleeRealm(env, prev_realm)
            return InternalIn(env)
        }
        frame := PushAndRestoreGenFrame(env, &t, 0) else {
            RestoreEnvFromCalleeRealm(env, prev_realm)
            return word.Exc
        }
        res := ray.RunIn(env, frame.fp, frame.resume_pc)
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
