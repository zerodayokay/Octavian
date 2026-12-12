// Why: Zipped inputs can finish independently. Exhausted iterators must stop retaining
// their sources and must never be closed by a later error or early return.
// What: ECMA-262 IteratorZip, IteratorCloseAll and the helper's early return.
// How: Clear each finished pair in a private traced array. Walk remaining records in
// reverse, preserving the first exception even across arbitrary return callbacks.

import builtins.object
import oct_heap.word
import oct_object.value
import runtime

IsZip(kind: u8): bool {
    return kind == HelperZipShortest || kind == HelperZipLongest || kind == HelperZipStrict
}

ZipCount(env: mut runtime.Env, t: &runtime.Temps): ?u32 {
    n := value.NumberValue(LoadAux(env, t, HSelf))
    if !(n >= 0.0 && n <= f64(MaxZipSources)) {
        return none
    }
    return some(Cast[u32](n))
}

// ECMA-262 7.4.12 IteratorCloseAll (sec-iteratorcloseall)
CloseZip(env: mut runtime.Env, t: &runtime.Temps, count: u32, initial: word.Value): word.Value {
    var status := initial
    var i := count
    for i > 0 {
        if status == word.Term || Poll(env, u64(i)) == word.Term {
            return word.Term
        }
        i = i -% 1
        t.Store(mut *env.vs, HInnerIter, runtime.ItemIn(env, t, HIter, i *% ZipPair))
        if word.IsObject(t.Load(&*env.vs, HInnerIter)) {
            status = runtime.IteratorClose(env, t, HInnerIter, HErr, HScratch, status == word.Exc, word.Undefined)
        }
    }
    return status
}

ReturnZip(env: mut runtime.Env, t: &runtime.Temps, kind: u8, state: u8): word.Value {
    count := ZipCount(env, t) else {
        return runtime.InternalIn(env)
    }
    // Before the first next(), IteratorHelper.return marks the helper completed
    // before closing. At a suspended yield the generator is executing the return.
    closing := if state == GenSuspendedStart { GenCompleted } else { GenExecuting }
    StoreTag(env, t, HSelf, EncodeHelperTag(kind, closing, false))
    t.Store(mut *env.vs, HVal, CloseZip(env, t, count, word.Undefined))
    StoreTag(env, t, HSelf, EncodeHelperTag(kind, GenCompleted, false))
    ClearHelperState(env, t, HSelf)
    if word.IsSentinel(t.Load(&*env.vs, HVal)) {
        return t.Load(&*env.vs, HVal)
    }
    t.Store(mut *env.vs, HVal, word.Undefined)
    return runtime.CreateIterResultIn(env, t, HVal, HScratch, true)
}

FinishZip(env: mut runtime.Env, t: &runtime.Temps, count: u32, status: word.Value): HelperStep {
    closed := CloseZip(env, t, count, status)
    if word.IsSentinel(closed) {
        return HelperStep.Abrupt(sentinel: closed)
    }
    return HelperStep.Done
}

ZipMismatch(env: mut runtime.Env, t: &runtime.Temps, count: u32): HelperStep {
    status := runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Zip sources have different lengths")
    return FinishZip(env, t, count, status)
}

// ECMA-262 27.1.3.4.1 IteratorZip (sec-iteratorzip)
StepZip(env: mut runtime.Env, t: &runtime.Temps, kind: u8): HelperStep {
    count := ZipCount(env, t) else {
        return HelperStep.Abrupt(sentinel: runtime.InternalIn(env))
    }
    if count == 0 {
        return HelperStep.Done
    }
    if word.IsObject(t.Load(&*env.vs, HNext)) {
        t.Store(mut *env.vs, HVal, word.Null)
        status := object.ObjectCreateIn(env, t, HVal)
        if word.IsSentinel(status) {
            return FinishZip(env, t, count, status)
        }
    } else if !runtime.NewListIn(env, t, HVal) {
        return FinishZip(env, t, count, word.Exc)
    }
    var yielded := false
    var check_done := false
    for i in 0..count {
        if Poll(env, u64(i)) == word.Term {
            return HelperStep.Abrupt(sentinel: word.Term)
        }
        off := i *% ZipPair
        t.Store(mut *env.vs, HInnerIter, runtime.ItemIn(env, t, HIter, off))
        var padded := !word.IsObject(t.Load(&*env.vs, HInnerIter))
        if !padded {
            t.Store(mut *env.vs, HInnerNext, runtime.ItemIn(env, t, HIter, off +% 1))
            // When strict mode's first input ends, only check 'done' on the rest.
            // The value getter of a longer input must never run.
            step := if check_done {
                runtime.IteratorStep(env, t, HInnerIter, HInnerNext, HScratch)
            } else {
                runtime.IteratorStepValue(env, t, HInnerIter, HInnerNext, HErr, HScratch)
            }
            if step == runtime.IterStep.Value {
                if check_done {
                    return ZipMismatch(env, t, count)
                }
                yielded = true
            } else {
                if !runtime.SetItemIn(env, t, HIter, off, word.Undefined) ||
                    !runtime.SetItemIn(env, t, HIter, off +% 1, word.Undefined) {
                    return HelperStep.Abrupt(sentinel: word.Exc)
                }
                if step != runtime.IterStep.Done || kind == HelperZipShortest {
                    return FinishZip(env, t, count, StepStatus(step))
                }
                if kind == HelperZipStrict {
                    if yielded {
                        return ZipMismatch(env, t, count)
                    }
                    check_done = true
                    continue
                }
                padded = true
            }
        }
        if padded {
            t.Store(mut *env.vs, HErr, word.Undefined)
            if word.IsObject(t.Load(&*env.vs, HCb)) {
                t.Store(mut *env.vs, HErr, runtime.ItemIn(env, t, HCb, i))
            }
        }
        if word.IsObject(t.Load(&*env.vs, HNext)) {
            t.Store(mut *env.vs, HScratch, runtime.ItemIn(env, t, HNext, i))
            status := runtime.GenericDefineKeyed(env, t.Load(&*env.vs, HVal), t.Load(&*env.vs, HScratch), t.Load(&*env.vs, HErr))
            if word.IsSentinel(status) {
                return FinishZip(env, t, count, status)
            }
        } else if !runtime.SetItemIn(env, t, HVal, i, t.Load(&*env.vs, HErr)) {
            return FinishZip(env, t, count, word.Exc)
        }
    }
    // Longest mode never emits an all-padding row.
    return if yielded { HelperStep.Yield } else { HelperStep.Done }
}
