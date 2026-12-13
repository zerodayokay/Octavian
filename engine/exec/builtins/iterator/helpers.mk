// Why: Implement `%IteratorHelperPrototype%.next` and `.return` and the lazy state machines for `map`, `filter`, `take`, `drop`, and `flatMap` (ECMA-262 27.1.2.1).
// What: `IteratorHelperNext`, `IteratorHelperReturn`, and internal step functions (`StepMap`, `StepFilter`, `StepTake`, `StepDrop`, `StepFlatMap`).
// How: Tracks generator state, helper kind, and `flatMap` inner iterator slots inside the helper's state cell, keeping transient heap values in `runtime.Temps` across callbacks and GC.

import oct_heap.word
import oct_object.value
import runtime
import stdmath = std.math

/// Temporaries for `%IteratorHelperPrototype%.next` and `.return`.
const HSelf: u64 = 0
const HIter: u64 = 1
const HNext: u64 = 2
const HCb: u64 = 3
const HVal: u64 = 4
const HScratch: u64 = 5
const HInnerIter: u64 = 6
const HInnerNext: u64 = 7
const HErr: u64 = 8
const HCells: u64 = 9

/// Result of advancing one step of an iterator helper generator body.
enum HelperStep {
    Yield
    LastYield
    Done
    Abrupt(sentinel: word.Value)
}

// ECMA-262 27.1.2.1.1 %IteratorHelperPrototype%.next (sec-%iteratorhelperprototype%.next)
/// `%IteratorHelperPrototype%.next()`: resumes the lazy iterator helper state machine.
export IteratorHelperNext(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, HCells, HelperNextIn)
}

HelperNextIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, HSelf, runtime.ThisArg(&*env, fp))
    // 1-2. Let O be this value; RequireInternalSlot(O, [[UnderlyingIterators]]).
    tag := RequireIteratorHelper(env, t, HSelf) else {
        return word.Exc
    }
    state := TagState(tag)
    if state == GenExecuting {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Generator is already executing")
    }
    if state == GenCompleted {
        t.Store(mut *env.vs, HVal, word.Undefined)
        return runtime.CreateIterResultIn(env, t, HVal, HScratch, true)
    }
    kind := TagKind(tag)
    inner_alive := TagInnerAlive(tag)
    // Enter executing state before running user callbacks or underlying iterator methods.
    StoreTag(env, t, HSelf, EncodeHelperTag(kind, GenExecuting, inner_alive))
    t.Store(mut *env.vs, HIter, LoadStateSlot(env, t, HSelf, SlotIter, HelperStateSlots))
    t.Store(mut *env.vs, HNext, LoadStateSlot(env, t, HSelf, SlotNext, HelperStateSlots))
    t.Store(mut *env.vs, HCb, LoadStateSlot(env, t, HSelf, SlotCallback, HelperStateSlots))
    if inner_alive {
        t.Store(mut *env.vs, HInnerIter, LoadStateSlot(env, t, HSelf, SlotInnerIter, HelperStateSlots))
        t.Store(mut *env.vs, HInnerNext, LoadStateSlot(env, t, HSelf, SlotInnerNext, HelperStateSlots))
    }
    outcome := AdvanceHelper(env, t, kind, inner_alive)
    match outcome {
        HelperStep.Yield {
            cur_tag := LoadTag(env, t, HSelf)
            StoreTag(env, t, HSelf, EncodeHelperTag(kind, GenSuspendedYield, TagInnerAlive(cur_tag)))
            return runtime.CreateIterResultIn(env, t, HVal, HScratch, false)
        }
        HelperStep.LastYield {
            // A final partial group has already consumed the done result.
            StoreTag(env, t, HSelf, EncodeHelperTag(kind, GenCompleted, false))
            ClearHelperState(env, t, HSelf)
            return runtime.CreateIterResultIn(env, t, HVal, HScratch, false)
        }
        HelperStep.Done {
            StoreTag(env, t, HSelf, EncodeHelperTag(kind, GenCompleted, false))
            ClearHelperState(env, t, HSelf)
            t.Store(mut *env.vs, HVal, word.Undefined)
            return runtime.CreateIterResultIn(env, t, HVal, HScratch, true)
        }
        HelperStep.Abrupt(sentinel) {
            StoreTag(env, t, HSelf, EncodeHelperTag(kind, GenCompleted, false))
            ClearHelperState(env, t, HSelf)
            return sentinel
        }
    }
}

/// Dispatches one `.next()` step according to `kind`.
AdvanceHelper(env: mut runtime.Env, t: &runtime.Temps, kind: u8, inner_alive: bool): HelperStep {
    if kind == HelperMap {
        return StepMap(env, t)
    }
    if kind == HelperFilter {
        return StepFilter(env, t)
    }
    if kind == HelperTake {
        return StepTake(env, t)
    }
    if kind == HelperDrop {
        return StepDrop(env, t)
    }
    if kind == HelperFlatMap {
        return StepFlatMap(env, t, inner_alive)
    }
    if kind == HelperChunks || kind == HelperWindows || kind == HelperPartialWindows {
        return StepGroup(env, t, kind)
    }
    if kind == HelperConcat {
        return StepConcat(env, t, inner_alive)
    }
    if IsZip(kind) {
        return StepZip(env, t, kind)
    }
    return HelperStep.Abrupt(sentinel: runtime.InternalIn(env))
}

/// Converts `IterStep` non-Value outcome to `HelperStep`.
FromIterStep(step: runtime.IterStep): HelperStep {
    return match step {
        runtime.IterStep.Done { HelperStep.Done }
        runtime.IterStep.Term { HelperStep.Abrupt(sentinel: word.Term) }
        _ { HelperStep.Abrupt(sentinel: word.Exc) }
    }
}

/// Lazy generator body for `Iterator.prototype.map` (27.1.3.3.11 step 6).
StepMap(env: mut runtime.Env, t: &runtime.Temps): HelperStep {
    // 6.b.i. Let value be ? IteratorStepValue(iterated). ii. If value is done, return ReturnCompletion(undefined).
    step := runtime.IteratorStepValue(env, t, HIter, HNext, HVal, HScratch)
    if step != runtime.IterStep.Value {
        return FromIterStep(step)
    }
    // 6.b.iii. Let mapped be Completion(Call(mapper, undefined, « value, F(counter) »)).
    args := [t.Load(&*env.vs, HVal), LoadAux(env, t, HSelf)]
    t.Store(mut *env.vs, HVal, runtime.Call(env, t.Load(&*env.vs, HCb), word.Undefined, &args))
    // 6.b.iv. IfAbruptCloseIterator(mapped, iterated).
    if word.IsSentinel(t.Load(&*env.vs, HVal)) {
        return HelperStep.Abrupt(sentinel: runtime.IfAbruptCloseIterator(env, t, HIter, HErr, HScratch, t.Load(&*env.vs, HVal)))
    }
    // 6.b.vi. Set counter to counter + 1.
    next_count: f64 = value.NumberValue(LoadAux(env, t, HSelf)) + 1.0
    StoreAux(env, t, HSelf, next_count)
    // 6.b.v. Let completion be Completion(Yield(mapped)).
    return HelperStep.Yield
}

/// Lazy generator body for `Iterator.prototype.filter` (27.1.3.3.5 step 6).
StepFilter(env: mut runtime.Env, t: &runtime.Temps): HelperStep {
    var poll_i: u64 = 0
    for {
        p := Poll(env, poll_i)
        if word.IsSentinel(p) {
            return HelperStep.Abrupt(sentinel: p)
        }
        poll_i = poll_i +% 1
        // 6.b.i. Let value be ? IteratorStepValue(iterated).
        step := runtime.IteratorStepValue(env, t, HIter, HNext, HVal, HScratch)
        if step != runtime.IterStep.Value {
            return FromIterStep(step)
        }
        // 6.b.iii. Let selected be Completion(Call(predicate, undefined, « value, F(counter) »)).
        args := [t.Load(&*env.vs, HVal), LoadAux(env, t, HSelf)]
        t.Store(mut *env.vs, HScratch, runtime.Call(env, t.Load(&*env.vs, HCb), word.Undefined, &args))
        // 6.b.iv. IfAbruptCloseIterator(selected, iterated).
        if word.IsSentinel(t.Load(&*env.vs, HScratch)) {
            return HelperStep.Abrupt(sentinel: runtime.IfAbruptCloseIterator(env, t, HIter, HErr, HScratch, t.Load(&*env.vs, HScratch)))
        }
        // 6.b.vi. Set counter to counter + 1.
        next_count: f64 = value.NumberValue(LoadAux(env, t, HSelf)) + 1.0
        StoreAux(env, t, HSelf, next_count)
        // 6.b.v. If ToBoolean(selected) is true, yield value.
        if Truthy(env, t.Load(&*env.vs, HScratch)) {
            return HelperStep.Yield
        }
    }
}

/// Lazy generator body for `Iterator.prototype.take` (27.1.3.3.14 step 10).
StepTake(env: mut runtime.Env, t: &runtime.Temps): HelperStep {
    rem: f64 = value.NumberValue(LoadAux(env, t, HSelf))
    // 10.b.i. If remaining = 0, return ? IteratorClose(iterated, ReturnCompletion(undefined)).
    if rem == 0.0 {
        closed := runtime.IteratorClose(env, t, HIter, HErr, HScratch, false, word.Undefined)
        if word.IsSentinel(closed) {
            return HelperStep.Abrupt(sentinel: closed)
        }
        return HelperStep.Done
    }
    // 10.b.ii. If remaining != +inf, set remaining to remaining - 1.
    if rem != stdmath.Inf {
        StoreAux(env, t, HSelf, rem - 1.0)
    }
    // 10.b.iii. Let value be ? IteratorStepValue(iterated).
    step := runtime.IteratorStepValue(env, t, HIter, HNext, HVal, HScratch)
    if step != runtime.IterStep.Value {
        return FromIterStep(step)
    }
    // 10.b.v. Yield value.
    return HelperStep.Yield
}

/// Lazy generator body for `Iterator.prototype.drop` (27.1.3.3.3 step 10).
StepDrop(env: mut runtime.Env, t: &runtime.Temps): HelperStep {
    var poll_i: u64 = 0
    // 10.b. Repeat, while remaining > 0:
    for value.NumberValue(LoadAux(env, t, HSelf)) > 0.0 {
        p := Poll(env, poll_i)
        if word.IsSentinel(p) {
            return HelperStep.Abrupt(sentinel: p)
        }
        poll_i = poll_i +% 1
        // 10.b.i. If remaining != +inf, set remaining to remaining - 1.
        rem: f64 = value.NumberValue(LoadAux(env, t, HSelf))
        if rem != stdmath.Inf {
            StoreAux(env, t, HSelf, rem - 1.0)
        }
        // 10.b.ii. Let next be ? IteratorStep(iterated) (does not read .value).
        step := runtime.IteratorStep(env, t, HIter, HNext, HScratch)
        if step != runtime.IterStep.Value {
            return FromIterStep(step)
        }
    }
    // 10.c. Repeat: i. Let value be ? IteratorStepValue(iterated). iii. Yield value.
    step := runtime.IteratorStepValue(env, t, HIter, HNext, HVal, HScratch)
    if step != runtime.IterStep.Value {
        return FromIterStep(step)
    }
    return HelperStep.Yield
}

/// Lazy generator body for `Iterator.prototype.flatMap` (27.1.3.3.7 step 5).
StepFlatMap(env: mut runtime.Env, t: &runtime.Temps, inner_alive: bool): HelperStep {
    var alive := inner_alive
    var poll_i: u64 = 0
    for {
        p := Poll(env, poll_i)
        if word.IsSentinel(p) {
            return HelperStep.Abrupt(sentinel: p)
        }
        poll_i = poll_i +% 1
        if alive {
            // 5.b.vii.1-2. Let innerValue be Completion(IteratorStepValue(innerIterator)).
            inner_step := runtime.IteratorStepValue(env, t, HInnerIter, HInnerNext, HVal, HScratch)
            if inner_step == runtime.IterStep.Value {
                return HelperStep.Yield
            }
            alive = false
            StoreTag(env, t, HSelf, EncodeHelperTag(HelperFlatMap, GenExecuting, false))
            ClearInnerState(env, t, HSelf)
            if inner_step == runtime.IterStep.Term {
                return HelperStep.Abrupt(sentinel: word.Term)
            }
            if inner_step == runtime.IterStep.Throw {
                // 5.b.vii.2.b. If innerValue is abrupt, return ? IteratorClose(iterated, innerValue).
                return HelperStep.Abrupt(sentinel: runtime.IteratorClose(env, t, HIter, HErr, HScratch, true, word.Undefined))
            }
        }
        // 5.b.i. Let value be ? IteratorStepValue(iterated).
        outer_step := runtime.IteratorStepValue(env, t, HIter, HNext, HVal, HScratch)
        if outer_step != runtime.IterStep.Value {
            return FromIterStep(outer_step)
        }
        // 5.b.iii. Let mapped be Completion(Call(mapper, undefined, « value, F(counter) »)).
        args := [t.Load(&*env.vs, HVal), LoadAux(env, t, HSelf)]
        t.Store(mut *env.vs, HVal, runtime.Call(env, t.Load(&*env.vs, HCb), word.Undefined, &args))
        // 5.b.iv. IfAbruptCloseIterator(mapped, iterated).
        if word.IsSentinel(t.Load(&*env.vs, HVal)) {
            return HelperStep.Abrupt(sentinel: runtime.IfAbruptCloseIterator(env, t, HIter, HErr, HScratch, t.Load(&*env.vs, HVal)))
        }
        next_count: f64 = value.NumberValue(LoadAux(env, t, HSelf)) + 1.0
        StoreAux(env, t, HSelf, next_count)
        // 5.b.v. Let innerIterator be Completion(GetIteratorFlattenable(mapped, reject-primitives)).
        fl := GetIteratorFlattenable(env, t, HVal, false, HInnerIter, HInnerNext, HScratch)
        // 5.b.vi. IfAbruptCloseIterator(innerIterator, iterated).
        if word.IsSentinel(fl) {
            return HelperStep.Abrupt(sentinel: runtime.IfAbruptCloseIterator(env, t, HIter, HErr, HScratch, fl))
        }
        alive = true
        StoreTag(env, t, HSelf, EncodeHelperTag(HelperFlatMap, GenExecuting, true))
        _ = StoreHelperSlotFrom(env, t, HSelf, SlotInnerIter, HInnerIter)
        _ = StoreHelperSlotFrom(env, t, HSelf, SlotInnerNext, HInnerNext)
    }
}

// ECMA-262 27.1.2.1.2 %IteratorHelperPrototype%.return (sec-%iteratorhelperprototype%.return)
/// `%IteratorHelperPrototype%.return()`: closes underlying (and active inner) iterators and transitions to completed.
export IteratorHelperReturn(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, HCells, HelperReturnIn)
}

HelperReturnIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, HSelf, runtime.ThisArg(&*env, fp))
    // 1-2. Let O be this value; RequireInternalSlot(O, [[UnderlyingIterators]]).
    tag := RequireIteratorHelper(env, t, HSelf) else {
        return word.Exc
    }
    state := TagState(tag)
    if state == GenExecuting {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Generator is already executing")
    }
    if state == GenCompleted {
        t.Store(mut *env.vs, HVal, word.Undefined)
        return runtime.CreateIterResultIn(env, t, HVal, HScratch, true)
    }
    kind := TagKind(tag)
    inner_alive := TagInnerAlive(tag)
    t.Store(mut *env.vs, HIter, LoadStateSlot(env, t, HSelf, SlotIter, HelperStateSlots))
    if inner_alive {
        t.Store(mut *env.vs, HInnerIter, LoadStateSlot(env, t, HSelf, SlotInnerIter, HelperStateSlots))
    }
    if kind == HelperConcat {
        return ReturnConcat(env, t, inner_alive)
    }
    if IsZip(kind) {
        return ReturnZip(env, t, kind, state)
    }
    // 4. If O.[[GeneratorState]] is suspendedStart: set completed, IteratorCloseAll(underlying), return done.
    if state == GenSuspendedStart {
        StoreTag(env, t, HSelf, EncodeHelperTag(kind, GenCompleted, false))
        ClearHelperState(env, t, HSelf)
        closed := runtime.IteratorClose(env, t, HIter, HErr, HScratch, false, word.Undefined)
        if word.IsSentinel(closed) {
            return closed
        }
        t.Store(mut *env.vs, HVal, word.Undefined)
        return runtime.CreateIterResultIn(env, t, HVal, HScratch, true)
    }
    // 5-6. GeneratorResumeAbrupt(O, ReturnCompletion(undefined)): mark executing while closing inner then outer.
    StoreTag(env, t, HSelf, EncodeHelperTag(kind, GenExecuting, false))
    if kind == HelperFlatMap && inner_alive {
        // 27.1.3.3.7 5.b.vii.3.b: backupCompletion = IteratorClose(innerIterator, completion);
        // IfAbruptCloseIterator(backupCompletion, iterated).
        backup := runtime.IteratorClose(env, t, HInnerIter, HErr, HScratch, false, word.Undefined)
        if word.IsSentinel(backup) {
            t.Store(mut *env.vs, HVal, runtime.IfAbruptCloseIterator(env, t, HIter, HErr, HScratch, backup))
            StoreTag(env, t, HSelf, EncodeHelperTag(kind, GenCompleted, false))
            ClearHelperState(env, t, HSelf)
            return t.Load(&*env.vs, HVal)
        }
    }
    t.Store(mut *env.vs, HVal, runtime.IteratorClose(env, t, HIter, HErr, HScratch, false, word.Undefined))
    StoreTag(env, t, HSelf, EncodeHelperTag(kind, GenCompleted, false))
    ClearHelperState(env, t, HSelf)
    if word.IsSentinel(t.Load(&*env.vs, HVal)) {
        return t.Load(&*env.vs, HVal)
    }
    t.Store(mut *env.vs, HVal, word.Undefined)
    return runtime.CreateIterResultIn(env, t, HVal, HScratch, true)
}
