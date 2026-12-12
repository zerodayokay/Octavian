// Why: Iterator.concat observes each iterator method immediately but opens sources lazily.
// What: IteratorConcat, StepConcat and ReturnConcat.
// How: Save the iterable and its method in a private list, retire each pair as it opens,
// and keep only the active iterator record in the helper's two inner slots.

import oct_heap.word
import oct_object.value
import runtime

const ConcatPair: u32 = 2
const MaxConcatInputs: u32 = 0xffff_ffff / ConcatPair

// ECMA-262 27.1.3.2.1 Iterator.concat (sec-iterator.concat)
/// Validate the inputs from left to right once. A failed getter cannot close a future source.
export IteratorConcat(env: mut runtime.Env, fp: u64): word.Value {
    count := runtime.ArgCount(&*env, fp)
    if count > MaxConcatInputs {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Too many iterables")
    }
    t := runtime.Reserve(env, fp, 0, ECells) else { return word.Exc }
    defer runtime.Release(env, t)
    if !runtime.NewListIn(env, &t, EIter) {
        return word.Exc
    }
    sym := SymbolIteratorIndex(env) else {
        return runtime.InternalIn(env)
    }
    for i in 0..count {
        if Poll(env, u64(i)) == word.Term {
            return word.Term
        }
        t.Store(mut *env.vs, EVal, runtime.Arg(&*env, fp, i))
        if !word.IsObject(t.Load(&*env.vs, EVal)) {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Iterator.concat requires iterable objects")
        }
        method := GetMethodSymbol(env, &t, EVal, sym, EScratch)
        if word.IsSentinel(method) {
            return method
        }
        if word.IsUndefined(method) {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Missing iterator method")
        }
        off := i *% ConcatPair
        if !runtime.SetItemIn(env, &t, EIter, off, t.Load(&*env.vs, EVal)) ||
            !runtime.SetItemIn(env, &t, EIter, off +% 1, t.Load(&*env.vs, EScratch)) {
            return word.Exc
        }
    }
    t.Store(mut *env.vs, ENext, CountWord(u64(count)))
    return CreateIteratorHelper(env, &t, HelperConcat, EIter, ENext, none, 0.0, EAcc)
}

OpenConcatSource(env: mut runtime.Env, t: &runtime.Temps, index: u32): word.Value {
    off := index *% ConcatPair
    t.Store(mut *env.vs, HVal, runtime.ItemIn(env, t, HIter, off))
    t.Store(mut *env.vs, HScratch, runtime.ItemIn(env, t, HIter, off +% 1))
    iter := runtime.Call0(env, t.Load(&*env.vs, HScratch), t.Load(&*env.vs, HVal))
    if word.IsSentinel(iter) {
        return iter
    }
    if !word.IsObject(iter) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Iterator method must return an object")
    }
    t.Store(mut *env.vs, HInnerIter, iter)
    next := runtime.GetIteratorDirect(env, t, HInnerIter, HInnerNext)
    if word.IsSentinel(next) {
        return next
    }
    // Release references to consumed iterables, including when the next one is infinite.
    if !runtime.SetItemIn(env, t, HIter, off, word.Undefined) ||
        !runtime.SetItemIn(env, t, HIter, off +% 1, word.Undefined) ||
        !StoreHelperSlotFrom(env, t, HSelf, SlotInnerIter, HInnerIter) ||
        !StoreHelperSlotFrom(env, t, HSelf, SlotInnerNext, HInnerNext) {
        return runtime.InternalIn(env)
    }
    StoreAux(env, t, HSelf, f64(index +% 1))
    StoreTag(env, t, HSelf, EncodeHelperTag(HelperConcat, GenExecuting, true))
    return word.Undefined
}

StepConcat(env: mut runtime.Env, t: &runtime.Temps, inner_alive: bool): HelperStep {
    var alive := inner_alive
    for {
        if !alive {
            index := value.NumberValue(LoadAux(env, t, HSelf))
            count := value.NumberValue(t.Load(&*env.vs, HNext))
            if index >= count {
                return HelperStep.Done
            }
            if !(index >= 0.0 && index < f64(MaxConcatInputs)) {
                return HelperStep.Abrupt(sentinel: runtime.InternalIn(env))
            }
            source := Cast[u32](index)
            if Poll(env, u64(source)) == word.Term {
                return HelperStep.Abrupt(sentinel: word.Term)
            }
            opened := OpenConcatSource(env, t, source)
            if word.IsSentinel(opened) {
                return HelperStep.Abrupt(sentinel: opened)
            }
        }
        step := runtime.IteratorStepValue(env, t, HInnerIter, HInnerNext, HVal, HScratch)
        if step == runtime.IterStep.Value {
            return HelperStep.Yield
        }
        if step != runtime.IterStep.Done {
            return FromIterStep(step)
        }
        ClearInnerState(env, t, HSelf)
        alive = false
    }
}

ReturnConcat(env: mut runtime.Env, t: &runtime.Temps, inner_alive: bool): word.Value {
    StoreTag(env, t, HSelf, EncodeHelperTag(HelperConcat, GenExecuting, false))
    if inner_alive {
        t.Store(mut *env.vs, HVal, runtime.IteratorClose(env, t, HInnerIter, HErr, HScratch, false, word.Undefined))
    }
    StoreTag(env, t, HSelf, EncodeHelperTag(HelperConcat, GenCompleted, false))
    ClearHelperState(env, t, HSelf)
    if word.IsSentinel(t.Load(&*env.vs, HVal)) {
        return t.Load(&*env.vs, HVal)
    }
    t.Store(mut *env.vs, HVal, word.Undefined)
    return runtime.CreateIterResultIn(env, t, HVal, HScratch, true)
}
