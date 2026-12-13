// The machine call boundary can carry one value. The opening operation
// produces two arbitrary JS values, so hold them in a private traced pair
// until the caller projects them. A step needs only one word: Hole stands
// for exhaustion and cannot be a value produced by JavaScript.

import oct_heap.word
import oct_object.closure

/// GetIterator at a native call site. The protocol is identical to Ray's,
/// including when next is looked up and what is rooted across its getter.
export OpenIteratorPair(env: mut Env, input: word.Value, self_ordinal: u32): word.Value {
    t := ReserveTopWith(env, &[input, word.Undefined, word.Undefined, word.Undefined]) else {
        return word.Exc
    }
    defer Release(env, t)
    if next := DirectIteratorNext(&*env, t.Load(&*env.vs, 0), self_ordinal) {
        t.Store(mut *env.vs, 1, t.Load(&*env.vs, 0))
        t.Store(mut *env.vs, 2, next)
    } else {
        r := GetIterator(env, &t, 0, 1, 2, 3)
        if word.IsSentinel(r) { return r }
    }
    var h := HeapOf(mut *env.s)
    size := closure.CaptureListBytes(2)
    pair := h.Alloc(size, closure.CaptureListLayout, 0) else err {
        return Fault(env, err)
    }
    // Load the two values from their roots only after the allocation.
    if !h.StoreRaw64(pair, size, closure.OffCaptureListCount, 2) ||
        !h.InitValue(pair, size, closure.CaptureListBytes(0), t.Load(&*env.vs, 1)) ||
        !h.InitValue(pair, size, closure.CaptureListBytes(1), t.Load(&*env.vs, 2)) {
        return InternalIn(env)
    }
    return word.EncodeObjectUnchecked(pair)
}

/// Return the yielded JS value, Hole for done, or the exact abrupt
/// completion. The iterator record's done flag lives in the caller.
export NativeIteratorStep(env: mut Env, args: []word.Value): word.Value {
    if args[2] == word.True {
        return word.Hole
    }
    if item := BuiltinStep(env, args[0], args[1]) {
        return if item.done { word.Hole } else { item.value }
    }
    t := ReserveTopWith(env, &[args[0], args[1], word.Undefined, word.Undefined]) else {
        return word.Exc
    }
    defer Release(env, t)
    return match CallStepValue(env, &t, 0, 1, 2, 3) {
        IterStep.Done { word.Hole }
        IterStep.Value { t.Load(&*env.vs, 2) }
        IterStep.Throw { word.Exc }
        IterStep.Term { word.Term }
    }
}
