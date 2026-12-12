// Why: A lazy iterator can request a very large group even when its input is short.
// What: Iterator.prototype.chunks and Iterator.prototype.windows, including allow-partial.
// How: Read only as many values as needed. Chunks yield their own arrays. Windows retain
// a private circular buffer and publish a fresh snapshot for each full window.

import builtins.array
import oct_heap.word
import oct_object.value
import runtime
import stdmath = std.math

const GroupMaxSize: f64 = 4_294_967_295.0

// ECMA-262 27.1.3.3.1 Iterator.prototype.chunks (sec-iterator.prototype.chunks)
/// Group successive input elements, including a final short chunk.
export IteratorProtoChunks(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, ECells, ChunksIn)
}

ChunksIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return GroupIn(env, fp, t, false)
}

// ECMA-262 27.1.3.3.16 Iterator.prototype.windows (sec-iterator.prototype.windows)
/// Slide a window by one input element at a time.
export IteratorProtoWindows(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, ECells, WindowsIn)
}

WindowsIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return GroupIn(env, fp, t, true)
}

GroupIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, windows: bool): word.Value {
    obj := runtime.ThisArg(&*env, fp)
    if !word.IsObject(obj) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Grouping requires an iterator object")
    }
    t.Store(mut *env.vs, EIter, obj)
    // Steps 4-5. Sizes are integral Numbers, without ToNumber or ToInteger rounding.
    count := runtime.Arg(&*env, fp, 0)
    if !word.IsNumber(count) {
        return CloseWithError(env, t, runtime.ErrorKind.TypeError, "Expected an integral group size")
    }
    width := value.NumberValue(count)
    if stdmath.IsInf(width) || width != ToIntegerOrInfinityDouble(width) {
        return CloseWithError(env, t, runtime.ErrorKind.TypeError, "Expected an integral group size")
    }
    if width < 1.0 || width > GroupMaxSize {
        return CloseWithError(env, t, runtime.ErrorKind.RangeError, "Group size is outside the array length range")
    }
    var kind := if windows { HelperWindows } else { HelperChunks }
    if windows && !word.IsUndefined(runtime.Arg(&*env, fp, 1)) {
        partial := array.AtomString(env, "allow-partial")
        if word.IsSentinel(partial) {
            return partial
        }
        eq := runtime.IsStrictlyEqual(env, runtime.Arg(&*env, fp, 1), partial)
        if word.IsSentinel(eq) {
            return eq
        }
        if eq == word.True {
            kind = HelperPartialWindows
        } else {
            full := array.AtomString(env, "only-full")
            if word.IsSentinel(full) {
                return full
            }
            valid := runtime.IsStrictlyEqual(env, runtime.Arg(&*env, fp, 1), full)
            if word.IsSentinel(valid) {
                return valid
            }
            if valid != word.True {
                return CloseWithError(env, t, runtime.ErrorKind.TypeError, "Invalid undersized window mode")
            }
        }
    }
    next := runtime.GetIteratorDirect(env, t, EIter, ENext)
    if word.IsSentinel(next) {
        return next
    }
    return CreateIteratorHelper(env, t, kind, EIter, ENext, none, width, EAcc)
}

// Fill the first window or the next independent chunk. An undersized result
// has already observed done. A later return must never close that source again.
FillGroup(env: mut runtime.Env, t: &runtime.Temps, kind: u8, width: u32): HelperStep {
    if !runtime.NewListIn(env, t, HCb) {
        return HelperStep.Abrupt(sentinel: word.Exc)
    }
    for i in 0..width {
        if Poll(env, u64(i)) == word.Term {
            return HelperStep.Abrupt(sentinel: word.Term)
        }
        step := runtime.IteratorStepValue(env, t, HIter, HNext, HVal, HScratch)
        if step != runtime.IterStep.Value {
            if step == runtime.IterStep.Done && i != 0 && kind != HelperWindows {
                t.Store(mut *env.vs, HVal, t.Load(&*env.vs, HCb))
                return HelperStep.LastYield
            }
            return FromIterStep(step)
        }
        if !runtime.SetItemIn(env, t, HCb, i, t.Load(&*env.vs, HVal)) {
            return HelperStep.Abrupt(sentinel: word.Exc)
        }
    }
    if kind == HelperChunks {
        t.Store(mut *env.vs, HVal, t.Load(&*env.vs, HCb))
        return HelperStep.Yield
    }
    if !StoreHelperSlotFrom(env, t, HSelf, SlotCallback, HCb) {
        return HelperStep.Abrupt(sentinel: runtime.InternalIn(env))
    }
    return YieldWindow(env, t, width, 0)
}

// SlotCallback holds the private window. SlotInnerNext holds its oldest index.
// A window advances only after a successful IteratorStepValue.
StepGroup(env: mut runtime.Env, t: &runtime.Temps, kind: u8): HelperStep {
    size := value.NumberValue(LoadAux(env, t, HSelf))
    if !(size >= 1.0 && size <= GroupMaxSize) {
        return HelperStep.Abrupt(sentinel: runtime.InternalIn(env))
    }
    width := Cast[u32](size)
    if kind == HelperChunks || word.IsUndefined(t.Load(&*env.vs, HCb)) {
        return FillGroup(env, t, kind, width)
    }
    step := runtime.IteratorStepValue(env, t, HIter, HNext, HVal, HScratch)
    if step != runtime.IterStep.Value {
        return FromIterStep(step)
    }
    position := value.NumberValue(LoadStateSlot(env, t, HSelf, SlotInnerNext, HelperStateSlots))
    if !(position >= 0.0 && position < f64(width)) {
        return HelperStep.Abrupt(sentinel: runtime.InternalIn(env))
    }
    oldest := Cast[u32](position)
    if !runtime.SetItemIn(env, t, HCb, oldest, t.Load(&*env.vs, HVal)) {
        return HelperStep.Abrupt(sentinel: word.Exc)
    }
    next := oldest +% 1
    return YieldWindow(env, t, width, if next < width { next } else { u32(0) })
}

YieldWindow(env: mut runtime.Env, t: &runtime.Temps, width: u32, oldest: u32): HelperStep {
    t.Store(mut *env.vs, HInnerNext, CountWord(u64(oldest)))
    if !StoreHelperSlotFrom(env, t, HSelf, SlotInnerNext, HInnerNext) {
        return HelperStep.Abrupt(sentinel: runtime.InternalIn(env))
    }
    if !runtime.NewListIn(env, t, HVal) {
        return HelperStep.Abrupt(sentinel: word.Exc)
    }
    var pos := oldest
    for i in 0..width {
        if Poll(env, u64(i)) == word.Term {
            return HelperStep.Abrupt(sentinel: word.Term)
        }
        if !runtime.SetItemIn(env, t, HVal, i, runtime.ItemIn(env, t, HCb, pos)) {
            return HelperStep.Abrupt(sentinel: word.Exc)
        }
        pos = pos +% 1
        if pos == width {
            pos = 0
        }
    }
    return HelperStep.Yield
}
