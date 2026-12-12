// Why: Eager consumers must close the iterator on conversion errors and early matches only.
// What: Iterator.prototype.includes and Iterator.prototype.join.
// How: Validate options before getting next, keep the iterator and all live values in Temps,
// and reuse the array string builder for balanced concatenation across collection points.

import builtins.array
import oct_heap.roots
import oct_heap.word
import oct_object.value
import runtime
import stdmath = std.math

const MaxIteratorCount: f64 = 9_007_199_254_740_991.0
const JoinStackReserve: u64 = 32_768
const IteratorJoinCells: u64 = ECells + array.BuilderCells

// ECMA-262 27.1.3.3.9 Iterator.prototype.includes (sec-iterator.prototype.includes)
/// Consume a direct iterator until a SameValueZero match, skipping the requested prefix.
export IteratorProtoIncludes(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, ECells, IncludesIn)
}

IncludesIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    receiver := runtime.ThisArg(&*env, fp)
    if !word.IsObject(receiver) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Iterator.prototype.includes requires an object")
    }
    t.Store(mut *env.vs, EIter, receiver)
    t.Store(mut *env.vs, EAcc, runtime.Arg(&*env, fp, 0))
    // Steps 4-7. skippedElements is never coerced, including when it is an object.
    count := runtime.Arg(&*env, fp, 1)
    var skip := 0.0
    if !word.IsUndefined(count) {
        if !word.IsNumber(count) {
            return CloseWithError(env, t, runtime.ErrorKind.TypeError, "Expected an integral number of skipped elements")
        }
        skip = value.NumberValue(count)
        if !stdmath.IsInf(skip) && skip != ToIntegerOrInfinityDouble(skip) {
            return CloseWithError(env, t, runtime.ErrorKind.TypeError, "Expected an integral number of skipped elements")
        }
        if skip < 0.0 || (skip > MaxIteratorCount && !stdmath.IsInf(skip)) {
            return CloseWithError(env, t, runtime.ErrorKind.RangeError, "Invalid number of skipped elements")
        }
    }
    next := runtime.GetIteratorDirect(env, t, EIter, ENext)
    if word.IsSentinel(next) {
        return next
    }
    var i: u64 = 0
    for {
        if Poll(env, i) == word.Term {
            return word.Term
        }
        step := runtime.IteratorStepValue(env, t, EIter, ENext, EVal, EScratch)
        if step != runtime.IterStep.Value {
            return if step == runtime.IterStep.Done { word.False } else if step == runtime.IterStep.Term { word.Term } else { word.Exc }
        }
        // Read .value even when skipping. +Infinity consumes the entire source.
        if Cast[f64](i) >= skip {
            eq := runtime.SameValueZero(env, t.Load(&*env.vs, EVal), t.Load(&*env.vs, EAcc))
            if word.IsSentinel(eq) {
                return eq
            }
            if eq == word.True {
                return runtime.IteratorClose(env, t, EIter, EErr, EScratch, false, word.True)
            }
        }
        i = i +% 1
    }
}

CloseWithError(env: mut runtime.Env, t: &runtime.Temps, kind: runtime.ErrorKind, message: str): word.Value {
    err := runtime.ThrowIn(env, kind, message)
    return runtime.IfAbruptCloseIterator(env, t, EIter, EErr, EScratch, err)
}

// ECMA-262 27.1.3.3.10 Iterator.prototype.join (sec-iterator.prototype.join)
/// Convert the separator once, then concatenate the successive string values.
export IteratorProtoJoin(env: mut runtime.Env, fp: u64): word.Value {
    var hr := roots.Heap.New(mut *env.s.agent_cx, env.pk) else {
        return runtime.InternalIn(env)
    }
    if word.IsSentinel(runtime.CheckStack(mut hr, JoinStackReserve)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Maximum call stack size exceeded")
    }
    return runtime.WithTemps(env, fp, 1, IteratorJoinCells, JoinIn)
}

JoinIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    receiver := runtime.ThisArg(&*env, fp)
    if !word.IsObject(receiver) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Iterator.prototype.join requires an object")
    }
    t.Store(mut *env.vs, EIter, receiver)
    sep := runtime.Arg(&*env, fp, 0)
    str_sep := if word.IsUndefined(sep) { array.AtomString(env, ",") } else { runtime.ToString(env, sep) }
    if word.IsSentinel(str_sep) {
        return runtime.IfAbruptCloseIterator(env, t, EIter, EErr, EScratch, str_sep)
    }
    t.Store(mut *env.vs, EAcc, str_sep)
    next := runtime.GetIteratorDirect(env, t, EIter, ENext)
    if word.IsSentinel(next) {
        return next
    }
    var builder := array.NewRootedBuilder(t, ECells)
    var i: u64 = 0
    for {
        if Poll(env, i) == word.Term {
            return word.Term
        }
        step := runtime.IteratorStepValue(env, t, EIter, ENext, EVal, EScratch)
        if step == runtime.IterStep.Done {
            return builder.Finish(env)
        }
        if step != runtime.IterStep.Value {
            return if step == runtime.IterStep.Term { word.Term } else { word.Exc }
        }
        if i != 0 {
            r := builder.Str(env, t.Load(&*env.vs, EAcc))
            if word.IsSentinel(r) {
                return r
            }
        }
        elem := t.Load(&*env.vs, EVal)
        if !word.IsUndefinedOrNull(elem) {
            text := runtime.ToString(env, elem)
            if word.IsSentinel(text) {
                return runtime.IfAbruptCloseIterator(env, t, EIter, EErr, EScratch, text)
            }
            r := builder.Str(env, text)
            if word.IsSentinel(r) {
                return r
            }
        }
        i = i +% 1
    }
}
