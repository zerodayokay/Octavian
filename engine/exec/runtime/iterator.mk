// Why: ECMA-262 iterator protocol operations drive synchronous iteration and abrupt
// iterator closing safely across user script calls and GC collections.
// What: IterStep, GetIterator, IteratorNext, IteratorStep, IteratorStepValue,
// IteratorClose, and IfAbruptCloseIterator.
// How: passes Temps slots for iterator, next method, value, and error state so no raw
// object references span Call, GetProperty, or allocation points.

import oct_heap.word
import oct_object.prop

// ECMA-262 27.1.3.3.18 Iterator.prototype [ %Symbol.iterator% ] (sec-iterator.prototype-%symbol.iterator%)
/// The self-returning method shared by synchronous and asynchronous iterator prototypes.
export IteratorSelfNative(env: mut Env, fp: u64): word.Value {
    // 1. Return the this value.
    return ThisArg(&*env, fp)
}

/// Outcome of `IteratorStep` (7.4.9) and `IteratorStepValue` (7.4.10).
export enum IterStep {
    Value
    Done
    Throw
    Term
}

/// Unboxed next result. Only IteratorStepValue can consume it directly.
/// Explicit calls to next must always create a fresh JavaScript object.
export struct IteratorItem {
    export done: bool
    export value: word.Value
}

/// A builtin step cannot allocate, call script or retain either word.
/// Decline before changing the iterator whenever a normal call is needed.
export type IteratorStepFn = fn(mut Env, word.Value, word.Value): ?IteratorItem

BuiltinStep(env: mut Env, iter: word.Value, next: word.Value): ?IteratorItem {
    advance := env.natives.iterator_step else { return none }
    if !word.IsObject(iter) || !word.IsObject(next) || TermPending(&*env) {
        return none
    }
    return advance(env, iter, next)
}

// ECMA-262 7.4.4 GetIterator (sec-getiterator)
/// Resolves sync iterator for `t[obj_slot]` via `%Symbol.iterator%`, storing the iterator object in `t[iter_slot]`
/// and its `.next` method in `t[next_slot]` (`t[scratch_slot]` roots the method). Returns `word.Undefined` on
/// success, else `word.Exc` or `word.Term`.
export GetIterator(env: mut Env, t: &Temps, obj_slot: u64, iter_slot: u64, next_slot: u64, scratch_slot: u64): word.Value {
    if TermPending(&*env) {
        return word.Term
    }
    // %Symbol.iterator% missing on Env cannot look up an iterator method.
    if env.names.iterator == 0 {
        return ThrowIn(env, ErrorKind.TypeError, "Value is not iterable")
    }
    // 1. If hint is not present, set hint to sync.
    // 2. Let method be ? GetMethod(obj, %Symbol.iterator%).
    sym_key := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), env.names.iterator))
    t.Store(mut *env.vs, scratch_slot, GetV(env, t.Load(&*env.vs, obj_slot), sym_key) else err {
        Fault(env, err)
    })
    if word.IsSentinel(t.Load(&*env.vs, scratch_slot)) {
        return t.Load(&*env.vs, scratch_slot)
    }
    if word.IsUndefinedOrNull(t.Load(&*env.vs, scratch_slot)) {
        return ThrowIn(env, ErrorKind.TypeError, "Value is not iterable")
    }
    if !IsCallable(env, t.Load(&*env.vs, scratch_slot)) {
        return ThrowIn(env, ErrorKind.TypeError, "Symbol.iterator is not a function")
    }
    // 3. Return ? GetIteratorFromMethod(obj, method).
    return GetIteratorFromMethod(env, t, obj_slot, scratch_slot, iter_slot, next_slot)
}

// ECMA-262 7.4.3 GetIteratorFromMethod (sec-getiteratorfrommethod)
/// Calls the supplied method once, rooting its iterator and next method in the given slots.
export GetIteratorFromMethod(env: mut Env, t: &Temps, obj_slot: u64, method_slot: u64, iter_slot: u64, next_slot: u64): word.Value {
    // 1. Let iterator be ? Call(method, obj).
    iterator := Call0(env, t.Load(&*env.vs, method_slot), t.Load(&*env.vs, obj_slot))
    if word.IsSentinel(iterator) {
        return iterator
    }
    // 2. If iterator is not an Object, throw a TypeError exception.
    if !word.IsObject(iterator) {
        return ThrowIn(env, ErrorKind.TypeError, "Iterator result is not an object")
    }
    t.Store(mut *env.vs, iter_slot, iterator)
    // 3. Return ? GetIteratorDirect(iterator).
    return GetIteratorDirect(env, t, iter_slot, next_slot)
}

// ECMA-262 7.4.2 GetIteratorDirect (sec-getiteratordirect)
/// Completes an iterator record by reading next exactly once.
export GetIteratorDirect(env: mut Env, t: &Temps, iter_slot: u64, next_slot: u64): word.Value {
    // 1. Let nextMethod be ? Get(obj, "next").
    next_fn := GenericGetNamed(env, t.Load(&*env.vs, iter_slot), env.names.iter_next)
    if word.IsSentinel(next_fn) {
        return next_fn
    }
    // 2-3. Return Iterator Record { [[Iterator]]: iterator, [[NextMethod]]: nextMethod, [[Done]]: false }.
    t.Store(mut *env.vs, next_slot, next_fn)
    return word.Undefined
}

// ECMA-262 7.4.6 IteratorNext (sec-iteratornext)
/// Calls `t[next_slot]` on `t[iter_slot]` (passing `t[value_slot]` when `has_value` is true) and checks that the
/// result is an Object. Returns the result object, or `word.Exc` / `word.Term`.
export IteratorNext(env: mut Env, t: &Temps, iter_slot: u64, next_slot: u64, has_value: bool, value_slot: u64): word.Value {
    if TermPending(&*env) {
        return word.Term
    }
    var result := word.Undefined
    // 1. If value is not present, then a. Let result be ? Call(iteratorRecord.[[NextMethod]], iteratorRecord.[[Iterator]]).
    if !has_value {
        result = Call0(env, t.Load(&*env.vs, next_slot), t.Load(&*env.vs, iter_slot))
    } else {
        // 2. Else, a. Let result be ? Call(iteratorRecord.[[NextMethod]], iteratorRecord.[[Iterator]], « value »).
        args := [t.Load(&*env.vs, value_slot)]
        result = CallFunction(env, t.Load(&*env.vs, next_slot), t.Load(&*env.vs, iter_slot), &args)
    }
    return CheckIteratorResult(env, result)
}

// IteratorNext step 3, yield* and AsyncIteratorClose validate the result
// of the method call, after awaiting it for an async iterator.
CheckIteratorResult(env: mut Env, result: word.Value): word.Value {
    if word.IsSentinel(result) {
        return result
    }
    if !word.IsObject(result) {
        return ThrowIn(env, ErrorKind.TypeError, "Iterator result is not an object")
    }
    // 4. Return result.
    return result
}

// ECMA-262 7.4.9 IteratorStep (sec-iteratorstep)
/// Advances `t[iter_slot]` via `t[next_slot]`, storing the intermediate IteratorResult object in `t[scratch_slot]`.
export IteratorStep(env: mut Env, t: &Temps, iter_slot: u64, next_slot: u64, scratch_slot: u64): IterStep {
    // 1. Let result be ? IteratorNext(iteratorRecord).
    res := IteratorNext(env, t, iter_slot, next_slot, false, iter_slot)
    if res == word.Term {
        return IterStep.Term
    }
    if word.IsSentinel(res) {
        return IterStep.Throw
    }
    t.Store(mut *env.vs, scratch_slot, res)
    // 2. Let done be Completion(IteratorComplete(result)).
    done_atom := env.names.iter_done
    done := GenericGetNamed(env, t.Load(&*env.vs, scratch_slot), done_atom)
    if done == word.Term {
        return IterStep.Term
    }
    if word.IsSentinel(done) {
        return IterStep.Throw
    }
    // 3. If done is true, return done.
    if ToBoolean(env, done) == word.True {
        return IterStep.Done
    }
    // 4. Return result.
    return IterStep.Value
}

// ECMA-262 7.4.10 IteratorStepValue (sec-iteratorstepvalue)
/// Steps `t[iter_slot]` via `t[next_slot]`, storing the yielded `.value` in `t[val_slot]` (`t[scratch_slot]` roots
/// the intermediate IteratorResult object).
export IteratorStepValue(env: mut Env, t: &Temps, iter_slot: u64, next_slot: u64, val_slot: u64, scratch_slot: u64): IterStep {
    if item := BuiltinStep(env, t.Load(&*env.vs, iter_slot), t.Load(&*env.vs, next_slot)) {
        if item.done {
            return IterStep.Done
        }
        t.Store(mut *env.vs, val_slot, item.value)
        return IterStep.Value
    }
    return CallStepValue(env, t, iter_slot, next_slot, val_slot, scratch_slot)
}

CallStepValue(env: mut Env, t: &Temps, iter_slot: u64, next_slot: u64, val_slot: u64, scratch_slot: u64): IterStep {
    // 1-4. Let result be ? IteratorStep(iteratorRecord). If done, return done.
    step := IteratorStep(env, t, iter_slot, next_slot, scratch_slot)
    if step != IterStep.Value {
        return step
    }
    // 5-7. Let value be Completion(IteratorValue(result)).
    val_atom := env.names.iter_value
    val := GenericGetNamed(env, t.Load(&*env.vs, scratch_slot), val_atom)
    if val == word.Term {
        return IterStep.Term
    }
    if word.IsSentinel(val) {
        return IterStep.Throw
    }
    t.Store(mut *env.vs, val_slot, val)
    return IterStep.Value
}

// ECMA-262 7.4.11 IteratorClose (sec-iteratorclose)
/// Closes `t[iter_slot]` on normal/early completion (`is_throw = false`, returning `normal_val`) or abrupt
/// exception (`is_throw = true`, preserving the pending exception in `t[err_slot]`); `t[ret_slot]` roots `.return`.
export IteratorClose(env: mut Env, t: &Temps, iter_slot: u64, err_slot: u64, ret_slot: u64, is_throw: bool, normal_val: word.Value): word.Value {
    // 1-2. Assert iterator is an Object and capture completion.
    t.Store(mut *env.vs, err_slot, normal_val)
    if is_throw {
        t.Store(mut *env.vs, err_slot, TakePending(env))
    }
    // 3. Let innerResult be Completion(GetMethod(iterator, "return")).
    ret_atom := env.names.iter_return
    ret_fn := GenericGetNamed(env, t.Load(&*env.vs, iter_slot), ret_atom)
    if word.IsSentinel(ret_fn) {
        if ret_fn == word.Term {
            return word.Term
        }
        if is_throw {
            env.s.agent_cx.pending = t.Load(&*env.vs, err_slot)
            return word.Exc
        }
        return ret_fn
    }
    // 4.a-b. If return is undefined, return ? completion.
    if word.IsUndefinedOrNull(ret_fn) {
        if is_throw {
            env.s.agent_cx.pending = t.Load(&*env.vs, err_slot)
            return word.Exc
        }
        return t.Load(&*env.vs, err_slot)
    }
    t.Store(mut *env.vs, ret_slot, ret_fn)
    if !IsCallable(env, t.Load(&*env.vs, ret_slot)) {
        if is_throw {
            env.s.agent_cx.pending = t.Load(&*env.vs, err_slot)
            return word.Exc
        }
        return ThrowIn(env, ErrorKind.TypeError, "Iterator .return is not a function")
    }
    // 4.c. Set innerResult to Completion(Call(return, iterator)).
    inner := Call0(env, t.Load(&*env.vs, ret_slot), t.Load(&*env.vs, iter_slot))
    // 5. If completion is a throw completion, return ? completion.
    if is_throw {
        if inner == word.Term {
            return word.Term
        }
        env.s.agent_cx.pending = t.Load(&*env.vs, err_slot)
        return word.Exc
    }
    // 6. If innerResult is a throw completion, return ? innerResult.
    if word.IsSentinel(inner) {
        return inner
    }
    // 7. If innerResult.[[Value]] is not an Object, throw a TypeError exception.
    if !word.IsObject(inner) {
        return ThrowIn(env, ErrorKind.TypeError, "Iterator .return result is not an object")
    }
    // 8. Return ? completion.
    return t.Load(&*env.vs, err_slot)
}

// ECMA-262 7.4.13 IfAbruptCloseIterator (sec-ifabruptcloseiterator)
/// Closes `t[iter_slot]` on abrupt `sentinel` (`word.Exc` or `word.Term`), preserving `word.Term` or the original
/// thrown exception.
export IfAbruptCloseIterator(env: mut Env, t: &Temps, iter_slot: u64, err_slot: u64, ret_slot: u64, sentinel: word.Value): word.Value {
    if sentinel == word.Term {
        return word.Term
    }
    return IteratorClose(env, t, iter_slot, err_slot, ret_slot, true, word.Undefined)
}
