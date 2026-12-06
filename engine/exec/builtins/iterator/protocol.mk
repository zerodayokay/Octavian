// Why: Implement shared ECMA-262 Clause 7.4 iterator protocol operations, interrupt polling, and `SetterThatIgnoresPrototypeProperties`.
// What: `Poll`, `InternAtom`, `GetNamedProp`, `Truthy`, `CountWord`, `ToIntegerOrInfinityDouble`, `GetMethodNamed`, `GetMethodSymbol`, `GetIteratorDirect`, `GetIteratorFlattenable`, `IterStep`, `IteratorStep`, `IteratorStepValue`, `IteratorClose`, `IfAbruptCloseIterator`, `CreateIteratorResultObject`, and `SetterThatIgnoresPrototypeProperties`.
// How: Polls the runtime interrupt word every 4,096 iterations in unbounded loops and stores every heap value surviving a `mut runtime.Env` call in `runtime.Temps`.

import oct_heap.word
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.value
import runtime
import stdmath = std.math

/// Iterations between interrupt polls.
const PollMask: u64 = 4095

/// Polls the interrupt word every 4,096 loop iterations: `word.Term` on termination, else `word.Undefined`.
export Poll(env: mut runtime.Env, i: u64): word.Value {
    if (i & PollMask) != PollMask {
        return word.Undefined
    }
    if runtime.TermPending(&*env) {
        return word.Term
    }
    return word.Undefined
}

/// Interns ASCII string `name` as an atom, or `none` with an internal error pending.
export InternAtom(env: mut runtime.Env, name: str): ?u32 {
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else {
        _ = runtime.InternalIn(env)
        return none
    }
    return some(atom)
}

/// Reads named property `name` from the object in `t[obj_slot]`: value or sentinel.
export GetNamedProp(env: mut runtime.Env, t: &runtime.Temps, obj_slot: u64, name: str): word.Value {
    atom := InternAtom(env, name) else {
        return word.Exc
    }
    return runtime.GenericGetNamed(env, t.Load(&*env.vs, obj_slot), atom)
}

/// Converts `v` to a boolean per ECMA-262 7.1.2 ToBoolean.
export Truthy(env: mut runtime.Env, v: word.Value): bool {
    return runtime.ToBoolean(env, v) == word.True
}

/// Converts integer count `n` (<= 2^53 - 1) to a Number word.
export CountWord(n: u64): word.Value {
    return value.FromNumber(Cast[f64](n))
}

/// `ToIntegerOrInfinity` on an already-converted finite/non-finite double `d` (7.1.5 steps 2-6).
export ToIntegerOrInfinityDouble(d: f64): f64 {
    if d != d || d == 0.0 {
        return 0.0
    }
    return if d < 0.0 { -stdmath.Floor(-d) } else { stdmath.Floor(d) }
}

// ECMA-262 7.3.10 GetMethod (sec-getmethod)
/// Looks up named method `name` on value `t[val_slot]` using `t[out_slot]` as a GC root: callable, `word.Undefined`, or a sentinel.
export GetMethodNamed(env: mut runtime.Env, t: &runtime.Temps, val_slot: u64, name: str, out_slot: u64): word.Value {
    // 1. Let func be ? GetV(V, P).
    t.Store(mut *env.vs, out_slot, GetNamedProp(env, t, val_slot, name))
    if word.IsSentinel(t.Load(&*env.vs, out_slot)) {
        return t.Load(&*env.vs, out_slot)
    }
    // 2. If func is either undefined or null, return undefined.
    if word.IsUndefinedOrNull(t.Load(&*env.vs, out_slot)) {
        return word.Undefined
    }
    // 3. If IsCallable(func) is false, throw a TypeError exception.
    if !runtime.IsCallable(env, t.Load(&*env.vs, out_slot)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Property is not a function")
    }
    // 4. Return func.
    return t.Load(&*env.vs, out_slot)
}

// ECMA-262 7.3.10 GetMethod (sec-getmethod)
/// Looks up symbol-keyed method `sym_idx` on value `t[val_slot]` using `t[out_slot]` as a GC root: callable, `word.Undefined`, or a sentinel.
export GetMethodSymbol(env: mut runtime.Env, t: &runtime.Temps, val_slot: u64, sym_idx: u32, out_slot: u64): word.Value {
    // 1. Let func be ? GetV(V, P).
    key := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), sym_idx))
    if word.IsObject(t.Load(&*env.vs, val_slot)) {
        t.Store(mut *env.vs, out_slot, runtime.GetProperty(env, word.RefIndex(t.Load(&*env.vs, val_slot)), key, t.Load(&*env.vs, val_slot)))
    } else if word.IsString(t.Load(&*env.vs, val_slot)) {
        sp := env.realm.GetIntrinsic(realm.IntrinsicId.StringProto)
        if word.IsObject(sp) {
            t.Store(mut *env.vs, out_slot, runtime.GetProperty(env, word.RefIndex(sp), key, t.Load(&*env.vs, val_slot)))
        } else {
            t.Store(mut *env.vs, out_slot, word.Undefined)
        }
    } else if word.IsUndefinedOrNull(t.Load(&*env.vs, val_slot)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot read properties of undefined or null")
    } else {
        t.Store(mut *env.vs, out_slot, word.Undefined)
    }
    if word.IsSentinel(t.Load(&*env.vs, out_slot)) {
        return t.Load(&*env.vs, out_slot)
    }
    // 2. If func is either undefined or null, return undefined.
    if word.IsUndefinedOrNull(t.Load(&*env.vs, out_slot)) {
        return word.Undefined
    }
    // 3. If IsCallable(func) is false, throw a TypeError exception.
    if !runtime.IsCallable(env, t.Load(&*env.vs, out_slot)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Symbol method is not a function")
    }
    // 4. Return func.
    return t.Load(&*env.vs, out_slot)
}

// ECMA-262 7.4.2 GetIteratorDirect (sec-getiteratordirect)
/// Reads `.next` from the object in `t[obj_slot]` and stores it into `t[next_slot]`: `word.Undefined` on success,
/// else sentinel (`word.Exc` or `word.Term`).
export GetIteratorDirect(env: mut runtime.Env, t: &runtime.Temps, obj_slot: u64, next_slot: u64): word.Value {
    // 1. Let nextMethod be ? Get(obj, "next").
    next_fn := GetNamedProp(env, t, obj_slot, "next")
    if word.IsSentinel(next_fn) {
        return next_fn
    }
    // 2-3. Return the Iterator Record { [[Iterator]]: obj, [[NextMethod]]: nextMethod, [[Done]]: false }.
    t.Store(mut *env.vs, next_slot, next_fn)
    return word.Undefined
}

// ECMA-262 7.4.5 GetIteratorFlattenable (sec-getiteratorflattenable)
/// Resolves an iterable or iterator in `t[obj_slot]` (`iterate_strings` = true for `Iterator.from`, false for
/// `flatMap`), storing the iterator object in `t[iter_slot]` and its `.next` in `t[next_slot]` (`scratch_slot` is
/// used to root `method`). Returns `word.Undefined` on success, else sentinel.
export GetIteratorFlattenable(
    env: mut runtime.Env,
    t: &runtime.Temps,
    obj_slot: u64,
    iterate_strings: bool,
    iter_slot: u64,
    next_slot: u64,
    scratch_slot: u64,
): word.Value {
    // 1. If obj is not an Object, then
    obj := t.Load(&*env.vs, obj_slot)
    if !word.IsObject(obj) {
        // 1.a. If primitiveHandling is reject-primitives, throw a TypeError exception.
        if !iterate_strings {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Value is not an object")
        }
        // 1.b. If obj is not a String, throw a TypeError exception.
        if !word.IsString(obj) {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Value is not iterable")
        }
    }
    // 2. Let method be ? GetMethod(obj, %Symbol.iterator%).
    var method := word.Undefined
    if sym_idx := SymbolIteratorIndex(env) {
        method = GetMethodSymbol(env, t, obj_slot, sym_idx, scratch_slot)
        if word.IsSentinel(method) {
            return method
        }
    }
    // 3. If method is undefined, then a. Let iterator be obj.
    var iterator := t.Load(&*env.vs, obj_slot)
    if !word.IsUndefined(method) {
        // 4. Else, a. Let iterator be ? Call(method, obj).
        t.Store(mut *env.vs, scratch_slot, method)
        iterator = runtime.Call0(env, t.Load(&*env.vs, scratch_slot), t.Load(&*env.vs, obj_slot))
        if word.IsSentinel(iterator) {
            return iterator
        }
    }
    // 5. If iterator is not an Object, throw a TypeError exception.
    if !word.IsObject(iterator) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Iterator result is not an object")
    }
    t.Store(mut *env.vs, iter_slot, iterator)
    // 6. Return ? GetIteratorDirect(iterator).
    return GetIteratorDirect(env, t, iter_slot, next_slot)
}

/// Outcome of `IteratorStep` (7.4.9) and `IteratorStepValue` (7.4.10).
export enum IterStep {
    Value
    Done
    Throw
    Term
}

// ECMA-262 7.4.9 IteratorStep (sec-iteratorstep)
/// Advances `t[iter_slot]` via `t[next_slot]`, checking `done` without reading `.value` (used by `drop`).
export IteratorStep(env: mut runtime.Env, t: &runtime.Temps, iter_slot: u64, next_slot: u64, scratch_slot: u64): IterStep {
    // 1. Let result be ? IteratorNext(iteratorRecord).
    res := runtime.Call0(env, t.Load(&*env.vs, next_slot), t.Load(&*env.vs, iter_slot))
    if res == word.Term {
        return IterStep.Term
    }
    if word.IsSentinel(res) {
        return IterStep.Throw
    }
    if !word.IsObject(res) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Iterator result is not an object")
        return IterStep.Throw
    }
    t.Store(mut *env.vs, scratch_slot, res)
    // 2. Let done be ? IteratorComplete(result).
    done := GetNamedProp(env, t, scratch_slot, "done")
    if done == word.Term {
        return IterStep.Term
    }
    if word.IsSentinel(done) {
        return IterStep.Throw
    }
    // 3. If done is true, return done.
    if Truthy(env, done) {
        return IterStep.Done
    }
    // 4. Return result.
    return IterStep.Value
}

// ECMA-262 7.4.10 IteratorStepValue (sec-iteratorstepvalue)
/// Steps `t[iter_slot]` via `t[next_slot]`, storing the yielded value in `t[val_slot]` (`t[scratch_slot]` roots the
/// intermediate result object).
export IteratorStepValue(env: mut runtime.Env, t: &runtime.Temps, iter_slot: u64, next_slot: u64, val_slot: u64, scratch_slot: u64): IterStep {
    // 1-4. Let result be ? IteratorStep(iteratorRecord). If done, return done.
    step := IteratorStep(env, t, iter_slot, next_slot, scratch_slot)
    if step != IterStep.Value {
        return step
    }
    // 5-7. Let value be Completion(IteratorValue(result)).
    val := GetNamedProp(env, t, scratch_slot, "value")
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
/// Closes `t[iter_slot]` on normal/early exit (`is_throw = false`, returning `normal_val`) or abrupt exception
/// (`is_throw = true`, preserving original pending exception in `t[err_slot]`); `t[ret_slot]` roots `.return`.
export IteratorClose(env: mut runtime.Env, t: &runtime.Temps, iter_slot: u64, err_slot: u64, ret_slot: u64, is_throw: bool, normal_val: word.Value): word.Value {
    t.Store(mut *env.vs, err_slot, normal_val)
    if is_throw {
        t.Store(mut *env.vs, err_slot, runtime.TakePending(env))
    }
    // 3. Let innerResult be Completion(GetMethod(iterator, "return")).
    ret_fn := GetNamedProp(env, t, iter_slot, "return")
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
    // 4.b. If return is undefined, return ? completion.
    if word.IsUndefinedOrNull(ret_fn) {
        if is_throw {
            env.s.agent_cx.pending = t.Load(&*env.vs, err_slot)
            return word.Exc
        }
        return t.Load(&*env.vs, err_slot)
    }
    t.Store(mut *env.vs, ret_slot, ret_fn)
    if !runtime.IsCallable(env, t.Load(&*env.vs, ret_slot)) {
        if is_throw {
            env.s.agent_cx.pending = t.Load(&*env.vs, err_slot)
            return word.Exc
        }
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Iterator .return is not a function")
    }
    // 4.c. Set innerResult to Completion(Call(return, iterator)).
    inner := runtime.Call0(env, t.Load(&*env.vs, ret_slot), t.Load(&*env.vs, iter_slot))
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
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Iterator .return result is not an object")
    }
    // 8. Return ? completion.
    return t.Load(&*env.vs, err_slot)
}

// ECMA-262 7.4.13 IfAbruptCloseIterator (sec-ifabruptcloseiterator)
/// Closes `t[iter_slot]` on abrupt `sentinel` (`word.Exc` or `word.Term`), preserving `word.Term` or the original
/// thrown exception.
export IfAbruptCloseIterator(env: mut runtime.Env, t: &runtime.Temps, iter_slot: u64, err_slot: u64, ret_slot: u64, sentinel: word.Value): word.Value {
    if sentinel == word.Term {
        return word.Term
    }
    return IteratorClose(env, t, iter_slot, err_slot, ret_slot, true, word.Undefined)
}

// ECMA-262 7.4.17 CreateIteratorResultObject (sec-createiterresultobject)
/// Creates `{ value: t[val_slot], done }` using `t[obj_slot]` as scratch temporary.
export CreateIteratorResultObject(env: mut runtime.Env, t: &runtime.Temps, val_slot: u64, obj_slot: u64, done: bool): word.Value {
    // 1. Assert: done is a Boolean. 2. Let obj be OrdinaryObjectCreate(%Object.prototype%).
    obj := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(obj) {
        return obj
    }
    t.Store(mut *env.vs, obj_slot, obj)
    // 3. Perform ! CreateDataPropertyOrThrow(obj, "value", value).
    av := InternAtom(env, "value") else {
        return word.Exc
    }
    rv := runtime.GenericDefineNamed(env, t.Load(&*env.vs, obj_slot), av, t.Load(&*env.vs, val_slot))
    if word.IsSentinel(rv) {
        return rv
    }
    // 4. Perform ! CreateDataPropertyOrThrow(obj, "done", done).
    ad := InternAtom(env, "done") else {
        return word.Exc
    }
    rd := runtime.GenericDefineNamed(env, t.Load(&*env.vs, obj_slot), ad, word.BoxBool(done))
    if word.IsSentinel(rd) {
        return rd
    }
    // 5. Return obj.
    return t.Load(&*env.vs, obj_slot)
}

// ECMA-262 27.1.3.3.2.2 SetterThatIgnoresPrototypeProperties (sec-setterthatignoresprototypeproperties)
/// `t[this_slot]` holds `this` and `t[val_slot]` holds `v`.
SetterThatIgnoresPrototypeProperties(
    env: mut runtime.Env,
    t: &runtime.Temps,
    this_slot: u64,
    home: word.Value,
    key: prop.PropertyKey,
    val_slot: u64,
): word.Value {
    // 1. If this is not an Object, throw a TypeError exception.
    this := t.Load(&*env.vs, this_slot)
    if !word.IsObject(this) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot set property on non-object")
    }
    // 2. If SameValue(this, home) is true, throw a TypeError exception (both are objects: identity).
    if this == home {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot set property on Iterator.prototype")
    }
    // 3. Let desc be ? this.[[GetOwnProperty]](p).
    desc := runtime.GetOwnProperty(env, word.RefIndex(this), key) else {
        return runtime.InternalIn(env)
    }
    // 4. If desc is undefined, perform ? CreateDataPropertyOrThrow(this, p, v).
    if desc.IsNone() {
        d := runtime.DataDescriptor(t.Load(&*env.vs, val_slot), shape.AttrDefaultData)
        ok := runtime.DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, this_slot)), key, &d)
        if word.IsSentinel(ok) {
            return ok
        }
        if ok == word.False {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot define property")
        }
        return word.Undefined
    }
    // 5. Else, perform ? Set(this, p, v, true).
    obj := t.Load(&*env.vs, this_slot)
    ok := runtime.SetProperty(env, word.RefIndex(obj), key, t.Load(&*env.vs, val_slot), obj)
    if word.IsSentinel(ok) {
        return ok
    }
    if ok == word.False {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot assign to read only property")
    }
    // 6. Return undefined.
    return word.Undefined
}
