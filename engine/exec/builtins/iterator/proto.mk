// Why: Implement `%Iterator.prototype%` lazy helper constructors, eager consumers, `[Symbol.iterator]`, `[Symbol.dispose]`, `constructor`, and `[Symbol.toStringTag]` accessors (ECMA-262 27.1.3.3).
// What: `IteratorProtoMap`, `IteratorProtoFilter`, `IteratorProtoFlatMap`, `IteratorProtoTake`, `IteratorProtoDrop`, `IteratorProtoReduce`, `IteratorProtoToArray`, `IteratorProtoForEach`, `IteratorProtoSome`, `IteratorProtoEvery`, `IteratorProtoFind`, `IteratorProtoConstructorGet`, `IteratorProtoConstructorSet`, `IteratorProtoSymbolIterator`, `IteratorProtoDispose`, `IteratorProtoToStringTagGet`, and `IteratorProtoToStringTagSet`.
// How: Shares prologue and loop helpers (`LazyCallbackSetup`, `LazyLimitSetup`, `EagerCallbackSetup`, `PredicateLoop`) and roots all heap values across `mut runtime.Env` calls in `runtime.Temps`.

import builtins.object
import oct_heap.word
import oct_object.prop
import oct_object.value
import runtime
import stdmath = std.math

/// Temporaries for lazy helper constructors (`map`, `filter`, `take`, `drop`, `flatMap`).
const LHIter: u64 = 0
const LHNext: u64 = 1
const LHCb: u64 = 2
const LHScratch: u64 = 3
const LHErr: u64 = 4
const LHOut: u64 = 5
const LHCells: u64 = 6

/// Shared setup for `map`, `filter`, and `flatMap` (steps 1-5): validates `this` is Object, closes on non-callable
/// callback, calls `GetIteratorDirect`, and creates helper object.
CreateCallbackHelper(env: mut runtime.Env, fp: u64, t: &runtime.Temps, kind: u8): word.Value {
    // 1. Let O be the this value. 2. If O is not an Object, throw a TypeError exception.
    o := runtime.ThisArg(&*env, fp)
    if !word.IsObject(o) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Iterator method called on non-object")
    }
    // 3. Let iterated be the Iterator Record { [[Iterator]]: O, [[NextMethod]]: undefined, [[Done]]: false }.
    t.Store(mut *env.vs, LHIter, o)
    cb := runtime.Arg(&*env, fp, 0)
    t.Store(mut *env.vs, LHCb, cb)
    // 4. If IsCallable(cb) is false, throw TypeError and close iterated.
    if !runtime.IsCallable(env, t.Load(&*env.vs, LHCb)) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Iterator helper callback is not a function")
        return runtime.IteratorClose(env, t, LHIter, LHErr, LHScratch, true, word.Undefined)
    }
    // 5. Set iterated to ? GetIteratorDirect(O).
    gd := runtime.GetIteratorDirect(env, t, LHIter, LHNext)
    if word.IsSentinel(gd) {
        return gd
    }
    // 6-7. Return CreateIteratorFromClosure(..., %IteratorHelperPrototype%).
    return CreateIteratorHelper(env, t, kind, LHIter, LHNext, some(LHCb), 0.0, LHOut)
}

/// Shared setup for `take` and `drop` (steps 1-9): validates `this` is Object, converts `limit` via `ToNumber`,
/// closes on error/NaN/negative, calls `GetIteratorDirect`, and creates helper object with `remaining = integerLimit`.
CreateLimitHelper(env: mut runtime.Env, fp: u64, t: &runtime.Temps, kind: u8): word.Value {
    // 1. Let O be the this value. 2. If O is not an Object, throw a TypeError exception.
    o := runtime.ThisArg(&*env, fp)
    if !word.IsObject(o) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Iterator method called on non-object")
    }
    // 3. Let iterated be { [[Iterator]]: O, [[NextMethod]]: undefined, [[Done]]: false }.
    t.Store(mut *env.vs, LHIter, o)
    // 4. Let numLimit be Completion(ToNumber(limit)). 5. IfAbruptCloseIterator(numLimit, iterated).
    num_limit := runtime.ToNumber(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(num_limit) {
        return runtime.IfAbruptCloseIterator(env, t, LHIter, LHErr, LHScratch, num_limit)
    }
    d := value.NumberValue(num_limit)
    // 6. If numLimit is NaN, return ? IteratorClose(iterated, ThrowCompletion(RangeError)).
    if d != d {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Iterator limit must not be NaN")
        return runtime.IteratorClose(env, t, LHIter, LHErr, LHScratch, true, word.Undefined)
    }
    // The finite upper bound prevents losing decrements above Number.MAX_SAFE_INTEGER.
    if d > MaxIteratorCount && !stdmath.IsInf(d) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Iterator limit exceeds Number.MAX_SAFE_INTEGER")
        return runtime.IteratorClose(env, t, LHIter, LHErr, LHScratch, true, word.Undefined)
    }
    // 7. Let integerLimit be ! ToIntegerOrInfinity(numLimit).
    int_limit := ToIntegerOrInfinityDouble(d)
    // 8. If integerLimit < 0, return ? IteratorClose(iterated, ThrowCompletion(RangeError)).
    if int_limit < 0.0 {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Iterator limit must be non-negative")
        return runtime.IteratorClose(env, t, LHIter, LHErr, LHScratch, true, word.Undefined)
    }
    // 9. Set iterated to ? GetIteratorDirect(O).
    gd := runtime.GetIteratorDirect(env, t, LHIter, LHNext)
    if word.IsSentinel(gd) {
        return gd
    }
    // 10-11. Return CreateIteratorFromClosure(..., %IteratorHelperPrototype%).
    return CreateIteratorHelper(env, t, kind, LHIter, LHNext, none, int_limit, LHOut)
}

// ECMA-262 27.1.3.3.11 Iterator.prototype.map (sec-iterator.prototype.map)
/// `Iterator.prototype.map(mapper)`.
export IteratorProtoMap(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, LHCells, MapIn)
}

MapIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return CreateCallbackHelper(env, fp, t, HelperMap)
}

// ECMA-262 27.1.3.3.5 Iterator.prototype.filter (sec-iterator.prototype.filter)
/// `Iterator.prototype.filter(predicate)`.
export IteratorProtoFilter(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, LHCells, FilterIn)
}

FilterIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return CreateCallbackHelper(env, fp, t, HelperFilter)
}

// ECMA-262 27.1.3.3.7 Iterator.prototype.flatMap (sec-iterator.prototype.flatmap)
/// `Iterator.prototype.flatMap(mapper)`.
export IteratorProtoFlatMap(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, LHCells, FlatMapIn)
}

FlatMapIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return CreateCallbackHelper(env, fp, t, HelperFlatMap)
}

// ECMA-262 27.1.3.3.14 Iterator.prototype.take (sec-iterator.prototype.take)
/// `Iterator.prototype.take(limit)`.
export IteratorProtoTake(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, LHCells, TakeIn)
}

TakeIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return CreateLimitHelper(env, fp, t, HelperTake)
}

// ECMA-262 27.1.3.3.3 Iterator.prototype.drop (sec-iterator.prototype.drop)
/// `Iterator.prototype.drop(limit)`.
export IteratorProtoDrop(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, LHCells, DropIn)
}

DropIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return CreateLimitHelper(env, fp, t, HelperDrop)
}

/// Temporaries for eager consumers (`reduce`, `toArray`, `forEach`, `some`, `every`, `find`).
const EIter: u64 = 0
const ENext: u64 = 1
const ECb: u64 = 2
const EVal: u64 = 3
const EAcc: u64 = 4
const EScratch: u64 = 5
const EErr: u64 = 6
const ECells: u64 = 7

/// Shared prologue for eager callback consumers (`forEach`, `some`, `every`, `find`, `reduce`):
/// validates `this` is Object, closes on non-callable callback, calls `GetIteratorDirect`.
StartEagerConsumer(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let O be the this value. 2. If O is not an Object, throw a TypeError exception.
    o := runtime.ThisArg(&*env, fp)
    if !word.IsObject(o) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Iterator method called on non-object")
    }
    // 3. Let iterated be { [[Iterator]]: O, [[NextMethod]]: undefined, [[Done]]: false }.
    t.Store(mut *env.vs, EIter, o)
    cb := runtime.Arg(&*env, fp, 0)
    t.Store(mut *env.vs, ECb, cb)
    // 4. If IsCallable(cb) is false, throw TypeError and close iterated.
    if !runtime.IsCallable(env, t.Load(&*env.vs, ECb)) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Iterator callback is not a function")
        return runtime.IteratorClose(env, t, EIter, EErr, EScratch, true, word.Undefined)
    }
    // 5. Return ? GetIteratorDirect(O).
    return runtime.GetIteratorDirect(env, t, EIter, ENext)
}

// ECMA-262 27.1.3.3.12 Iterator.prototype.reduce (sec-iterator.prototype.reduce)
/// `Iterator.prototype.reduce(reducer, initialValue)`.
export IteratorProtoReduce(env: mut runtime.Env, fp: u64): word.Value {
    has_initial := runtime.ArgCount(&*env, fp) >= 2
    t := runtime.Reserve(env, fp, 2, ECells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return ReduceIn(env, fp, &t, has_initial)
}

ReduceIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, has_initial: bool): word.Value {
    st := StartEagerConsumer(env, fp, t)
    if word.IsSentinel(st) {
        return st
    }
    var counter: u64 = 0
    // 6-7. If initialValue is not present, take first value; else accumulator = initialValue.
    if !has_initial {
        step := runtime.IteratorStepValue(env, t, EIter, ENext, EAcc, EScratch)
        if step == runtime.IterStep.Term {
            return word.Term
        }
        if step == runtime.IterStep.Throw {
            return word.Exc
        }
        if step == runtime.IterStep.Done {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Reduce of empty iterator with no initial value")
        }
        counter = 1
    } else {
        t.Store(mut *env.vs, EAcc, runtime.Arg(&*env, fp, 1))
    }
    // 8. Repeat:
    for {
        p := Poll(env, counter)
        if word.IsSentinel(p) {
            return p
        }
        step := runtime.IteratorStepValue(env, t, EIter, ENext, EVal, EScratch)
        if step == runtime.IterStep.Term {
            return word.Term
        }
        if step == runtime.IterStep.Throw {
            return word.Exc
        }
        if step == runtime.IterStep.Done {
            return t.Load(&*env.vs, EAcc)
        }
        args := [t.Load(&*env.vs, EAcc), t.Load(&*env.vs, EVal), CountWord(counter)]
        res := runtime.Call(env, t.Load(&*env.vs, ECb), word.Undefined, &args)
        if word.IsSentinel(res) {
            return runtime.IfAbruptCloseIterator(env, t, EIter, EErr, EScratch, res)
        }
        t.Store(mut *env.vs, EAcc, res)
        counter = counter +% 1
    }
}

// ECMA-262 27.1.3.3.15 Iterator.prototype.toArray (sec-iterator.prototype.toarray)
/// `Iterator.prototype.toArray()`.
export IteratorProtoToArray(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, ECells, ToArrayIn)
}

ToArrayIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let O be the this value. 2. If O is not an Object, throw a TypeError exception.
    o := runtime.ThisArg(&*env, fp)
    if !word.IsObject(o) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Iterator.prototype.toArray called on non-object")
    }
    t.Store(mut *env.vs, EIter, o)
    // 3. Let iterated be ? GetIteratorDirect(O).
    gd := runtime.GetIteratorDirect(env, t, EIter, ENext)
    if word.IsSentinel(gd) {
        return gd
    }
    // 4. Let items be a new empty List (Array built in place in `t[EAcc]`).
    if !runtime.NewListIn(env, t, EAcc) {
        return word.Exc
    }
    // 5. Repeat:
    var i: u64 = 0
    for {
        p := Poll(env, i)
        if word.IsSentinel(p) {
            return p
        }
        step := runtime.IteratorStepValue(env, t, EIter, ENext, EVal, EScratch)
        if step == runtime.IterStep.Term {
            return word.Term
        }
        if step == runtime.IterStep.Throw {
            return word.Exc
        }
        if step == runtime.IterStep.Done {
            return t.Load(&*env.vs, EAcc)
        }
        if i <= 0xFFFF_FFFE {
            if !runtime.SetItemIn(env, t, EAcc, Trunc[u32](i), t.Load(&*env.vs, EVal)) {
                return word.Exc
            }
        } else {
            r := runtime.GenericDefineKeyed(env, t.Load(&*env.vs, EAcc), CountWord(i), t.Load(&*env.vs, EVal))
            if word.IsSentinel(r) {
                return r
            }
        }
        i = i +% 1
    }
}

/// Shared loop mode for `forEach`, `some`, `every`, and `find`.
enum PredicateMode {
    ForEach
    Some
    Every
    Find
}

RunPredicateConsumer(env: mut runtime.Env, fp: u64, t: &runtime.Temps, mode: PredicateMode): word.Value {
    st := StartEagerConsumer(env, fp, t)
    if word.IsSentinel(st) {
        return st
    }
    var counter: u64 = 0
    for {
        p := Poll(env, counter)
        if word.IsSentinel(p) {
            return p
        }
        step := runtime.IteratorStepValue(env, t, EIter, ENext, EVal, EScratch)
        if step == runtime.IterStep.Term {
            return word.Term
        }
        if step == runtime.IterStep.Throw {
            return word.Exc
        }
        if step == runtime.IterStep.Done {
            return match mode {
                PredicateMode.Some { word.False }
                PredicateMode.Every { word.True }
                _ { word.Undefined }
            }
        }
        args := [t.Load(&*env.vs, EVal), CountWord(counter)]
        t.Store(mut *env.vs, EScratch, runtime.Call(env, t.Load(&*env.vs, ECb), word.Undefined, &args))
        if word.IsSentinel(t.Load(&*env.vs, EScratch)) {
            return runtime.IfAbruptCloseIterator(env, t, EIter, EErr, EScratch, t.Load(&*env.vs, EScratch))
        }
        match mode {
            PredicateMode.ForEach {}
            PredicateMode.Some {
                if Truthy(env, t.Load(&*env.vs, EScratch)) {
                    return runtime.IteratorClose(env, t, EIter, EErr, EScratch, false, word.True)
                }
            }
            PredicateMode.Every {
                if !Truthy(env, t.Load(&*env.vs, EScratch)) {
                    return runtime.IteratorClose(env, t, EIter, EErr, EScratch, false, word.False)
                }
            }
            PredicateMode.Find {
                if Truthy(env, t.Load(&*env.vs, EScratch)) {
                    // Preserve `t[EVal]` across `IteratorClose` (`.return()` may trigger GC).
                    closed := runtime.IteratorClose(env, t, EIter, EErr, EScratch, false, word.Undefined)
                    if word.IsSentinel(closed) {
                        return closed
                    }
                    return t.Load(&*env.vs, EVal)
                }
            }
        }
        counter = counter +% 1
    }
}

// ECMA-262 27.1.3.3.8 Iterator.prototype.forEach (sec-iterator.prototype.foreach)
/// `Iterator.prototype.forEach(procedure)`.
export IteratorProtoForEach(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, ECells, ForEachIn)
}

ForEachIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return RunPredicateConsumer(env, fp, t, PredicateMode.ForEach)
}

// ECMA-262 27.1.3.3.13 Iterator.prototype.some (sec-iterator.prototype.some)
/// `Iterator.prototype.some(predicate)`.
export IteratorProtoSome(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, ECells, SomeIn)
}

SomeIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return RunPredicateConsumer(env, fp, t, PredicateMode.Some)
}

// ECMA-262 27.1.3.3.4 Iterator.prototype.every (sec-iterator.prototype.every)
/// `Iterator.prototype.every(predicate)`.
export IteratorProtoEvery(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, ECells, EveryIn)
}

EveryIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return RunPredicateConsumer(env, fp, t, PredicateMode.Every)
}

// ECMA-262 27.1.3.3.6 Iterator.prototype.find (sec-iterator.prototype.find)
/// `Iterator.prototype.find(predicate)`.
export IteratorProtoFind(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, ECells, FindIn)
}

FindIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return RunPredicateConsumer(env, fp, t, PredicateMode.Find)
}

// ECMA-262 27.1.3.3.2.1 get Iterator.prototype.constructor (sec-get-iterator.prototype.constructor)
/// `get Iterator.prototype.constructor`: returns `%Iterator%`.
export IteratorProtoConstructorGet(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    // 1. Return %Iterator%.
    return IteratorConstructorObject(env)
}

// ECMA-262 27.1.3.3.2.2 set Iterator.prototype.constructor (sec-set-iterator.prototype.constructor)
/// `set Iterator.prototype.constructor(v)`: `SetterThatIgnoresPrototypeProperties`.
export IteratorProtoConstructorSet(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, object.PrototypeSetterCells, ConstructorSetIn)
}

ConstructorSetIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 0))
    home := IteratorProtoObject(&*env)
    key := prop.AtomPropertyKey(env.s.Cells(), env.names.constructor)
    // 1. Perform ? SetterThatIgnoresPrototypeProperties(this value, %Iterator.prototype%, "constructor", v).
    return object.SetterThatIgnoresPrototypeProperties(env, t, home, key)
}

// ECMA-262 27.1.3.3.18 Iterator.prototype [ %Symbol.iterator% ] (sec-iterator.prototype-%symbol.iterator%)
/// `Iterator.prototype[Symbol.iterator]()`: returns `this`.
export IteratorProtoSymbolIterator(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Return the this value.
    return runtime.ThisArg(&*env, fp)
}

// ECMA-262 27.1.3.3.17 Iterator.prototype [ %Symbol.dispose% ] (sec-iterator.prototype-%symbol.dispose%)
/// `Iterator.prototype[Symbol.dispose]()`: invokes `.return()` if callable and returns `undefined`.
export IteratorProtoDispose(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, 2, DisposeIn)
}

DisposeIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let O be the this value.
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    // 2. Let return be ? GetMethod(O, "return").
    ret_fn := GetMethodNamed(env, t, 0, "return", 1)
    if word.IsSentinel(ret_fn) {
        return ret_fn
    }
    // 3. If return is not undefined, perform ? Call(return, O).
    if !word.IsUndefined(ret_fn) {
        t.Store(mut *env.vs, 1, ret_fn)
        r := runtime.Call0(env, t.Load(&*env.vs, 1), t.Load(&*env.vs, 0))
        if word.IsSentinel(r) {
            return r
        }
    }
    // 4. Return undefined.
    return word.Undefined
}

// ECMA-262 27.1.3.3.19.1 get Iterator.prototype [ %Symbol.toStringTag% ] (sec-get-iterator.prototype-%symbol.tostringtag%)
/// `get Iterator.prototype[Symbol.toStringTag]`: returns `"Iterator"`.
export IteratorProtoToStringTagGet(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    // 1. Return "Iterator".
    atom := InternAtom(env, "Iterator") else {
        return word.Exc
    }
    return word.EncodeStringUnchecked(atom)
}

// ECMA-262 27.1.3.3.19.2 set Iterator.prototype [ %Symbol.toStringTag% ] (sec-set-iterator.prototype-%symbol.tostringtag%)
/// `set Iterator.prototype[Symbol.toStringTag](v)`: `SetterThatIgnoresPrototypeProperties`.
export IteratorProtoToStringTagSet(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, object.PrototypeSetterCells, ToStringTagSetIn)
}

ToStringTagSetIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 0))
    sym_idx := SymbolToStringTagIndex(env) else {
        return runtime.InternalIn(env)
    }
    home := IteratorProtoObject(&*env)
    key := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), sym_idx))
    // 1. Perform ? SetterThatIgnoresPrototypeProperties(this value, %Iterator.prototype%, %Symbol.toStringTag%, v).
    return object.SetterThatIgnoresPrototypeProperties(env, t, home, key)
}
