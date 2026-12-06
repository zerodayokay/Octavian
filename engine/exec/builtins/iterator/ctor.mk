// Why: Implement the `Iterator` constructor, `Iterator.from`, and `%WrapForValidIteratorPrototype%` (`next` and `return`) per ECMA-262 27.1.3.
// What: `Iterator`, `IteratorConstructor`, `IteratorFrom`, `WrapForValidIteratorNext`, and `WrapForValidIteratorReturn`.
// How: Enforces abstract-base construction (`new.target !== Iterator`), flattens iterables/iterators in `Iterator.from`, and roots all values across `mut runtime.Env` calls in `runtime.Temps`.

import oct_heap.word
import oct_object.realm
import runtime

// ECMA-262 27.1.3.1.1 Iterator (sec-iterator)
/// Abstract base `Iterator()` constructor: throws `TypeError` if called directly or with `new.target === Iterator`,
/// otherwise returns `OrdinaryCreateFromConstructor(NewTarget, "%Iterator.prototype%")`.
export Iterator(env: mut runtime.Env, fp: u64): word.Value {
    // 1. If NewTarget is either undefined or the active function object, throw a TypeError exception.
    nt := runtime.NewTargetArg(&*env, fp)
    if word.IsUndefined(nt) || nt == runtime.CalleeArg(&*env, fp) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Abstract class Iterator not directly constructable")
    }
    // 2. Return ? OrdinaryCreateFromConstructor(NewTarget, "%Iterator.prototype%").
    return runtime.OrdinaryCreateFromConstructor(env, nt, realm.IntrinsicId.IteratorProto)
}

/// Exported alias for `Iterator` native table registration.
export IteratorConstructor(env: mut runtime.Env, fp: u64): word.Value {
    return Iterator(env, fp)
}

/// Temporaries for `Iterator.from`: `0` input O, `1` iterator, `2` nextMethod, `3` scratch, `4` wrapper output.
const FrO: u64 = 0
const FrIter: u64 = 1
const FrNext: u64 = 2
const FrScratch: u64 = 3
const FrOut: u64 = 4
const FrCells: u64 = 5

// ECMA-262 27.1.3.2.2 Iterator.from (sec-iterator.from)
/// `Iterator.from(O)`: converts iterable or iterator `O` into an `Iterator` instance, wrapping if needed.
export IteratorFrom(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, FrCells, FromIn)
}

FromIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, FrO, runtime.Arg(&*env, fp, 0))
    // 1. Let iteratorRecord be ? GetIteratorFlattenable(O, iterate-string-primitives).
    fl := GetIteratorFlattenable(env, t, FrO, true, FrIter, FrNext, FrScratch)
    if word.IsSentinel(fl) {
        return fl
    }
    // 2. Let hasInstance be ? OrdinaryHasInstance(%Iterator%, iteratorRecord.[[Iterator]]).
    var has_inst := word.False
    ctor := IteratorConstructorObject(env)
    if word.IsObject(ctor) {
        has_inst = runtime.OrdinaryHasInstance(env, ctor, t.Load(&*env.vs, FrIter))
        if word.IsSentinel(has_inst) {
            return has_inst
        }
    } else {
        // OCT: when `%Iterator%` global is not installed in an isolated test env, check prototype chain against
        // `%Iterator.prototype%`.
        proto := IteratorProtoObject(&*env)
        if word.IsObject(proto) {
            t.Store(mut *env.vs, FrScratch, t.Load(&*env.vs, FrIter))
            for {
                cur := runtime.GetPrototypeOf(env, word.RefIndex(t.Load(&*env.vs, FrScratch)))
                if word.IsSentinel(cur) {
                    return cur
                }
                if !word.IsObject(cur) {
                    break
                }
                if cur == IteratorProtoObject(&*env) {
                    has_inst = word.True
                    break
                }
                t.Store(mut *env.vs, FrScratch, cur)
            }
        }
    }
    // 3. If hasInstance is true, return iteratorRecord.[[Iterator]].
    if has_inst == word.True {
        return t.Load(&*env.vs, FrIter)
    }
    // 4-6. Let wrapper be OrdinaryObjectCreate(%WrapForValidIteratorPrototype%, « [[Iterated]] »), set
    // wrapper.[[Iterated]] to iteratorRecord, return wrapper.
    return CreateWrapIterator(env, t, FrIter, FrNext, FrOut)
}

/// Temporaries for `%WrapForValidIteratorPrototype%.next`: `0` this, `1` underlying iterator, `2` nextMethod.
const WNThis: u64 = 0
const WNIter: u64 = 1
const WNNext: u64 = 2
const WNCells: u64 = 3

// ECMA-262 27.1.3.2.2.1.1 %WrapForValidIteratorPrototype%.next (sec-%wrapforvaliditeratorprototype%.next)
/// `%WrapForValidIteratorPrototype%.next()`: forwards to `[[Iterated]].[[NextMethod]]`.
export WrapForValidIteratorNext(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, WNCells, WrapNextIn)
}

WrapNextIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let O be the this value. 2. Perform ? RequireInternalSlot(O, [[Iterated]]).
    t.Store(mut *env.vs, WNThis, runtime.ThisArg(&*env, fp))
    if !RequireWrapIterator(env, t, WNThis) {
        return word.Exc
    }
    // 3. Let iteratorRecord be O.[[Iterated]].
    t.Store(mut *env.vs, WNIter, LoadStateSlot(env, t, WNThis, SlotIter, 2))
    t.Store(mut *env.vs, WNNext, LoadStateSlot(env, t, WNThis, SlotNext, 2))
    // 4. Return ? Call(iteratorRecord.[[NextMethod]], iteratorRecord.[[Iterator]]).
    return runtime.Call0(env, t.Load(&*env.vs, WNNext), t.Load(&*env.vs, WNIter))
}

/// Temporaries for `%WrapForValidIteratorPrototype%.return`: `0` this, `1` underlying iterator, `2` returnMethod/val, `3` obj.
const WRThis: u64 = 0
const WRIter: u64 = 1
const WRVal: u64 = 2
const WRObj: u64 = 3
const WRCells: u64 = 4

// ECMA-262 27.1.3.2.2.1.2 %WrapForValidIteratorPrototype%.return (sec-%wrapforvaliditeratorprototype%.return)
/// `%WrapForValidIteratorPrototype%.return()`: forwards to `[[Iterated]].[[Iterator]].return()`, or `{ value: undefined, done: true }`.
export WrapForValidIteratorReturn(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, WRCells, WrapReturnIn)
}

WrapReturnIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let O be the this value. 2. Perform ? RequireInternalSlot(O, [[Iterated]]).
    t.Store(mut *env.vs, WRThis, runtime.ThisArg(&*env, fp))
    if !RequireWrapIterator(env, t, WRThis) {
        return word.Exc
    }
    // 3. Let iterator be O.[[Iterated]].[[Iterator]]. 4. Assert: iterator is an Object.
    t.Store(mut *env.vs, WRIter, LoadStateSlot(env, t, WRThis, SlotIter, 2))
    // 5. Let returnMethod be ? GetMethod(iterator, "return").
    ret_fn := GetMethodNamed(env, t, WRIter, "return", WRVal)
    if word.IsSentinel(ret_fn) {
        return ret_fn
    }
    // 6. If returnMethod is undefined, return CreateIteratorResultObject(undefined, true).
    if word.IsUndefined(ret_fn) {
        t.Store(mut *env.vs, WRVal, word.Undefined)
        return CreateIteratorResultObject(env, t, WRVal, WRObj, true)
    }
    // 7. Return ? Call(returnMethod, iterator).
    t.Store(mut *env.vs, WRVal, ret_fn)
    return runtime.Call0(env, t.Load(&*env.vs, WRVal), t.Load(&*env.vs, WRIter))
}
