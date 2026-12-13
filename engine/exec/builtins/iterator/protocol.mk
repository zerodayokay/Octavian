// Why: Implement shared ECMA-262 Clause 7.4 iterator protocol operations and interrupt polling.
// What: Iterator helper property access, numeric conversions and GetIteratorFlattenable.
// How: Polls the runtime interrupt word every 4,096 iterations in unbounded loops and stores every heap value surviving a `mut runtime.Env` call in `runtime.Temps`.

import oct_heap.word
import oct_object.prop
import oct_object.realm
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
    return runtime.GetIteratorDirect(env, t, iter_slot, next_slot)
}
