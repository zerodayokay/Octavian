// Why: ECMA-262 `instanceof` checks Symbol.hasInstance hooks and walks prototype chains
// while safely unwrapping arbitrarily deep bound-function chains.
// What: InstanceofOperator and OrdinaryHasInstance.
// How: iterates through bound-function targets in a loop instead of recursing and roots
// receiver and constructor values in Temps across getter and Call evaluations.

import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.exotic
import oct_object.prop

// ECMA-262 13.10.2 InstanceofOperator (sec-instanceofoperator)
/// InstanceofOperator(V, target): True or False, or a sentinel. OrdinaryHasInstance's step 2 on a bound function
/// starts this operator again on its target: a loop, so a deep bind chain costs no native stack. V and target wait in
/// temporaries 0 and 1 across the getters and calls that may run script.
export InstanceofOperator(env: mut Env, v: word.Value, target0: word.Value): word.Value {
    t := ReserveTopWith(env, [v, target0][..]) else {
        return word.Exc
    }
    defer Release(env, t)
    return InstanceofRooted(env, &t)
}

// InstanceofOperator over V and target in temporaries 0 and 1 of `t`; each bound target is stored over target.
InstanceofRooted(env: mut Env, t: &Temps): word.Value {
    for {
        // 1. If target is not an Object, throw a TypeError exception.
        if !word.IsObject(t.Load(&*env.vs, 1)) {
            return ThrowIn(env, ErrorKind.TypeError, "Right-hand side of 'instanceof' is not an object")
        }
        // 2. Let instOfHandler be ? GetMethod(target, @@hasInstance). 3. If it is not undefined, return
        // ToBoolean(? Call(instOfHandler, target, « V »)).
        // OCT: an environment whose `names.has_instance` is 0 has no well-known symbols yet and skips steps 2-3.
        if env.names.has_instance != 0 {
            r := HasInstanceMethod(env, t)
            if r != word.Undefined {
                return r
            }
        }
        // 4. If IsCallable(target) is false, throw a TypeError exception.
        if !IsCallable(env, t.Load(&*env.vs, 1)) {
            return ThrowIn(env, ErrorKind.TypeError, "Right-hand side of 'instanceof' is not callable")
        }
        // 5. Return ? OrdinaryHasInstance(target, V); its step 2, a bound target, returns ? InstanceofOperator(V,
        // BC): the loop's next turn.
        if !IsBound(env, t.Load(&*env.vs, 1)) {
            return HasInstanceRooted(env, t)
        }
        h := HeapOf(mut *env.s)
        t.Store(mut *env.vs, 1, exotic.BoundTarget(&h, word.RefIndex(t.Load(&*env.vs, 1))))
    }
}

// InstanceofOperator's steps 2 and 3 for V and target in temporaries 0 and 1 of `t`: undefined when target has no
// @@hasInstance method, else its call's ToBoolean, or a sentinel. Both are read again after the method's getter.
HasInstanceMethod(env: mut Env, t: &Temps): word.Value {
    key := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), env.names.has_instance))
    target := t.Load(&*env.vs, 1)
    handler := GetProperty(env, word.RefIndex(target), key, target)
    if word.IsSentinel(handler) || word.IsUndefinedOrNull(handler) {
        return if word.IsSentinel(handler) { handler } else { word.Undefined }
    }
    h_r := elements.PushWordRoot(env.root_scope, handler)
    defer h_r.Pop()
    // 7.3.10 GetMethod 3. If IsCallable(func) is false, throw a TypeError exception.
    if !IsCallable(env, h_r.Get()) {
        return ThrowIn(env, ErrorKind.TypeError, "Symbol.hasInstance is not a function")
    }
    // 3.a. Return ToBoolean(? Call(instOfHandler, target, « V »)).
    args := [t.Load(&*env.vs, 0)]
    r := Call(env, h_r.Get(), t.Load(&*env.vs, 1), args[..])
    if word.IsSentinel(r) {
        return r
    }
    return ToBoolean(env, r)
}

// ECMA-262 7.3.21 OrdinaryHasInstance (sec-ordinaryhasinstance)
/// OrdinaryHasInstance(C, O): True or False, or a sentinel. C and O wait in temporaries across Get(C, "prototype"),
/// whose getter may run script.
export OrdinaryHasInstance(env: mut Env, c: word.Value, o: word.Value): word.Value {
    c_r := elements.PushWordRoot(env.root_scope, c)
    defer c_r.Pop()
    o_r := elements.PushWordRoot(env.root_scope, o)
    defer o_r.Pop()
    // 1. If IsCallable(C) is false, return false.
    if !IsCallable(env, c_r.Get()) {
        return word.False
    }
    pair := [o_r.Get(), c_r.Get()]
    t := ReserveTopWith(env, pair[..]) else {
        return word.Exc
    }
    defer Release(env, t)
    return HasInstanceRooted(env, &t)
}

// OrdinaryHasInstance for O and a callable C in temporaries 0 and 1 of `t` (InstanceofOperator's layout).
HasInstanceRooted(env: mut Env, t: &Temps): word.Value {
    // 2. If C has a [[BoundTargetFunction]] internal slot, return ? InstanceofOperator(O, BC).
    if IsBound(env, t.Load(&*env.vs, 1)) {
        h := HeapOf(mut *env.s)
        t.Store(mut *env.vs, 1, exotic.BoundTarget(&h, word.RefIndex(t.Load(&*env.vs, 1))))
        return InstanceofRooted(env, t)
    }
    // 3. If O is not an Object, return false.
    if !word.IsObject(t.Load(&*env.vs, 0)) {
        return word.False
    }
    // 4. Let P be ? Get(C, "prototype").
    p := GenericGetNamed(env, t.Load(&*env.vs, 1), env.names.prototype)
    if word.IsSentinel(p) {
        return p
    }
    // 5. If P is not an Object, throw a TypeError exception.
    if !word.IsObject(p) {
        return ThrowIn(env, ErrorKind.TypeError, "Function has non-object prototype in instanceof check")
    }
    // 6. Repeat: a. Set O to ? O.[[GetPrototypeOf]](). b. If O is null, return false. c. If SameValue(P, O) is
    // true, return true. Root P across [[GetPrototypeOf]] (which may invoke a Proxy trap).
    pt := ReserveTopWith(env, [p][..]) else {
        return word.Exc
    }
    defer Release(env, pt)
    var cur := t.Load(&*env.vs, 0)
    for {
        cur = GetPrototypeOf(env, word.RefIndex(cur))
        if word.IsSentinel(cur) {
            return cur
        }
        if !word.IsObject(cur) {
            return word.False
        }
        if cur == pt.Load(&*env.vs, 0) {
            return word.True
        }
    }
}

// True when `f` is a bound function exotic object (EX2).
IsBound(env: mut Env, f: word.Value): bool {
    f_r := elements.PushWordRoot(env.root_scope, f)
    defer f_r.Pop()
    h := HeapOf(mut *env.s)
    return LookObj(&h, env.ss, word.RefIndex(f_r.Get())).rec.instance_type == cell.InstanceBoundFunction
}
