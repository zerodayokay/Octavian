// Why: The Reflect namespace exposes all 13 ECMAScript meta-object operations as static functions returning booleans, descriptors, or trap results.
//
// What: ReflectApply, ReflectConstruct, ReflectDefineProperty, ReflectDeleteProperty, ReflectGet, ReflectGetOwnPropertyDescriptor, ReflectGetPrototypeOf, ReflectHas, ReflectIsExtensible, ReflectOwnKeys, ReflectPreventExtensions, ReflectSet, and ReflectSetPrototypeOf.
//
// How: Validates target and arguments per ECMA-262 28.1 and delegates directly to Dispatch* internal method helpers with values rooted in Temps.

import builtins.object
import oct_heap.word
import runtime

// ============================================================================
// 28.1.1 Reflect.apply ( target, thisArgument, argumentsList )
// ============================================================================

const RaTarget: u64 = 0
const RaThis: u64 = 1
const RaArgLike: u64 = 2
const RaArgList: u64 = 3
const RaCells: u64 = 4

// ECMA-262 28.1.1 Reflect.apply (sec-reflect.apply)
/// Native implementation of `Reflect.apply(target, thisArgument, argumentsList)`.
export ReflectApply(env: mut runtime.Env, fp: u64): word.Value {
    // 1. If IsCallable(target) is false, throw a TypeError exception.
    if !runtime.IsCallable(env, runtime.Arg(&*env, fp, 0)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Reflect.apply requires a callable target")
    }
    t := runtime.Reserve(env, fp, 3, RaCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, RaTarget, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, RaThis, runtime.Arg(&*env, fp, 1))
    t.Store(mut *env.vs, RaArgLike, runtime.Arg(&*env, fp, 2))
    return ReflectApplyIn(env, &t)
}

ReflectApplyIn(env: mut runtime.Env, t: &runtime.Temps): word.Value {
    // 2. Let args be ? CreateListFromArrayLike(argumentsList).
    if !CreateListFromArrayLikeInto(env, t, RaArgLike, RaArgList, false) {
        return word.Exc
    }
    // 3-4. Perform PrepareForTailCall(); Return ? Call(target, thisArgument, args).
    if IsProxy(&*env, t.Load(&*env.vs, RaTarget)) {
        return ProxyCallWithArray(env, t.Load(&*env.vs, RaTarget), t.Load(&*env.vs, RaThis), t, RaArgList)
    }
    return CallWithArrayArg(env, t, RaTarget, RaThis, RaArgList)
}

// ============================================================================
// 28.1.2 Reflect.construct ( target, argumentsList [ , newTarget ] )
// ============================================================================

const RcTarget: u64 = 0
const RcNewTarget: u64 = 1
const RcArgLike: u64 = 2
const RcArgList: u64 = 3
const RcCells: u64 = 4

// ECMA-262 28.1.2 Reflect.construct (sec-reflect.construct)
/// Native implementation of `Reflect.construct(target, argumentsList [, newTarget])`.
export ReflectConstruct(env: mut runtime.Env, fp: u64): word.Value {
    argc := runtime.ArgCount(&*env, fp)
    // 1. If IsConstructor(target) is false, throw a TypeError exception.
    if !IsConstructorValue(env, runtime.Arg(&*env, fp, 0)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Reflect.construct requires a constructor target")
    }
    // 2. If newTarget is not present, set newTarget to target. 3. Else if IsConstructor(newTarget) is false, throw TypeError.
    has_new_target := argc >= 3
    if has_new_target && !IsConstructorValue(env, runtime.Arg(&*env, fp, 2)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Reflect.construct newTarget is not a constructor")
    }
    t := runtime.Reserve(env, fp, 3, RcCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, RcTarget, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, RcNewTarget, if has_new_target { runtime.Arg(&*env, fp, 2) } else { runtime.Arg(&*env, fp, 0) })
    t.Store(mut *env.vs, RcArgLike, runtime.Arg(&*env, fp, 1))
    return ReflectConstructIn(env, &t)
}

ReflectConstructIn(env: mut runtime.Env, t: &runtime.Temps): word.Value {
    // 4. Let args be ? CreateListFromArrayLike(argumentsList).
    if !CreateListFromArrayLikeInto(env, t, RcArgLike, RcArgList, false) {
        return word.Exc
    }
    // 5. Return ? Construct(target, args, newTarget).
    if IsProxy(&*env, t.Load(&*env.vs, RcTarget)) {
        return ProxyConstructWithArray(env, t.Load(&*env.vs, RcTarget), t, RcArgList, t.Load(&*env.vs, RcNewTarget))
    }
    return ConstructWithArrayArg(env, t, RcTarget, RcArgList, RcNewTarget)
}

// ============================================================================
// 28.1.3 Reflect.defineProperty ( target, propertyKey, attributes )
// ============================================================================

const RdTarget: u64 = 0
const RdKey: u64 = 1
const RdBlock: u64 = 2
const RdCells: u64 = RdBlock + object.BlockCells

// ECMA-262 28.1.3 Reflect.defineProperty (sec-reflect.defineproperty)
/// Native implementation of `Reflect.defineProperty(target, propertyKey, attributes)`.
export ReflectDefineProperty(env: mut runtime.Env, fp: u64): word.Value {
    // 1. If target is not an Object, throw a TypeError exception.
    if !word.IsObject(runtime.Arg(&*env, fp, 0)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Reflect.defineProperty called on non-object")
    }
    return runtime.WithTemps(env, fp, 3, RdCells, ReflectDefinePropertyIn)
}

ReflectDefinePropertyIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, RdTarget, runtime.Arg(&*env, fp, 0))
    // 2. Let key be ? ToPropertyKey(propertyKey).
    key := object.ToPropertyKey(env, runtime.Arg(&*env, fp, 1)) else {
        return word.Exc
    }
    t.Store(mut *env.vs, RdKey, object.KeyWord(key))
    // 3. Let desc be ? ToPropertyDescriptor(attributes).
    t.Store(mut *env.vs, RdBlock +% object.BlockObj, runtime.Arg(&*env, fp, 2))
    desc := ProxyToPropertyDescriptor(env, t, RdBlock) else {
        return word.Exc
    }
    // 4. Return ? target.[[DefineOwnProperty]](key, desc).
    return DispatchDefineOwnProperty(env, t, RdBlock, t.Load(&*env.vs, RdTarget), object.KeyIn(&*env, t, RdKey), &desc)
}

// ============================================================================
// 28.1.4 Reflect.deleteProperty ( target, propertyKey )
// ============================================================================

// ECMA-262 28.1.4 Reflect.deleteProperty (sec-reflect.deleteproperty)
/// Native implementation of `Reflect.deleteProperty(target, propertyKey)`.
export ReflectDeleteProperty(env: mut runtime.Env, fp: u64): word.Value {
    // 1. If target is not an Object, throw a TypeError exception.
    if !word.IsObject(runtime.Arg(&*env, fp, 0)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Reflect.deleteProperty called on non-object")
    }
    return runtime.WithTemps(env, fp, 2, 1, ReflectDeletePropertyIn)
}

ReflectDeletePropertyIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, 0, runtime.Arg(&*env, fp, 0))
    // 2. Let key be ? ToPropertyKey(propertyKey).
    key := object.ToPropertyKey(env, runtime.Arg(&*env, fp, 1)) else {
        return word.Exc
    }
    // 3. Return ? target.[[Delete]](key).
    return DispatchDelete(env, t.Load(&*env.vs, 0), key)
}

// ============================================================================
// 28.1.5 Reflect.get ( target, propertyKey [ , receiver ] )
// ============================================================================

// ECMA-262 28.1.5 Reflect.get (sec-reflect.get)
/// Native implementation of `Reflect.get(target, propertyKey [, receiver])`.
export ReflectGet(env: mut runtime.Env, fp: u64): word.Value {
    argc := runtime.ArgCount(&*env, fp)
    // 1. If target is not an Object, throw a TypeError exception.
    if !word.IsObject(runtime.Arg(&*env, fp, 0)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Reflect.get called on non-object")
    }
    has_receiver := argc >= 3
    t := runtime.Reserve(env, fp, 3, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.Arg(&*env, fp, 0))
    // 3. If receiver is not present, set receiver to target.
    t.Store(mut *env.vs, 1, if has_receiver { runtime.Arg(&*env, fp, 2) } else { runtime.Arg(&*env, fp, 0) })
    return ReflectGetIn(env, fp, &t)
}

ReflectGetIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 2. Let key be ? ToPropertyKey(propertyKey).
    key := object.ToPropertyKey(env, runtime.Arg(&*env, fp, 1)) else {
        return word.Exc
    }
    // 4. Return ? target.[[Get]](key, receiver).
    return DispatchGet(env, t.Load(&*env.vs, 0), key, t.Load(&*env.vs, 1))
}

// ============================================================================
// 28.1.6 Reflect.getOwnPropertyDescriptor ( target, propertyKey )
// ============================================================================

const RgTarget: u64 = 0
const RgBlock: u64 = 1
const RgCells: u64 = RgBlock + object.BlockCells

// ECMA-262 28.1.6 Reflect.getOwnPropertyDescriptor (sec-reflect.getownpropertydescriptor)
/// Native implementation of `Reflect.getOwnPropertyDescriptor(target, propertyKey)`.
export ReflectGetOwnPropertyDescriptor(env: mut runtime.Env, fp: u64): word.Value {
    // 1. If target is not an Object, throw a TypeError exception.
    if !word.IsObject(runtime.Arg(&*env, fp, 0)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Reflect.getOwnPropertyDescriptor called on non-object")
    }
    return runtime.WithTemps(env, fp, 2, RgCells, ReflectGetOwnPropertyDescriptorIn)
}

ReflectGetOwnPropertyDescriptorIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, RgTarget, runtime.Arg(&*env, fp, 0))
    // 2. Let key be ? ToPropertyKey(propertyKey).
    key := object.ToPropertyKey(env, runtime.Arg(&*env, fp, 1)) else {
        return word.Exc
    }
    // 3. Let desc be ? target.[[GetOwnProperty]](key).
    res := DispatchGetOwnProperty(env, t, RgBlock, t.Load(&*env.vs, RgTarget), key)
    if res.outcome == OwnPropOutcome.Threw {
        return word.Exc
    }
    if res.outcome == OwnPropOutcome.Absent {
        return word.Undefined
    }
    // 4. Return FromPropertyDescriptor(desc).
    d := object.Described(&*env, t, RgBlock, &res.meta)
    return object.FromPropertyDescriptor(env, t, RgBlock, &d)
}

// ============================================================================
// 28.1.7 Reflect.getPrototypeOf ( target )
// ============================================================================

// ECMA-262 28.1.7 Reflect.getPrototypeOf (sec-reflect.getprototypeof)
/// Native implementation of `Reflect.getPrototypeOf(target)`.
export ReflectGetPrototypeOf(env: mut runtime.Env, fp: u64): word.Value {
    // 1. If target is not an Object, throw a TypeError exception.
    target := runtime.Arg(&*env, fp, 0)
    if !word.IsObject(target) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Reflect.getPrototypeOf called on non-object")
    }
    // 2. Return ? target.[[GetPrototypeOf]]().
    return DispatchGetPrototypeOf(env, target)
}

// ============================================================================
// 28.1.8 Reflect.has ( target, propertyKey )
// ============================================================================

// ECMA-262 28.1.8 Reflect.has (sec-reflect.has)
/// Native implementation of `Reflect.has(target, propertyKey)`.
export ReflectHas(env: mut runtime.Env, fp: u64): word.Value {
    // 1. If target is not an Object, throw a TypeError exception.
    if !word.IsObject(runtime.Arg(&*env, fp, 0)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Reflect.has called on non-object")
    }
    return runtime.WithTemps(env, fp, 2, 1, ReflectHasIn)
}

ReflectHasIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, 0, runtime.Arg(&*env, fp, 0))
    // 2. Let key be ? ToPropertyKey(propertyKey).
    key := object.ToPropertyKey(env, runtime.Arg(&*env, fp, 1)) else {
        return word.Exc
    }
    // 3. Return ? target.[[HasProperty]](key).
    return DispatchHasProperty(env, t.Load(&*env.vs, 0), key)
}

// ============================================================================
// 28.1.9 Reflect.isExtensible ( target )
// ============================================================================

// ECMA-262 28.1.9 Reflect.isExtensible (sec-reflect.isextensible)
/// Native implementation of `Reflect.isExtensible(target)`.
export ReflectIsExtensible(env: mut runtime.Env, fp: u64): word.Value {
    // 1. If target is not an Object, throw a TypeError exception.
    target := runtime.Arg(&*env, fp, 0)
    if !word.IsObject(target) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Reflect.isExtensible called on non-object")
    }
    // 2. Return ? target.[[IsExtensible]]().
    return DispatchIsExtensible(env, target)
}

// ============================================================================
// 28.1.10 Reflect.ownKeys ( target )
// ============================================================================

// ECMA-262 28.1.10 Reflect.ownKeys (sec-reflect.ownkeys)
/// Native implementation of `Reflect.ownKeys(target)`.
export ReflectOwnKeys(env: mut runtime.Env, fp: u64): word.Value {
    // 1. If target is not an Object, throw a TypeError exception.
    target := runtime.Arg(&*env, fp, 0)
    if !word.IsObject(target) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Reflect.ownKeys called on non-object")
    }
    // 2-3. Let keys be ? target.[[OwnPropertyKeys]](); Return CreateArrayFromList(keys).
    return DispatchOwnPropertyKeys(env, target)
}

// ============================================================================
// 28.1.11 Reflect.preventExtensions ( target )
// ============================================================================

// ECMA-262 28.1.11 Reflect.preventExtensions (sec-reflect.preventextensions)
/// Native implementation of `Reflect.preventExtensions(target)`.
export ReflectPreventExtensions(env: mut runtime.Env, fp: u64): word.Value {
    // 1. If target is not an Object, throw a TypeError exception.
    target := runtime.Arg(&*env, fp, 0)
    if !word.IsObject(target) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Reflect.preventExtensions called on non-object")
    }
    // 2. Return ? target.[[PreventExtensions]]().
    return DispatchPreventExtensions(env, target)
}

// ============================================================================
// 28.1.12 Reflect.set ( target, propertyKey, V [ , receiver ] )
// ============================================================================

// ECMA-262 28.1.12 Reflect.set (sec-reflect.set)
/// Native implementation of `Reflect.set(target, propertyKey, V [, receiver])`.
export ReflectSet(env: mut runtime.Env, fp: u64): word.Value {
    argc := runtime.ArgCount(&*env, fp)
    // 1. If target is not an Object, throw a TypeError exception.
    if !word.IsObject(runtime.Arg(&*env, fp, 0)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Reflect.set called on non-object")
    }
    has_receiver := argc >= 4
    t := runtime.Reserve(env, fp, 4, 3) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 2))
    // 3. If receiver is not present, set receiver to target.
    t.Store(mut *env.vs, 2, if has_receiver { runtime.Arg(&*env, fp, 3) } else { runtime.Arg(&*env, fp, 0) })
    return ReflectSetIn(env, fp, &t)
}

ReflectSetIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 2. Let key be ? ToPropertyKey(propertyKey).
    key := object.ToPropertyKey(env, runtime.Arg(&*env, fp, 1)) else {
        return word.Exc
    }
    // 4. Return ? target.[[Set]](key, V, receiver).
    return DispatchSet(env, t.Load(&*env.vs, 0), key, t.Load(&*env.vs, 1), t.Load(&*env.vs, 2))
}

// ============================================================================
// 28.1.13 Reflect.setPrototypeOf ( target, proto )
// ============================================================================

// ECMA-262 28.1.13 Reflect.setPrototypeOf (sec-reflect.setprototypeof)
/// Native implementation of `Reflect.setPrototypeOf(target, proto)`.
export ReflectSetPrototypeOf(env: mut runtime.Env, fp: u64): word.Value {
    // 1. If target is not an Object, throw a TypeError exception.
    target := runtime.Arg(&*env, fp, 0)
    if !word.IsObject(target) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Reflect.setPrototypeOf called on non-object")
    }
    // 2. If proto is not an Object and proto is not null, throw a TypeError exception.
    proto := runtime.Arg(&*env, fp, 1)
    if !word.IsObject(proto) && !word.IsNull(proto) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Reflect.setPrototypeOf prototype must be an object or null")
    }
    // 3. Return ? target.[[SetPrototypeOf]](proto).
    return DispatchSetPrototypeOf(env, target, proto)
}
