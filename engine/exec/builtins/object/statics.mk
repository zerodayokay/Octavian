// Why: Implement the `Object` constructor and static methods that do not require scratch key-list buffers (ECMA-262 20.1.1-20.1.2, 7.3.15-7.3.16).
// What: `ObjectConstructor`, `ObjectCreateIn`, `PrototypeFrom`, `WrapperFromConstructor`, `DpCells`, `DefineProperty`, `GdCells`, `GetOwnPropertyDescriptor`, `DescriptorObject`, `GetPrototypeOf`, `SetPrototypeOf`, `Is`, `HasOwn`, `HasOwnProperty`, `IsExtensible`, `PreventExtensions`, `Level`, `FreezeObject`, `SetIntegrityLevel`, `TestIntegrityLevel`, and `IsFrozen`.
// How: Keeps transient values in `runtime.Temps`, takes shape integrity edges for ordinary `seal`/`freeze`, unmaps frozen mapped-arguments objects, and routes `Proxy` objects through their trap sequences.

import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.exotic
import oct_object.prop
import oct_object.realm
import oct_object.shape
import runtime

// ECMA-262 20.1.1.1 Object (sec-object-value)
/// Object(value) with `new_target` (undefined for a call) and the active function `callee`: an object, or a sentinel.
export ObjectConstructor(env: mut runtime.Env, new_target: word.Value, callee: word.Value, value: word.Value): word.Value {
    // 1. If NewTarget is neither undefined nor the active function object, then a. Return ?
    // OrdinaryCreateFromConstructor(NewTarget, "%Object.prototype%").
    if !word.IsUndefined(new_target) && new_target != callee {
        return runtime.OrdinaryCreateFromConstructor(env, new_target, realm.IntrinsicId.ObjectProto)
    }
    // 2. If value is either undefined or null, return OrdinaryObjectCreate(%Object.prototype%).
    if word.IsUndefinedOrNull(value) {
        return runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    }
    // 3. Return ! ToObject(value).
    return runtime.ToObject(env, value)
}

// ECMA-262 10.1.12 OrdinaryObjectCreate (sec-ordinaryobjectcreate)
/// OrdinaryObjectCreate(proto) for the prototype in temporary `at` of `t` (an object or null), which the new object
/// replaces there: the object, or a sentinel.
export ObjectCreateIn(env: mut runtime.Env, t: &runtime.Temps, at: u64): word.Value {
    // 1-3. MakeBasicObject, then set [[Prototype]] to proto: the realm's %Object.prototype% root, then the prototype
    // edge unless proto is that intrinsic.
    o := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(o) {
        return o
    }
    proto := t.Load(&*env.vs, at)
    t.Store(mut *env.vs, at, o)
    if proto == env.realm.GetIntrinsic(realm.IntrinsicId.ObjectProto) {
        return o
    }
    r := runtime.SetPrototypeOf(env, word.RefIndex(t.Load(&*env.vs, at)), proto)
    return if word.IsSentinel(r) { r } else { t.Load(&*env.vs, at) }
}

// ECMA-262 10.1.14 GetPrototypeFromConstructor (sec-getprototypefromconstructor)
// Steps 3 and 4.
/// A custom prototype or sentinel, or none to keep the active realm's default.
export PrototypeFrom(env: mut runtime.Env, constructor: word.Value, fallback: realm.IntrinsicId): ?word.Value {
    p := runtime.ConstructorPrototype(env, constructor, fallback)
    return if word.IsUndefined(p) { none } else { some(p) }
}

/// A wrapper of primitive `prim` (ToObject's, Table 13) whose prototype is `new_target`'s `prototype` when that is an
/// object (OrdinaryCreateFromConstructor with the [[XData]] slot, as the Number, Boolean and String constructors make
/// one), or a sentinel. Their natives call it with values, so it roots them in the frame on top (TopTemps).
export WrapperFromConstructor(env: mut runtime.Env, new_target: word.Value, prim: word.Value): word.Value {
    t := runtime.ReserveTopWith(env, &[prim, new_target]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return WrapperIn(env, &t)
}

/// WrapperFromConstructor's temporaries: the primitive, then its wrapper; `newTarget`, then the prototype.
const WrapPrim: u64 = 0
const WrapProto: u64 = 1
const WrapCells: u64 = 2

/// WrapperFromConstructor's steps over its temporaries `t`.
WrapperIn(env: mut runtime.Env, t: &runtime.Temps): word.Value {
    prim := t.Load(&*env.vs, WrapPrim)
    fallback := if word.IsNumber(prim) { realm.IntrinsicId.NumberProto } else if word.IsString(prim) { realm.IntrinsicId.StringProto } else { realm.IntrinsicId.BooleanProto }
    proto := PrototypeFrom(env, t.Load(&*env.vs, WrapProto), fallback)
    has_proto := proto.IsSome()
    if p := proto {
        if word.IsSentinel(p) {
            return p
        }
        t.Store(mut *env.vs, WrapProto, p)
    }
    o := runtime.ToObject(env, t.Load(&*env.vs, WrapPrim))
    if word.IsSentinel(o) || !has_proto {
        return o
    }
    t.Store(mut *env.vs, WrapPrim, o)
    r := runtime.SetPrototypeOf(env, word.RefIndex(t.Load(&*env.vs, WrapPrim)), t.Load(&*env.vs, WrapProto))
    return if word.IsSentinel(r) { r } else { t.Load(&*env.vs, WrapPrim) }
}

/// Object.defineProperty's temporaries: the key (KeyWord), then a descriptor block.
const DpKey: u64 = 0
const DpBlock: u64 = 1
/// The count of Object.defineProperty's temporaries.
export const DpCells: u64 = DpBlock + BlockCells

// ECMA-262 20.1.2.4 Object.defineProperty (sec-object.defineproperty)
/// `O` (argument 0 of the frame at `fp`) with property `P` (argument 1) defined from `Attributes` (argument 2), with
/// temporaries `t`; or a sentinel.
export DefineProperty(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. If O is not an Object, throw a TypeError exception.
    if !word.IsObject(runtime.Arg(&*env, fp, 0)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Object.defineProperty called on non-object")
    }
    // 2. Let key be ? ToPropertyKey(P).
    key := ToPropertyKey(env, runtime.Arg(&*env, fp, 1)) else {
        return word.Exc
    }
    t.Store(mut *env.vs, DpKey, KeyWord(key))
    // 3. Let desc be ? ToPropertyDescriptor(Attributes).
    t.Store(mut *env.vs, DpBlock +% BlockObj, runtime.Arg(&*env, fp, 2))
    desc := ToPropertyDescriptor(env, t, DpBlock) else {
        return word.Exc
    }
    // 4. Perform ? DefinePropertyOrThrow(O, key, desc). 5. Return O.
    d := Described(&*env, t, DpBlock, &desc)
    if !DefinePropertyOrThrow(env, word.RefIndex(runtime.Arg(&*env, fp, 0)), KeyIn(&*env, t, DpKey), &d) {
        return word.Exc
    }
    return runtime.Arg(&*env, fp, 0)
}

/// Object.getOwnPropertyDescriptor's temporaries: ToObject(O), then a descriptor block.
const GdObj: u64 = 0
const GdBlock: u64 = 1
/// The count of Object.getOwnPropertyDescriptor's temporaries.
export const GdCells: u64 = GdBlock + BlockCells

// ECMA-262 20.1.2.8 Object.getOwnPropertyDescriptor (sec-object.getownpropertydescriptor)
/// The descriptor object of own property `P` (argument 1 of the frame at `fp`) of ToObject(`O`) (argument 0), with
/// temporaries `t`: an object, undefined, or a sentinel.
export GetOwnPropertyDescriptor(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let obj be ? ToObject(O).
    obj := runtime.ToObject(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(obj) {
        return obj
    }
    t.Store(mut *env.vs, GdObj, obj)
    // 2. Let key be ? ToPropertyKey(P): used at once, before anything allocates.
    key := ToPropertyKey(env, runtime.Arg(&*env, fp, 1)) else {
        return word.Exc
    }
    // 3. Let desc be ? obj.[[GetOwnProperty]](key). 4. Return FromPropertyDescriptor(desc).
    return DescriptorObject(env, t, GdBlock, word.RefIndex(t.Load(&*env.vs, GdObj)), key)
}

/// FromPropertyDescriptor(obj.[[GetOwnProperty]](key)), made in the descriptor block at `at` of `t`: an object,
/// undefined, or a sentinel (propagates Proxy trap exceptions intact).
export DescriptorObject(env: mut runtime.Env, t: &runtime.Temps, at: u64, obj: u32, key: prop.PropertyKey): word.Value {
    res := runtime.GetOwnPropertyStatus(env, obj, key)
    if res.outcome == runtime.ProxyOwnOutcome.Term {
        return word.Term
    }
    if res.outcome == runtime.ProxyOwnOutcome.Exc {
        return word.Exc
    }
    if res.outcome == runtime.ProxyOwnOutcome.Absent {
        return word.Undefined
    }
    return FromPropertyDescriptor(env, t, at, &res.desc)
}

// ECMA-262 20.1.2.12 Object.getPrototypeOf (sec-object.getprototypeof)
/// The prototype of ToObject(`o`), or a sentinel.
export GetPrototypeOf(env: mut runtime.Env, o: word.Value): word.Value {
    // 1. Let obj be ? ToObject(O). 2. Return ? obj.[[GetPrototypeOf]]().
    obj := runtime.ToObject(env, o)
    if word.IsSentinel(obj) {
        return obj
    }
    return runtime.GetPrototypeOf(env, word.RefIndex(obj))
}

// ECMA-262 20.1.2.23 Object.setPrototypeOf (sec-object.setprototypeof)
/// `O` (argument 0 of the frame at `fp`), its prototype set to `proto` (argument 1), or a sentinel.
export SetPrototypeOf(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Set O to ? RequireObjectCoercible(O).
    if word.IsSentinel(RequireObjectCoercible(env, runtime.Arg(&*env, fp, 0))) {
        return word.Exc
    }
    // 2. If proto is not an Object and proto is not null, throw a TypeError exception.
    proto := runtime.Arg(&*env, fp, 1)
    if !word.IsObject(proto) && !word.IsNull(proto) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Object prototype may only be an Object or null")
    }
    // 3. If O is not an Object, return O.
    o := runtime.Arg(&*env, fp, 0)
    if !word.IsObject(o) {
        return o
    }
    // 4. Let status be ? O.[[SetPrototypeOf]](proto). 5. If status is false, throw a TypeError exception.
    status := runtime.SetPrototypeOf(env, word.RefIndex(o), proto)
    if word.IsSentinel(status) {
        return status
    }
    if status == word.False {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "cannot set prototype")
    }
    // 6. Return O.
    return runtime.Arg(&*env, fp, 0)
}

// ECMA-262 20.1.2.15 Object.is (sec-object.is)
/// SameValue(value1, value2) as a Boolean, or a sentinel (out of memory flattening a rope).
export Is(env: mut runtime.Env, value1: word.Value, value2: word.Value): word.Value {
    // 1. Return SameValue(value1, value2).
    same := runtime.SameValue(mut *env.s, value1, value2) else {
        return runtime.InternalIn(env)
    }
    return word.BoxBool(same)
}

// ECMA-262 20.1.2.14 Object.hasOwn (sec-object.hasown)
/// HasOwnProperty(ToObject(O), ToPropertyKey(P)) for arguments 0 and 1 of the frame at `fp`, ToObject's result in
/// temporary 0 of `t`; or a sentinel.
export HasOwn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let obj be ? ToObject(O).
    obj := runtime.ToObject(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(obj) {
        return obj
    }
    t.Store(mut *env.vs, 0, obj)
    // 2. Let key be ? ToPropertyKey(P). 3. Return ? HasOwnProperty(obj, key).
    key := ToPropertyKey(env, runtime.Arg(&*env, fp, 1)) else {
        return word.Exc
    }
    return HasOwnProperty(env, word.RefIndex(t.Load(&*env.vs, 0)), key)
}

// ECMA-262 7.3.12 HasOwnProperty (sec-hasownproperty)
/// True when `obj` has own property `key`, False, or a sentinel (propagates Proxy trap exceptions intact).
export HasOwnProperty(env: mut runtime.Env, obj: u32, key: prop.PropertyKey): word.Value {
    // 1. Let desc be ? O.[[GetOwnProperty]](P). 2. If desc is undefined, return false. 3. Return true.
    res := runtime.GetOwnPropertyStatus(env, obj, key)
    if res.outcome == runtime.ProxyOwnOutcome.Term {
        return word.Term
    }
    if res.outcome == runtime.ProxyOwnOutcome.Exc {
        return word.Exc
    }
    return word.BoxBool(res.outcome == runtime.ProxyOwnOutcome.Found)
}

// ECMA-262 20.1.2.16 Object.isExtensible (sec-object.isextensible)
/// IsExtensible(o): false for a primitive; propagates Proxy `isExtensible` trap errors intact.
export IsExtensible(env: mut runtime.Env, o: word.Value): word.Value {
    // 1. If O is not an Object, return false. 2. Return ? IsExtensible(O).
    if !word.IsObject(o) {
        return word.False
    }
    return runtime.IsExtensible(env, word.RefIndex(o))
}

// ECMA-262 20.1.2.20 Object.preventExtensions (sec-object.preventextensions)
/// `O` (argument 0 of the frame at `fp`), made non-extensible, or a sentinel.
export PreventExtensions(env: mut runtime.Env, fp: u64): word.Value {
    // 1. If O is not an Object, return O.
    o := runtime.Arg(&*env, fp, 0)
    if !word.IsObject(o) {
        return o
    }
    // 2. Let status be ? O.[[PreventExtensions]](). 3. If status is false, throw a TypeError exception.
    status := runtime.PreventExtensions(env, word.RefIndex(o))
    if word.IsSentinel(status) {
        return status
    }
    if status == word.False {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "cannot prevent extensions")
    }
    // 4. Return O.
    return runtime.Arg(&*env, fp, 0)
}

/// The integrity levels (7.3.15 and 7.3.16): their shape edges.
export enum Level {
    Sealed
    Frozen
}

/// The shape edge of level `l`.
EdgeOf(l: Level): u8 {
    return if l == Level.Frozen { shape.EdgeFreeze } else { shape.EdgeSeal }
}

// ECMA-262 20.1.2.6 Object.freeze (sec-object.freeze)
// ECMA-262 20.1.2.22 Object.seal (sec-object.seal)
/// `O` (argument 0 of the frame at `fp`) at integrity level `l`, or a sentinel.
export FreezeObject(env: mut runtime.Env, fp: u64, l: Level): word.Value {
    // 1. If O is not an Object, return O.
    o := runtime.Arg(&*env, fp, 0)
    if !word.IsObject(o) {
        return o
    }
    // 2. Let status be ? SetIntegrityLevel(O, level). 3. If status is false, throw a TypeError exception.
    status := SetIntegrityLevel(env, word.RefIndex(o), l)
    if word.IsSentinel(status) {
        return status
    }
    if status == word.False {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot prevent extensions")
    }
    // 4. Return O.
    return runtime.Arg(&*env, fp, 0)
}

/// Calls `env.proxy.own_property_keys` on rooted Proxy `t[obj_slot]`, storing the resulting JS Array into
/// `t[out_slot]` and returning its length, or `none` with a pending exception/termination.
ProxyKeysInto(env: mut runtime.Env, t: &runtime.Temps, obj_slot: u64, out_slot: u64): ?u32 {
    hooks := env.proxy else {
        _ = runtime.InternalIn(env)
        return none
    }
    f := hooks.own_property_keys
    arr := f(env, t.Load(&*env.vs, obj_slot))
    if word.IsSentinel(arr) {
        return none
    }
    t.Store(mut *env.vs, out_slot, arr)
    var h := runtime.HeapOf(mut *env.s)
    return some(elements.ArrayLength(&h, word.RefIndex(t.Load(&*env.vs, out_slot))))
}

/// Converts rooted Proxy key `t[arr_slot][j]` (String or Symbol) to a storage `prop.PropertyKey`.
ProxyKeyAt(env: mut runtime.Env, t: &runtime.Temps, arr_slot: u64, j: u32): ?prop.PropertyKey {
    return ToPropertyKey(env, runtime.ItemIn(env, t, arr_slot, j))
}

/// Full ECMA-262 7.3.15 SetIntegrityLevel routing through Proxy traps (`preventExtensions`, `ownKeys`,
/// `getOwnPropertyDescriptor`, `defineProperty`).
SetIntegrityLevelProxy(env: mut runtime.Env, obj: u32, l: Level): word.Value {
    obj_w := word.EncodeObject(obj) else {
        return runtime.InternalIn(env)
    }
    t := runtime.ReserveTopWith(env, &[obj_w, word.Undefined]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    // 1. Let status be ? O.[[PreventExtensions]](). 2. If status is false, return false.
    status := runtime.PreventExtensions(env, word.RefIndex(t.Load(&*env.vs, 0)))
    if word.IsSentinel(status) || status == word.False {
        return status
    }
    // 3. Let keys be ? O.[[OwnPropertyKeys]]().
    n := ProxyKeysInto(env, &t, 0, 1) else {
        return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
    }
    // 4. If level is sealed, define { [[Configurable]]: false } on every key.
    if l == Level.Sealed {
        desc := runtime.PropertyDescriptor(
            present: runtime.DescConfigurable,
            attrs: 0,
            value: word.Undefined,
            get: word.Undefined,
            set: word.Undefined,
        )
        var j: u32 = 0
        for j < n {
            key := ProxyKeyAt(env, &t, 1, j) else {
                return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
            }
            if !DefinePropertyOrThrow(env, word.RefIndex(t.Load(&*env.vs, 0)), key, &desc) {
                return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
            }
            j = j +% 1
        }
        return word.True
    }
    // 5. Else (frozen): query [[GetOwnProperty]] per key and clear configurable (plus writable for data properties).
    var j: u32 = 0
    for j < n {
        key := ProxyKeyAt(env, &t, 1, j) else {
            return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
        }
        cur := runtime.GetOwnPropertyStatus(env, word.RefIndex(t.Load(&*env.vs, 0)), key)
        if cur.outcome == runtime.ProxyOwnOutcome.Term {
            return word.Term
        }
        if cur.outcome == runtime.ProxyOwnOutcome.Exc {
            return word.Exc
        }
        if cur.outcome == runtime.ProxyOwnOutcome.Found {
            present := if runtime.IsAccessorDescriptor(&cur.desc) {
                runtime.DescConfigurable
            } else {
                runtime.DescConfigurable | runtime.DescWritable
            }
            desc := runtime.PropertyDescriptor(
                present: present,
                attrs: 0,
                value: word.Undefined,
                get: word.Undefined,
                set: word.Undefined,
            )
            key2 := ProxyKeyAt(env, &t, 1, j) else {
                return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
            }
            if !DefinePropertyOrThrow(env, word.RefIndex(t.Load(&*env.vs, 0)), key2, &desc) {
                return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
            }
        }
        j = j +% 1
    }
    // 6. Return true.
    return word.True
}

// ECMA-262 7.3.15 SetIntegrityLevel (sec-setintegritylevel)
/// Applies level `l` to object `obj`: True, False (when a Proxy `preventExtensions` trap returns false), or a sentinel.
/// Ordinary objects take a single interned integrity edge; Proxies route through all 4 traps.
export SetIntegrityLevel(env: mut runtime.Env, obj: u32, l: Level): word.Value {
    kind := InstanceTypeOf(env, obj)
    if kind == cell.InstanceProxy {
        return SetIntegrityLevelProxy(env, obj, l)
    }
    if kind == cell.InstanceModuleNamespace {
        // No module namespace descriptor can change. The exact no-op
        // cases are already at the requested level, including empty modules.
        var sc := env.scratch.Sub() else {
            return runtime.InternalIn(env)
        }
        defer sc.Free()
        return TestIntegrityLevel(env, &sc, obj, l)
    }
    if (ShapeFlags(env, obj) & shape.ShapeFlagIntegerIndexed) != 0 {
        status := runtime.PreventExtensions(env, obj)
        if status != word.True {
            return status
        }
        // Index 0 is the first own key when there are any elements. Its
        // descriptor rejects configurable:false. Preserve non-extensibility.
        if runtime.IsValidIntegerIndex(&*env, obj, kind, 0.0) {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot redefine a TypedArray index")
        }
    }
    var h := runtime.HeapOf(mut *env.s)
    // 6.b's defines make every index of a mapped arguments object non-writable, which unmaps it (10.4.4.2 step
    // 7.b.ii): the flag does not, so a freeze unmaps first. A seal keeps the mappings.
    if l == Level.Frozen && h.Kind(obj) == elements.KindMappedArguments {
        exotic.ArgumentsUnmapAll(mut h, obj) else {
            return runtime.InternalIn(env)
        }
    }
    // 1-4. Let status be ? O.[[PreventExtensions]](); 5-6. the level's attributes on every own key.
    prop.SetIntegrity(mut h, env.ss, env.agent, obj, EdgeOf(l)) else {
        return runtime.InternalIn(env)
    }
    // 7. Return true.
    return word.True
}

/// The shape flags of object `obj`: one shape read.
ShapeFlags(env: mut runtime.Env, obj: u32): u16 {
    var h := runtime.HeapOf(mut *env.s)
    return env.ss.GetShape(h.ShapeId(obj)).flags
}

/// ECMA-262 7.3.16 TestIntegrityLevel for a Proxy object: routes through `isExtensible`, `ownKeys`, and
/// `getOwnPropertyDescriptor` traps with rooted key array.
TestIntegrityLevelProxy(env: mut runtime.Env, obj: u32, l: Level): word.Value {
    obj_w := word.EncodeObject(obj) else {
        return runtime.InternalIn(env)
    }
    t := runtime.ReserveTopWith(env, &[obj_w, word.Undefined]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    // 1. Let extensible be ? IsExtensible(O). 2. If extensible is true, return false.
    ext := runtime.IsExtensible(env, word.RefIndex(t.Load(&*env.vs, 0)))
    if word.IsSentinel(ext) {
        return ext
    }
    if ext == word.True {
        return word.False
    }
    // 4. Let keys be ? O.[[OwnPropertyKeys]]().
    n := ProxyKeysInto(env, &t, 0, 1) else {
        return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
    }
    // 5. For each element k of keys, do
    var j: u32 = 0
    for j < n {
        key := ProxyKeyAt(env, &t, 1, j) else {
            return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
        }
        res := runtime.GetOwnPropertyStatus(env, word.RefIndex(t.Load(&*env.vs, 0)), key)
        if res.outcome == runtime.ProxyOwnOutcome.Term {
            return word.Term
        }
        if res.outcome == runtime.ProxyOwnOutcome.Exc {
            return word.Exc
        }
        if res.outcome == runtime.ProxyOwnOutcome.Found {
            if (res.desc.attrs & shape.AttrConfigurable) != 0 {
                return word.False
            }
            if l == Level.Frozen && runtime.IsDataDescriptor(&res.desc) && (res.desc.attrs & shape.AttrWritable) != 0 {
                return word.False
            }
        }
        j = j +% 1
    }
    return word.True
}

// ECMA-262 7.3.16 TestIntegrityLevel (sec-testintegritylevel)
/// True when object `obj` is at level `l`, False, or a sentinel. Ordinary shapes with the level's flag answer at
/// once; Proxies route through `isExtensible`, `ownKeys`, and `getOwnPropertyDescriptor` traps.
export TestIntegrityLevel(env: mut runtime.Env, a: &Arena, obj: u32, l: Level): word.Value {
    if InstanceTypeOf(env, obj) == cell.InstanceProxy {
        return TestIntegrityLevelProxy(env, obj, l)
    }
    flags := ShapeFlags(env, obj)
    if (flags & shape.ShapeFlagIntegerIndexed) != 0 && runtime.IsValidIntegerIndex(&*env, obj, InstanceTypeOf(env, obj), 0.0) {
        return word.False
    }
    if shape.IntegrityHolds(flags, EdgeOf(l)) {
        return word.True
    }
    // 1. Let extensible be ? IsExtensible(O). 2. If extensible is true, return false.
    if (flags & shape.ShapeFlagExtensible) != 0 {
        return word.False
    }
    // 3. NOTE. 4. Let keys be ? O.[[OwnPropertyKeys]]().
    keys := ReadOwnKeys(env, a, obj) else {
        return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
    }
    // 5. For each element k of keys, do
    for j in 0..keys.Len() {
        // a. Let currentDesc be ? O.[[GetOwnProperty]](k). b. If currentDesc is not undefined, then
        res := runtime.GetOwnPropertyStatus(env, obj, keys.Key(&*env, j))
        if res.outcome == runtime.ProxyOwnOutcome.Term {
            return word.Term
        }
        if res.outcome == runtime.ProxyOwnOutcome.Exc {
            return word.Exc
        }
        if res.outcome == runtime.ProxyOwnOutcome.Found {
            // i. If currentDesc.[[Configurable]] is true, return false.
            if (res.desc.attrs & shape.AttrConfigurable) != 0 {
                return word.False
            }
            // ii. If level is frozen and IsDataDescriptor(currentDesc) is true, then 1. If
            // currentDesc.[[Writable]] is true, return false.
            if l == Level.Frozen && runtime.IsDataDescriptor(&res.desc) && (res.desc.attrs & shape.AttrWritable) != 0 {
                return word.False
            }
        }
    }
    // 6. Return true.
    return word.True
}

// ECMA-262 20.1.2.17 Object.isFrozen (sec-object.isfrozen)
// ECMA-262 20.1.2.18 Object.isSealed (sec-object.issealed)
/// TestIntegrityLevel(o, l): true for a primitive.
export IsFrozen(env: mut runtime.Env, a: &Arena, o: word.Value, l: Level): word.Value {
    // 1. If O is not an Object, return true. 2. Return ? TestIntegrityLevel(O, level).
    if !word.IsObject(o) {
        return word.True
    }
    return TestIntegrityLevel(env, a, word.RefIndex(o), l)
}
