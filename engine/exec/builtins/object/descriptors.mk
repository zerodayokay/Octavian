// Why: Convert between ECMAScript Property Descriptor objects and `runtime.PropertyDescriptor` (ECMA-262 6.2.6.4, 6.2.6.5) while keeping descriptor values GC-rooted.
// What: `BlockObj`, `BlockValue`, `BlockGet`, `BlockSet`, `BlockCells`, `ToPropertyDescriptor`, `Described`, `FromPropertyDescriptor`, and `DefinePropertyOrThrow`.
// How: Stores the descriptor object and its `[[Value]]`, `[[Get]]`, and `[[Set]]` words in a four-slot `runtime.Temps` block so getters and allocations never leave unrooted heap references.

import oct_heap.word
import oct_object.prop
import oct_object.realm
import oct_object.shape
import runtime

/// A descriptor block's cells, from its first temporary: the object, then [[Value]], [[Get]] and [[Set]].
export const BlockObj: u64 = 0
/// [[Value]].
export const BlockValue: u64 = 1
/// [[Get]].
export const BlockGet: u64 = 2
/// [[Set]].
export const BlockSet: u64 = 3
/// The count of a block's cells.
export const BlockCells: u64 = 4

/// The descriptor fields in the order ToPropertyDescriptor reads them (steps 3 to 14) and FromPropertyDescriptor
/// writes them (steps 3 to 8 read value, writable, get, set, enumerable, configurable).
const FieldNames: [6]str = ["value", "writable", "get", "set", "enumerable", "configurable"]

/// Get(O, name) when HasProperty(O, name), O the block's object at `at` of `t`: the value, `word.Hole` when absent,
/// or a sentinel.
GetIfPresent(env: mut runtime.Env, t: &runtime.Temps, at: u64, name: str): word.Value {
    key := NamedKey(env, name) else {
        return word.Exc
    }
    has := runtime.ObjectHasProperty(env, word.RefIndex(t.Load(&*env.vs, at +% BlockObj)), key)
    if word.IsSentinel(has) {
        return has
    }
    if has == word.False {
        return word.Hole
    }
    // The name is interned again: HasProperty may run script (a Proxy's trap) that drops the atom's last name.
    key2 := NamedKey(env, name) else {
        return word.Exc
    }
    o := t.Load(&*env.vs, at +% BlockObj)
    return runtime.GetProperty(env, word.RefIndex(o), key2, o)
}

/// Reads boolean field `name` of the block's object into `d` (present bit `bit`, attribute `attr`): false with a
/// sentinel pending.
ReadFlag(env: mut runtime.Env, t: &runtime.Temps, at: u64, name: str, bit: u8, attr: u8, d: mut runtime.PropertyDescriptor): bool {
    v := GetIfPresent(env, t, at, name)
    if word.IsSentinel(v) {
        return false
    }
    if v != word.Hole {
        // b. Let x be ToBoolean(? Get(Obj, name)). c. Set desc.[[Field]] to x.
        d.present = d.present | bit
        if runtime.ToBoolean(env, v) == word.True {
            d.attrs = d.attrs | attr
        }
    }
    return true
}

/// Reads accessor field `name` of the block's object into block cell `cell`: true when present, false when absent,
/// none with a sentinel pending (a TypeError for a value that is neither callable nor undefined).
ReadAccessor(env: mut runtime.Env, t: &runtime.Temps, at: u64, cell: u64, name: str): ?bool {
    f := GetIfPresent(env, t, at, name)
    if word.IsSentinel(f) {
        return none
    }
    if f == word.Hole {
        return some(false)
    }
    t.Store(mut *env.vs, at +% cell, f)
    // b. If IsCallable(getter) is false and getter is not undefined, throw a TypeError exception.
    g := t.Load(&*env.vs, at +% cell)
    if !word.IsUndefined(g) && !runtime.IsCallable(env, g) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "getter or setter is not a function")
        return none
    }
    return some(true)
}

// ECMA-262 6.2.6.5 ToPropertyDescriptor (sec-topropertydescriptor)
/// The descriptor the block's object at `at` of `t` describes: its present fields and attributes, its value fields
/// left in the block (Described reads them); none with `cx.pending` set.
export ToPropertyDescriptor(env: mut runtime.Env, t: &runtime.Temps, at: u64): ?runtime.PropertyDescriptor {
    // 1. If Obj is not an Object, throw a TypeError exception.
    if !word.IsObject(t.Load(&*env.vs, at +% BlockObj)) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "property description must be an object")
        return none
    }
    // 2. Let desc be a new Property Descriptor that initially has no fields.
    var d := runtime.PropertyDescriptor(present: 0, attrs: 0, value: word.Undefined, get: word.Undefined, set: word.Undefined)
    for cell in BlockValue..BlockCells {
        t.Store(mut *env.vs, at +% cell, word.Undefined)
    }
    // 3-6. enumerable, then configurable.
    if !ReadFlag(env, t, at, "enumerable", runtime.DescEnumerable, shape.AttrEnumerable, mut d) || !ReadFlag(env, t, at, "configurable", runtime.DescConfigurable, shape.AttrConfigurable, mut d) {
        return none
    }
    // 7-8. value.
    v := GetIfPresent(env, t, at, "value")
    if word.IsSentinel(v) {
        return none
    }
    if v != word.Hole {
        d.present = d.present | runtime.DescValue
        t.Store(mut *env.vs, at +% BlockValue, v)
    }
    // 9-10. writable.
    if !ReadFlag(env, t, at, "writable", runtime.DescWritable, shape.AttrWritable, mut d) {
        return none
    }
    // 11-12. get. 13-14. set.
    has_get := ReadAccessor(env, t, at, BlockGet, "get") else {
        return none
    }
    if has_get {
        d.present = d.present | runtime.DescGet
    }
    has_set := ReadAccessor(env, t, at, BlockSet, "set") else {
        return none
    }
    if has_set {
        d.present = d.present | runtime.DescSet
    }
    // 15. If desc has a [[Get]] or [[Set]] field, then a. If desc has a [[Value]] or [[Writable]] field, throw a
    // TypeError exception.
    if runtime.IsAccessorDescriptor(&d) && runtime.IsDataDescriptor(&d) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "invalid property descriptor: both accessors and a value or writable")
        return none
    }
    // 16. Return desc.
    return some(d)
}

/// `d` with its value, getter and setter read from the block at `at` of `t`: built right before the define that
/// takes it, with no allocation in between.
export Described(env: &runtime.Env, t: &runtime.Temps, at: u64, d: &runtime.PropertyDescriptor): runtime.PropertyDescriptor {
    return runtime.PropertyDescriptor(
        present: d.present,
        attrs: d.attrs,
        value: t.Load(&*env.vs, at +% BlockValue),
        get: t.Load(&*env.vs, at +% BlockGet),
        set: t.Load(&*env.vs, at +% BlockSet),
    )
}

// ECMA-262 6.2.6.4 FromPropertyDescriptor (sec-frompropertydescriptor)
/// A new ordinary object with `d`'s present fields, made in the block at `at` of `t` (its value fields stored there
/// first, before anything allocates), or a sentinel.
export FromPropertyDescriptor(env: mut runtime.Env, t: &runtime.Temps, at: u64, d: &runtime.PropertyDescriptor): word.Value {
    t.Store(mut *env.vs, at +% BlockValue, d.value)
    t.Store(mut *env.vs, at +% BlockGet, d.get)
    t.Store(mut *env.vs, at +% BlockSet, d.set)
    // 1. If Desc is undefined, return undefined (the caller's). 2. Let obj be OrdinaryObjectCreate(%Object.prototype%).
    obj := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(obj) {
        return obj
    }
    t.Store(mut *env.vs, at +% BlockObj, obj)
    // 3-8. For each present field, in order: Perform ! CreateDataPropertyOrThrow(obj, name, field).
    bits := [runtime.DescValue, runtime.DescWritable, runtime.DescGet, runtime.DescSet, runtime.DescEnumerable, runtime.DescConfigurable]
    for i in 0..6 {
        if !d.Has(bits[i]) {
            continue
        }
        atom := env.s.InternBytes(env.atoms, FieldNames[i].AsBytes()) else {
            return runtime.InternalIn(env)
        }
        v := match i {
            0 { t.Load(&*env.vs, at +% BlockValue) }
            1 { word.BoxBool((d.attrs & shape.AttrWritable) != 0) }
            2 { t.Load(&*env.vs, at +% BlockGet) }
            3 { t.Load(&*env.vs, at +% BlockSet) }
            4 { word.BoxBool((d.attrs & shape.AttrEnumerable) != 0) }
            _ { word.BoxBool((d.attrs & shape.AttrConfigurable) != 0) }
        }
        r := runtime.GenericDefineNamed(env, t.Load(&*env.vs, at +% BlockObj), atom, v)
        if word.IsSentinel(r) {
            return r
        }
    }
    // 9. Return obj.
    return t.Load(&*env.vs, at +% BlockObj)
}

// ECMA-262 7.3.8 DefinePropertyOrThrow (sec-definepropertyorthrow)
/// DefinePropertyOrThrow(O, key, desc): true, or false with a sentinel pending (a TypeError when
/// [[DefineOwnProperty]] refuses).
export DefinePropertyOrThrow(env: mut runtime.Env, obj: u32, key: prop.PropertyKey, desc: &runtime.PropertyDescriptor): bool {
    // 1. Let success be ? O.[[DefineOwnProperty]](P, desc).
    r := runtime.DefineOwnProperty(env, obj, key, desc)
    if word.IsSentinel(r) {
        return false
    }
    // 2. If success is false, throw a TypeError exception.
    if r == word.False {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "cannot redefine property")
        return false
    }
    // 3. Return unused.
    return true
}
