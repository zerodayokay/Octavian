// Why: Implement `%Object.prototype%` methods and legacy `Object.prototype` accessor builtins (ECMA-262 20.1.3).
// What: `HasOwnPropertyMethod`, `IsPrototypeOf`, `PropertyIsEnumerable`, `ToLocaleString`, `ObjectToString`, `ValueOf`, `ProtoGetter`, `ProtoSetter`, `DefineAccessor`, `LaCells`, `LookupAccessor`, `IsArray`, and `BuiltinTag`.
// How: Re-reads frame arguments after calls that may collect or run script, roots intermediate objects and keys in `runtime.Temps`, and unwraps Proxies in `IsArray` and `ObjectToString`.

import oct_heap.word
import oct_object.cell
import oct_object.prop
import oct_object.shape
import runtime

// ECMA-262 20.1.3.2 Object.prototype.hasOwnProperty (sec-object.prototype.hasownproperty)
/// Whether ToObject(this) has own property `V` (argument 0 of the frame at `fp`), the key in temporary 0 of `t`; or a
/// sentinel.
export HasOwnPropertyMethod(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let P be ? ToPropertyKey(V). 2. Let O be ? ToObject(this value). 3. Return ? HasOwnProperty(O, P).
    key := ToPropertyKey(env, runtime.Arg(&*env, fp, 0)) else {
        return word.Exc
    }
    t.Store(mut *env.vs, 0, KeyWord(key))
    o := runtime.ToObject(env, runtime.ThisArg(&*env, fp))
    if word.IsSentinel(o) {
        return o
    }
    return HasOwnProperty(env, word.RefIndex(o), KeyIn(&*env, t, 0))
}

// ECMA-262 20.1.3.3 Object.prototype.isPrototypeOf (sec-object.prototype.isprototypeof)
/// Whether ToObject(this) is on the prototype chain of `V` (argument 0 of the frame at `fp`), ToObject's result in
/// temporary 0 of `t`; or a sentinel.
export IsPrototypeOf(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. If V is not an Object, return false.
    if !word.IsObject(runtime.Arg(&*env, fp, 0)) {
        return word.False
    }
    // 2. Let O be ? ToObject(this value).
    o := runtime.ToObject(env, runtime.ThisArg(&*env, fp))
    if word.IsSentinel(o) {
        return o
    }
    t.Store(mut *env.vs, 0, o)
    // 3. Repeat: a. Set V to ? V.[[GetPrototypeOf]](). b. If V is null, return false. c. If SameValue(O, V) is
    // true, return true.
    var p := runtime.Arg(&*env, fp, 0)
    for {
        p = runtime.GetPrototypeOf(env, word.RefIndex(p))
        if word.IsSentinel(p) || word.IsNull(p) {
            return if word.IsNull(p) { word.False } else { p }
        }
        if p == t.Load(&*env.vs, 0) {
            return word.True
        }
    }
}

// ECMA-262 20.1.3.4 Object.prototype.propertyIsEnumerable (sec-object.prototype.propertyisenumerable)
/// Whether ToObject(this) has an enumerable own property `V` (argument 0 of the frame at `fp`), the key in temporary
/// 0 of `t`; or a sentinel.
export PropertyIsEnumerable(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let P be ? ToPropertyKey(V). 2. Let O be ? ToObject(this value).
    key := ToPropertyKey(env, runtime.Arg(&*env, fp, 0)) else {
        return word.Exc
    }
    t.Store(mut *env.vs, 0, KeyWord(key))
    o := runtime.ToObject(env, runtime.ThisArg(&*env, fp))
    if word.IsSentinel(o) {
        return o
    }
    // 3. Let desc be ? O.[[GetOwnProperty]](P). 4. If desc is undefined, return false. 5. Return desc.[[Enumerable]].
    e := IsEnumerableOwn(env, word.RefIndex(o), KeyIn(&*env, t, 0)) else {
        return word.Exc
    }
    return word.BoxBool(e)
}

// ECMA-262 20.1.3.5 Object.prototype.toLocaleString (sec-object.prototype.tolocalestring)
/// Invoke(this, "toString") for the frame at `fp`, or a sentinel.
export ToLocaleString(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let O be the this value. 2. Return ? Invoke(O, "toString").
    f := runtime.GenericGetNamed(env, runtime.ThisArg(&*env, fp), env.names.to_string)
    if word.IsSentinel(f) {
        return f
    }
    return runtime.Call0(env, f, runtime.ThisArg(&*env, fp))
}

// ECMA-262 7.2.2 IsArray (sec-isarray)
/// Recursive Proxy-unwrapping IsArray for Object.prototype.toString step 4: `word.True`, `word.False`, or `word.Exc`
/// (TypeError pending when a revoked Proxy is encountered).
IsArrayForToString(env: mut runtime.Env, v: word.Value): word.Value {
    var cur := v
    for {
        if !word.IsObject(cur) {
            return word.False
        }
        idx := word.RefIndex(cur)
        var h := runtime.HeapOf(mut *env.s)
        rec := env.ss.GetShape(h.ShapeId(idx))
        if rec.instance_type == cell.InstanceArray {
            return word.True
        }
        if rec.instance_type == cell.InstanceProxy {
            sz := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
            target := h.LoadValue(idx, sz, 16)
            if word.IsNull(target) || !word.IsObject(target) {
                return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot perform 'IsArray' on a proxy that has been revoked")
            }
            cur = target
            continue
        }
        return word.False
    }
}

// ECMA-262 20.1.3.6 Object.prototype.toString (sec-object.prototype.tostring)
/// "[object Tag]" for `this`, or a sentinel.
export ObjectToString(env: mut runtime.Env, this: word.Value): word.Value {
    // 1. If the this value is undefined, return "[object Undefined]". 2. If null, return "[object Null]".
    if word.IsUndefined(this) {
        return AtomString(env, "[object Undefined]")
    }
    if word.IsNull(this) {
        return AtomString(env, "[object Null]")
    }
    // 3. Let O be ! ToObject(this value).
    o := runtime.ToObject(env, this)
    if word.IsSentinel(o) {
        return o
    }
    t := runtime.ReserveTopWith(env, [o, word.Undefined][..]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    // 4. Let isArray be ? IsArray(O) (recursively unwraps Proxies; throws TypeError on revoked Proxy).
    is_arr := IsArrayForToString(env, t.Load(&*env.vs, 0))
    if word.IsSentinel(is_arr) {
        return is_arr
    }
    // 5-14. Compute builtinTag from isArray, [[ParameterMap]], [[Call]], or internal slots before @@toStringTag.
    builtin_tag := if is_arr == word.True {
        "[object Array]"
    } else {
        callable := runtime.IsCallable(env, t.Load(&*env.vs, 0))
        BuiltinTag(InstanceTypeOf(env, word.RefIndex(t.Load(&*env.vs, 0))), callable)
    }
    // 15. Let tag be ? Get(O, %Symbol.toStringTag%).
    if env.names.to_string_tag != 0 {
        key := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), env.names.to_string_tag))
        tag := runtime.GetProperty(env, word.RefIndex(t.Load(&*env.vs, 0)), key, t.Load(&*env.vs, 0))
        if word.IsSentinel(tag) {
            return tag
        }
        // 16-17. If tag is a String, return "[object " + tag + "]".
        if word.IsString(tag) {
            t.Store(mut *env.vs, 0, tag)
            prefix := AtomString(env, "[object ")
            if word.IsSentinel(prefix) {
                return prefix
            }
            t.Store(mut *env.vs, 1, prefix)
            with_tag := env.s.Concat(word.RefIndex(t.Load(&*env.vs, 1)), word.RefIndex(t.Load(&*env.vs, 0))) else {
                return runtime.InternalIn(env)
            }
            t.Store(mut *env.vs, 1, word.EncodeStringUnchecked(with_tag))
            suffix := AtomString(env, "]")
            if word.IsSentinel(suffix) {
                return suffix
            }
            full := env.s.Concat(word.RefIndex(t.Load(&*env.vs, 1)), word.RefIndex(suffix)) else {
                return runtime.InternalIn(env)
            }
            return word.EncodeStringUnchecked(full)
        }
    }
    // 16-17. tag was not a String: return "[object " + builtinTag + "]".
    return AtomString(env, builtin_tag)
}

/// Steps 4 to 14 and 16 of 20.1.3.6: "[object ", the builtinTag of instance type `t`, and "]" (one atom per tag).
BuiltinTag(t: u16, callable: bool): str {
    // 4. Let isArray be ? IsArray(O). 5. If isArray is true, let builtinTag be "Array".
    if t == cell.InstanceArray {
        return "[object Array]"
    }
    // 6. Else if O has a [[ParameterMap]] internal slot (or is an unmapped arguments object), "Arguments".
    if t == cell.InstanceMappedArguments || t == cell.InstanceUnmappedArguments {
        return "[object Arguments]"
    }
    // 7. Else if O has a [[Call]] internal method, "Function".
    if callable {
        return "[object Function]"
    }
    // 8-13. The internal slot's tag (TaggedTypes).
    for i in 0..TaggedTypes.Len() {
        if TaggedTypes[i] == t {
            return Tags[i]
        }
    }
    // 14. Else, let builtinTag be "Object".
    return "[object Object]"
}

/// Steps 8 to 13's internal slots by instance type: [[ErrorData]], [[BooleanData]], [[NumberData]], [[StringData]],
/// [[DateValue]], [[RegExpMatcher]], and each one's tag.
const TaggedTypes: [6]u16 = [cell.InstanceError, cell.InstanceBooleanWrapper, cell.InstanceNumberWrapper, cell.InstanceStringWrapper, cell.InstanceDate, cell.InstanceRegExp]
const Tags: [6]str = ["[object Error]", "[object Boolean]", "[object Number]", "[object String]", "[object Date]", "[object RegExp]"]

// ECMA-262 20.1.3.7 Object.prototype.valueOf (sec-object.prototype.valueof)
/// ToObject(this), or a sentinel.
export ValueOf(env: mut runtime.Env, this: word.Value): word.Value {
    // 1. Return ? ToObject(this value).
    return runtime.ToObject(env, this)
}

// ECMA-262 20.1.3.8.1 get Object.prototype.__proto__ (sec-get-object.prototype.__proto__)
/// The prototype of ToObject(this), or a sentinel.
export ProtoGetter(env: mut runtime.Env, this: word.Value): word.Value {
    // 1. Let O be ? ToObject(this value). 2. Return ? O.[[GetPrototypeOf]]().
    return GetPrototypeOf(env, this)
}

// ECMA-262 20.1.3.8.2 set Object.prototype.__proto__ (sec-set-object.prototype.__proto__)
/// Sets this's prototype to `proto` (argument 0 of the frame at `fp`) when both allow it: undefined, or a sentinel.
export ProtoSetter(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let O be ? RequireObjectCoercible(this value).
    if word.IsSentinel(RequireObjectCoercible(env, runtime.ThisArg(&*env, fp))) {
        return word.Exc
    }
    // 2. If proto is not an Object and proto is not null, return undefined. 3. If O is not an Object, return
    // undefined.
    this := runtime.ThisArg(&*env, fp)
    proto := runtime.Arg(&*env, fp, 0)
    if (!word.IsObject(proto) && !word.IsNull(proto)) || !word.IsObject(this) {
        return word.Undefined
    }
    // 4. Let status be ? O.[[SetPrototypeOf]](proto). 5. If status is false, throw a TypeError exception.
    status := runtime.SetPrototypeOf(env, word.RefIndex(this), proto)
    if word.IsSentinel(status) {
        return status
    }
    if status == word.False {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "cannot set prototype")
    }
    // 6. Return undefined.
    return word.Undefined
}

// ECMA-262 20.1.3.9.1 Object.prototype.__defineGetter__ (sec-object.prototype.__defineGetter__)
// ECMA-262 20.1.3.9.2 Object.prototype.__defineSetter__ (sec-object.prototype.__defineSetter__)
/// Defines an enumerable, configurable accessor half (the getter when `getter`), argument 1 of the frame at `fp`, for
/// key `P` (argument 0) on ToObject(this), ToObject's result in temporary 0 of `t`: undefined, or a sentinel.
export DefineAccessor(env: mut runtime.Env, fp: u64, t: &runtime.Temps, getter: bool): word.Value {
    // 1. Let O be ? ToObject(this value).
    o := runtime.ToObject(env, runtime.ThisArg(&*env, fp))
    if word.IsSentinel(o) {
        return o
    }
    t.Store(mut *env.vs, 0, o)
    // 2. If IsCallable(getter) is false, throw a TypeError exception.
    if !runtime.IsCallable(env, runtime.Arg(&*env, fp, 1)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "accessor is not a function")
    }
    // 4. Let key be ? ToPropertyKey(P): taken before step 3's descriptor is built, so the descriptor reads the
    // function from the frame after ToPropertyKey's script.
    key := ToPropertyKey(env, runtime.Arg(&*env, fp, 0)) else {
        return word.Exc
    }
    // 3. Let desc be PropertyDescriptor { [[Get]]: getter, [[Enumerable]]: true, [[Configurable]]: true } (or [[Set]]).
    f := runtime.Arg(&*env, fp, 1)
    bit := if getter { runtime.DescGet } else { runtime.DescSet }
    desc := runtime.PropertyDescriptor(
        present: bit | runtime.DescEnumerable | runtime.DescConfigurable,
        attrs: shape.AttrEnumerable | shape.AttrConfigurable,
        value: word.Undefined,
        get: if getter { f } else { word.Undefined },
        set: if getter { word.Undefined } else { f },
    )
    // 5. Perform ? DefinePropertyOrThrow(O, key, desc). 6. Return undefined.
    if !DefinePropertyOrThrow(env, word.RefIndex(t.Load(&*env.vs, 0)), key, &desc) {
        return word.Exc
    }
    return word.Undefined
}

/// LookupAccessor's temporaries: the object on the chain, and the key (KeyWord).
const LaObj: u64 = 0
const LaKey: u64 = 1
/// The count of LookupAccessor's temporaries.
export const LaCells: u64 = 2

// ECMA-262 20.1.3.9.3 Object.prototype.__lookupGetter__ (sec-object.prototype.__lookupGetter__)
// ECMA-262 20.1.3.9.4 Object.prototype.__lookupSetter__ (sec-object.prototype.__lookupSetter__)
/// The getter (when `getter`) or setter of the first accessor `P` (argument 0 of the frame at `fp`) names on
/// ToObject(this)'s chain, with temporaries `t`: the function, undefined, or a sentinel.
export LookupAccessor(env: mut runtime.Env, fp: u64, t: &runtime.Temps, getter: bool): word.Value {
    // 1. Let O be ? ToObject(this value). 2. Let key be ? ToPropertyKey(P).
    o := runtime.ToObject(env, runtime.ThisArg(&*env, fp))
    if word.IsSentinel(o) {
        return o
    }
    t.Store(mut *env.vs, LaObj, o)
    key := ToPropertyKey(env, runtime.Arg(&*env, fp, 0)) else {
        return word.Exc
    }
    t.Store(mut *env.vs, LaKey, KeyWord(key))
    // 3. Repeat,
    for {
        // a. Let desc be ? O.[[GetOwnProperty]](key).
        res := runtime.GetOwnPropertyStatus(env, word.RefIndex(t.Load(&*env.vs, LaObj)), KeyIn(&*env, t, LaKey))
        if res.outcome == runtime.ProxyOwnOutcome.Term {
            return word.Term
        }
        if res.outcome == runtime.ProxyOwnOutcome.Exc {
            return word.Exc
        }
        // b. If desc is not undefined: i. If IsAccessorDescriptor(desc) is true, return desc.[[Get]] (or [[Set]]).
        // ii. Return undefined.
        if res.outcome == runtime.ProxyOwnOutcome.Found {
            if !runtime.IsAccessorDescriptor(&res.desc) {
                return word.Undefined
            }
            return if getter { res.desc.get } else { res.desc.set }
        }
        // c. Set O to ? O.[[GetPrototypeOf]](). d. If O is null, return undefined.
        next := runtime.GetPrototypeOf(env, word.RefIndex(t.Load(&*env.vs, LaObj)))
        if word.IsSentinel(next) || word.IsNull(next) {
            return if word.IsNull(next) { word.Undefined } else { next }
        }
        t.Store(mut *env.vs, LaObj, next)
    }
}
