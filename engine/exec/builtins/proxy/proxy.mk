// Why: Proxy and Reflect builtins share key/descriptor conversion, descriptor compatibility checks, and argument-list extraction.
//
// What: Layer and shared package helpers (KeyToJsValue, WordToPropertyKey, IsCompatibleDescriptor, CreateListFromArrayLikeInto, CallWithArrayArg, ConstructWithArrayArg).
//
// How: Validates property descriptors per ECMA-262 10.1.6.3 and unpacks array-like arguments in stack buffers with scratch sub-arena fallback above MaxStackArgs.

import builtins
import builtins.object
import oct_heap.word
import oct_object.elements
import oct_object.prop
import oct_object.shape
import oct_object.value
import runtime

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + builtins.Layer() + object.Layer() + runtime.Layer()
}

/// Maximum number of arguments passed in a stack buffer before falling back to a scratch sub-arena.
const MaxStackArgs: int = 64

/// Maximum length accepted by CreateListFromArrayLike (matches Function.prototype.apply).
const MaxListArgs: f64 = 16_777_216.0

/// Converts storage key `key` into a JavaScript property key value (String or Symbol) for Proxy traps.
/// Returns `word.Exc` on internal allocation failure.
KeyToJsValue(env: mut runtime.Env, key: prop.PropertyKey): word.Value {
    return match key {
        prop.PropertyKey.Index(i) { object.IndexString(env, i) }
        prop.PropertyKey.Named(k) { k.word }
    }
}

/// Converts a String or Symbol `word.Value` to a storage `prop.PropertyKey`, or `none` with an internal error pending.
WordToPropertyKey(env: mut runtime.Env, w: word.Value): ?prop.PropertyKey {
    k := (prop.ToPropertyKey(mut *env.s, env.atoms, w) else {
        _ = runtime.InternalIn(env)
        return none
    }) else {
        _ = runtime.InternalIn(env)
        return none
    }
    return some(k)
}

/// Compares two PropertyDescriptors `a` and `b` at field-value level, using `SameValue` for `[[Value]]`.
/// Reads values from `t` at `block_a` and `block_b` after any string-flattening `SameValue`.
/// ECMA-262 10.1.6.3 ValidateAndApplyPropertyDescriptor (sec-validateandapplypropertydescriptor), validation only.
/// Returns `some(true)` if compatible, `some(false)` if incompatible, or `none` if `SameValue` failed.
IsCompatibleDescriptor(
    env: mut runtime.Env,
    extensible: bool,
    t: &runtime.Temps,
    block_desc: u64,
    desc_meta: &runtime.PropertyDescriptor,
    has_current: bool,
    block_cur: u64,
    cur_meta: &runtime.PropertyDescriptor,
): ?bool {
    // 1-2. If current is undefined: return extensible.
    if !has_current {
        return some(extensible)
    }
    // 4. If Desc has no fields, return true.
    if desc_meta.present == 0 {
        return some(true)
    }
    // 5. If current.[[Configurable]] is false:
    if (cur_meta.attrs & shape.AttrConfigurable) == 0 {
        // 5.a. If Desc.[[Configurable]] is true, return false.
        if desc_meta.Has(runtime.DescConfigurable) && (desc_meta.attrs & shape.AttrConfigurable) != 0 {
            return some(false)
        }
        // 5.b. If Desc has [[Enumerable]] and it differs from current.[[Enumerable]], return false.
        if desc_meta.Has(runtime.DescEnumerable) && (desc_meta.attrs & shape.AttrEnumerable) != (cur_meta.attrs & shape.AttrEnumerable) {
            return some(false)
        }
        // 5.c. If IsGenericDescriptor(Desc) is false and IsAccessorDescriptor(Desc) != IsAccessorDescriptor(current), return false.
        if !runtime.IsGenericDescriptor(desc_meta) && runtime.IsAccessorDescriptor(desc_meta) != runtime.IsAccessorDescriptor(cur_meta) {
            return some(false)
        }
        if runtime.IsAccessorDescriptor(cur_meta) {
            // 5.d.i-ii. Different [[Get]] or [[Set]] returns false.
            if desc_meta.Has(runtime.DescGet) && t.Load(&*env.vs, block_desc +% object.BlockGet) != t.Load(&*env.vs, block_cur +% object.BlockGet) {
                return some(false)
            }
            if desc_meta.Has(runtime.DescSet) && t.Load(&*env.vs, block_desc +% object.BlockSet) != t.Load(&*env.vs, block_cur +% object.BlockSet) {
                return some(false)
            }
            return some(true)
        }
        // 5.e. Else if current.[[Writable]] is false:
        if (cur_meta.attrs & shape.AttrWritable) == 0 {
            // 5.e.i. If Desc.[[Writable]] is true, return false.
            if desc_meta.Has(runtime.DescWritable) && (desc_meta.attrs & shape.AttrWritable) != 0 {
                return some(false)
            }
            // 5.e.ii. If Desc has [[Value]], return SameValue(Desc.[[Value]], current.[[Value]]).
            if desc_meta.Has(runtime.DescValue) {
                same := runtime.SameValue(mut *env.s, t.Load(&*env.vs, block_desc +% object.BlockValue), t.Load(&*env.vs, block_cur +% object.BlockValue)) else {
                    _ = runtime.InternalIn(env)
                    return none
                }
                return some(same)
            }
        }
    }
    // 6-7. Configurable or compatible change.
    return some(true)
}

// ECMA-262 6.2.6.6 CompletePropertyDescriptor (sec-completepropertydescriptor)
/// Completes `desc` in place (its value fields already hold `undefined` in `t` when absent): returns the completed
/// metadata flags; the caller reads value fields from `t`.
CompleteDescriptorMeta(desc: runtime.PropertyDescriptor): runtime.PropertyDescriptor {
    var d := desc
    // 2. If IsGenericDescriptor(Desc) is true or IsDataDescriptor(Desc) is true:
    if runtime.IsGenericDescriptor(&d) || runtime.IsDataDescriptor(&d) {
        // 2.a-b. Ensure [[Value]] (undefined) and [[Writable]] (false).
        d.present = d.present | runtime.DescValue | runtime.DescWritable
    } else {
        // 3.a-b. Ensure [[Get]] (undefined) and [[Set]] (undefined).
        d.present = d.present | runtime.DescGet | runtime.DescSet
    }
    // 4-5. Ensure [[Enumerable]] (false) and [[Configurable]] (false).
    d.present = d.present | runtime.DescEnumerable | runtime.DescConfigurable
    return d
}

/// Copies elements of an Array rooted in `t` at `arr_slot` into `buf` (or scratch) and calls `DispatchCall`.
CallWithArrayArg(env: mut runtime.Env, t: &runtime.Temps, fn_slot: u64, this_slot: u64, arr_slot: u64): word.Value {
    var h := runtime.HeapOf(mut *env.s)
    arr_idx := word.RefIndex(t.Load(&*env.vs, arr_slot))
    n := Cast[int](elements.ArrayLength(&h, arr_idx))
    if n <= MaxStackArgs {
        var buf: [MaxStackArgs]word.Value = [word.Undefined; MaxStackArgs]
        for i in 0..n {
            buf[i] = runtime.ItemIn(env, t, arr_slot, Trunc[u32](Cast[u64](i)))
        }
        return DispatchCall(env, t.Load(&*env.vs, fn_slot), t.Load(&*env.vs, this_slot), buf[0..n])
    }
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    var list := sc.Slice[word.Value](n) else {
        return runtime.InternalIn(env)
    }
    for i in 0..n {
        list[i] = runtime.ItemIn(env, t, arr_slot, Trunc[u32](Cast[u64](i)))
    }
    return DispatchCall(env, t.Load(&*env.vs, fn_slot), t.Load(&*env.vs, this_slot), list[..])
}

/// Copies elements of an Array rooted in `t` at `arr_slot` into `buf` (or scratch) and calls `DispatchConstruct`.
ConstructWithArrayArg(env: mut runtime.Env, t: &runtime.Temps, ctor_slot: u64, arr_slot: u64, new_target_slot: u64): word.Value {
    var h := runtime.HeapOf(mut *env.s)
    arr_idx := word.RefIndex(t.Load(&*env.vs, arr_slot))
    n := Cast[int](elements.ArrayLength(&h, arr_idx))
    if n <= MaxStackArgs {
        var buf: [MaxStackArgs]word.Value = [word.Undefined; MaxStackArgs]
        for i in 0..n {
            buf[i] = runtime.ItemIn(env, t, arr_slot, Trunc[u32](Cast[u64](i)))
        }
        return DispatchConstruct(env, t.Load(&*env.vs, ctor_slot), buf[0..n], t.Load(&*env.vs, new_target_slot))
    }
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    var list := sc.Slice[word.Value](n) else {
        return runtime.InternalIn(env)
    }
    for i in 0..n {
        list[i] = runtime.ItemIn(env, t, arr_slot, Trunc[u32](Cast[u64](i)))
    }
    return DispatchConstruct(env, t.Load(&*env.vs, ctor_slot), list[..], t.Load(&*env.vs, new_target_slot))
}

// ECMA-262 7.3.17 CreateArrayFromList (sec-createarrayfromlist)
/// Builds a new Array in `t` at `out_slot` containing `elements` (or returns `false` with a sentinel pending).
CreateArrayFromSlice(env: mut runtime.Env, t: &runtime.Temps, out_slot: u64, items: []word.Value): bool {
    if !runtime.NewListIn(env, t, out_slot) {
        return false
    }
    for i in 0..items.Len() {
        if !runtime.SetItemIn(env, t, out_slot, Trunc[u32](Cast[u64](i)), items[i]) {
            return false
        }
    }
    return true
}

// ECMA-262 7.3.19 CreateListFromArrayLike (sec-createlistfromarraylike)
/// Reads an array-like object at `obj_slot` of `t` into a newly allocated rooted Array at `out_slot` of `t`.
/// When `string_or_symbol` is true, every element must be a String or Symbol (for `[[OwnPropertyKeys]]`).
/// Returns `false` with `cx.pending` set on TypeError / RangeError / trap throw.
CreateListFromArrayLikeInto(env: mut runtime.Env, t: &runtime.Temps, obj_slot: u64, out_slot: u64, string_or_symbol: bool): bool {
    // 2. If obj is not an Object, throw a TypeError exception.
    if !word.IsObject(t.Load(&*env.vs, obj_slot)) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "CreateListFromArrayLike called on non-object")
        return false
    }
    // 3. Let len be ? LengthOfArrayLike(obj): Get(obj, "length") then ToLength.
    len_val := DispatchGetNamed(env, t.Load(&*env.vs, obj_slot), env.names.length)
    if word.IsSentinel(len_val) {
        return false
    }
    lw := runtime.ToLength(env, len_val)
    if word.IsSentinel(lw) {
        return false
    }
    len_f := value.NumberValue(lw)
    if len_f > MaxListArgs {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Too many elements in array-like object")
        return false
    }
    n := Cast[u32](len_f)
    // 4. Let list be a new empty List (rooted Array in `out_slot`).
    if !runtime.NewListIn(env, t, out_slot) {
        return false
    }
    // 5-6. Loop index = 0 while index < len:
    var i: u32 = 0
    for i < n {
        // 6.a-b. Let indexName be ! ToString(index); let next be ? Get(obj, indexName).
        next := DispatchGetIndex(env, t.Load(&*env.vs, obj_slot), i)
        if word.IsSentinel(next) {
            return false
        }
        // 6.c. If elementTypes does not contain Type(next), throw a TypeError exception.
        if string_or_symbol && !word.IsString(next) && !word.IsSymbol(next) {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "proxy ownKeys must return an array-like of strings and symbols")
            return false
        }
        if !runtime.SetItemIn(env, t, out_slot, i, next) {
            return false
        }
        i = i +% 1
    }
    return true
}

/// Reads a descriptor object at `t` (`block +% object.BlockObj`) via `DispatchHasProperty` + `DispatchGet`,
/// supporting both ordinary descriptor objects and Proxy descriptor objects.
/// ECMA-262 6.2.6.5 ToPropertyDescriptor (sec-topropertydescriptor)
ProxyToPropertyDescriptor(env: mut runtime.Env, t: &runtime.Temps, block: u64): ?runtime.PropertyDescriptor {
    // 1. If Obj is not an Object, throw a TypeError exception.
    if !word.IsObject(t.Load(&*env.vs, block +% object.BlockObj)) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Property description must be an object")
        return none
    }
    // 2. Let desc be a new Property Descriptor that initially has no fields.
    var d := runtime.PropertyDescriptor(present: 0, attrs: 0, value: word.Undefined, get: word.Undefined, set: word.Undefined)
    for cell_i in object.BlockValue..object.BlockCells {
        t.Store(mut *env.vs, block +% cell_i, word.Undefined)
    }
    // 3-6. enumerable, then configurable.
    if !ReadDescFlag(env, t, block, "enumerable", runtime.DescEnumerable, shape.AttrEnumerable, mut d) {
        return none
    }
    if !ReadDescFlag(env, t, block, "configurable", runtime.DescConfigurable, shape.AttrConfigurable, mut d) {
        return none
    }
    // 7-8. value.
    v := GetDescFieldIfPresent(env, t, block, "value")
    if word.IsSentinel(v) {
        return none
    }
    if v != word.Hole {
        d.present = d.present | runtime.DescValue
        t.Store(mut *env.vs, block +% object.BlockValue, v)
    }
    // 9-10. writable.
    if !ReadDescFlag(env, t, block, "writable", runtime.DescWritable, shape.AttrWritable, mut d) {
        return none
    }
    // 11-12. get. 13-14. set.
    has_get := ReadDescAccessor(env, t, block, object.BlockGet, "get") else {
        return none
    }
    if has_get {
        d.present = d.present | runtime.DescGet
    }
    has_set := ReadDescAccessor(env, t, block, object.BlockSet, "set") else {
        return none
    }
    if has_set {
        d.present = d.present | runtime.DescSet
    }
    // 15. Cannot have both accessor and data fields.
    if runtime.IsAccessorDescriptor(&d) && runtime.IsDataDescriptor(&d) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Invalid property descriptor. Cannot both specify accessors and a value or writable attribute")
        return none
    }
    return some(d)
}

/// Helper: Get(O, name) if HasProperty(O, name), returning `word.Hole` when absent or `word.Exc` on throw.
GetDescFieldIfPresent(env: mut runtime.Env, t: &runtime.Temps, block: u64, name: str): word.Value {
    key := object.NamedKey(env, name) else {
        return word.Exc
    }
    has := DispatchHasProperty(env, t.Load(&*env.vs, block +% object.BlockObj), key)
    if word.IsSentinel(has) {
        return has
    }
    if has == word.False {
        return word.Hole
    }
    key2 := object.NamedKey(env, name) else {
        return word.Exc
    }
    obj := t.Load(&*env.vs, block +% object.BlockObj)
    return DispatchGet(env, obj, key2, obj)
}

/// Helper: reads boolean descriptor flag `name` into `d`.
ReadDescFlag(env: mut runtime.Env, t: &runtime.Temps, block: u64, name: str, bit: u8, attr: u8, d: mut runtime.PropertyDescriptor): bool {
    v := GetDescFieldIfPresent(env, t, block, name)
    if word.IsSentinel(v) {
        return false
    }
    if v != word.Hole {
        d.present = d.present | bit
        if runtime.ToBoolean(env, v) == word.True {
            d.attrs = d.attrs | attr
        }
    }
    return true
}

/// Helper: reads accessor function `name` into `t[block + cell]`.
ReadDescAccessor(env: mut runtime.Env, t: &runtime.Temps, block: u64, cell: u64, name: str): ?bool {
    f := GetDescFieldIfPresent(env, t, block, name)
    if word.IsSentinel(f) {
        return none
    }
    if f == word.Hole {
        return some(false)
    }
    t.Store(mut *env.vs, block +% cell, f)
    g := t.Load(&*env.vs, block +% cell)
    if !word.IsUndefined(g) && !runtime.IsCallable(env, g) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "getter or setter is not a function")
        return none
    }
    return some(true)
}
