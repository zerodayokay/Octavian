// Why: property bytecode fallbacks and generic runtime paths handle any base value,
// primitive boxing, key conversion, and exotic dispatch uniformly.
// What: GenericGetNamed, GenericGetKeyed, GenericSetNamed, GenericSetKeyed,
// GenericDefineKeyed, GenericDefineNamed, GenericDeleteNamed, GenericDeleteKeyed, GenericHasKeyed.
// How: converts keys to PropertyKey (rooting across Object ToPrimitive) and dispatches to
// access.mk, define.mk, TypedArrays, Proxies, or SharedStructs.

import oct_heap.cx
import oct_heap.halo
import oct_heap.word
import oct_object.elements
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_platform.vm

/// The key of atom `atom` (an index when the atom is an array-index string, PR1): two field reads, no hashing.
NamedKey(env: mut Env, atom: u32): prop.PropertyKey {
    return prop.AtomPropertyKey(env.s.Cells(), atom)
}

/// The key of value `v` (ECMA-262 7.1.21 ToPropertyKey): none for an Object, whose ToPrimitive calls script.
// OCT: an Object key requires ToPrimitive coercion; `KeyOf` faults if called without `ToPropertyKey`.
KeyOf(env: mut Env, v: word.Value): vm.Error!prop.PropertyKey {
    k := prop.ToPropertyKey(mut *env.s, env.atoms, v) else {
        fail OutOfMemory
    }
    key := k else {
        fail vm.Unsupported
    }
    return key
}

// ECMA-262 7.1.21 ToPropertyKey (sec-topropertykey), step 1 for an Object key
/// `key` as a primitive key word: an Object through ToPrimitive with hint string (its toString or valueOf may run
/// script), a primitive as it is (KeyOf keys it); a sentinel when the conversion throws.
PrimitiveKey(env: mut Env, key: word.Value): word.Value {
    if word.IsObject(key) {
        return ToPropertyKey(env, key)
    }
    return key
}

/// The prototype a property access on primitive `v` starts at (ToObject, ECMA-262 7.1.20, without making the wrapper:
/// its only own properties are a String's, which StringOwn reads), or none for `undefined` and `null`.
PrimitiveProto(env: mut Env, v: word.Value): ?u32 {
    var id := realm.IntrinsicId.NumberProto
    if word.IsString(v) {
        id = realm.IntrinsicId.StringProto
    } else if word.IsBoolean(v) {
        id = realm.IntrinsicId.BooleanProto
    } else if word.IsSymbol(v) {
        id = realm.IntrinsicId.SymbolProto
    } else if word.IsBigInt(v) {
        id = realm.IntrinsicId.BigIntProto
    } else if !word.IsNumber(v) {
        return none
    }
    p := env.realm.GetIntrinsic(id)
    if !word.IsObject(p) {
        return none
    }
    return some(word.RefIndex(p))
}

/// True when primitive String `s` has own property `key` (10.4.3.5 over the String itself): its `length`, or an index
/// below it. Its own properties are read-only and non-configurable, so a store or a delete needs no more (no unit).
StringHasOwn(env: mut Env, s: word.Value, key: prop.PropertyKey): bool {
    return match key {
        .Named(k) { k.word == AtomWord(env.names.length) }
        .Index(i) { i < env.s.Cells().Units(word.RefIndex(s)) }
    }
}

/// A primitive String's own property `key` (10.4.3.5 over the String itself): its `length` or the unit at an index
/// below it, as one-unit String; none for any other key.
StringOwn(env: mut Env, s: word.Value, key: prop.PropertyKey): vm.Error!?word.Value {
    s_r := elements.PushWordRoot(env.root_scope, s)
    defer s_r.Pop()
    if !StringHasOwn(env, s_r.Get(), key) {
        return none
    }
    match key {
        .Named(k: _) {
            return some(word.BoxInt32(Trunc[i32](env.s.Cells().Units(word.RefIndex(s_r.Get())))))
        }
        .Index(i) {
            if b := IndexedAscii(&*env, s_r.Get(), i) {
                return some(try AsciiUnit(env, b))
            }
            unit := env.s.Substring(word.RefIndex(s_r.Get()), u64(i), u64(i) +% 1) else {
                fail OutOfMemory
            }
            return some(word.EncodeStringUnchecked(unit))
        }
    }
}

// ECMA-262 7.3.3 GetV (sec-getv)
/// The value of property `key` of `base`, any value: an object's [[Get]] with `base` as receiver, a primitive's through
/// its prototype; a TypeError for `undefined` and `null`.
GetV(env: mut Env, base: word.Value, key: prop.PropertyKey): vm.Error!word.Value {
    if word.IsObject(base) {
        return try GetIn(env, word.RefIndex(base), key, base)
    }
    base_r := elements.PushWordRoot(env.root_scope, base)
    defer base_r.Pop()
    if word.IsString(base_r.Get()) {
        if v := try StringOwn(env, base_r.Get(), key) {
            return v
        }
    }
    // 1. Let O be ? ToObject(V): a TypeError for undefined and null.
    proto := PrimitiveProto(env, base_r.Get()) else {
        if word.IsUndefinedOrNull(base_r.Get()) {
            return ThrowIn(env, ErrorKind.TypeError, "Cannot read properties of undefined or null")
        }
        return word.Undefined
    }
    // 2. Return ? O.[[Get]](P, V).
    return try GetIn(env, proto, key, base_r.Get())
}

/// The generic named get (`GetNamed`'s fallback, 03 3.7): `base[atom]`.
export GenericGetNamed(env: mut Env, base: word.Value, atom: u32): word.Value {
    RayRt.Cov(&*env.s.agent_cx, CovGetNamed)
    if IsSharedStructOrArray(&*env, base) {
        return SharedGetNamed(&*env, base, atom)
    }
    base_r := elements.PushWordRoot(env.root_scope, base)
    defer base_r.Pop()
    key := NamedKey(env, atom)
    return GetV(env, base_r.Get(), key) else err {
        Fault(env, err)
    }
}

/// The generic keyed get: `base[key]`, the key converted once (PR1).
export GenericGetKeyed(env: mut Env, base: word.Value, key: word.Value): word.Value {
    RayRt.Cov(&*env.s.agent_cx, CovGetKeyed)
    if IsSharedStructOrArray(&*env, base) {
        return SharedGetKeyed(env, base, key)
    }
    return GetKeyedIn(env, base, key) else err {
        Fault(env, err)
    }
}

GetKeyedIn(env: mut Env, base: word.Value, key: word.Value): vm.Error!word.Value {
    if word.IsUndefinedOrNull(base) {
        return ThrowIn(env, ErrorKind.TypeError, "Cannot read properties of undefined or null")
    }
    if k := prop.KeyNoAlloc(env.s.Cells(), key) {
        return try GetV(env, base, k)
    }
    key_r := elements.PushWordRoot(env.root_scope, key)
    defer key_r.Pop()
    t := ReserveTopWith(env, &[base]) else {
        return word.Exc
    }
    defer Release(env, t)
    return GetKeyedRooted(env, &t, key_r.Get())
}

// The keyed get past KeyNoAlloc, `base` in temporary 0 of `t` across the key's conversion.
GetKeyedRooted(env: mut Env, t: &Temps, key: word.Value): word.Value {
    k := SlowKey(env, key) else {
        return word.Exc
    }
    return GetV(env, t.Load(&*env.vs, 0), k) else err {
        Fault(env, err)
    }
}

/// The key of `key` past `prop.KeyNoAlloc`: `ToPropertyKey` of an Object, whose `ToPrimitive` may run script,
/// then the conversion that may intern; none with the throw pending. The keyed paths call it with their other
/// operands in temporaries.
/// OCT: a freshly interned key's atom is held only by the key across the get, set or define, which may run script or
/// allocate; a freshly interned atom stays live only while referenced by the key across script calls.
SlowKey(env: mut Env, key: word.Value): ?prop.PropertyKey {
    pk := PrimitiveKey(env, key)
    if word.IsSentinel(pk) {
        return none
    }
    k := KeyOf(env, pk) else err {
        _ = Fault(env, err)
        return none
    }
    return some(k)
}

// ECMA-262 6.2.5.6 PutValue (sec-putvalue)
/// `base[key] = v` for a property reference: [[Set]] on `base` (a primitive's through its prototype, with the
/// primitive as receiver), a false result a TypeError in strict code. Returns `v`, or a sentinel: every caller tests
/// the result for a sentinel only, and reads its own rooted copy of `v` (a setter may have moved it).
SetV(env: mut Env, base: word.Value, key: prop.PropertyKey, v: word.Value, strict: bool): vm.Error!word.Value {
    base_r := elements.PushWordRoot(env.root_scope, base)
    defer base_r.Pop()
    v_r := elements.PushWordRoot(env.root_scope, v)
    defer v_r.Pop()
    var ok := word.False
    if word.IsObject(base_r.Get()) {
        // 3.d. Let succeeded be ? baseObj.[[Set]](V.[[ReferencedName]], W, GetThisValue(V)).
        b_now := base_r.Get()
        ok = try SetIn(env, word.RefIndex(b_now), key, v_r.Get(), b_now)
    } else {
        // 3.c. Let baseObj be ? ToObject(V.[[Base]]): a TypeError for undefined and null.
        if word.IsUndefinedOrNull(base_r.Get()) {
            return ThrowIn(env, ErrorKind.TypeError, "Cannot set properties of undefined or null")
        }
        // A String's own properties are read-only (10.4.3.5); any other key goes up the wrapper's prototype chain with
        // the primitive as receiver, where only a setter succeeds.
        if !word.IsString(base_r.Get()) || !StringHasOwn(env, base_r.Get(), key) {
            if proto := PrimitiveProto(env, base_r.Get()) {
                ok = try SetIn(env, proto, key, v_r.Get(), base_r.Get())
            }
        }
    }
    if word.IsSentinel(ok) {
        return ok
    }
    // 3.e. If succeeded is false and V.[[Strict]] is true, throw a TypeError exception.
    if ok == word.False && strict {
        return ThrowIn(env, ErrorKind.TypeError, "Cannot assign to read only property")
    }
    return v_r.Get()
}

/// The generic named set: `base[atom] = v`; returns `v` or a sentinel.
export GenericSetNamed(env: mut Env, base: word.Value, atom: u32, v: word.Value, strict: bool): word.Value {
    RayRt.Cov(&*env.s.agent_cx, CovSetNamed)
    if IsSharedStructOrArray(&*env, base) {
        return SharedSetNamed(env, base, atom, v, strict)
    }
    base_r := elements.PushWordRoot(env.root_scope, base)
    defer base_r.Pop()
    v_r := elements.PushWordRoot(env.root_scope, v)
    defer v_r.Pop()
    key := NamedKey(env, atom)
    return SetV(env, base_r.Get(), key, v_r.Get(), strict) else err {
        Fault(env, err)
    }
}

/// The generic keyed set: `base[key] = v`, the key converted once; returns `v` or a sentinel.
export GenericSetKeyed(env: mut Env, base: word.Value, key: word.Value, v: word.Value, strict: bool): word.Value {
    RayRt.Cov(&*env.s.agent_cx, CovSetKeyed)
    if IsSharedStructOrArray(&*env, base) {
        return SharedSetKeyed(env, base, key, v, strict)
    }
    return SetKeyedIn(env, base, key, v, strict) else err {
        Fault(env, err)
    }
}

SetKeyedIn(env: mut Env, base: word.Value, key: word.Value, v: word.Value, strict: bool): vm.Error!word.Value {
    if word.IsUndefinedOrNull(base) {
        return ThrowIn(env, ErrorKind.TypeError, "Cannot set properties of undefined or null")
    }
    if k := prop.KeyNoAlloc(env.s.Cells(), key) {
        return try SetV(env, base, k, v, strict)
    }
    key_r := elements.PushWordRoot(env.root_scope, key)
    defer key_r.Pop()
    t := ReserveTopWith(env, &[base, v]) else {
        return word.Exc
    }
    defer Release(env, t)
    return SetKeyedRooted(env, &t, key_r.Get(), strict)
}

// The keyed set past KeyNoAlloc, `base` and `v` in temporaries 0 and 1 of `t` across the key's conversion.
SetKeyedRooted(env: mut Env, t: &Temps, key: word.Value, strict: bool): word.Value {
    k := SlowKey(env, key) else {
        return word.Exc
    }
    return SetV(env, t.Load(&*env.vs, 0), k, t.Load(&*env.vs, 1), strict) else err {
        Fault(env, err)
    }
}

// ECMA-262 7.3.6 CreateDataPropertyOrThrow (sec-createdatapropertyorthrow)
/// The generic define of an object literal's or a class field's data property: `key` (any value, converted once)
/// becomes a default data property of object `obj`; a refused define is a TypeError. Returns `v` or a sentinel.
export GenericDefineKeyed(env: mut Env, obj: word.Value, key: word.Value, v: word.Value): word.Value {
    RayRt.Cov(&*env.s.agent_cx, CovDefineKeyed)
    return DefineKeyedIn(env, obj, key, v) else err {
        Fault(env, err)
    }
}

DefineKeyedIn(env: mut Env, obj: word.Value, key: word.Value, v: word.Value): vm.Error!word.Value {
    if k := prop.KeyNoAlloc(env.s.Cells(), key) {
        return try DefineIn(env, obj, k, v)
    }
    key_r := elements.PushWordRoot(env.root_scope, key)
    defer key_r.Pop()
    t := ReserveTopWith(env, &[obj, v]) else {
        return word.Exc
    }
    defer Release(env, t)
    return DefineKeyedRooted(env, &t, key_r.Get())
}

// The keyed define past KeyNoAlloc, `obj` and `v` in temporaries 0 and 1 of `t` across the key's conversion.
DefineKeyedRooted(env: mut Env, t: &Temps, key: word.Value): word.Value {
    k := SlowKey(env, key) else {
        return word.Exc
    }
    return DefineIn(env, t.Load(&*env.vs, 0), k, t.Load(&*env.vs, 1)) else err {
        Fault(env, err)
    }
}

DefineIn(env: mut Env, obj: word.Value, key: prop.PropertyKey, v: word.Value): vm.Error!word.Value {
    if !word.IsObject(obj) {
        fail vm.RangeError
    }
    v_r := elements.PushWordRoot(env.root_scope, v)
    defer v_r.Pop()
    // 1. Let success be ? CreateDataProperty(O, P, V).
    ok := try Define(env, word.RefIndex(obj), key, &DataDescriptor(v_r.Get(), shape.AttrDefaultData))
    if word.IsSentinel(ok) {
        return ok
    }
    // 2. If success is false, throw a TypeError exception. 3. Return unused.
    if ok == word.False {
        return ThrowIn(env, ErrorKind.TypeError, "Cannot define property")
    }
    return v_r.Get()
}

/// The generic named define: `atom` becomes a default data property of object `obj` (GenericDefineKeyed for an atom).
export GenericDefineNamed(env: mut Env, obj: word.Value, atom: u32, v: word.Value): word.Value {
    RayRt.Cov(&*env.s.agent_cx, CovDefineNamed)
    return DefineIn(env, obj, NamedKey(env, atom), v) else err {
        Fault(env, err)
    }
}

/// The generic named delete: `delete base[atom]` (GenericDeleteKeyed for an atom).
export GenericDeleteNamed(env: mut Env, base: word.Value, atom: u32, strict: bool): word.Value {
    RayRt.Cov(&*env.s.agent_cx, CovDeleteNamed)
    return DeleteV(env, base, NamedKey(env, atom), strict) else err {
        Fault(env, err)
    }
}

/// The generic delete: `delete base[key]` (ECMA-262 13.5.1.2, a property reference): True or False (a
/// non-configurable property in sloppy code), a TypeError in strict code for a non-configurable one or always for
/// `undefined` and `null`.
export GenericDeleteKeyed(env: mut Env, base: word.Value, key: word.Value, strict: bool): word.Value {
    RayRt.Cov(&*env.s.agent_cx, CovDeleteKeyed)
    return DeleteKeyedIn(env, base, key, strict) else err {
        Fault(env, err)
    }
}

DeleteKeyedIn(env: mut Env, base: word.Value, key: word.Value, strict: bool): vm.Error!word.Value {
    // 5.b. (ToObject) A TypeError for undefined and null, before the key is converted.
    if word.IsUndefinedOrNull(base) {
        return ThrowIn(env, ErrorKind.TypeError, "Cannot convert undefined or null to object")
    }
    if k := prop.KeyNoAlloc(env.s.Cells(), key) {
        return try DeleteV(env, base, k, strict)
    }
    key_r := elements.PushWordRoot(env.root_scope, key)
    defer key_r.Pop()
    t := ReserveTopWith(env, &[base]) else {
        return word.Exc
    }
    defer Release(env, t)
    return DeleteKeyedRooted(env, &t, key_r.Get(), strict)
}

// The keyed delete past KeyNoAlloc, `base` in temporary 0 of `t` across the key's conversion.
DeleteKeyedRooted(env: mut Env, t: &Temps, key: word.Value, strict: bool): word.Value {
    k := SlowKey(env, key) else {
        return word.Exc
    }
    return DeleteV(env, t.Load(&*env.vs, 0), k, strict) else err {
        Fault(env, err)
    }
}

// ECMA-262 13.5.1.2 delete UnaryExpression, steps 5.b to 5.e for a property reference with key `k`.
DeleteV(env: mut Env, base: word.Value, k: prop.PropertyKey, strict: bool): vm.Error!word.Value {
    if word.IsUndefinedOrNull(base) {
        return ThrowIn(env, ErrorKind.TypeError, "Cannot convert undefined or null to object")
    }
    base_r := elements.PushWordRoot(env.root_scope, base)
    defer base_r.Pop()
    var ok := word.True
    if word.IsObject(base_r.Get()) {
        // 5.c. Let deleteStatus be ? baseObj.[[Delete]](ref.[[ReferencedName]]).
        ok = try DeleteIn(env, word.RefIndex(base_r.Get()), k)
    } else if word.IsString(base_r.Get()) && StringHasOwn(env, base_r.Get(), k) {
        // A wrapper's `length` and string indexes are non-configurable (10.4.3.5): the delete fails.
        ok = word.False
    }
    // 5.d. If deleteStatus is false and ref.[[Strict]] is true, throw a TypeError exception.
    if ok == word.False && strict {
        return ThrowIn(env, ErrorKind.TypeError, "Cannot delete property")
    }
    return ok
}

/// The generic `in` (ECMA-262 13.10.1, RelationalExpression `in`): a TypeError unless `base` is an object, then
/// HasProperty with the key converted once. True, False, or a sentinel.
export GenericHasKeyed(env: mut Env, base: word.Value, key: word.Value): word.Value {
    RayRt.Cov(&*env.s.agent_cx, CovHasKeyed)
    return HasKeyedIn(env, base, key) else err {
        Fault(env, err)
    }
}

HasKeyedIn(env: mut Env, base: word.Value, key: word.Value): vm.Error!word.Value {
    // 5. If rval is not an Object, throw a TypeError exception.
    if !word.IsObject(base) {
        return ThrowIn(env, ErrorKind.TypeError, "Cannot use 'in' operator on a non-object")
    }
    // 6. Return ? HasProperty(rval, ? ToPropertyKey(lval)).
    if k := prop.KeyNoAlloc(env.s.Cells(), key) {
        return try HasIn(env, word.RefIndex(base), k)
    }
    key_r := elements.PushWordRoot(env.root_scope, key)
    defer key_r.Pop()
    t := ReserveTopWith(env, &[base]) else {
        return word.Exc
    }
    defer Release(env, t)
    return HasKeyedRooted(env, &t, key_r.Get())
}

// `in` past KeyNoAlloc, `base` in temporary 0 of `t` across the key's conversion.
HasKeyedRooted(env: mut Env, t: &Temps, key: word.Value): word.Value {
    k := SlowKey(env, key) else {
        return word.Exc
    }
    return HasIn(env, word.RefIndex(t.Load(&*env.vs, 0)), k) else err {
        Fault(env, err)
    }
}

// A primitive's in-range code unit is an own, immutable property. Cache
// at most one flat string per ASCII character, never a view of its source.
// Native readers reload the root from this fixed table after each collection.
const AsciiCount: int = cx.AsciiUnitCount

IndexedAscii(env: &Env, s: word.Value, i: u32): ?u8 {
    bytes := env.s.Cells().AsciiBytes(word.RefIndex(s)) else { return none }
    if Cast[int](i) >= bytes.Len() { return none }
    b := bytes[Cast[int](i)]
    return if Cast[int](b) < AsciiCount { some(b) } else { none }
}

CachedAsciiUnit(env: &Env, b: u8): ?word.Value {
    v := env.jobs.ascii_units[Cast[int](b)]
    return if v == word.Undefined { none } else { some(v) }
}

AsciiUnit(env: mut Env, b: u8): vm.Error!word.Value {
    if item := CachedAsciiUnit(&*env, b) { return item }
    s := env.s.NewFlatTrustedAscii(&[b]) else { fail OutOfMemory }
    v := word.EncodeStringUnchecked(s)
    env.jobs.ascii_units[Cast[int](b)] = v
    if halo.NamesNursery(&*env.s.bt, v) {
        env.trusted_rem.Add(RangeAscii, u32(b))
    }
    return env.jobs.ascii_units[Cast[int](b)]
}
