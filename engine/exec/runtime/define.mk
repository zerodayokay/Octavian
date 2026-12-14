import oct_heap.cage
// Why: ECMA-262 [[DefineOwnProperty]] must validate and apply descriptor updates across
// fast shape slots, dictionary properties, elements, arrays, strings, and arguments.
// What: DefineOwnProperty.
// How: reads the current descriptor once, validates via ValidateAndApplyPropertyDescriptor,
// and updates shape transitions, dictionaries, or exotic stores with operands rooted.

import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.exotic
import oct_object.prop
import oct_object.shape
import oct_object.value
import oct_platform.vm
import stdmath = std.math

/// What ValidateAndApplyPropertyDescriptor decided: whether the define succeeds, and when it changes the property the
/// property's new fields (an accessor's functions are put in a pair when it is stored, PR2).
struct Verdict {
    ok: bool
    store: bool
    accessor: bool
    attrs: u8
    value: word.Value
    get: word.Value
    set: word.Value
}

const Rejected: Verdict = Verdict(ok: false, store: false, accessor: false, attrs: 0, value: word.Undefined, get: word.Undefined, set: word.Undefined)
const Unchanged: Verdict = Verdict(ok: true, store: false, accessor: false, attrs: 0, value: word.Undefined, get: word.Undefined, set: word.Undefined)

/// The descriptor's boolean field `bit` (writable, enumerable or configurable) where present, else `fallback`'s.
MergeAttr(desc: &PropertyDescriptor, field: u8, bit: u8, fallback: u8): u8 {
    return if desc.Has(field) { desc.attrs & bit } else { fallback & bit }
}

/// A descriptor's value field `w` where field `bit` is present, else undefined (the default of steps 2 and 6).
Field(desc: &PropertyDescriptor, bit: u8, w: word.Value): word.Value {
    return if desc.Has(bit) { w } else { word.Undefined }
}

/// The enumerable and configurable bits of a property defined by `desc` over attributes `base` (6.a, 6.b, 6.c).
KeptAttrs(desc: &PropertyDescriptor, base: u8): u8 {
    return MergeAttr(desc, DescEnumerable, shape.AttrEnumerable, base) | MergeAttr(desc, DescConfigurable, shape.AttrConfigurable, base)
}

/// True when step 5.e.ii compares values: the current property is a non-configurable, non-writable data property and
/// the descriptor has a [[Value]]. Only then does the caller compute SameValue (it may flatten a string).
NeedsSameValue(desc: &PropertyDescriptor, current: &PropertyDescriptor): bool {
    return desc.Has(DescValue) && !IsAccessorDescriptor(current) && (current.attrs & (shape.AttrConfigurable | shape.AttrWritable)) == 0
}

// ECMA-262 10.1.6.3 ValidateAndApplyPropertyDescriptor (sec-validateandapplypropertydescriptor)
/// The validation of a define of `desc` on an object whose extensibility is `extensible` over the property `current`
/// (none when absent), with O not undefined (step 6 always applies; IsCompatiblePropertyDescriptor's caller ignores
/// the property it returns). `value_same` is SameValue(Desc.[[Value]], current.[[Value]]) where NeedsSameValue asks.
/// Pure: the caller applies the verdict.
Validate(extensible: bool, desc: &PropertyDescriptor, current: ?PropertyDescriptor, value_same: bool): Verdict {
    // 1. Assert: P is a property key.
    cur := current else {
        // 2. If current is undefined: a. If extensible is false, return false. b. (O is not undefined.)
        if !extensible {
            return Rejected
        }
        // 2.c. If IsAccessorDescriptor(Desc) is true, create an own accessor property whose fields are Desc's or the
        // defaults (undefined getter and setter, false booleans).
        if IsAccessorDescriptor(desc) {
            return Verdict(ok: true, store: true, accessor: true, attrs: KeptAttrs(desc, 0), value: word.Undefined, get: Field(desc, DescGet, desc.get), set: Field(desc, DescSet, desc.set))
        }
        // 2.d. Else, create an own data property whose fields are Desc's or the defaults. 2.e. Return true.
        attrs := KeptAttrs(desc, 0) | MergeAttr(desc, DescWritable, shape.AttrWritable, 0)
        return Verdict(ok: true, store: true, accessor: false, attrs: attrs, value: Field(desc, DescValue, desc.value), get: word.Undefined, set: word.Undefined)
    }
    // 3. Assert: current is a fully populated Property Descriptor. 4. If Desc has no fields, return true.
    if desc.present == 0 {
        return Unchanged
    }
    // 5. If current.[[Configurable]] is false, then
    if !CanChange(desc, &cur, value_same) {
        return Rejected
    }
    cur_accessor := IsAccessorDescriptor(&cur)
    // 5.e.iii. If Desc has a [[Value]] field, return SameValue(Desc.[[Value]], current.[[Value]]): a non-configurable,
    // non-writable data property that step 5 accepts is left unmodified (the step's NOTE), whatever word Desc's value
    // is (a String of the same code units is SameValue but another cell). No other field of it may differ either.
    if !cur_accessor && (cur.attrs & (shape.AttrConfigurable | shape.AttrWritable)) == 0 {
        return Unchanged
    }
    // 6.a. If IsDataDescriptor(current) and IsAccessorDescriptor(Desc): an accessor property with current's or Desc's
    // [[Configurable]] and [[Enumerable]], Desc's [[Get]] and [[Set]] or undefined.
    if !cur_accessor && IsAccessorDescriptor(desc) {
        return Verdict(ok: true, store: true, accessor: true, attrs: KeptAttrs(desc, cur.attrs), value: word.Undefined, get: Field(desc, DescGet, desc.get), set: Field(desc, DescSet, desc.set))
    }
    // 6.b. If IsAccessorDescriptor(current) and IsDataDescriptor(Desc): a data property with current's or Desc's
    // [[Configurable]] and [[Enumerable]], Desc's [[Value]] and [[Writable]] or undefined and false.
    if cur_accessor && IsDataDescriptor(desc) {
        attrs := KeptAttrs(desc, cur.attrs) | MergeAttr(desc, DescWritable, shape.AttrWritable, 0)
        return Verdict(ok: true, store: true, accessor: false, attrs: attrs, value: Field(desc, DescValue, desc.value), get: word.Undefined, set: word.Undefined)
    }
    // 6.c. Else, set each field of Desc on the property.
    writable := if cur_accessor { u8(0) } else { MergeAttr(desc, DescWritable, shape.AttrWritable, cur.attrs) }
    attrs := KeptAttrs(desc, cur.attrs) | writable
    v := Verdict(
        ok: true,
        store: true,
        accessor: cur_accessor,
        attrs: attrs,
        value: if desc.Has(DescValue) { desc.value } else { cur.value },
        get: if desc.Has(DescGet) { desc.get } else { cur.get },
        set: if desc.Has(DescSet) { desc.set } else { cur.set },
    )
    // A define that changes nothing stores nothing: no transition, no pair.
    if v.attrs == cur.attrs && v.value == cur.value && v.get == cur.get && v.set == cur.set {
        return Unchanged
    }
    // 7. Return true.
    return v
}

/// Step 5 of ValidateAndApplyPropertyDescriptor: false when `current`, non-configurable, refuses `desc`.
CanChange(desc: &PropertyDescriptor, current: &PropertyDescriptor, value_same: bool): bool {
    if (current.attrs & shape.AttrConfigurable) != 0 {
        return true
    }
    // 5.a. If Desc has a [[Configurable]] field and Desc.[[Configurable]] is true, return false.
    if desc.Has(DescConfigurable) && (desc.attrs & shape.AttrConfigurable) != 0 {
        return false
    }
    // 5.b. If Desc has an [[Enumerable]] field and it differs from current.[[Enumerable]], return false.
    if desc.Has(DescEnumerable) && (desc.attrs & shape.AttrEnumerable) != (current.attrs & shape.AttrEnumerable) {
        return false
    }
    // 5.c. If IsGenericDescriptor(Desc) is false and IsAccessorDescriptor(Desc) is not IsAccessorDescriptor(current),
    // return false.
    if !IsGenericDescriptor(desc) && IsAccessorDescriptor(desc) != IsAccessorDescriptor(current) {
        return false
    }
    if IsAccessorDescriptor(current) {
        // 5.d.i-ii. A different [[Get]] or [[Set]] (functions: SameValue is identity) returns false.
        return !(desc.Has(DescGet) && desc.get != current.get) && !(desc.Has(DescSet) && desc.set != current.set)
    }
    // 5.e. Else if current.[[Writable]] is false: i. Desc.[[Writable]] true returns false; iii. a [[Value]] that is not
    // SameValue to current's returns false (one that is returns true: Validate's caller of this step).
    if (current.attrs & shape.AttrWritable) == 0 {
        if desc.Has(DescWritable) && (desc.attrs & shape.AttrWritable) != 0 {
            return false
        }
        if desc.Has(DescValue) && !value_same {
            return false
        }
    }
    return true
}

/// The property a verdict stores (PR2): a data property's value, or an accessor's pair, reusing `current`'s pair when
/// the functions are its own (`ReplacedPair`), else a new one. Allocates only a new pair. A define keeps the watched
/// mark of the property it changes (VC6, S11), which no descriptor carries.
StoredOf(h: mut elements.ObjectHeap, v: &Verdict, current: ?elements.Property): vm.Error!elements.Property {
    var attrs := v.attrs
    var pair: ?word.Value = none
    if cur := current {
        attrs = attrs | (cur.attrs & shape.AttrWatched)
        if (cur.attrs & shape.AttrAccessor) != 0 {
            pair = some(cur.value)
        }
    }
    if !v.accessor {
        return elements.Property(value: v.value, attrs: attrs)
    }
    if old := pair {
        return elements.Property(value: try prop.ReplacedPair(h, old, some(v.get), some(v.set)), attrs: attrs | shape.AttrAccessor)
    }
    return elements.Property(value: try prop.NewAccessorPair(h, v.get, v.set), attrs: attrs | shape.AttrAccessor)
}

// ECMA-262 10.1.6 [[DefineOwnProperty]] (sec-ordinary-object-internal-methods-and-internal-slots-defineownproperty-p-desc)
// ECMA-262 10.1.6.1 OrdinaryDefineOwnProperty (sec-ordinarydefineownproperty)
/// Defines `desc` as object `obj`'s own property `key`: true, false, or EXC (an array length that is no uint32 throws
/// a RangeError; a storage fault an internal error).
export DefineOwnProperty(env: mut Env, obj: u32, key: prop.PropertyKey, desc: &PropertyDescriptor): word.Value {
    return Define(env, obj, key, desc) else err {
        Fault(env, err)
    }
}

/// [[DefineOwnProperty]] by the key's storage: an array's `length` (ArraySetLength), an index (the elements, or an
/// exotic object's own store), or a named key (the shape or the property dictionary).
Define(env: mut Env, obj: u32, key: prop.PropertyKey, desc: &PropertyDescriptor): vm.Error!word.Value {
    var h := HeapOf(mut *env.s)
    o := LookObj(&h, env.ss, obj)
    if o.rec.instance_type == cell.InstanceProxy {
        pw := word.EncodeObject(obj) else {
            return InternalIn(env)
        }
        return ProxyDefineOwnPropertyHook(env, pw, key, desc)
    }
    if o.rec.instance_type == cell.InstanceModuleNamespace {
        return try ModuleNsDefineOwn(env, o.obj, key, desc)
    }
    if o.rec.instance_type == exotic.InstanceSharedStruct || o.rec.instance_type == exotic.InstanceSharedArray {
        return SharedDefineKey(env, o.obj, key, desc)
    }
    if (o.rec.flags & shape.ShapeFlagIntegerIndexed) != 0 {
        if num_idx := CanonicalNumericIndex(&*env, key) {
            return TypedArrayDefineOwnProperty(env, o.obj, o.rec.instance_type, num_idx, desc)
        }
    }
    match key {
        .Named(k) {
            if IsArrayLength(&o, env.names.length, k) {
                return try DefineArrayLength(env, &o, desc)
            }
            return try DefineNamed(env, &o, k, desc)
        }
        .Index(i) {
            return try DefineIndex(env, &o, i, desc)
        }
    }
}

// ECMA-262 10.4.6.6 [[DefineOwnProperty]] (sec-module-namespace-exotic-objects-defineownproperty-p-desc)
// Both live exports and @@toStringTag accept exact no-op definitions.
// Their writable and enumerable attributes differ. Read the binding even
// for an empty descriptor so an uninitialized export still throws.
ModuleNsDefineOwn(env: mut Env, obj: u32, key: prop.PropertyKey, desc: &PropertyDescriptor): vm.Error!word.Value {
    initial := Field(desc, DescValue, desc.value)
    requested := elements.PushWordRoot(env.root_scope, initial)
    defer requested.Pop()
    own := ModuleNsGetOwnProperty(env, obj, key)
    match own.outcome {
        .Exc { return word.Exc }
        .Term { return word.Term }
        .Absent { return word.False }
        .Found {}
    }
    if IsAccessorDescriptor(desc) || !CanChange(desc, &own.desc, true) {
        return word.False
    }
    if desc.Has(DescWritable) && ((desc.attrs ^ own.desc.attrs) & shape.AttrWritable) != 0 {
        return word.False
    }
    if desc.Has(DescValue) {
        return word.BoxBool(try SameValue(mut *env.s, requested.Get(), own.desc.value))
    }
    return word.True
}

/// The verdict of a define of `desc` over own property `current` of an object whose extensibility is `extensible`:
/// one SameValue at most (step 5.e.ii), then Validate.
Decide(env: mut Env, extensible: bool, desc: &PropertyDescriptor, current: ?elements.Property): vm.Error!Verdict {
    cur := current else {
        return Validate(extensible, desc, none, false)
    }
    var h := HeapOf(mut *env.s)
    cd := Described(&h, cur)
    var same := false
    if NeedsSameValue(desc, &cd) {
        same = try SameValue(mut *env.s, desc.value, cd.value)
    }
    return Validate(extensible, desc, some(cd), same)
}

/// True when the object `o` views is extensible (S10).
Extensible(o: &ObjView): bool {
    return (o.rec.flags & shape.ShapeFlagExtensible) != 0
}

// Rooted continuation of `DefineNamed` when an unmaterialized closure `.prototype` must be materialized before
// `ValidateAndApplyPropertyDescriptor` (`t[0]=obj`, `t[1]=desc.value`, `t[2]=desc.get`, `t[3]=desc.set`).
DefineNamedAfterLazyProto(
    env: mut Env,
    t: &Temps,
    k: prop.PropKey,
    present: u8,
    attrs: u8,
): vm.Error!word.Value {
    _ = try MaterializeLazyPrototype(env, word.RefIndex(t.Load(&*env.vs, 0)))
    var h := HeapOf(mut *env.s)
    o := LookObj(&h, env.ss, word.RefIndex(t.Load(&*env.vs, 0)))
    desc := PropertyDescriptor(
        present: present,
        attrs: attrs,
        value: t.Load(&*env.vs, 1),
        get: t.Load(&*env.vs, 2),
        set: t.Load(&*env.vs, 3),
    )
    return try DefineNamed(env, &o, k, &desc)
}

/// OrdinaryDefineOwnProperty for named key `k` (S11, S13, S18): one lookup for the current property, then an add or
/// an attribute change through the storage layer.
DefineNamed(env: mut Env, o: &ObjView, k: prop.PropKey, desc: &PropertyDescriptor): vm.Error!word.Value {
    // EX8 GlobalObject named String properties live in `global_dict` VC7 cells.
    if o.rec.instance_type == cell.InstanceGlobalObject && word.IsString(k.word) {
        current := GlobalOwnNamed(env, o.obj, k)
        v := try Decide(env, Extensible(o), desc, current)
        if !v.store {
            return word.BoxBool(v.ok)
        }
        var h_g := HeapOf(mut *env.s)
        p := try StoredOf(mut h_g, &v, current)
        return try GlobalDefineStringProp(env, o.obj, k.Index(), p.value, p.attrs)
    }
    // 1. Let current be ? O.[[GetOwnProperty]](P).
    // Empty non-dictionary ordinary/array/promise/etc. shapes cannot hold own named properties (except lazy Function.prototype).
    is_lazy_proto := o.rec.instance_type == cell.InstanceFunction && k.word == AtomWord(env.names.prototype)
    var current: ?elements.Property = none
    if o.rec.prop_count != 0 || (o.rec.flags & shape.ShapeFlagDictionary) != 0 || is_lazy_proto {
        var h := HeapOf(mut *env.s)
        current = OwnNamed(&h, env.ss, env.names.length, o, k)
    }
    // Lazy closure `.prototype`: materialize before Validate whenever the define preserves the existing
    // value or needs SameValue against a non-writable `.prototype` slot; otherwise clear the lazy flag once the
    // explicit replacement value is stored.
    var clear_lazy_proto := false
    if cur := current {
        if o.rec.instance_type == cell.InstanceFunction && k.word == AtomWord(env.names.prototype) && IsLazyPrototype(env.s.Cells(), o.obj, &o.rec) {
            if !desc.Has(DescValue) || (cur.attrs & shape.AttrWritable) == 0 {
                init: [4]word.Value = [word.EncodeObjectUnchecked(o.obj), desc.value, desc.get, desc.set]
                temps := ReserveTopWith(env, &init) else {
                    fail OutOfMemory
                }
                defer Release(env, temps)
                return try DefineNamedAfterLazyProto(env, &temps, k, desc.present, desc.attrs)
            }
            clear_lazy_proto = true
        }
    }
    // 2. Let extensible be ? IsExtensible(O). 3. Return ValidateAndApplyPropertyDescriptor(O, P, extensible, Desc,
    // current).
    v := try Decide(env, Extensible(o), desc, current)
    if !v.store {
        return word.BoxBool(v.ok)
    }
    var h2 := HeapOf(mut *env.s)
    p := try StoredOf(mut h2, &v, current)
    keys := KeysOf(&h2)
    if current.IsNone() {
        res := try AddOwn(env, o.obj, k, p.value, p.attrs)
        if res == word.True && (o.rec.flags & shape.ShapeFlagIsPrototype) != 0 {
            _ = env.realm.InvalidateProtoChain(1)
        }
        return res
    }
    if !(try prop.DefineAttributes[prop.CellKeys](mut h2, env.ss, env.agent, &keys, o.obj, k, p.value, p.attrs)) {
        fail vm.RangeError
    }
    if clear_lazy_proto {
        if !ClearLazyPrototypeFlag(mut h2, o.obj, &o.rec) {
            fail vm.RangeError
        }
    }
    if (o.rec.flags & shape.ShapeFlagIsPrototype) != 0 {
        if h2.ShapeId(o.obj) != o.shape_id || (o.rec.flags & shape.ShapeFlagDictionary) != 0 || (p.attrs & shape.AttrAccessor) != 0 {
            _ = env.realm.InvalidateProtoChain(1)
        }
    } else if (p.attrs & shape.AttrAccessor) != 0 {
        if hdr := h2.PrototypeHeader(o.obj) {
            if (hdr.gc & (cage.GcPinned | cage.GcPublic)) != 0 {
                _ = env.realm.InvalidateProtoChain(1)
            }
        }
    }
    return word.True
}

/// [[DefineOwnProperty]] for index `i` by the elements kind (E4): a String wrapper's string index is only checked
/// (10.4.3.2 step 2), its other indexes and a mapped arguments object's go to their own stores (10.4.3.2 step 3,
/// 10.4.4.2), an array's are refused past a non-writable length (10.4.2.1 step 2), and the rest are elements.
DefineIndex(env: mut Env, o: &ObjView, i: u32, desc: &PropertyDescriptor): vm.Error!word.Value {
    var h := HeapOf(mut *env.s)
    kind := h.Kind(o.obj)
    if kind == elements.KindStringWrapper && exotic.IsStringIndex(&h, o.obj, i) {
        // ECMA-262 10.4.3.2 step 1. Let stringDesc be StringGetOwnProperty(S, P). 2. If stringDesc is not undefined: a.
        // Let extensible be S.[[Extensible]]. b. Return IsCompatiblePropertyDescriptor(extensible, Desc, stringDesc),
        // which is ValidateAndApplyPropertyDescriptor(undefined, "", extensible, Desc, stringDesc): nothing is stored.
        current := try OwnIn(env, o, prop.PropertyKey.Index(i: i))
        return word.BoxBool((try Decide(env, Extensible(o), desc, current)).ok)
    }
    is_array := o.rec.instance_type == shape.InstanceArray
    length_writable := shape.LengthWritable(o.rec.flags)
    // ECMA-262 10.4.2.1 step 2.h: if index >= length and the length is not writable, return false (before any
    // validation, so a refused index allocates no accessor pair).
    if is_array && !length_writable && i >= elements.ArrayLength(&h, o.obj) {
        return word.False
    }
    current := OwnElement(&h, o, i)
    cur_has := current.IsSome()
    cur_attrs: u8 = if c := current { c.attrs } else { 0 }
    cur_val := if c := current { c.value } else { word.Undefined }
    cur_r := elements.PushWordRoot(env.root_scope, cur_val)
    defer cur_r.Pop()
    v := try Decide(env, Extensible(o), desc, current)
    if !v.store {
        return word.BoxBool(v.ok)
    }
    var h2 := HeapOf(mut *env.s)
    cur_live: ?elements.Property = if cur_has { some(elements.Property(value: cur_r.Get(), attrs: cur_attrs)) } else { none }
    p := try StoredOf(mut h2, &v, cur_live)
    if kind == elements.KindMappedArguments {
        // ECMA-262 10.4.4.2 steps 5 to 8: the store, then the map follows the define.
        try exotic.ArgumentsDefineElement(mut h2, o.obj, i, p, desc.Has(DescValue))
        return word.True
    }
    if kind == elements.KindStringWrapper {
        return word.BoxBool(try exotic.StringWrapperDefineElement(mut h2, o.obj, i, p))
    }
    if p.attrs == shape.AttrDefaultData && elements.IsLatticeKind(kind) {
        // A default element on a lattice store is [[Set]]'s element store (DefineElement and ArrayDefineIndex take
        // SetElement then), whose growth takes GrowElement's three steps.
        if stored := try StoreElement(env, o, i, p.value) {
            return stored
        }
    }
    var h3 := HeapOf(mut *env.s)
    if is_array {
        // ECMA-262 10.4.2.1 steps 2.i to 2.l: the element, then the length past it.
        return word.BoxBool(try exotic.ArrayDefineIndex(mut h3, o.obj, i, p, length_writable))
    }
    try elements.DefineElement(mut h3, o.obj, i, p.value, p.attrs)
    return word.True
}

// ECMA-262 7.1.7 ToUint32 on a Number f64 (exact for all IEEE-754 finite doubles).
ToUint32F64(n: f64): u32 {
    if n != n || n == 0.0 || n == stdmath.Inf || n == -stdmath.Inf {
        return 0
    }
    int_val := if n < 0.0 { -stdmath.Floor(-n) } else { stdmath.Floor(n) }
    // For |int_val| >= 2^84, ulp(int_val) >= 2^32 so int_val is an exact multiple of 2^32.
    if int_val >= 19342813113834066795298816.0 || int_val <= -19342813113834066795298816.0 {
        return 0
    }
    m := int_val - stdmath.Floor(int_val / 4294967296.0) * 4294967296.0
    if m < 0.0 || m >= 4294967296.0 {
        return 0
    }
    return Cast[u32](m)
}

// Rooted slow path for ArraySetLength steps 3-5 when `desc.value` is String, Object, Symbol, or BigInt
// (`t[0] = array`, `t[1] = desc.value`). Preserves exact ECMA-262 10.4.2.4 two-step ToUint32 -> ToNumber ordering.
DefineArrayLengthRooted(env: mut Env, t: &Temps, desc_present: u8, desc_attrs: u8): vm.Error!word.Value {
    // 3. Let newLen be ? ToUint32(Desc.[[Value]]).
    n1_w := ToNumber(env, t.Load(&*env.vs, 1))
    if word.IsSentinel(n1_w) {
        return n1_w
    }
    new_len := ToUint32F64(value.NumberValue(n1_w))
    // 4. Let numberLen be ? ToNumber(Desc.[[Value]]).
    n2_w := ToNumber(env, t.Load(&*env.vs, 1))
    if word.IsSentinel(n2_w) {
        return n2_w
    }
    n2 := value.NumberValue(n2_w)
    // 5. If SameValueZero(newLen, numberLen) is false, throw a RangeError exception.
    if n2 != n2 || f64(new_len) != n2 {
        return ThrowIn(env, ErrorKind.RangeError, "Invalid array length")
    }
    // Reload array shape/length after user-observable ToNumber conversions.
    var h := HeapOf(mut *env.s)
    arr_idx := word.RefIndex(t.Load(&*env.vs, 0))
    o := LookObj(&h, env.ss, arr_idx)
    writable := shape.LengthWritable(o.rec.flags)
    cur := exotic.ArrayLengthProperty(&h, o.obj, writable)
    cd := DataDescriptor(cur.value, cur.attrs)
    var nd := PropertyDescriptor(
        present: desc_present,
        attrs: desc_attrs,
        value: LengthValue(new_len),
        get: word.Undefined,
        set: word.Undefined,
    )
    if !Validate(true, &nd, some(cd), new_len == elements.ArrayLength(&h, o.obj)).ok {
        return word.False
    }
    dw: ?bool = if (desc_present & DescWritable) != 0 { some((desc_attrs & shape.AttrWritable) != 0) } else { none }
    r := try exotic.ArraySetLength(mut h, o.obj, new_len, dw, writable, o.rec.flags)
    if r.make_read_only {
        try MakeLengthReadOnly(env, o.obj)
    }
    return word.BoxBool(r.ok)
}

// ECMA-262 10.4.2.4 ArraySetLength (sec-arraysetlength)
/// [[DefineOwnProperty]](A, "length", Desc) for the array the view `o` names (10.4.2.1 step 1): steps 1 to 6 here,
/// OrdinaryDefineOwnProperty's checks of the other fields through Validate (PR3), steps 7 to 20 in
/// `exotic.ArraySetLength`, and the read-only length as a shape transition (E10).
DefineArrayLength(env: mut Env, o: &ObjView, desc: &PropertyDescriptor): vm.Error!word.Value {
    // 1. If Desc does not have a [[Value]] field, return ! OrdinaryDefineOwnProperty(A, "length", Desc).
    if !desc.Has(DescValue) {
        var h0 := HeapOf(mut *env.s)
        writable0 := shape.LengthWritable(o.rec.flags)
        cur0 := exotic.ArrayLengthProperty(&h0, o.obj, writable0)
        cd0 := DataDescriptor(cur0.value, cur0.attrs)
        v := Validate(true, desc, some(cd0), true)
        if v.ok && v.store && writable0 && (v.attrs & shape.AttrWritable) == 0 {
            try MakeLengthReadOnly(env, o.obj)
        }
        return word.BoxBool(v.ok)
    }
    // 2. Let newLenDesc be a copy of Desc. 3. Let newLen be ? ToUint32(Desc.[[Value]]). 4. Let numberLen be
    // ? ToNumber(Desc.[[Value]]). 5. If SameValueZero(newLen, numberLen) is false, throw a RangeError exception.
    n := LengthNumber(desc.value) else {
        init_arr := [word.EncodeObjectUnchecked(o.obj), desc.value]
        t := ReserveTopWith(env, &init_arr) else {
            return word.Exc
        }
        defer Release(env, t)
        return try DefineArrayLengthRooted(env, &t, desc.present, desc.attrs)
    }
    if !(n >= 0.0 && n <= 4294967295.0) || f64(Cast[u32](n)) != n {
        return ThrowIn(env, ErrorKind.RangeError, "Invalid array length")
    }
    new_len := Cast[u32](n)
    var h := HeapOf(mut *env.s)
    writable := shape.LengthWritable(o.rec.flags)
    cur := exotic.ArrayLengthProperty(&h, o.obj, writable)
    cd := DataDescriptor(cur.value, cur.attrs)
    // 6. Set newLenDesc.[[Value]] to newLen. OrdinaryDefineOwnProperty's checks of the other fields (PR3); a changed
    // length of a non-writable one is refused here, as steps 12 and 13 refuse it.
    var nd := *desc
    nd.value = LengthValue(new_len)
    if !Validate(true, &nd, some(cd), new_len == elements.ArrayLength(&h, o.obj)).ok {
        return word.False
    }
    // 7 to 20: the storage half, deleting elements from the end; 18.b.ii and 19 ask for the read-only length.
    dw: ?bool = if desc.Has(DescWritable) { some((desc.attrs & shape.AttrWritable) != 0) } else { none }
    r := try exotic.ArraySetLength(mut h, o.obj, new_len, dw, writable, o.rec.flags)
    if r.make_read_only {
        try MakeLengthReadOnly(env, o.obj)
    }
    return word.BoxBool(r.ok)
}

/// ToNumber of an array length's [[Value]] for the values that need no script: a Number, a Boolean, `null` and
/// `undefined` (ECMA-262 7.1.4, Table 13); none for the others.
// OCT: a String or an Object length requires ToNumber coercion; a Symbol or a BigInt throws TypeError.
// TypeError then.
LengthNumber(v: word.Value): ?f64 {
    if word.IsInt32(v) {
        return some(f64(word.UnboxInt32(v)))
    }
    if word.IsDouble(v) {
        return some(word.UnboxDouble(v))
    }
    if word.IsBoolean(v) {
        return some(if v == word.True { 1.0 } else { 0.0 })
    }
    if word.IsNull(v) {
        return some(0.0)
    }
    if word.IsUndefined(v) {
        return some(word.UnboxDouble(word.CanonicalNaN))
    }
    return none
}

/// Makes array `arr`'s `length` non-writable: its shape's read-only-length edge (E10), interned (S11); in dictionary
/// mode, the dictionary shape with the flag, shared per root and flags (S18).
MakeLengthReadOnly(env: mut Env, arr: u32): vm.Error!void {
    var h := HeapOf(mut *env.s)
    id := h.ShapeId(arr)
    var child: u32 = 0
    if (env.ss.GetShape(id).flags & shape.ShapeFlagDictionary) != 0 {
        child = try env.ss.DictionaryIntegrityShape(env.agent, id, shape.EdgeLengthReadOnly)
    } else {
        child = try env.ss.Transition(env.agent, id, trusted.ShapeEdge(kind: shape.EdgeLengthReadOnly, attrs: 0, key: 0), false)
    }
    if !h.SetShapeId(arr, child) {
        fail vm.RangeError
    }
}

/// Length `len` as an array's `length` word holds it: an Int32 when it fits, else an exact Double (E10, V8).
LengthValue(len: u32): word.Value {
    return if len <= 0x7FFF_FFFF { word.BoxInt32(Trunc[i32](len)) } else { word.Box(f64(len)) }
}
