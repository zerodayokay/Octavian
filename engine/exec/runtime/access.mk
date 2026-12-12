// Why: ordinary JS property access must walk prototype chains, invoke getters/setters,
// and handle exotic elements and WindowProxy access checks without native recursion.
// What: ObjectHasProperty, GetProperty, SetProperty, DeleteProperty,
// OwnPropertyKeysStatus, and OwnPropertyKeys.
// How: each prototype step reads the object's shape once into ObjView and walks chains
// iteratively, rooting operands in Temps across any allocating or script-running call.

import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.exotic
import oct_object.prop
import oct_object.shape
import oct_platform.vm

/// No arguments, for a getter call.
const NoArgs: [0]word.Value = []

/// The object the view `o`'s prototype names, or none at the chain's end (`null`).
ProtoObject(env: mut Env, o: &ObjView): vm.Error!?u32 {
    p := try ResolveProtoIn(&*env, &o.rec)
    if !word.IsObject(p) {
        return none
    }
    return some(word.RefIndex(p))
}

// ECMA-262 10.1.7 [[HasProperty]] (sec-ordinary-object-internal-methods-and-internal-slots-hasproperty-p)
// ECMA-262 10.1.7.1 OrdinaryHasProperty (sec-ordinaryhasproperty)
/// True when object `obj` or an object on its prototype chain has property `key`: True, False, or EXC.
export ObjectHasProperty(env: mut Env, obj: u32, key: prop.PropertyKey): word.Value {
    return HasIn(env, obj, key) else err {
        Fault(env, err)
    }
}

/// Outcome of resolving a `WindowProxy`'s `[[Window]]` target and checking `AccessCheckHooks` (`EX9`, `06 11.3`).
struct WindowProxyForward {
    status: u8
    win_idx: u32
}

const WpForwardOk: u8 = 0
const WpForwardInternal: u8 = 1
const WpForwardNoTarget: u8 = 2
const WpForwardDenied: u8 = 3

/// Non-collecting `WindowProxy` target + access check (`EX9`, `06 11.3`; read-only `&Env` for CS38).
CheckWindowProxyForward(env: &Env, wp_idx: u32): WindowProxyForward {
    wp_val := word.EncodeObject(wp_idx) else {
        return WindowProxyForward(status: WpForwardInternal, win_idx: 0)
    }
    cells := env.s.Cells()
    win_val := cells.bt.CellLoadValue(cells.c, wp_idx, exotic.WindowProxyCellSize, exotic.OffWindowProxyTarget)
    if !word.IsObject(win_val) {
        return WindowProxyForward(status: WpForwardNoTarget, win_idx: 0)
    }
    win_idx := word.RefIndex(win_val)
    win_rec := LookShape(env, win_idx)
    if !env.realm.CheckSubspaceAccess(win_rec.realm_subspace, wp_val, win_val) {
        return WindowProxyForward(status: WpForwardDenied, win_idx: 0)
    }
    return WindowProxyForward(status: WpForwardOk, win_idx: win_idx)
}

RaiseWindowProxyError(env: mut Env, status: u8): word.Value {
    if status == WpForwardInternal {
        return InternalIn(env)
    }
    if status == WpForwardNoTarget {
        return ThrowIn(env, ErrorKind.TypeError, "WindowProxy has no target window")
    }
    return ThrowIn(env, ErrorKind.TypeError, "Cross-origin access denied")
}

HasIn(env: mut Env, obj: u32, key: prop.PropertyKey): vm.Error!word.Value {
    var cur := obj
    for {
        o := View(env, cur)
        if o.rec.instance_type == cell.InstanceProxy {
            pw := word.EncodeObject(cur) else {
                return InternalIn(env)
            }
            return ProxyHasPropertyHook(env, pw, key)
        }
        if o.rec.instance_type == exotic.InstanceWindowProxy {
            fw := CheckWindowProxyForward(&*env, cur)
            if fw.status != WpForwardOk {
                return RaiseWindowProxyError(env, fw.status)
            }
            cur = fw.win_idx
            continue
        }
        if o.rec.instance_type == exotic.InstanceSharedStruct || o.rec.instance_type == exotic.InstanceSharedArray {
            return word.BoxBool(SharedHasOwnKey(&*env, cur, key))
        }
        if o.rec.instance_type == cell.InstanceModuleNamespace {
            return word.BoxBool(ModuleNsHasProperty(env, cur, key))
        }
        if (o.rec.flags & shape.ShapeFlagIntegerIndexed) != 0 {
            if num_idx := CanonicalNumericIndex(&*env, key) {
                return word.BoxBool(IsValidIntegerIndex(&*env, o.obj, o.rec.instance_type, num_idx))
            }
        }
        // 1. Let hasOwn be ? O.[[GetOwnProperty]](P). 2. If hasOwn is not undefined, return true.
        if OwnAttrs(env, &o, key).IsSome() {
            return word.True
        }
        // 3. Let parent be ? O.[[GetPrototypeOf]](). 4. If parent is not null, return ? parent.[[HasProperty]](P).
        // 5. Return false.
        cur = try ProtoObject(env, &o) else {
            return word.False
        }
    }
}

// ECMA-262 10.1.8 [[Get]] (sec-ordinary-object-internal-methods-and-internal-slots-get-p-receiver)
// ECMA-262 10.1.8.1 OrdinaryGet (sec-ordinaryget)
/// The value of property `key` of object `obj` with `receiver` as a getter's `this`: the value, or a sentinel (a
/// getter's throw, or a storage fault).
export GetProperty(env: mut Env, obj: u32, key: prop.PropertyKey, receiver: word.Value): word.Value {
    return GetIn(env, obj, key, receiver) else err {
        Fault(env, err)
    }
}

GetIn(env: mut Env, obj: u32, key: prop.PropertyKey, receiver: word.Value): vm.Error!word.Value {
    // 2.b. If parent is null, return undefined.
    return (try Lookup(env, obj, key, receiver)) else { word.Undefined }
}

/// Non-collecting shape read for dispatching Proxy and TypedArray without exposing live raw words across `View`.
LookShape(env: &Env, obj: u32): trusted.ShapeRecord {
    return env.ss.GetShape(env.s.bt.CellLoadShapeId(env.s.c, obj, cage.ObjectHeaderBytes))
}

/// Non-collecting `ObjView` read for ordinary property chain loops.
ViewConst(env: &Env, obj: u32): ObjView {
    sid := env.s.bt.CellLoadShapeId(env.s.c, obj, cage.ObjectHeaderBytes)
    return ObjView(obj: obj, shape_id: sid, rec: env.ss.GetShape(sid))
}

/// OrdinaryGet over the chain from object `obj`, none when no object on it has `key` (the global paths tell an
/// absent binding from an `undefined` one).
Lookup(env: mut Env, obj: u32, key: prop.PropertyKey, receiver: word.Value): vm.Error!?word.Value {
    var cur := obj
    var recv := receiver
    for {
        rec := LookShape(&*env, cur)
        if rec.instance_type == cell.InstanceProxy {
            if next := ForwardProxy(&*env, cur, false) {
                env.jobs.builtin_shapes.RememberHandler(next.proof, env.realm.Id(), env.realm.Subspace(), env.cycle.PublicShapeEpoch())
                cur = word.RefIndex(next.target)
                continue
            }
            pw := word.EncodeObject(cur) else {
                return some(InternalIn(env))
            }
            return some(ProxyGetHook(env, pw, key, recv))
        }
        if rec.instance_type == exotic.InstanceWindowProxy {
            fw := CheckWindowProxyForward(&*env, cur)
            if fw.status != WpForwardOk {
                return some(RaiseWindowProxyError(env, fw.status))
            }
            if word.IsObject(recv) && word.RefIndex(recv) == cur {
                recv = word.EncodeObjectUnchecked(fw.win_idx)
            }
            cur = fw.win_idx
            continue
        }
        if rec.instance_type == cell.InstanceModuleNamespace {
            return some(ModuleNsGetProperty(env, cur, key))
        }
        if rec.instance_type == exotic.InstanceSharedStruct || rec.instance_type == exotic.InstanceSharedArray {
            target := ResolveSharedSlotKey(&*env, cur, key)
            return some(SharedReadByTarget(&*env, cur, target))
        }
        if (rec.flags & shape.ShapeFlagIntegerIndexed) != 0 {
            if num_idx := CanonicalNumericIndex(&*env, key) {
                return some(TypedArrayGetElement(env, cur, rec.instance_type, num_idx))
            }
        }
        o := View(env, cur)
        // 1. Let desc be ? O.[[GetOwnProperty]](P).
        p := try OwnIn(env, &o, key) else {
            // 2. If desc is undefined: a. Let parent be ? O.[[GetPrototypeOf]](). b. If parent is null, return
            // undefined. c. Return ? parent.[[Get]](P, Receiver).
            cur = try ProtoObject(env, &o) else {
                return none
            }
            continue
        }
        // 3. If IsDataDescriptor(desc) is true, return desc.[[Value]].
        if (p.attrs & shape.AttrAccessor) == 0 {
            return some(p.value)
        }
        // 4. Assert: IsAccessorDescriptor(desc). 5. Let getter be desc.[[Get]]. 6. If getter is undefined, return
        // undefined. 7. Return ? Call(getter, Receiver).
        var h := HeapOf(mut *env.s)
        getter := prop.PairGetter(&h, p.value)
        if word.IsUndefined(getter) {
            return some(word.Undefined)
        }
        return some(CallFunction(env, getter, recv, &NoArgs))
    }
}

// ECMA-262 10.1.9 [[Set]] (sec-ordinary-object-internal-methods-and-internal-slots-set-p-v-receiver)
// ECMA-262 10.1.9.1 OrdinarySet (sec-ordinaryset)
/// Sets property `key` of object `obj` to `v` with `receiver` as a setter's `this` and the object a data property
/// lands on: True, False (a read-only property, a missing setter, a non-extensible receiver), or a sentinel.
export SetProperty(env: mut Env, obj: u32, key: prop.PropertyKey, v: word.Value, receiver: word.Value): word.Value {
    return SetIn(env, obj, key, v, receiver) else err {
        Fault(env, err)
    }
}

SetIn(env: mut Env, obj: u32, key: prop.PropertyKey, v: word.Value, receiver: word.Value): vm.Error!word.Value {
    // 1. Let ownDesc be ? O.[[GetOwnProperty]](P). 2. Return ? OrdinarySetWithOwnDescriptor(O, P, V, Receiver,
    // ownDesc), its step 1 walking the chain while ownDesc is undefined. Its data steps read only attributes, so a
    // String wrapper's string index makes no String (OwnAttrs).
    start_rec := LookShape(&*env, obj)
    if start_rec.instance_type == cell.InstanceProxy {
        pw := word.EncodeObject(obj) else {
            return InternalIn(env)
        }
        return ProxySetHook(env, pw, key, v, receiver)
    }
    if start_rec.instance_type == exotic.InstanceWindowProxy {
        fw := CheckWindowProxyForward(&*env, obj)
        if fw.status != WpForwardOk {
            return RaiseWindowProxyError(env, fw.status)
        }
        next_recv := if word.IsObject(receiver) && word.RefIndex(receiver) == obj {
            word.EncodeObjectUnchecked(fw.win_idx)
        } else {
            receiver
        }
        return try SetIn(env, fw.win_idx, key, v, next_recv)
    }
    if start_rec.instance_type == cell.InstanceModuleNamespace {
        return word.False
    }
    if start_rec.instance_type == exotic.InstanceSharedStruct || start_rec.instance_type == exotic.InstanceSharedArray {
        if word.IsObject(receiver) && word.RefIndex(receiver) == obj {
            return SharedSetKey(env, obj, key, v)
        }
        sview := ViewConst(&*env, obj)
        if attrs := SharedOwnAttrs(&*env, obj, key) {
            return try SetWithOwn(env, &sview, &sview, key, v, receiver, elements.Property(value: word.Undefined, attrs: attrs))
        }
        return try SetOnReceiver(env, &sview, &sview, false, key, v, receiver)
    }
    if (start_rec.flags & shape.ShapeFlagIntegerIndexed) != 0 {
        if num_idx := CanonicalNumericIndex(&*env, key) {
            if word.IsObject(receiver) && word.RefIndex(receiver) == obj {
                return TypedArraySetElement(env, obj, start_rec.instance_type, num_idx, v)
            }
            if !IsValidIntegerIndex(&*env, obj, start_rec.instance_type, num_idx) {
                return word.True
            }
            ta_prop := elements.Property(value: word.Undefined, attrs: shape.AttrDefaultData)
            ta_view := ObjView(obj: obj, shape_id: 0, rec: start_rec)
            return try SetWithOwn(env, &ta_view, &ta_view, key, v, receiver, ta_prop)
        }
    }
    v_r := elements.PushWordRoot(env.root_scope, v)
    defer v_r.Pop()
    recv_r := elements.PushWordRoot(env.root_scope, receiver)
    defer recv_r.Pop()
    start := ViewConst(&*env, obj)
    var o := start
    for {
        if p := OwnAttrs(env, &o, key) {
            return try SetWithOwn(env, &start, &o, key, v_r.Get(), recv_r.Get(), p)
        }
        // OrdinarySetWithOwnDescriptor 1.a. Let parent be ? O.[[GetPrototypeOf]](). 1.b. If parent is not null,
        // return ? parent.[[Set]](P, V, Receiver). 1.c. Else, ownDesc is a writable, enumerable, configurable data
        // property with value undefined: step 2 for a key no object on the chain has.
        next := try ProtoObject(env, &o) else {
            return try SetOnReceiver(env, &start, &start, false, key, v_r.Get(), recv_r.Get())
        }
        next_rec := LookShape(&*env, next)
        if next_rec.instance_type == cell.InstanceProxy {
            pw := word.EncodeObject(next) else {
                return InternalIn(env)
            }
            return ProxySetHook(env, pw, key, v_r.Get(), recv_r.Get())
        }
        if next_rec.instance_type == exotic.InstanceSharedStruct || next_rec.instance_type == exotic.InstanceSharedArray {
            recv_now := recv_r.Get()
            if word.IsObject(recv_now) && word.RefIndex(recv_now) == next {
                return SharedSetKey(env, next, key, v_r.Get())
            }
            if attrs := SharedOwnAttrs(&*env, next, key) {
                nview := ViewConst(&*env, next)
                return try SetWithOwn(env, &start, &nview, key, v_r.Get(), recv_now, elements.Property(value: word.Undefined, attrs: attrs))
            }
            return try SetOnReceiver(env, &start, &start, false, key, v_r.Get(), recv_now)
        }
        if (next_rec.flags & shape.ShapeFlagIntegerIndexed) != 0 {
            if num_idx := CanonicalNumericIndex(&*env, key) {
                recv_now := recv_r.Get()
                if word.IsObject(recv_now) && word.RefIndex(recv_now) == next {
                    return TypedArraySetElement(env, next, next_rec.instance_type, num_idx, v_r.Get())
                }
                if !IsValidIntegerIndex(&*env, next, next_rec.instance_type, num_idx) {
                    return word.True
                }
                ta_prop := elements.Property(value: word.Undefined, attrs: shape.AttrDefaultData)
                ta_view := ObjView(obj: next, shape_id: 0, rec: next_rec)
                return try SetWithOwn(env, &start, &ta_view, key, v_r.Get(), recv_now, ta_prop)
            }
        }
        o = ViewConst(&*env, next)
    }
}

// ECMA-262 10.1.9.2 OrdinarySetWithOwnDescriptor (sec-ordinarysetwithowndescriptor)
/// Steps 2 to 7 for own property `p` of `holder`, the object the walk from `start` found it on.
SetWithOwn(env: mut Env, start: &ObjView, holder: &ObjView, key: prop.PropertyKey, v: word.Value, receiver: word.Value, p: elements.Property): vm.Error!word.Value {
    if (p.attrs & shape.AttrAccessor) == 0 {
        // 2. If IsDataDescriptor(ownDesc) is true: a. If ownDesc.[[Writable]] is false, return false.
        if (p.attrs & shape.AttrWritable) == 0 {
            return word.False
        }
        return try SetOnReceiver(env, start, holder, true, key, v, receiver)
    }
    // 3. Assert: IsAccessorDescriptor(ownDesc). 4. Let setter be ownDesc.[[Set]]. 5. If setter is undefined, return
    // false. 6. Perform ? Call(setter, Receiver, « V »). 7. Return true.
    init_sw := [v, receiver]
    t := ReserveTopWith(env, &init_sw) else {
        fail OutOfMemory
    }
    defer Release(env, t)
    var h := HeapOf(mut *env.s)
    setter := prop.PairSetter(&h, p.value)
    if word.IsUndefined(setter) {
        return word.False
    }
    args := [t.Load(&*env.vs, 0)]
    r := CallFunction(env, setter, t.Load(&*env.vs, 1), &args)
    if word.IsSentinel(r) {
        return r
    }
    return word.True
}

/// OrdinarySetWithOwnDescriptor steps 2.b to 2.h: the data property lands on the receiver. `holder_has` says the walk
/// found a writable data property on `holder`; else no object on the chain from `start` has the key. Step 2.c's lookup
/// is already done for two receivers: the holder (its own property is the one found) and `start` (the walk passed it
/// without finding one), so only another receiver is looked up.
SetOnReceiver(env: mut Env, start: &ObjView, holder: &ObjView, holder_has: bool, key: prop.PropertyKey, v: word.Value, receiver: word.Value): vm.Error!word.Value {
    // 2.b. If Receiver is not an Object, return false.
    if !word.IsObject(receiver) {
        return word.False
    }
    r := word.RefIndex(receiver)
    if holder_has && r == holder.obj && (holder.rec.flags & shape.ShapeFlagIntegerIndexed) == 0 {
        return try StoreOwn(env, holder, key, v)
    }
    if r == start.obj && (start.rec.flags & shape.ShapeFlagIntegerIndexed) == 0 {
        return try CreateOwn(env, start, key, v)
    }
    // 2.c. Let existingDescriptor be ? Receiver.[[GetOwnProperty]](P).
    ro := ViewConst(&*env, r)
    if ro.rec.instance_type == cell.InstanceProxy {
        return ProxyReceiverSet(env, r, key, v)
    }
    if ro.rec.instance_type == cell.InstanceModuleNamespace {
        // @@toStringTag is non-writable. String exports must be read
        // before the write, since a binding in its TDZ throws.
        match key {
            .Named(k) { if word.IsSymbol(k.word) { return word.False } }
            .Index {}
        }
        return try ModuleNsDefineOwn(env, r, key, &ValueOnly(v))
    }
    if ro.rec.instance_type == exotic.InstanceSharedStruct || ro.rec.instance_type == exotic.InstanceSharedArray {
        return SharedSetKey(env, r, key, v)
    }
    if (ro.rec.flags & shape.ShapeFlagIntegerIndexed) != 0 {
        if num_idx := CanonicalNumericIndex(&*env, key) {
            desc := DataDescriptor(v, shape.AttrDefaultData)
            return TypedArrayDefineOwnProperty(env, r, ro.rec.instance_type, num_idx, &desc)
        }
    }
    v_r := elements.PushWordRoot(env.root_scope, v)
    defer v_r.Pop()
    existing := OwnAttrs(env, &ro, key) else {
        // 2.d. If existingDescriptor is undefined: i. Assert: Receiver does not currently have a property P. ii.
        // Return ? CreateDataProperty(Receiver, P, V).
        return try CreateOwn(env, &ro, key, v_r.Get())
    }
    // 2.e. If IsAccessorDescriptor(existingDescriptor), return false. 2.f. If existingDescriptor.[[Writable]] is false,
    // return false.
    if (existing.attrs & shape.AttrAccessor) != 0 || (existing.attrs & shape.AttrWritable) == 0 {
        return word.False
    }
    return try StoreOwn(env, &ro, key, v_r.Get())
}

/// OrdinarySetWithOwnDescriptor 2.g-h, Receiver.[[DefineOwnProperty]](P, { [[Value]]: V }) on an existing writable
/// data property of the object `o` views: a store that keeps the attributes, by the key's storage, with no validation
/// left to do (ValidateAndApplyPropertyDescriptor 6.c sets only the value).
StoreOwn(env: mut Env, o: &ObjView, key: prop.PropertyKey, v: word.Value): vm.Error!word.Value {
    if o.rec.instance_type == cell.InstanceModuleNamespace {
        return word.False
    }
    if o.rec.instance_type == exotic.InstanceSharedStruct || o.rec.instance_type == exotic.InstanceSharedArray {
        return SharedSetKey(env, o.obj, key, v)
    }
    v_r := elements.PushWordRoot(env.root_scope, v)
    defer v_r.Pop()
    match key {
        .Named(k) {
            if o.rec.instance_type == cell.InstanceGlobalObject && word.IsString(k.word) {
                existing := GlobalOwnNamed(env, o.obj, k) else {
                    return word.False
                }
                return word.BoxBool(try GlobalDefineStringProp(env, o.obj, k.Index(), v_r.Get(), existing.attrs))
            }
            if IsArrayLength(o, env.names.length, k) {
                // An array's `length` takes ArraySetLength, which may delete elements (10.4.2.1 step 1).
                return try DefineArrayLength(env, o, &ValueOnly(v_r.Get()))
            }
            var h := HeapOf(mut *env.s)
            keys := KeysOf(&h)
            if !(try prop.SetOwnValue[prop.CellKeys](mut h, env.ss, &keys, o.obj, k, v_r.Get())) {
                fail vm.RangeError
            }
            if o.rec.instance_type == cell.InstanceFunction && k.word == AtomWord(env.names.prototype) {
                if !ClearLazyPrototypeFlag(mut h, o.obj, &o.rec) {
                    fail vm.RangeError
                }
            }
            return word.True
        }
        .Index(i) {
            var h := HeapOf(mut *env.s)
            kind := h.Kind(o.obj)
            if kind == elements.KindMappedArguments && exotic.ArgumentsSetMapped(mut h, o.obj, i, v_r.Get()) {
                // ECMA-262 10.4.4.4 steps 1 to 3: a mapped index stores into its parameter's cell.
                return word.True
            }
            if stored := try StoreElement(env, o, i, v_r.Get()) {
                return stored
            }
            return try DefineIndex(env, o, i, &ValueOnly(v_r.Get()))
        }
    }
}

/// The element store of [[Set]] and CreateDataProperty for index `i` of the object `o` views, whose elements kind is
/// `kind`: when its elements are a lattice or Dictionary store, an array's (10.4.2.1 step 2, refused past a
/// non-writable length) or another object's element; none for an exotic object's own store, which takes
/// [[DefineOwnProperty]]. The caller has checked an existing element's writability or, for a new one, extensibility.
/// An element that fits is one store; a store that must grow takes GrowElement's three steps.
StoreElement(env: mut Env, o: &ObjView, i: u32, v: word.Value): vm.Error!?word.Value {
    // GrowElement's operands, rooted before any heap call (`CS38`).
    o_w := word.EncodeObjectUnchecked(o.obj)
    o_r := elements.PushWordRoot(env.root_scope, o_w)
    defer o_r.Pop()
    v_r := elements.PushWordRoot(env.root_scope, v)
    defer v_r.Pop()
    var h := HeapOf(mut *env.s)
    kind := h.Kind(o.obj)
    if !elements.IsLatticeKind(kind) && kind != elements.KindDictionary {
        return none
    }
    is_array := o.rec.instance_type == shape.InstanceArray
    if is_array && exotic.ArrayIndexRefused(&h, o.obj, i, shape.LengthWritable(o.rec.flags)) {
        return some(word.False)
    }
    g := (try ElementInPlace(mut h, is_array, o.obj, i, v_r.Get())) else {
        return some(word.True)
    }
    operands := [o_r.Get(), v_r.Get()]
    return some(GrowElement(env, &operands, is_array, i, &g))
}

// ECMA-262 7.3.5 CreateDataProperty (sec-createdataproperty)
/// CreateDataProperty(O, P, V) for a property the object `o` views does not have: a default data property, refused
/// (false) on a non-extensible object. A named key is one transition (S11); an index is StoreElement's, or an exotic
/// object's [[DefineOwnProperty]].
CreateOwn(env: mut Env, o: &ObjView, key: prop.PropertyKey, v: word.Value): vm.Error!word.Value {
    // 1. Let newDesc be the PropertyDescriptor { [[Value]]: V, [[Writable]]: true, [[Enumerable]]: true,
    // [[Configurable]]: true }. 2. Return ? O.[[DefineOwnProperty]](P, newDesc): with no current property, only the
    // extensible flag can refuse it (ValidateAndApplyPropertyDescriptor step 2.a).
    if !Extensible(o) {
        return word.False
    }
    match key {
        .Named(k) {
            if o.rec.instance_type == cell.InstanceGlobalObject && word.IsString(k.word) {
                return word.BoxBool(try GlobalDefineStringProp(env, o.obj, k.Index(), v, shape.AttrDefaultData))
            }
            res := try AddOwn(env, o.obj, k, v, shape.AttrDefaultData)
            if res == word.True && (o.rec.flags & shape.ShapeFlagIsPrototype) != 0 {
                _ = env.realm.InvalidateProtoChain(1)
            }
            return res
        }
        .Index(i) {
            v_r := elements.PushWordRoot(env.root_scope, v)
            defer v_r.Pop()
            if stored := try StoreElement(env, o, i, v_r.Get()) {
                return stored
            }
            return try DefineIndex(env, o, i, &DataDescriptor(v_r.Get(), shape.AttrDefaultData))
        }
    }
}

// ECMA-262 10.1.10 [[Delete]] (sec-ordinary-object-internal-methods-and-internal-slots-delete-p)
// ECMA-262 10.1.10.1 OrdinaryDelete (sec-ordinarydelete)
/// Deletes own property `key` of object `obj`: True (absent or deleted), False (non-configurable), or EXC.
export DeleteProperty(env: mut Env, obj: u32, key: prop.PropertyKey): word.Value {
    return DeleteIn(env, obj, key) else err {
        Fault(env, err)
    }
}

/// OrdinaryDelete's steps are the storage layer's, by the key's storage (S6, S18, E8; 10.4.3, 10.4.4.5).
DeleteIn(env: mut Env, obj: u32, key: prop.PropertyKey): vm.Error!word.Value {
    o := View(env, obj)
    if o.rec.instance_type == cell.InstanceProxy {
        pw := word.EncodeObject(obj) else {
            return InternalIn(env)
        }
        return ProxyDeletePropertyHook(env, pw, key)
    }
    if o.rec.instance_type == cell.InstanceModuleNamespace {
        return word.BoxBool(ModuleNsDeleteProperty(env, obj, key))
    }
    if o.rec.instance_type == exotic.InstanceSharedStruct || o.rec.instance_type == exotic.InstanceSharedArray {
        return word.False
    }
    if (o.rec.flags & shape.ShapeFlagIntegerIndexed) != 0 {
        if num_idx := CanonicalNumericIndex(&*env, key) {
            return word.BoxBool(!IsValidIntegerIndex(&*env, obj, o.rec.instance_type, num_idx))
        }
    }
    var h := HeapOf(mut *env.s)
    match key {
        .Named(k) {
            if o.rec.instance_type == cell.InstanceGlobalObject && word.IsString(k.word) {
                return word.BoxBool(GlobalDeleteStringProp(env, obj, k.Index()))
            }
            // An array's `length` is non-configurable (10.4.2.2 step 7): 4. Return false.
            if IsArrayLength(&o, env.names.length, k) {
                return word.False
            }
            keys := KeysOf(&h)
            deleted := try prop.DeleteProperty[prop.CellKeys](mut h, env.ss, env.agent, &keys, obj, k)
            if deleted && (o.rec.flags & shape.ShapeFlagIsPrototype) != 0 {
                _ = env.realm.InvalidateProtoChain(1)
            }
            return word.BoxBool(deleted)
        }
        .Index(i) {
            kind := h.Kind(obj)
            if kind == elements.KindMappedArguments {
                return word.BoxBool(try exotic.ArgumentsDeleteElement(mut h, obj, i, o.rec.flags))
            }
            if kind == elements.KindStringWrapper {
                return word.BoxBool(try exotic.StringWrapperDeleteElement(mut h, obj, i, o.rec.flags))
            }
            return word.BoxBool(try elements.DeleteElement(mut h, obj, i, o.rec.flags))
        }
    }
}

// ECMA-262 10.1.11 [[OwnPropertyKeys]] (sec-ordinary-object-internal-methods-and-internal-slots-ownpropertykeys)
// ECMA-262 10.1.11.1 OrdinaryOwnPropertyKeys (sec-ordinaryownpropertykeys)
/// Object `obj`'s own keys in the specification's order, split as PR1 splits keys: its integer keys ascending in
/// `indexes` (step 2), then its String keys in creation order and its Symbol keys in creation order in `names` (steps 3
/// and 4). A String wrapper lists its string's indexes first (10.4.3.3); an array's `length` is its first String key.
/// Status-preserving [[OwnPropertyKeys]]: returns `word.Undefined` on success, else `word.Exc` / `word.Term` when
/// a Proxy trap throws or storage fails.
export OwnPropertyKeysStatus(env: mut Env, obj: u32, indexes: mut List[u32], names: mut List[word.Value]): word.Value {
    return OwnPropertyKeysIn(env, obj, indexes, names) else err {
        Fault(env, err)
    }
}

/// Object `obj`'s own property keys (`indexes` ascending then `names` String and Symbol keys in creation order).
export OwnPropertyKeys(env: mut Env, obj: u32, indexes: mut List[u32], names: mut List[word.Value]): OutOfMemory!void {
    res := try OwnPropertyKeysIn(env, obj, indexes, names)
    if word.IsSentinel(res) {
        fail OutOfMemory
    }
}

OwnPropertyKeysIn(env: mut Env, obj: u32, indexes: mut List[u32], names: mut List[word.Value]): OutOfMemory!word.Value {
    o := View(env, obj)
    if o.rec.instance_type == cell.InstanceProxy {
        return ProxyOwnKeysInto(env, obj, indexes, names)
    }
    if o.rec.instance_type == cell.InstanceModuleNamespace {
        try ModuleNsOwnKeys(env, obj, names)
        return word.Undefined
    }
    if o.rec.instance_type == exotic.InstanceSharedStruct || o.rec.instance_type == exotic.InstanceSharedArray {
        try SharedOwnKeys(&*env, obj, indexes, names)
        return word.Undefined
    }
    // 1. Let keys be a new empty List. 2. For each own property key P of O such that P is an array index, in ascending
    // numeric index order, append P.
    if (o.rec.flags & shape.ShapeFlagIntegerIndexed) != 0 {
        try TypedArrayOwnIndexes(&*env, obj, o.rec.instance_type, indexes)
    }
    var h := HeapOf(mut *env.s)
    kind := h.Kind(obj)
    if (o.rec.flags & shape.ShapeFlagIntegerIndexed) == 0 {
        if kind == elements.KindStringWrapper {
            try exotic.StringWrapperIndexes(&h, obj, indexes)
        } else if kind == elements.KindMappedArguments {
            try exotic.ExoticStoreIndexes(&h, obj, 0, indexes)
        } else {
            try elements.ElementIndexes(&h, obj, indexes)
        }
    }
    // 3. For each own property key P of O such that P is a String and P is not an array index, in ascending
    // chronological order of property creation, append P: an array's `length`, made with the array (10.4.2.2 step 7),
    // comes first.
    if o.rec.instance_type == shape.InstanceArray {
        try names.Push(AtomWord(env.names.length))
    }
    // 3 (the shape's or the dictionary's String keys) and 4. Each Symbol, in creation order. 5. Return keys.
    if o.rec.instance_type == cell.InstanceGlobalObject {
        try GlobalAppendStringKeys(env, obj, names)
    }
    var h2 := HeapOf(mut *env.s)
    keys := KeysOf(&h2)
    try prop.OwnPropertyKeys[prop.CellKeys](&h2, env.ss, &keys, obj, names)
    return word.Undefined
}
