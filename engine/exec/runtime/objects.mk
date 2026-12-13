// Why: ordinary JS objects, arrays, String wrappers, and mapped arguments share shape-
// driven prototype, extensibility, own-property, and SameValue operations.
// What: GetPrototypeOf, SetPrototypeOf, PrototypeKey, IsExtensible, ObjectIsExtensible,
// PreventExtensions, GetOwnPropertyStatus, GetOwnProperty, and SameValue.
// How: snapshots each object's shape once into ObjView and dispatches exotic behaviors
// by elements kind and instance type, delegating Proxy objects to Env.proxy.

import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_object.bigint
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_object.value
import oct_platform.vm
import std.build

/// An object as one step of an internal method reads it: its index, its shape id and its record (S1: immutable, so
/// one read per step).
struct ObjView {
    obj: u32
    shape_id: u32
    rec: trusted.ShapeRecord
}

/// Reads object `obj`'s shape once.
LookObj(h: &elements.ObjectHeap, ss: &shape.ShapeSpace, obj: u32): ObjView {
    id := h.ShapeId(obj)
    return ObjView(obj: obj, shape_id: id, rec: ss.GetShape(id))
}

/// The atom `atom`'s value word, as a named key's word holds it (PR1).
AtomWord(atom: u32): word.Value {
    return word.EncodeStringUnchecked(atom)
}

/// The [[Prototype]] shape `rec` names (S3): an object, `null`, or an intrinsic resolved in the realm of the shape's
/// subspace across all realms owned by this agent (`ResolveShapePrototypeOwned`, S4, CT12.1, `04 13.2`).
ResolveProto(r: &realm.Realm, rec: &trusted.ShapeRecord): vm.Error!word.Value {
    p := r.ResolveShapePrototypeOwned(rec) else {
        fail vm.Unsupported
    }
    return p
}

/// Resolves `rec`'s `[[Prototype]]` in `env` (`A47`): public shapes (`realm_subspace == 0`) resolve intrinsic numbers in
/// the agent's primary realm (`env.jobs.primary_intrinsics` or `subspace_realms[0]`), and secondary-realm shapes resolve
/// cleanly in their own peer realm via `ResolveShapePrototypeOwned`.
export ResolveProtoParts(r: &realm.Realm, jobs: &JobQueue, rec: &trusted.ShapeRecord): vm.Error!word.Value {
    if rec.realm_subspace == 0 && r.Subspace() != 0 {
        if intr_id := realm.DecodeIntrinsicProto(rec.prototype) {
            if jobs.primary_realm_id != realm.InvalidRealmId && jobs.primary_realm_id == r.SubspaceRealmId(0) {
                idx := Cast[int](u32(intr_id))
                intr := jobs.primary_intrinsics.Items()
                if idx >= 0 && idx < intr.Len() {
                    return intr[idx]
                }
            }
        }
    }
    return try ResolveProto(r, rec)
}

ResolveProtoIn(env: &Env, rec: &trusted.ShapeRecord): vm.Error!word.Value {
    return try ResolveProtoParts(&*env.realm, &*env.jobs, rec)
}

// ECMA-262 10.1.1 [[GetPrototypeOf]] (sec-ordinary-object-internal-methods-and-internal-slots-getprototypeof)
// ECMA-262 10.1.1.1 OrdinaryGetPrototypeOf (sec-ordinarygetprototypeof)
/// Object `obj`'s prototype: an object word or `null`; EXC only for a prototype no realm resolves (ResolveProtoIn).
export GetPrototypeOf(env: mut Env, obj: u32): word.Value {
    // 1. Return O.[[Prototype]]: the shape's prototype word (S3), one shape read.
    var h := HeapOf(mut *env.s)
    rec := env.ss.GetShape(h.ShapeId(obj))
    if rec.instance_type == cell.InstanceProxy {
        pw := word.EncodeObject(obj) else {
            return InternalIn(env)
        }
        return ProxyGetPrototypeOfHook(env, pw)
    }
    return ResolveProtoIn(&*env, &rec) else err {
        Fault(env, err)
    }
}

// ECMA-262 10.1.2 [[SetPrototypeOf]] (sec-ordinary-object-internal-methods-and-internal-slots-setprototypeof-v)
// ECMA-262 10.1.2.1 OrdinarySetPrototypeOf (sec-ordinarysetprototypeof)
/// Sets object `obj`'s prototype to `v` (an object word or `null`): true, false, or EXC. A change is one interned
/// prototype edge (S11), so objects that take the same prototype share their shapes.
export SetPrototypeOf(env: mut Env, obj: u32, v: word.Value): word.Value {
    return SetProto(env, obj, v) else err {
        Fault(env, err)
    }
}

SetProto(env: mut Env, obj: u32, v: word.Value): vm.Error!word.Value {
    if !word.IsObject(v) && !word.IsNull(v) {
        fail vm.RangeError
    }
    v_r := elements.PushWordRoot(env.root_scope, v)
    defer v_r.Pop()
    var h := HeapOf(mut *env.s)
    o := LookObj(&h, env.ss, obj)
    if o.rec.instance_type == cell.InstanceProxy {
        pw := word.EncodeObject(obj) else {
            return InternalIn(env)
        }
        return ProxySetPrototypeOfHook(env, pw, v_r.Get())
    }
    // 1. Let current be O.[[Prototype]]. 2. If SameValue(V, current) is true, return true: both are objects or
    // null, so SameValue is identity of the resolved words (an intrinsic prototype resolves to its object).
    if v_r.Get() == (try ResolveProtoParts(&*env.realm, &*env.jobs, &o.rec)) {
        return word.True
    }
    // ECMA-262 10.4.7.1 SetImmutablePrototype (`%Object.prototype%`):
    // Since step 2 already returned true iff SameValue(V, current), any distinct prototype returns false.
    if shape.IsImmutableProto(o.rec.flags) || IsAnyRealmObjectProto(&*env.realm, obj) {
        return word.False
    }
    // 3. Let extensible be O.[[Extensible]]. 4. If extensible is false, return false.
    if (o.rec.flags & shape.ShapeFlagExtensible) == 0 {
        return word.False
    }
    // 5. Let p be V. 6. Let done be false. 7. Repeat, while done is false: a. If p is null, set done to true.
    var p := v_r.Get()
    for word.IsObject(p) {
        // 7.b. Else if SameValue(p, O) is true, return false.
        if word.RefIndex(p) == obj {
            return word.False
        }
        // 7.c. Else: i. If p.[[GetPrototypeOf]] is not the ordinary one, set done to true (a Proxy).
        // ii. Else, set p to p.[[Prototype]].
        p_rec := LookObj(&h, env.ss, word.RefIndex(p)).rec
        if p_rec.instance_type == cell.InstanceProxy {
            break
        }
        p = try ResolveProtoParts(&*env.realm, &*env.jobs, &p_rec)
    }
    // 8. Set O.[[Prototype]] to V: the prototype edge, whose key is V's word (S3, S11). A private prototype makes the
    // child agent-local (S12).
    // OCT: a dictionary-mode object takes the edge from its dictionary shape (S13 holds: the edge keeps no
    // descriptors), not the dictionary shape of the new root and its flags, so two such objects can hold different
    // dictionary shapes for one root and flags (S18's sharing); `oct_object.shape` has no exported way to name that
    // shape yet (status question).
    var key := realm.ProtoNull
    var private_proto := false
    if word.IsObject(v_r.Get()) {
        proto := try PrototypeKey(mut h, env.ss, word.RefIndex(v_r.Get()))
        key = proto.key
        private_proto = proto.private
    }
    child := try env.ss.Transition(env.agent, o.shape_id, trusted.ShapeEdge(kind: shape.EdgeChangeProto, attrs: 0, key: key), private_proto)
    if !h.SetShapeId(obj, child) {
        fail vm.RangeError
    }
    if o.rec.instance_type == cell.InstanceGlobalObject {
        GlobalSyncPrototype(env, obj, key)
    }
    if (o.rec.flags & shape.ShapeFlagIsPrototype) != 0 {
        _ = env.realm.InvalidateProtoChain(1)
    }
    // 9. Return true.
    return word.True
}

/// Builds the stable shape key of an object prototype.
export PrototypeKey(h: mut elements.ObjectHeap, ss: &shape.ShapeSpace, idx: u32): vm.Error!(key: u64, private: bool) {
    hdr := h.PrototypeHeader(idx) else {
        fail vm.RangeError
    }
    if (hdr.gc & (cage.GcPinned | cage.GcPublic)) == 0 {
        if ss.Table().RefExact(hdr.shape_id).IsNone() || !h.PinAsPrototype(idx) {
            fail vm.RangeError
        }
    }
    if build.Profile != build.ProfileKind.Release {
        pinned := h.PrototypeHeader(idx) else {
            fail vm.RangeError
        }
        // INVARIANT S12: PinAsPrototype above or the initial header flags make the prototype immovable.
        Assert((pinned.gc & (cage.GcPinned | cage.GcPublic)) != 0)
    }
    return (key: realm.EncodeObjectProto(idx), private: (hdr.gc & cage.GcPublic) == 0)
}

// ECMA-262 10.1.3 [[IsExtensible]] (sec-ordinary-object-internal-methods-and-internal-slots-isextensible)
// ECMA-262 10.1.3.1 OrdinaryIsExtensible (sec-ordinaryisextensible)
/// Status-preserving [[IsExtensible]]: returns boolean word, or EXC / TERM when a Proxy trap throws.
export IsExtensible(env: mut Env, obj: u32): word.Value {
    var h := HeapOf(mut *env.s)
    rec := env.ss.GetShape(h.ShapeId(obj))
    if rec.instance_type == cell.InstanceProxy {
        pw := word.EncodeObject(obj) else {
            return InternalIn(env)
        }
        return ProxyIsExtensibleHook(env, pw)
    }
    return word.BoxBool((rec.flags & shape.ShapeFlagExtensible) != 0)
}

/// True when object `obj` is extensible (S10: a shape flag).
export ObjectIsExtensible(env: mut Env, obj: u32): bool {
    // 1. Return O.[[Extensible]].
    return IsExtensible(env, obj) == word.True
}

/// ArrayBuffer metadata bit indicating [[ArrayBufferMaxByteLength]].
export const FlagBufferResizable: u64 = u64(1) << 63

// ECMA-262 10.4.5.15 IsTypedArrayFixedLength (sec-istypedarrayfixedlength)
/// A fixed view of a growable shared store cannot lose and regain keys.
/// A fixed view of a resizable ArrayBuffer can, even at length zero.
export FixedTypedArrayKeys(env: &Env, buf_idx: u32, raw_len: u64): bool {
    if raw_len == AutoLength {
        return false
    }
    if LookShape(env, buf_idx).instance_type == cell.InstanceSharedArrayBuffer {
        return true
    }
    meta := env.s.bt.CellLoadValue(env.s.c, buf_idx, ArrayBufferCellBytes, OffBufferMeta)
    return (meta & FlagBufferResizable) == 0
}

// ECMA-262 10.4.5.1 [[PreventExtensions]] (sec-typedarray-preventextensions)
// ECMA-262 10.1.4 [[PreventExtensions]] (sec-ordinary-object-internal-methods-and-internal-slots-preventextensions)
// ECMA-262 10.1.4.1 OrdinaryPreventExtensions (sec-ordinarypreventextensions)
/// Makes object `obj` non-extensible: true, or EXC on a storage fault. One interned integrity edge (S10, S11).
export PreventExtensions(env: mut Env, obj: u32): word.Value {
    rec := LookShape(&*env, obj)
    if rec.instance_type == cell.InstanceProxy {
        pw := word.EncodeObject(obj) else {
            return InternalIn(env)
        }
        return ProxyPreventExtensionsHook(env, pw)
    }
    if (rec.flags & shape.ShapeFlagIntegerIndexed) != 0 {
        w := MakeTypedArrayWitness(&*env, obj, rec.instance_type)
        if !FixedTypedArrayKeys(&*env, w.buf_idx, w.raw_array_len) {
            return word.False
        }
    }
    // 1. Set O.[[Extensible]] to false. 2. Return true.
    var h := HeapOf(mut *env.s)
    prop.SetIntegrity(mut h, env.ss, env.agent, obj, shape.EdgePreventExtensions) else err {
        return Fault(env, err)
    }
    if rec.instance_type == cell.InstanceGlobalObject {
        GlobalMarkNonExtensible(env, obj)
    }
    if (rec.flags & shape.ShapeFlagIsPrototype) != 0 {
        _ = env.realm.InvalidateProtoChain(1)
    }
    return word.True
}

// ECMA-262 10.1.5 [[GetOwnProperty]] (sec-ordinary-object-internal-methods-and-internal-slots-getownproperty-p)
// ECMA-262 10.1.5.1 OrdinaryGetOwnProperty (sec-ordinarygetownproperty)
// ECMA-262 10.4.5.2 [[GetOwnProperty]] (sec-typedarray-getownproperty)
/// Status-preserving [[GetOwnProperty]]: returns `ProxyOwnProp` with `outcome` indicating `Found`, `Absent`,
/// `Exc`, or `Term`.
export GetOwnPropertyStatus(env: mut Env, obj: u32, key: prop.PropertyKey): ProxyOwnProp {
    o := View(env, obj)
    if o.rec.instance_type == cell.InstanceProxy {
        pw := word.EncodeObject(obj) else {
            _ = InternalIn(env)
            return ProxyOwnProp(outcome: ProxyOwnOutcome.Exc, desc: EmptyProxyDesc)
        }
        return ProxyGetOwnPropertyHook(env, pw, key)
    }
    if o.rec.instance_type == cell.InstanceModuleNamespace {
        return ModuleNsGetOwnProperty(env, o.obj, key)
    }
    if o.rec.instance_type == exotic.InstanceSharedStruct || o.rec.instance_type == exotic.InstanceSharedArray {
        p := SharedGetOwnProperty(&*env, o.obj, key) else {
            return ProxyOwnProp(outcome: ProxyOwnOutcome.Absent, desc: EmptyProxyDesc)
        }
        var h := HeapOf(mut *env.s)
        return ProxyOwnProp(outcome: ProxyOwnOutcome.Found, desc: Described(&h, p))
    }
    if (o.rec.flags & shape.ShapeFlagIntegerIndexed) != 0 {
        if num_idx := CanonicalNumericIndex(&*env, key) {
            val := TypedArrayGetElement(env, o.obj, o.rec.instance_type, num_idx)
            if val == word.Term {
                return ProxyOwnProp(outcome: ProxyOwnOutcome.Term, desc: EmptyProxyDesc)
            }
            if word.IsSentinel(val) {
                return ProxyOwnProp(outcome: ProxyOwnOutcome.Exc, desc: EmptyProxyDesc)
            }
            if word.IsUndefined(val) {
                return ProxyOwnProp(outcome: ProxyOwnOutcome.Absent, desc: EmptyProxyDesc)
            }
            return ProxyOwnProp(outcome: ProxyOwnOutcome.Found, desc: DataDescriptor(val, shape.AttrDefaultData))
        }
    }
    p := OwnIn(env, &o, key) else err {
        _ = Fault(env, err)
        return ProxyOwnProp(outcome: ProxyOwnOutcome.Exc, desc: EmptyProxyDesc)
    }
    item := p else {
        return ProxyOwnProp(outcome: ProxyOwnOutcome.Absent, desc: EmptyProxyDesc)
    }
    var h := HeapOf(mut *env.s)
    return ProxyOwnProp(outcome: ProxyOwnOutcome.Found, desc: Described(&h, item))
}

/// Object `obj`'s own property `key` as a fully populated descriptor, or none (an error only from storage).
export GetOwnProperty(env: mut Env, obj: u32, key: prop.PropertyKey): vm.Error!?PropertyDescriptor {
    o := View(env, obj)
    if o.rec.instance_type == cell.InstanceProxy {
        pw := word.EncodeObject(obj) else {
            fail vm.RangeError
        }
        res := ProxyGetOwnPropertyHook(env, pw, key)
        if res.outcome == ProxyOwnOutcome.Exc || res.outcome == ProxyOwnOutcome.Term {
            fail vm.Unsupported
        }
        if res.outcome == ProxyOwnOutcome.Absent {
            return none
        }
        return some(res.desc)
    }
    if o.rec.instance_type == cell.InstanceModuleNamespace {
        res := ModuleNsGetOwnProperty(env, o.obj, key)
        if res.outcome != ProxyOwnOutcome.Found {
            return none
        }
        return some(res.desc)
    }
    if o.rec.instance_type == exotic.InstanceSharedStruct || o.rec.instance_type == exotic.InstanceSharedArray {
        p := SharedGetOwnProperty(&*env, o.obj, key) else {
            return none
        }
        var h2 := HeapOf(mut *env.s)
        return some(Described(&h2, p))
    }
    if (o.rec.flags & shape.ShapeFlagIntegerIndexed) != 0 {
        if num_idx := CanonicalNumericIndex(&*env, key) {
            val := TypedArrayGetElement(env, o.obj, o.rec.instance_type, num_idx)
            if word.IsSentinel(val) {
                fail vm.Unsupported
            }
            if word.IsUndefined(val) {
                return none
            }
            return some(DataDescriptor(val, shape.AttrDefaultData))
        }
    }
    p := try OwnIn(env, &o, key) else {
        // 1. If O does not have an own property with key P, return undefined.
        return none
    }
    // 2-9. A descriptor of the property's fields: its value and [[Writable]], or its [[Get]] and [[Set]], then
    // [[Enumerable]] and [[Configurable]].
    var h := HeapOf(mut *env.s)
    return some(Described(&h, p))
}

/// The view of object `obj` (one shape read).
View(env: mut Env, obj: u32): ObjView {
    var h := HeapOf(mut *env.s)
    return LookObj(&h, env.ss, obj)
}

/// A String wrapper's string index as OwnAttrs reports it (10.4.3.5): an own, enumerable, read-only, non-configurable
/// data property. Its value, the code unit there as a String, is made only where a value is read (OwnIn).
const StringIndexProperty: elements.Property = elements.Property(value: word.Undefined, attrs: exotic.StringIndexAttrs)

/// High 32 bits of raw `OffFunctionIndex` (`closure.mk`, `FieldKind.Raw64`): bit 0 = lazy `.prototype` unmaterialized.
/// Inline slot 2 stays `word.Undefined` (a valid JS value, 100% HV1-clean and moving-GC-safe); `CopyCell` copies all 8 bytes.
const OffFunctionFlags: u64 = closure.OffFunctionIndex +% 4
const LazyProtoFlagMask: u64 = u64(1) << 32

/// True iff ordinary closure `obj` still has an unmaterialized lazy `.prototype`.
IsLazyPrototype(cells: string.Cells, obj: u32, rec: &trusted.ShapeRecord): bool {
    return rec.instance_type == cell.InstanceFunction &&
        cells.bt.CellLoadRef32(cells.c, obj, closure.OffCaptureCount, OffFunctionFlags) != 0
}

/// Clears the lazy `.prototype` flag on function object `fn_obj` while preserving its 32-bit `fn_index`.
ClearLazyPrototypeFlag(h: mut elements.ObjectHeap, fn_obj: u32, rec: &trusted.ShapeRecord): bool {
    sz := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
    fn_idx := h.LoadU32(fn_obj, closure.OffCaptureCount, closure.OffFunctionIndex)
    return h.StoreRaw64(fn_obj, sz, closure.OffFunctionIndex, u64(fn_idx))
}

/// Resolves the `%Object.prototype%` of function object `fn_obj`'s creating realm.
LazyProtoBase(env: &Env, fn_obj: u32): word.Value {
    frec := env.ss.GetShape(env.s.bt.CellLoadShapeId(env.s.c, fn_obj, cage.ObjectHeaderBytes))
    if frec.realm_subspace != env.realm.Subspace() {
        rid := env.realm.SubspaceRealmId(frec.realm_subspace)
        if rid != realm.InvalidRealmId {
            if intr := env.realm.GetIntrinsicIn(rid, realm.IntrinsicId.ObjectProto) {
                return intr
            }
        }
    }
    return word.Undefined
}

/// Writes the materialized prototype word from rooted temp `t[1]` directly into `t[0]`'s `prototype` slot
/// (fast or dictionary mode) and clears its lazy flag, bypassing JS writability so `Object.freeze(f); f.prototype`
/// materializes cleanly without holding a raw word across `HeapOf`.
InstallLazyProtoWord(env: mut Env, t: &Temps): vm.Error!void {
    k := match prop.AtomPropertyKey(env.s.Cells(), env.names.prototype) {
        .Named(k) { k }
        .Index(i: _) { fail vm.RangeError }
    }
    var h := HeapOf(mut *env.s)
    fn_obj := word.RefIndex(t.Load(&*env.vs, 0))
    o := LookObj(&h, env.ss, fn_obj)
    proto_w := t.Load(&*env.vs, 1)
    if (o.rec.flags & shape.ShapeFlagDictionary) != 0 {
        ov := h.LoadU32(fn_obj, cage.ObjectHeaderBytes, cage.OffOverflow)
        r := elements.TableRef(obj: fn_obj, owner_off: cage.OffOverflow, idx: ov)
        if !(try elements.TableUpdate(mut h, &r, k.word, k.hash, proto_w, none)) {
            fail vm.RangeError
        }
        fn_after := word.RefIndex(t.Load(&*env.vs, 0))
        if !ClearLazyPrototypeFlag(mut h, fn_after, &o.rec) {
            fail vm.RangeError
        }
        return
    }
    found := env.ss.LookupOwn(o.shape_id, &o.rec, k.Index(), k.hash).found else {
        fail vm.RangeError
    }
    loc := shape.ResolveSlot(&o.rec, found.slot)
    if loc.is_inline {
        sz := cell.ObjectCellSize(u32(o.rec.internal_words), u32(o.rec.inline_cap))
        if !h.StoreValue(fn_obj, sz, loc.inline_byte_offset, proto_w) || !ClearLazyPrototypeFlag(mut h, fn_obj, &o.rec) {
            fail vm.RangeError
        }
        return
    }
    ov := h.LoadU32(fn_obj, cage.ObjectHeaderBytes, cage.OffOverflow)
    ov_sz := cell.OverflowCellSize(h.LoadU32(ov, cell.OverflowHeaderBytes, cell.OffOverflowCap))
    if !h.StoreValue(ov, ov_sz, cell.OverflowSlotOffset(loc.overflow_slot_index), proto_w) || !ClearLazyPrototypeFlag(mut h, fn_obj, &o.rec) {
        fail vm.RangeError
    }
}

/// Rooted body of `MaterializeLazyPrototype`: `t[0]` holds `F`, `t[1]` holds the allocated prototype.
MaterializeLazyPrototypeRooted(env: mut Env, t: &Temps): vm.Error!word.Value {
    proto_base := LazyProtoBase(&*env, word.RefIndex(t.Load(&*env.vs, 0)))
    p := try NewOrdinaryObject(env, proto_base, realm.IntrinsicId.ObjectProto)
    t.Store(mut *env.vs, 1, p)
    try InstallLazyProtoWord(env, t)
    d := DataDescriptor(t.Load(&*env.vs, 0), shape.AttrWritable | shape.AttrConfigurable)
    if word.IsSentinel(DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), NamedKey(env, env.names.constructor), &d)) {
        fail vm.RangeError
    }
    return t.Load(&*env.vs, 1)
}

/// Materializes an ordinary function closure's deferred `.prototype` object (`10.2.5 MakeConstructor` step 5)
/// on first observation, keeping `F` and the new prototype GC-rooted across every allocation.
MaterializeLazyPrototype(env: mut Env, fn_obj: u32): vm.Error!word.Value {
    fn_w := word.EncodeObject(fn_obj) else {
        fail vm.RangeError
    }
    init: [2]word.Value = [fn_w, word.Undefined]
    temps := ReserveTopWith(env, &init) else {
        fail OutOfMemory
    }
    defer Release(env, temps)
    return try MaterializeLazyPrototypeRooted(env, &temps)
}

/// O.[[GetOwnProperty]](P) as stored (S13, PR2) for the object `o` views, its shape already read: the value, an
/// accessor's pair, and the attributes the shape's integrity level gives them (S10), or none. A String wrapper's string
/// index makes its one-unit String (10.4.3.1 step 3; 10.4.3.5 steps 11 and 12), and an unmaterialized closure
/// `.prototype` materializes lazily.
OwnIn(env: mut Env, o: &ObjView, key: prop.PropertyKey): vm.Error!?elements.Property {
    if o.rec.instance_type == cell.InstanceGlobalObject {
        match key {
            .Named(k) {
                if word.IsString(k.word) {
                    return GlobalOwnNamed(env, o.obj, k)
                }
            }
            .Index(i: _) {}
        }
    }
    var h := HeapOf(mut *env.s)
    i := StringIndexOf(&h, o, key) else {
        stored := OwnStored(&h, env.ss, env.names.length, o, key) else {
            return none
        }
        if o.rec.instance_type == cell.InstanceFunction {
            is_proto_key := match key {
                .Named(k) { k.word == AtomWord(env.names.prototype) }
                .Index(i: _) { false }
            }
            if is_proto_key && IsLazyPrototype(env.s.Cells(), o.obj, &o.rec) {
                mat := try MaterializeLazyPrototype(env, o.obj)
                return some(elements.Property(value: mat, attrs: stored.attrs))
            }
        }
        return some(stored)
    }
    s := exotic.StringData(&h, o.obj)
    unit := env.s.Substring(word.RefIndex(s), u64(i), u64(i) +% 1) else {
        fail OutOfMemory
    }
    return some(elements.Property(value: word.EncodeStringUnchecked(unit), attrs: exotic.StringIndexAttrs))
}

/// OwnIn for the paths that read only a property's presence and attributes ([[HasProperty]], [[Set]]'s data steps): a
/// String wrapper's string index is StringIndexProperty, so nothing is allocated.
OwnAttrs(env: mut Env, o: &ObjView, key: prop.PropertyKey): ?elements.Property {
    if o.rec.instance_type == cell.InstanceGlobalObject {
        match key {
            .Named(k) {
                if word.IsString(k.word) {
                    return GlobalOwnNamed(env, o.obj, k)
                }
            }
            .Index(i: _) {}
        }
    }
    var h := HeapOf(mut *env.s)
    if StringIndexOf(&h, o, key).IsSome() {
        return some(StringIndexProperty)
    }
    return OwnStored(&h, env.ss, env.names.length, o, key)
}

/// The index `key` names when it is a string index of the String wrapper `o` views (below its string's length,
/// 10.4.3.5 step 10), else none. The instance type, in the record already read, settles every other object.
StringIndexOf(h: &elements.ObjectHeap, o: &ObjView, key: prop.PropertyKey): ?u32 {
    if o.rec.instance_type != cell.InstanceStringWrapper {
        return none
    }
    match key {
        .Named(k: _) {
            return none
        }
        .Index(i) {
            if exotic.IsStringIndex(h, o.obj, i) {
                return some(i)
            }
            return none
        }
    }
}

/// Own property `key` of the object `o` views from its storage, a String wrapper's string index aside (OwnIn).
OwnStored(h: &elements.ObjectHeap, ss: &shape.ShapeSpace, length: u32, o: &ObjView, key: prop.PropertyKey): ?elements.Property {
    return match key {
        .Named(k) { OwnNamed(h, ss, length, o, k) }
        .Index(i) { OwnElement(h, o, i) }
    }
}

/// True when named key `k` is the `length` of the array `o` views: its internal word, not a shape property (E10).
IsArrayLength(o: &ObjView, length: u32, k: prop.PropKey): bool {
    return o.rec.instance_type == shape.InstanceArray && k.word == AtomWord(length)
}

/// Own named property `k` of the object `o` views: an array's `length` is its internal word with the writable bit of
/// its shape (E10); everything else is the shape's or the property dictionary's (S13, S18), one lookup.
OwnNamed(h: &elements.ObjectHeap, ss: &shape.ShapeSpace, length: u32, o: &ObjView, k: prop.PropKey): ?elements.Property {
    if IsArrayLength(o, length, k) {
        return some(exotic.ArrayLengthProperty(h, o.obj, shape.LengthWritable(o.rec.flags)))
    }
    keys := KeysOf(h)
    return prop.GetOwnProperty[prop.CellKeys](h, ss, &keys, o.obj, k)
}

/// Own element `i` of the object `o` views, by its elements kind (E4): a mapped arguments object's (10.4.4.1), a
/// String wrapper's exotic store past its string (10.4.3.1), or the elements store (section 4).
OwnElement(h: &elements.ObjectHeap, o: &ObjView, i: u32): ?elements.Property {
    k := h.Kind(o.obj)
    if k == elements.KindMappedArguments {
        return exotic.ArgumentsGetOwnElement(h, o.obj, i, o.rec.flags)
    }
    if k == elements.KindStringWrapper {
        return exotic.StringWrapperOwnElement(h, o.obj, i, o.rec.flags)
    }
    return elements.GetOwnElement(h, o.obj, i, o.rec.flags)
}

// ECMA-262 7.2.9 SameValue (sec-samevalue)
/// SameValue(x, y): equal words, the same Number (NaN is NaN, +0 is not -0), or Strings of the same code units. The
/// string compare flattens a rope (T12), so it may allocate.
export SameValue(s: mut string.StrHeap, x: word.Value, y: word.Value): OutOfMemory!bool {
    // 1. If Type(x) is not Type(y), return false: a word of another tag differs below.
    if x == y {
        return true
    }
    // 2. If x is a Number, return Number::sameValue(x, y).
    if word.IsNumber(x) && word.IsNumber(y) {
        return value.SameNumberValue(x, y)
    }
    // 3. Return SameValueNonNumber(x, y): step 3 BigInt::equal (ECMA-262 6.1.6.2.13), step 4 String equality.
    if word.IsBigInt(x) && word.IsBigInt(y) {
        return BigIntsEqual(&*s, word.RefIndex(x), word.RefIndex(y))
    }
    if !word.IsString(x) || !word.IsString(y) {
        return false
    }
    return try StringsEqual(s, word.RefIndex(x), word.RefIndex(y))
}

/// True when BigInt cells `a` and `b` represent the same mathematical value (ECMA-262 6.1.6.2.13 BigInt::equal).
BigIntsEqual(s: &string.StrHeap, a: u32, b: u32): bool {
    bc := bigint.Cells(c: s.c, bt: &*s.bt)
    na := bc.LimbCount(a)
    nb := bc.LimbCount(b)
    if na != nb {
        return false
    }
    if na == 0 {
        return true
    }
    if bc.IsNegative(a) != bc.IsNegative(b) {
        return false
    }
    var i: u64 = 0
    for i < na {
        if bc.Limb(a, na, i) != bc.Limb(b, nb, i) {
            return false
        }
        i = i +% 1
    }
    return true
}

/// True when strings `a` and `b` hold the same code units: WTF-8 is canonical (T5), so equal units are equal bytes.
StringsEqual(s: mut string.StrHeap, a: u32, b: u32): OutOfMemory!bool {
    fa := try s.Flatten(a)
    fb := try s.Flatten(b)
    cl := s.Cells()
    if cl.ByteLen(fa) != cl.ByteLen(fb) {
        return false
    }
    sa := cl.SpanOf(fa) else {
        return false
    }
    sb := cl.SpanOf(fb) else {
        return false
    }
    return cl.SpansEqual(sa, sb)
}
