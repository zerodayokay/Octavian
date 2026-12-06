// Why: ordinary object internal methods must behave identically in fast shape mode and
// dictionary mode, including accessor getters/setters and descriptor validation.
// What: unit tests for GetOwnProperty, DefineOwnProperty, Get/Set/DeleteProperty,
// GetPrototypeOf/SetPrototypeOf, IsExtensible/PreventExtensions, and OwnPropertyKeys.
// How: exercises data and accessor properties, non-configurable descriptor transitions,
// receiver-vs-holder Set semantics, and key enumeration ordering.

import oct_heap.cx
import oct_heap.halo
import oct_heap.word
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_object.symbol

/// The value word of object `o`.
ObjWord(o: u32): word.Value {
    return word.EncodeObjectUnchecked(o)
}

/// Defines data property `k` = `v` with attributes `attrs`; true when the define returned true.
DefData(env: mut Env, o: u32, k: prop.PropertyKey, v: word.Value, attrs: u8): bool {
    return DefineOwnProperty(env, o, k, &DataDescriptor(v, attrs)) == word.True
}

/// Object `o`'s shape id.
ShapeOf(env: mut Env, o: u32): u32 {
    var h := HeapOf(mut *env.s)
    return h.ShapeId(o)
}

/// [[Get]] with the object itself as receiver.
GetOf(env: mut Env, o: u32, k: prop.PropertyKey): word.Value {
    return GetProperty(env, o, k, ObjWord(o))
}

/// [[Set]] with the object itself as receiver.
SetOf(env: mut Env, o: u32, k: prop.PropertyKey, v: word.Value): word.Value {
    return SetProperty(env, o, k, v, ObjWord(o))
}

/// Data properties: define, get, has, set, the writable and configurable attributes, delete, and key order.
DataBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    o := NewObj(env) else {
        ck.That(false)
        return
    }
    ka := Key(env, "a") else {
        ck.That(false)
        return
    }
    kb := Key(env, "b") else {
        ck.That(false)
        return
    }
    kc := Key(env, "c") else {
        ck.That(false)
        return
    }
    ck.That(DefData(env, o, ka, word.BoxInt32(1), shape.AttrDefaultData))
    ck.That(DefData(env, o, kb, word.BoxInt32(2), shape.AttrEnumerable))
    ck.That(GetOf(env, o, ka) == word.BoxInt32(1) && GetOf(env, o, kb) == word.BoxInt32(2) && GetOf(env, o, kc) == word.Undefined)
    ck.That(ObjectHasProperty(env, o, ka) == word.True && ObjectHasProperty(env, o, kc) == word.False)
    // [[Set]]: a writable property takes the value; a non-writable one refuses it; a missing one is created.
    ck.That(SetOf(env, o, ka, word.BoxInt32(10)) == word.True && GetOf(env, o, ka) == word.BoxInt32(10))
    ck.That(SetOf(env, o, kb, word.BoxInt32(20)) == word.False && GetOf(env, o, kb) == word.BoxInt32(2))
    ck.That(SetOf(env, o, kc, word.True) == word.True && GetOf(env, o, kc) == word.True)
    d := (GetOwnProperty(env, o, kc) else { none }) else {
        ck.That(false)
        return
    }
    ck.That(d.present == DataDescriptor(word.True, 0).present && d.attrs == shape.AttrDefaultData && d.value == word.True)
    // ValidateAndApplyPropertyDescriptor on a non-configurable property: the same value (SameValue over two String
    // cells of the same units) is accepted and leaves the property as it was, its word and its shape (step 5.e.iii);
    // another value, configurable or enumerable changes, are refused.
    s1 := Str(env, "same") else {
        ck.That(false)
        return
    }
    s2 := Str(env, "same") else {
        ck.That(false)
        return
    }
    ck.That(s1 != s2 && DefData(env, o, kc, s1, shape.AttrEnumerable))
    frozen_shape := ShapeOf(env, o)
    ck.That(DefineOwnProperty(env, o, kc, &ValueOnly(s2)) == word.True && GetOf(env, o, kc) == s1 && ShapeOf(env, o) == frozen_shape)
    ck.That(DefineOwnProperty(env, o, kc, &ValueOnly(word.BoxInt32(3))) == word.False)
    ck.That(DefineOwnProperty(env, o, kc, &DataDescriptor(s1, shape.AttrDefaultData)) == word.False)
    ck.That(DeleteProperty(env, o, kc) == word.False && DeleteProperty(env, o, ka) == word.True && ObjectHasProperty(env, o, ka) == word.False)
    ck.That(DeleteProperty(env, o, ka) == word.True)
    // A new property takes only the present boolean fields; absent ones default to false (step 2.d).
    kd := Key(env, "d") else {
        ck.That(false)
        return
    }
    var stray := ValueOnly(word.Null)
    stray.attrs = 0xFF
    ck.That(DefineOwnProperty(env, o, kd, &stray) == word.True)
    dd := (GetOwnProperty(env, o, kd) else { none }) else {
        ck.That(false)
        return
    }
    ck.That(dd.attrs == 0 && DeleteProperty(env, o, kd) == word.False)
    // [[OwnPropertyKeys]]: integer keys ascending, then strings in creation order.
    k2 := Key(env, "2") else {
        ck.That(false)
        return
    }
    k0 := Key(env, "0") else {
        ck.That(false)
        return
    }
    ck.That(DefData(env, o, k2, word.Null, shape.AttrDefaultData) && DefData(env, o, k0, word.Null, shape.AttrDefaultData))
    var idx := List[u32].New(fx.a)
    var names := List[word.Value].New(fx.a)
    OwnPropertyKeys(env, o, mut idx, mut names) else {
        ck.That(false)
    }
    ck.That(idx.Len() == 2 && idx.Items()[0] == 0 && idx.Items()[1] == 2)
    ck.That(names.Len() == 3 && names.Items()[0] == AtomWord(Atom(env, "b") else { 0 }) && names.Items()[1] == AtomWord(Atom(env, "c") else { 0 }))
    ck.That(names.Items()[2] == KeyWord(kd))
}

test "L1-64 ordinary data properties: [[DefineOwnProperty]], [[Get]], [[HasProperty]], [[Set]], [[Delete]], [[OwnPropertyKeys]]" (sys: &System) {
    Assert(try WithEnv(sys, DataBody))
}

/// Accessors through the call seam: a getter gets the receiver, a throwing getter's EXC comes back, a setter gets its
/// value, a missing setter refuses, data and accessor forms convert into each other.
AccessorBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    proto := NewObj(env) else {
        ck.That(false)
        return
    }
    kg := Key(env, "g") else {
        ck.That(false)
        return
    }
    kt := Key(env, "t") else {
        ck.That(false)
        return
    }
    ks := Key(env, "s") else {
        ck.That(false)
        return
    }
    // g: getter returning `this` (stub 1); t: getter that throws (stub 2); s: setter that records (stub 3).
    ck.That(DefineOwnProperty(env, proto, kg, &AccessorDescriptor(word.BoxInt32(1), word.Undefined, shape.AttrConfigurable)) == word.True)
    ck.That(DefineOwnProperty(env, proto, kt, &AccessorDescriptor(word.BoxInt32(2), word.Undefined, shape.AttrConfigurable)) == word.True)
    ck.That(DefineOwnProperty(env, proto, ks, &AccessorDescriptor(word.Undefined, word.BoxInt32(3), shape.AttrConfigurable)) == word.True)
    child := NewPlain(env, realm.EncodeObjectProto(proto)) else {
        ck.That(false)
        return
    }
    // An inherited getter runs with the receiver as `this` (OrdinaryGet step 7).
    ck.That(GetOf(env, child, kg) == ObjWord(child))
    ck.That(GetOf(env, child, kt) == word.Exc && PendingKind(env) == ErrorKind.TypeError)
    // An inherited setter takes the value and creates nothing on the receiver (OrdinarySetWithOwnDescriptor step 3).
    env.s.agent_cx.pending = word.Undefined
    ck.That(SetOf(env, child, ks, word.BoxInt32(42)) == word.True && env.s.agent_cx.pending == word.BoxInt32(42))
    env.s.agent_cx.pending = word.Undefined
    ck.That(ObjectHasProperty(env, child, ks) == word.True && (GetOwnProperty(env, child, ks) else { none }).IsNone())
    // A getter-only accessor refuses a set (step 5).
    ck.That(SetOf(env, child, kg, word.True) == word.False)
    // A getter that re-enters the runtime through the environment (stub 4 reads `this.x`).
    kr := Key(env, "r") else {
        ck.That(false)
        return
    }
    kx := Key(env, "x") else {
        ck.That(false)
        return
    }
    ck.That(DefineOwnProperty(env, proto, kr, &AccessorDescriptor(word.BoxInt32(4), word.Undefined, shape.AttrConfigurable)) == word.True)
    ck.That(DefData(env, child, kx, word.BoxInt32(77), shape.AttrDefaultData) && GetOf(env, child, kr) == word.BoxInt32(77))
    // The accessor's descriptor; replacing only its setter keeps the getter (PR2: a new pair).
    d := (GetOwnProperty(env, proto, kg) else { none }) else {
        ck.That(false)
        return
    }
    ck.That(IsAccessorDescriptor(&d) && d.get == word.BoxInt32(1) && d.set == word.Undefined && d.attrs == shape.AttrConfigurable)
    var only_set := AccessorDescriptor(word.Undefined, word.BoxInt32(3), 0)
    only_set.present = DescSet
    ck.That(DefineOwnProperty(env, proto, kg, &only_set) == word.True)
    d2 := (GetOwnProperty(env, proto, kg) else { none }) else {
        ck.That(false)
        return
    }
    ck.That(d2.get == word.BoxInt32(1) && d2.set == word.BoxInt32(3))
    // Accessor to data (6.b): the value defaults to undefined and writable to false; then back to an accessor (6.a).
    var to_data := ValueOnly(word.BoxInt32(5))
    ck.That(DefineOwnProperty(env, proto, kg, &to_data) == word.True && GetOf(env, proto, kg) == word.BoxInt32(5))
    d3 := (GetOwnProperty(env, proto, kg) else { none }) else {
        ck.That(false)
        return
    }
    ck.That(IsDataDescriptor(&d3) && d3.attrs == shape.AttrConfigurable)
    ck.That(DefineOwnProperty(env, proto, kg, &AccessorDescriptor(word.BoxInt32(1), word.Undefined, shape.AttrConfigurable)) == word.True)
    ck.That(GetOf(env, proto, kg) == ObjWord(proto))
}

/// The kind of the pending placeholder error, or Internal when something else is pending.
PendingKind(env: mut Env): ErrorKind {
    return PlaceholderKind(env.s.agent_cx.pending) else {
        ErrorKind.Internal
    }
}

test "L1-64 accessor properties through the call seam: inherited getters and setters, conversions (PR2)" (sys: &System) {
    Assert(try WithEnv(sys, AccessorBody))
}

/// [[GetPrototypeOf]], [[SetPrototypeOf]] (a cycle, a non-extensible object, the same prototype), [[IsExtensible]] and
/// [[PreventExtensions]].
ProtoBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    o := NewObj(env) else {
        ck.That(false)
        return
    }
    p := NewObj(env) else {
        ck.That(false)
        return
    }
    kx := Key(env, "x") else {
        ck.That(false)
        return
    }
    op := env.realm.GetIntrinsic(realm.IntrinsicId.ObjectProto)
    // An intrinsic prototype resolves in the shape's realm (S3, S4).
    ck.That(GetPrototypeOf(env, o) == op && GetPrototypeOf(env, word.RefIndex(op)) == word.Null)
    ck.That(SetPrototypeOf(env, o, op) == word.True)
    ck.That(DefData(env, p, kx, word.BoxInt32(7), shape.AttrDefaultData))
    ck.That(SetPrototypeOf(env, o, ObjWord(p)) == word.True && GetPrototypeOf(env, o) == ObjWord(p) && GetOf(env, o, kx) == word.BoxInt32(7))
    // A cycle is refused (OrdinarySetPrototypeOf step 7.b), and so is a change of a non-extensible object (step 4).
    ck.That(SetPrototypeOf(env, p, ObjWord(o)) == word.False && SetPrototypeOf(env, o, ObjWord(o)) == word.False)
    ck.That(SetPrototypeOf(env, o, word.Null) == word.True && GetPrototypeOf(env, o) == word.Null && GetOf(env, o, kx) == word.Undefined)
    // Two objects that take the same prototype from the same shape share their new shape (S11's interned edge).
    q1 := NewObj(env) else {
        ck.That(false)
        return
    }
    q2 := NewObj(env) else {
        ck.That(false)
        return
    }
    ck.That(SetPrototypeOf(env, q1, ObjWord(p)) == word.True && SetPrototypeOf(env, q2, ObjWord(p)) == word.True)
    var h := HeapOf(mut *env.s)
    ck.That(h.ShapeId(q1) == h.ShapeId(q2) && env.ss.GetShape(h.ShapeId(q1)).owner == TestAgent)
    ck.That(ObjectIsExtensible(env, o) && PreventExtensions(env, o) == word.True && !ObjectIsExtensible(env, o))
    ck.That(SetPrototypeOf(env, o, ObjWord(p)) == word.False && SetPrototypeOf(env, o, word.Null) == word.True)
    // A non-extensible object takes no new property: CreateDataProperty and [[Set]] both refuse.
    ck.That(DefData(env, o, kx, word.True, shape.AttrDefaultData) == false && SetOf(env, o, kx, word.True) == word.False)
}

test "L1-64 prototypes and extensibility: [[GetPrototypeOf]], [[SetPrototypeOf]], [[IsExtensible]], [[PreventExtensions]]" (sys: &System) {
    Assert(try WithEnv(sys, ProtoBody))
}

/// Dictionary mode (S18): deleting a property other than the last sends the object there; every method still works,
/// and the key order is the creation order.
DictionaryBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    o := NewObj(env) else {
        ck.That(false)
        return
    }
    var keys: [6]prop.PropertyKey = [prop.PropertyKey.Index(i: 0); 6]
    names := ["p0", "p1", "p2", "p3", "p4", "p5"]
    for i in 0..6 {
        keys[i] = Key(env, names[i]) else {
            ck.That(false)
            return
        }
        ck.That(DefData(env, o, keys[i], word.BoxInt32(Trunc[i32](i)), shape.AttrDefaultData))
    }
    ck.That(DeleteProperty(env, o, keys[1]) == word.True)
    var h := HeapOf(mut *env.s)
    ck.That(prop.DictionaryVersion(&h, env.ss, o).IsSome())
    ck.That(GetOf(env, o, keys[1]) == word.Undefined && GetOf(env, o, keys[4]) == word.BoxInt32(4))
    ck.That(SetOf(env, o, keys[4], word.BoxInt32(40)) == word.True && GetOf(env, o, keys[4]) == word.BoxInt32(40))
    ck.That(DefData(env, o, keys[2], word.BoxInt32(2), 0) && SetOf(env, o, keys[2], word.True) == word.False)
    ck.That(DeleteProperty(env, o, keys[2]) == word.False && DefData(env, o, keys[1], word.Null, shape.AttrDefaultData))
    // Prototype change and extensibility work on a dictionary shape too (DeriveChild keeps the dictionary flag).
    ck.That(SetPrototypeOf(env, o, word.Null) == word.True && GetPrototypeOf(env, o) == word.Null && GetOf(env, o, keys[3]) == word.BoxInt32(3))
    var h2 := HeapOf(mut *env.s)
    ck.That(shape.VerifyShapeS13Hook(env.ss.VerifyCtx(), h2.ShapeId(o)) == cx.CheckPassed)
    ck.That((env.ss.GetShape(h2.ShapeId(o)).flags & shape.ShapeFlagDictionary) != 0)
    var idx := List[u32].New(fx.a)
    var out := List[word.Value].New(fx.a)
    OwnPropertyKeys(env, o, mut idx, mut out) else {
        ck.That(false)
    }
    // p0, p2, p3, p4, p5 in creation order, then p1 re-added last.
    ck.That(idx.Len() == 0 && out.Len() == 6 && out.Items()[0] == KeyWord(keys[0]) && out.Items()[5] == KeyWord(keys[1]))
}

test "L1-64 dictionary mode: every internal method over a property dictionary (S18)" (sys: &System) {
    Assert(try WithEnv(sys, DictionaryBody))
}

/// A descriptor with only the fields `present` (attribute values from `attrs`), its value fields `get` and `set`.
DescOf(present: u8, attrs: u8, get: word.Value, set: word.Value): PropertyDescriptor {
    return PropertyDescriptor(present: present, attrs: attrs, value: word.Undefined, get: get, set: set)
}

/// The named key `key` holds, none for an index.
NamedOf(key: prop.PropertyKey): ?prop.PropKey {
    return match key {
        .Named(k) { some(k) }
        .Index(i: _) { none }
    }
}

/// ValidateAndApplyPropertyDescriptor over non-configurable properties (10.1.6.3 steps 4 and 5): a descriptor with no
/// fields, data to accessor and back, the same or another getter and setter, a writable change; and a define keeps a
/// property's watched mark (VC6), so a value-only define of it stays a store.
ValidateBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    o := NewObj(env) else {
        ck.That(false)
        return
    }
    kd := Key(env, "d") else {
        ck.That(false)
        return
    }
    kw := Key(env, "w") else {
        ck.That(false)
        return
    }
    kg := Key(env, "g") else {
        ck.That(false)
        return
    }
    // d: read-only data; w: writable data; g: an accessor with getter 1 and no setter; none configurable.
    ck.That(DefData(env, o, kd, word.BoxInt32(1), shape.AttrEnumerable) && DefData(env, o, kw, word.BoxInt32(1), shape.AttrWritable))
    ck.That(DefineOwnProperty(env, o, kg, &AccessorDescriptor(word.BoxInt32(1), word.Undefined, 0)) == word.True)
    before := ShapeOf(env, o)
    // 4. A descriptor with no fields succeeds and changes nothing.
    empty := DescOf(0, 0, word.Undefined, word.Undefined)
    ck.That(DefineOwnProperty(env, o, kd, &empty) == word.True && DefineOwnProperty(env, o, kg, &empty) == word.True)
    // 5.c. A non-configurable property keeps its kind; a generic descriptor that changes nothing is accepted.
    ck.That(DefineOwnProperty(env, o, kd, &AccessorDescriptor(word.BoxInt32(1), word.Undefined, shape.AttrEnumerable)) == word.False)
    ck.That(DefineOwnProperty(env, o, kg, &ValueOnly(word.BoxInt32(1))) == word.False)
    ck.That(DefineOwnProperty(env, o, kg, &DescOf(DescEnumerable, 0, word.Undefined, word.Undefined)) == word.True)
    // 5.d. The same getter or setter is accepted; another is refused.
    ck.That(DefineOwnProperty(env, o, kg, &DescOf(DescGet, 0, word.BoxInt32(1), word.Undefined)) == word.True)
    ck.That(DefineOwnProperty(env, o, kg, &DescOf(DescSet, 0, word.Undefined, word.Undefined)) == word.True)
    ck.That(DefineOwnProperty(env, o, kg, &DescOf(DescGet, 0, word.BoxInt32(2), word.Undefined)) == word.False)
    ck.That(DefineOwnProperty(env, o, kg, &DescOf(DescSet, 0, word.Undefined, word.BoxInt32(3))) == word.False)
    ck.That(ShapeOf(env, o) == before && GetOf(env, o, kg) == ObjWord(o) && GetOf(env, o, kd) == word.BoxInt32(1))
    // 5.e.i. A read-only property never becomes writable; a writable one takes a new value, then becomes read-only once.
    wr := DescOf(DescWritable, shape.AttrWritable, word.Undefined, word.Undefined)
    ro := DescOf(DescWritable, 0, word.Undefined, word.Undefined)
    ck.That(DefineOwnProperty(env, o, kd, &wr) == word.False && DefineOwnProperty(env, o, kd, &ro) == word.True)
    ck.That(DefineOwnProperty(env, o, kw, &ValueOnly(word.BoxInt32(2))) == word.True && GetOf(env, o, kw) == word.BoxInt32(2))
    ck.That(DefineOwnProperty(env, o, kw, &ro) == word.True && DefineOwnProperty(env, o, kw, &wr) == word.False)
    ck.That(SetOf(env, o, kw, word.BoxInt32(3)) == word.False && GetOf(env, o, kw) == word.BoxInt32(2))
    // A watched property (VC6) of a fast object keeps its mark through a define: a value-only define stores, with no
    // attribute edge, and the stored attributes still carry the mark.
    ow := NewObj(env) else {
        ck.That(false)
        return
    }
    kv := Key(env, "v") else {
        ck.That(false)
        return
    }
    named := NamedOf(kv) else {
        ck.That(false)
        return
    }
    var h := HeapOf(mut *env.s)
    keys := KeysOf(&h)
    _ = prop.AddProperty[prop.CellKeys](mut h, env.ss, env.agent, &keys, ow, named, word.BoxInt32(1), shape.AttrDefaultData | shape.AttrWatched) else {
        ck.That(false)
    }
    watched := ShapeOf(env, ow)
    ck.That((env.ss.GetShape(watched).flags & shape.ShapeFlagDictionary) == 0)
    ck.That(DefineOwnProperty(env, ow, kv, &ValueOnly(word.BoxInt32(2))) == word.True && ShapeOf(env, ow) == watched && GetOf(env, ow, kv) == word.BoxInt32(2))
    ck.That(StoredAttrs(env, ow, named) == (shape.AttrDefaultData | shape.AttrWatched))
}

/// The attributes object `o` stores for named key `k` (no mask: a descriptor's view drops the watched mark), 0 when
/// it has none.
StoredAttrs(env: mut Env, o: u32, k: prop.PropKey): u8 {
    var h := HeapOf(mut *env.s)
    keys := KeysOf(&h)
    p := prop.GetOwnProperty[prop.CellKeys](&h, env.ss, &keys, o, k) else {
        return 0
    }
    return p.attrs
}

test "L1-64 ValidateAndApplyPropertyDescriptor over non-configurable properties: steps 4, 5.c, 5.d and 5.e" (sys: &System) {
    Assert(try WithEnv(sys, ValidateBody))
}

/// OrdinarySetWithOwnDescriptor's receiver steps (10.1.9.2 step 2): an inherited writable data property lands on the
/// receiver and leaves the holder; a receiver that is the holder stores there; another receiver's own writable
/// property is stored, its accessor or read-only one refuses, a missing one is created; a primitive or non-extensible
/// receiver refuses.
ReceiverBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    proto := NewObj(env) else {
        ck.That(false)
        return
    }
    child := NewPlain(env, realm.EncodeObjectProto(proto)) else {
        ck.That(false)
        return
    }
    other := NewObj(env) else {
        ck.That(false)
        return
    }
    var k: [5]prop.PropertyKey = [prop.PropertyKey.Index(i: 0); 5]
    names := ["x", "y", "z", "w", "n"]
    for i in 0..5 {
        k[i] = Key(env, names[i]) else {
            ck.That(false)
            return
        }
    }
    for i in 0..4 {
        ck.That(DefData(env, proto, k[i], word.BoxInt32(1), shape.AttrDefaultData))
    }
    // 2.d: the walk's start lacks x, so x lands on it with default attributes; the holder keeps its own.
    ck.That(SetOf(env, child, k[0], word.BoxInt32(2)) == word.True && GetOf(env, child, k[0]) == word.BoxInt32(2) && GetOf(env, proto, k[0]) == word.BoxInt32(1))
    d := (GetOwnProperty(env, child, k[0]) else { none }) else {
        ck.That(false)
        return
    }
    ck.That(d.attrs == shape.AttrDefaultData)
    // 2.g-h: the receiver is the holder, found above the start: the holder's property takes the value.
    ck.That(SetProperty(env, child, k[3], word.BoxInt32(9), ObjWord(proto)) == word.True && GetOf(env, proto, k[3]) == word.BoxInt32(9))
    ck.That((GetOwnProperty(env, child, k[3]) else { none }).IsNone())
    // Another receiver: its writable x is stored (2.g-h); its accessor y and read-only z refuse (2.e, 2.f); n, which
    // no object has, is created on it and not on the start (2.d).
    rcv := ObjWord(other)
    ck.That(DefData(env, other, k[0], word.BoxInt32(5), shape.AttrDefaultData) && DefData(env, other, k[2], word.BoxInt32(5), shape.AttrConfigurable))
    ck.That(DefineOwnProperty(env, other, k[1], &AccessorDescriptor(word.BoxInt32(1), word.Undefined, shape.AttrConfigurable)) == word.True)
    ck.That(SetProperty(env, proto, k[0], word.BoxInt32(6), rcv) == word.True && GetOf(env, other, k[0]) == word.BoxInt32(6) && GetOf(env, proto, k[0]) == word.BoxInt32(1))
    ck.That(SetProperty(env, proto, k[1], word.BoxInt32(6), rcv) == word.False && SetProperty(env, proto, k[2], word.BoxInt32(6), rcv) == word.False)
    ck.That(GetOf(env, other, k[2]) == word.BoxInt32(5))
    ck.That(SetProperty(env, child, k[4], word.BoxInt32(7), rcv) == word.True && GetOf(env, other, k[4]) == word.BoxInt32(7) && ObjectHasProperty(env, child, k[4]) == word.False)
    // 2.b: a primitive receiver refuses. A non-extensible receiver takes no new property (CreateDataProperty), the
    // walk's start or another.
    ck.That(SetProperty(env, proto, k[0], word.BoxInt32(6), word.BoxInt32(5)) == word.False)
    ck.That(PreventExtensions(env, other) == word.True && SetProperty(env, proto, k[3], word.BoxInt32(6), rcv) == word.False)
    ck.That(PreventExtensions(env, child) == word.True && SetOf(env, child, k[1], word.BoxInt32(6)) == word.False)
    ck.That((GetOwnProperty(env, other, k[3]) else { none }).IsNone() && GetOf(env, proto, k[3]) == word.BoxInt32(9))
}

test "L1-64 OrdinarySet's receiver: the start, the holder, another object, a primitive (10.1.9.2 step 2)" (sys: &System) {
    Assert(try WithEnv(sys, ReceiverBody))
}

/// The key of symbol cell `sym` (PR1).
SymbolKey(env: mut Env, sym: u32): ?prop.PropertyKey {
    k := KeyOf(env, word.EncodeSymbolUnchecked(sym)) else {
        return none
    }
    return some(k)
}

/// True when `out` holds exactly `want`, in order.
ListIs(out: &List[word.Value], want: []word.Value): bool {
    if out.Len() != want.Len() {
        return false
    }
    for i in 0..want.Len() {
        if out.Items()[i] != want[i] {
            return false
        }
    }
    return true
}

/// [[OwnPropertyKeys]] with Symbol keys (10.1.11.1): indexes ascending, then strings in creation order, then symbols in
/// creation order, however the keys were interleaved; the same in dictionary mode (S18).
SymbolKeysBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    var pinned := halo.PinnedSymbolAllocator.New(fx.a, TestAgent, 3)
    defer pinned.Close()
    s1 := symbol.NewSymbol(mut *env.s, mut pinned, fx.hasher, word.Undefined) else {
        ck.That(false)
        return
    }
    s2 := symbol.NewSymbol(mut *env.s, mut pinned, fx.hasher, word.Undefined) else {
        ck.That(false)
        return
    }
    ks1 := SymbolKey(env, s1) else {
        ck.That(false)
        return
    }
    ks2 := SymbolKey(env, s2) else {
        ck.That(false)
        return
    }
    kb := Key(env, "b") else {
        ck.That(false)
        return
    }
    ka := Key(env, "a") else {
        ck.That(false)
        return
    }
    kc := Key(env, "c") else {
        ck.That(false)
        return
    }
    o := NewObj(env) else {
        ck.That(false)
        return
    }
    for key in [kb, ks1, prop.PropertyKey.Index(i: 7), ka, ks2, prop.PropertyKey.Index(i: 0)] {
        ck.That(DefData(env, o, key, word.True, shape.AttrDefaultData))
    }
    var idx := List[u32].New(fx.a)
    var names := List[word.Value].New(fx.a)
    OwnPropertyKeys(env, o, mut idx, mut names) else {
        ck.That(false)
    }
    sw1 := word.EncodeSymbolUnchecked(s1)
    sw2 := word.EncodeSymbolUnchecked(s2)
    ck.That(idx.Len() == 2 && idx.Items()[0] == 0 && idx.Items()[1] == 7)
    ck.That(ListIs(&names, [KeyWord(kb), KeyWord(ka), sw1, sw2][..]))
    // Dictionary mode (a delete other than the last), then one more string: still strings before symbols.
    ck.That(DeleteProperty(env, o, kb) == word.True && DefData(env, o, kc, word.True, shape.AttrDefaultData))
    ck.That((env.ss.GetShape(ShapeOf(env, o)).flags & shape.ShapeFlagDictionary) != 0)
    var idx2 := List[u32].New(fx.a)
    var names2 := List[word.Value].New(fx.a)
    OwnPropertyKeys(env, o, mut idx2, mut names2) else {
        ck.That(false)
    }
    ck.That(idx2.Len() == 2 && ListIs(&names2, [KeyWord(ka), KeyWord(kc), sw1, sw2][..]))
}

test "L1-64 [[OwnPropertyKeys]]: indexes, then strings, then symbols, each in its order, fast and in dictionary mode" (sys: &System) {
    Assert(try WithEnv(sys, SymbolKeysBody))
}
