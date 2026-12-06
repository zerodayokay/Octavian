// Why: sparse/dictionary elements, Array length truncation, String wrapper exotic indices,
// and mapped arguments objects must match ECMA-262 internal-method semantics.
// What: unit tests for objects.mk, access.mk, define.mk, and arguments.mk exotic paths.
// How: exercises prototype-chain holes, non-writable array length, read-only dictionary
// shapes, String indexing order, and mapped parameter cell updates.

import oct_heap.cx
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.exotic
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.string

/// The index key `i`.
Idx(i: u32): prop.PropertyKey {
    return prop.PropertyKey.Index(i: i)
}

/// Elements of an ordinary object: holes read through the prototype, non-default attributes, delete, and a frozen
/// object's refusals (S10).
ElementsBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    proto := NewObj(env) else {
        ck.That(false)
        return
    }
    o := NewPlain(env, realm.EncodeObjectProto(proto)) else {
        ck.That(false)
        return
    }
    ck.That(SetOf(env, proto, Idx(3), word.BoxInt32(33)) == word.True)
    for i in [u32(0), 1, 5] {
        ck.That(SetOf(env, o, Idx(i), word.BoxInt32(Trunc[i32](i))) == word.True)
    }
    // A hole reads the prototype's element (E8: the chain is walked when no protector covers it).
    ck.That(GetOf(env, o, Idx(5)) == word.BoxInt32(5) && GetOf(env, o, Idx(3)) == word.BoxInt32(33) && GetOf(env, o, Idx(4)) == word.Undefined)
    ck.That(ObjectHasProperty(env, o, Idx(3)) == word.True && ObjectHasProperty(env, o, Idx(2)) == word.False)
    // A non-default element is a Dictionary entry (E9) whose attributes hold: read-only refuses a set.
    ck.That(DefData(env, o, Idx(1), word.BoxInt32(11), shape.AttrEnumerable))
    ck.That(SetOf(env, o, Idx(1), word.True) == word.False && GetOf(env, o, Idx(1)) == word.BoxInt32(11))
    ck.That(DeleteProperty(env, o, Idx(1)) == word.False && DeleteProperty(env, o, Idx(0)) == word.True && ObjectHasProperty(env, o, Idx(0)) == word.False)
    var idx := List[u32].New(fx.a)
    var names := List[word.Value].New(fx.a)
    OwnPropertyKeys(env, o, mut idx, mut names) else {
        ck.That(false)
    }
    ck.That(idx.Len() == 2 && idx.Items()[0] == 1 && idx.Items()[1] == 5 && names.Len() == 0)
    // Frozen (one integrity edge, S10): elements refuse a set, a define and a delete.
    var h := HeapOf(mut *env.s)
    prop.SetIntegrity(mut h, env.ss, env.agent, o, shape.EdgeFreeze) else {
        ck.That(false)
    }
    ck.That(SetOf(env, o, Idx(5), word.True) == word.False && DeleteProperty(env, o, Idx(5)) == word.False)
    ck.That(DefData(env, o, Idx(9), word.True, shape.AttrDefaultData) == false && GetOf(env, o, Idx(5)) == word.BoxInt32(5))
}

test "L1-64 elements: holes through the prototype, Dictionary entries, deletes and a frozen object (E4 to E9, S10)" (sys: &System) {
    Assert(try WithEnv(sys, ElementsBody))
}

/// A new array of length `len` whose prototype is %Object.prototype% (ArrayCreate's object side).
NewArray(env: mut Env, len: u64): string.HeapError!u32 {
    sid := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceArray, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 0, 1, 0, 0))
    rec := env.ss.GetShape(sid)
    var h := HeapOf(mut *env.s)
    return try exotic.ArrayCreate(mut h, sid, &rec, len)
}

/// Arrays (EX1, E10): `length` follows the elements, truncation, an invalid length is a RangeError, a read-only length
/// is a shape flag that refuses growth, and `length` is the first String key.
ArrayBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    arr := NewArray(env, 0) else {
        ck.That(false)
        return
    }
    kl := Key(env, "length") else {
        ck.That(false)
        return
    }
    ck.That(SetOf(env, arr, Idx(0), word.True) == word.True && SetOf(env, arr, Idx(5), word.False) == word.True)
    ck.That(GetOf(env, arr, kl) == word.BoxInt32(6) && ObjectHasProperty(env, arr, Idx(3)) == word.False)
    // Setting `length` smaller deletes from the end (ArraySetLength steps 16 to 18).
    ck.That(SetOf(env, arr, kl, word.BoxInt32(3)) == word.True && GetOf(env, arr, kl) == word.BoxInt32(3) && GetOf(env, arr, Idx(5)) == word.Undefined)
    // A length that is no uint32 throws a RangeError (step 5).
    ck.That(DefineOwnProperty(env, arr, kl, &ValueOnly(word.Box(1.5))) == word.Exc && IsErrorOf(env, realm.IntrinsicId.RangeErrorProto))
    // { [[Value]]: 2, [[Writable]]: false }: truncation, then the read-only length's shape edge (E10).
    var ro := ValueOnly(word.BoxInt32(2))
    ro.present = ro.present | DescWritable
    ck.That(DefineOwnProperty(env, arr, kl, &ro) == word.True && GetOf(env, arr, kl) == word.BoxInt32(2))
    var h := HeapOf(mut *env.s)
    ck.That(!shape.LengthWritable(env.ss.GetShape(h.ShapeId(arr)).flags))
    // Past a read-only length nothing is added, and the length takes no new value (10.4.2.1 step 2.h; ArraySetLength
    // steps 12 and 13); the same length again is accepted, writable again is not.
    ck.That(SetOf(env, arr, Idx(7), word.True) == word.False && SetOf(env, arr, kl, word.BoxInt32(5)) == word.False)
    ck.That(DefineOwnProperty(env, arr, kl, &ValueOnly(word.Box(2.0))) == word.True)
    var w := ValueOnly(word.BoxInt32(2))
    w.present = DescWritable
    w.attrs = shape.AttrWritable
    ck.That(DefineOwnProperty(env, arr, kl, &w) == word.False && DeleteProperty(env, arr, kl) == word.False)
    var idx := List[u32].New(fx.a)
    var names := List[word.Value].New(fx.a)
    OwnPropertyKeys(env, arr, mut idx, mut names) else {
        ck.That(false)
    }
    ck.That(idx.Len() == 1 && idx.Items()[0] == 0 && names.Len() == 1 && names.Items()[0] == KeyWord(kl))
    // A non-configurable element stops a truncation (step 18.b): the length ends one past it, and the define fails.
    b := NewArray(env, 0) else {
        ck.That(false)
        return
    }
    ck.That(SetOf(env, b, Idx(0), word.True) == word.True && DefData(env, b, Idx(1), word.True, shape.AttrWritable))
    ck.That(SetOf(env, b, Idx(2), word.True) == word.True && SetOf(env, b, kl, word.BoxInt32(0)) == word.False && GetOf(env, b, kl) == word.BoxInt32(2))
    ck.That(shape.LengthWritable(env.ss.GetShape(ShapeOf(env, b)).flags))
    // Step 18.b.ii: with [[Writable]] false, the stopped truncation still leaves the length read-only, one past the
    // element that stopped it.
    c := NewArray(env, 0) else {
        ck.That(false)
        return
    }
    ck.That(SetOf(env, c, Idx(0), word.True) == word.True && DefData(env, c, Idx(1), word.True, shape.AttrWritable) && SetOf(env, c, Idx(2), word.True) == word.True)
    var zero_ro := ValueOnly(word.BoxInt32(0))
    zero_ro.present = zero_ro.present | DescWritable
    ck.That(DefineOwnProperty(env, c, kl, &zero_ro) == word.False && GetOf(env, c, kl) == word.BoxInt32(2) && GetOf(env, c, Idx(1)) == word.True)
    ck.That(ObjectHasProperty(env, c, Idx(2)) == word.False && !shape.LengthWritable(env.ss.GetShape(ShapeOf(env, c)).flags))
    // Step 12: a longer length keeps the elements and adds holes. Step 16's validation comes before any delete: an
    // enumerable length is refused and the array keeps its elements.
    g := NewArray(env, 0) else {
        ck.That(false)
        return
    }
    ck.That(SetOf(env, g, Idx(0), word.True) == word.True && SetOf(env, g, kl, word.BoxInt32(10)) == word.True)
    ck.That(GetOf(env, g, kl) == word.BoxInt32(10) && GetOf(env, g, Idx(0)) == word.True && ObjectHasProperty(env, g, Idx(5)) == word.False)
    var enum_len := ValueOnly(word.BoxInt32(0))
    enum_len.present = enum_len.present | DescEnumerable
    enum_len.attrs = shape.AttrEnumerable
    ck.That(DefineOwnProperty(env, g, kl, &enum_len) == word.False && GetOf(env, g, kl) == word.BoxInt32(10) && GetOf(env, g, Idx(0)) == word.True)
}

/// A dictionary-mode array (a named property other than the last deleted, S18) makes its length read-only as the
/// shared dictionary shape of its root and flags: two such arrays end on one shape, which passes S13.
DictArrayBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    kl := Key(env, "length") else {
        ck.That(false)
        return
    }
    kp := Key(env, "p") else {
        ck.That(false)
        return
    }
    kq := Key(env, "q") else {
        ck.That(false)
        return
    }
    var ids: [2]u32 = [0, 0]
    for n in 0..2 {
        arr := NewArray(env, 4) else {
            ck.That(false)
            return
        }
        ck.That(DefData(env, arr, kp, word.True, shape.AttrDefaultData) && DefData(env, arr, kq, word.True, shape.AttrDefaultData))
        ck.That(DeleteProperty(env, arr, kp) == word.True)
        var ro := ValueOnly(word.Undefined)
        ro.present = DescWritable
        ck.That(DefineOwnProperty(env, arr, kl, &ro) == word.True && SetOf(env, arr, Idx(9), word.True) == word.False)
        ck.That(GetOf(env, arr, kl) == word.BoxInt32(4) && GetOf(env, arr, kq) == word.True)
        var h := HeapOf(mut *env.s)
        ids[n] = h.ShapeId(arr)
    }
    rec := env.ss.GetShape(ids[0])
    ck.That(ids[0] == ids[1] && (rec.flags & shape.ShapeFlagDictionary) != 0 && !shape.LengthWritable(rec.flags))
    ck.That(shape.VerifyShapeS13Hook(env.ss.VerifyCtx(), ids[0]) == cx.CheckPassed)
}

test "L1-64 arrays in dictionary mode: the read-only length is the shared dictionary shape (E10, S18)" (sys: &System) {
    Assert(try WithEnv(sys, DictArrayBody))
}

test "L1-64 arrays: length over the elements, ArraySetLength, and the read-only length's shape flag (EX1, E10)" (sys: &System) {
    Assert(try WithEnv(sys, ArrayBody))
}

/// True when the pending exception is an Error object whose prototype is the current realm's intrinsic `proto`.
IsErrorOf(env: mut Env, proto: realm.IntrinsicId): bool {
    e := env.s.agent_cx.pending
    if !word.IsObject(e) {
        return false
    }
    return GetPrototypeOf(env, word.RefIndex(e)) == env.realm.GetIntrinsic(proto)
}

/// String wrappers (EX5; 10.4.3): string indexes are read-only own properties made from the code unit, other indexes
/// live in the exotic store, `length` is an own property, and the keys list the string's indexes first.
StringWrapperBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    root := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceStringWrapper, realm.EncodeIntrinsicProto(realm.IntrinsicId.StringProto), 1, 1, 0, 0)) else {
        ck.That(false)
        return
    }
    sid := env.ss.AddDataProperty(root, env.names.length, 0) else {
        ck.That(false)
        return
    }
    rec := env.ss.GetShape(sid)
    s := Str(env, "abc") else {
        ck.That(false)
        return
    }
    var h := HeapOf(mut *env.s)
    w := exotic.StringCreate(mut h, sid, &rec, s) else {
        ck.That(false)
        return
    }
    kl := Key(env, "length") else {
        ck.That(false)
        return
    }
    ck.That(IsStr(env, GetOf(env, w, Idx(1)), "b") && GetOf(env, w, kl) == word.BoxInt32(3))
    // [[HasProperty]] and [[Set]] read only a string index's presence and attributes: no unit String is made.
    t0 := env.s.agent_cx.alloc_top
    ck.That(ObjectHasProperty(env, w, Idx(2)) == word.True && ObjectHasProperty(env, w, Idx(3)) == word.False && SetOf(env, w, Idx(1), word.True) == word.False)
    ck.That(env.s.agent_cx.alloc_top == t0)
    // 10.4.3.2 step 2: a string index accepts only a compatible define, and nothing is stored.
    sa := Str(env, "a") else {
        ck.That(false)
        return
    }
    ck.That(DefineOwnProperty(env, w, Idx(0), &ValueOnly(sa)) == word.True && DefineOwnProperty(env, w, Idx(0), &ValueOnly(word.True)) == word.False)
    ck.That(SetOf(env, w, Idx(0), word.True) == word.False && DeleteProperty(env, w, Idx(0)) == word.False)
    // Other indexes are ordinary elements of the wrapper.
    ck.That(SetOf(env, w, Idx(5), word.Null) == word.True && GetOf(env, w, Idx(5)) == word.Null && DeleteProperty(env, w, Idx(5)) == word.True)
    ck.That(SetOf(env, w, Idx(4), word.Null) == word.True)
    var idx := List[u32].New(fx.a)
    var names := List[word.Value].New(fx.a)
    OwnPropertyKeys(env, w, mut idx, mut names) else {
        ck.That(false)
    }
    ck.That(idx.Len() == 4 && idx.Items()[2] == 2 && idx.Items()[3] == 4 && names.Len() == 1 && names.Items()[0] == KeyWord(kl))
}

test "L1-64 String wrappers: string indexes, the exotic store, and the key order (EX5, 10.4.3)" (sys: &System) {
    Assert(try WithEnv(sys, StringWrapperBody))
}

/// Mapped arguments (EX4; 10.4.4): a mapped index reads and writes its parameter's cell until a define makes it
/// read-only, which breaks the mapping; a delete removes it.
ArgumentsBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    var sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceMappedArguments, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 3, Trunc[u8](exotic.MappedInternalWords), 0, 0)) else {
        ck.That(false)
        return
    }
    na := shape.AttrWritable | shape.AttrConfigurable
    for name in ["length", "callee", "iterator"] {
        k := Atom(env, name) else {
            ck.That(false)
            return
        }
        sid = env.ss.AddDataProperty(sid, k, na) else {
            ck.That(false)
            return
        }
    }
    rec := env.ss.GetShape(sid)
    var h := HeapOf(mut *env.s)
    c := closure.NewCell(mut h, word.BoxInt32(1)) else {
        ck.That(false)
        return
    }
    args := [word.BoxInt32(1), word.BoxInt32(2)]
    cells := [c, u32(0)]
    slots := [word.BoxInt32(2), word.Undefined, word.Undefined]
    o := exotic.CreateMappedArguments(mut h, sid, &rec, args[..], cells[..], slots[..]) else {
        ck.That(false)
        return
    }
    ck.That(GetOf(env, o, Idx(0)) == word.BoxInt32(1) && GetOf(env, o, Idx(1)) == word.BoxInt32(2))
    // A mapped index writes its parameter's cell (10.4.4.4), and a parameter write shows through (10.4.4.3).
    ck.That(SetOf(env, o, Idx(0), word.BoxInt32(9)) == word.True)
    var h2 := HeapOf(mut *env.s)
    ck.That(closure.LoadCell(&h2, c) == word.BoxInt32(9) && closure.StoreCell(mut h2, c, word.BoxInt32(8)))
    ck.That(GetOf(env, o, Idx(0)) == word.BoxInt32(8))
    // A read-only define breaks the mapping, keeping the value (10.4.4.2 step 7.b.ii).
    var ro := ValueOnly(word.BoxInt32(0))
    ro.present = DescWritable
    ck.That(DefineOwnProperty(env, o, Idx(0), &ro) == word.True)
    var h3 := HeapOf(mut *env.s)
    ck.That(closure.StoreCell(mut h3, c, word.BoxInt32(7)) && GetOf(env, o, Idx(0)) == word.BoxInt32(8) && SetOf(env, o, Idx(0), word.True) == word.False)
    ck.That(DeleteProperty(env, o, Idx(1)) == word.True && ObjectHasProperty(env, o, Idx(1)) == word.False)
}

test "L1-64 mapped arguments: parameter cells through [[Get]], [[Set]], [[DefineOwnProperty]], [[Delete]] (EX4)" (sys: &System) {
    Assert(try WithEnv(sys, ArgumentsBody))
}
