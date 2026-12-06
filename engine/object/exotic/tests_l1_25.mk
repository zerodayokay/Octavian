// Why: array, bound function, mapped/unmapped arguments, and String wrapper exotic objects must match their layouts and ECMA-262 invariants.
// What: tests covering exotic instance-type table sizes, Array length/index edge cases, BoundFunctionCreate, unmapped/mapped arguments aliasing and freeze unmapping, and StringWrapper indices.
// How: exercises exotic APIs under WithEnv and verifies exact parameter cell sharing and dictionary promotions.

import cell
import closure
import elements
import oct_heap.trusted
import oct_heap.word
import shape

const NoWords: [0]word.Value = []
const NoAttrs: [0]u8 = []

/// The rows of `cell`'s instance-type table agree with the offsets this module writes, and the parameter
/// map's own row sizes it as `ParameterMapBytes` does (O1).
LayoutsBody(env: mut Env, ck: mut Checks) {
    arr := env.types.Get(cell.InstanceArray)
    ck.That(arr.fixed_internal_words == 1 && arr.FieldKindAt(0) == trusted.FieldKindValue && elements.OffArrayLength == 16)
    b := env.types.Get(cell.InstanceBoundFunction)
    ck.That(b.fixed_internal_words == 3 && b.FieldKindAt(0) == trusted.FieldKindValue && b.FieldKindAt(1) == trusted.FieldKindValue)
    ck.That(b.FieldKindAt(2) == trusted.FieldKindRef32Lo && OffBoundArgs == 32)
    m := env.types.Get(cell.InstanceMappedArguments)
    ck.That(u32(m.fixed_internal_words) == MappedInternalWords && m.FieldKindAt(2) == trusted.FieldKindRef32Lo && OffParameterMap == 32)
    ck.That(u32(env.types.Get(cell.InstanceUnmappedArguments).fixed_internal_words) == UnmappedInternalWords)
    sw := env.types.Get(cell.InstanceStringWrapper)
    ck.That(sw.fixed_internal_words == 1 && sw.FieldKindAt(0) == trusted.FieldKindValue && OffStringData == 16)
    pm := env.types.Get(InstanceInternalParameterMap)
    for n in [u32(0), 1, 2, 3, 9] {
        ck.That(pm.IsValid() && ParameterMapBytes(n) == pm.CellSize(0) +% (pm.VarBytes(n) else { 999 }))
    }
}

test "L1-25: the exotic layouts agree with the instance-type table" (sys: &System) {
    ck := WithEnv(sys, LayoutsBody)
    Assert(ck.failed == 0 && ck.seen > 8)
}

/// EX1: ArrayCreate's bound and length; index sets past the length extend it; a non-writable length refuses an index
/// past it; ArraySetLength shortens, stops at a non-configurable element, and reports when `length` becomes read-only;
/// a length past 2^31 - 1 is an exact Double.
ArrayBody(env: mut Env, ck: mut Checks) {
    sid := Shape(&*env, cell.InstanceArray, 1, 0, NoAttrs[..]) else {
        ck.That(false)
        return
    }
    rec := env.ss.GetShape(sid)
    ck.That((ArrayCreate(mut *env.h, sid, &rec, 0x1_0000_0000) else { 0 }) == 0)
    a := ArrayCreate(mut *env.h, sid, &rec, 3) else {
        ck.That(false)
        return
    }
    ck.That(elements.ArrayLength(&*env.h, a) == 3 && elements.GetElement(&*env.h, a, 0).IsNone())
    // E8, E10: a nonzero length with no elements is all holes, so the kind is holey; an empty array is packed.
    ck.That(elements.IsHoley(env.h.Kind(a)) && !elements.IsHoley(env.h.Kind(ArrayCreate(mut *env.h, sid, &rec, 0) else { a })))
    lp := ArrayLengthProperty(&*env.h, a, true)
    ck.That(lp.value == word.BoxInt32(3) && lp.attrs == shape.AttrWritable && LengthAttrs(false) == 0)
    // [[Set]] past the length extends it; inside it does not.
    ck.That(ArraySetIndex(mut *env.h, a, 5, word.BoxInt32(50), true) else { false })
    ck.That(elements.ArrayLength(&*env.h, a) == 6 && (elements.GetElement(&*env.h, a, 5) else { 0 }) == word.BoxInt32(50))
    ck.That(ArraySetIndex(mut *env.h, a, 1, word.BoxInt32(10), true) else { false })
    ck.That(elements.ArrayLength(&*env.h, a) == 6)
    // 10.4.2.1 step 2.f: a non-writable length refuses an index at or past it, and takes one below it.
    ck.That(!(ArraySetIndex(mut *env.h, a, 6, word.True, false) else { true }) && elements.ArrayLength(&*env.h, a) == 6)
    ck.That(ArraySetIndex(mut *env.h, a, 2, word.True, false) else { false })
    // A non-configurable element at 3, then a truncation to 1 stops past it (18.b) and reports false.
    ck.That(ArrayDefineIndex(mut *env.h, a, 3, elements.Property(value: word.Null, attrs: shape.AttrWritable), true) else { false })
    r := ArraySetLength(mut *env.h, a, 1, none, true, shape.ShapeFlagExtensible) else {
        ck.That(false)
        return
    }
    ck.That(!r.ok && !r.make_read_only && elements.ArrayLength(&*env.h, a) == 4)
    ck.That(elements.GetElement(&*env.h, a, 5).IsNone() && (elements.GetElement(&*env.h, a, 2) else { 0 }) == word.True)
    // Shortening with [[Writable]] false: succeeds to the stop, and asks for the read-only transition (18.b.ii).
    r2 := ArraySetLength(mut *env.h, a, 0, some(false), true, shape.ShapeFlagExtensible) else {
        ck.That(false)
        return
    }
    ck.That(!r2.ok && r2.make_read_only && elements.ArrayLength(&*env.h, a) == 4)
    // A read-only length (step 12 and 13): the same value with no [[Writable]] succeeds, anything else fails.
    ck.That(ReadOnlyLength(env, a, 4, none) && !ReadOnlyLength(env, a, 5, none) && !ReadOnlyLength(env, a, 2, none))
    ck.That(!ReadOnlyLength(env, a, 4, some(true)) && elements.ArrayLength(&*env.h, a) == 4)
    // Lengthening a writable length, then a length past 2^31 - 1 kept as an exact Double (V8).
    big := ArraySetLength(mut *env.h, a, 0x8000_0001, none, true, shape.ShapeFlagExtensible) else {
        ck.That(false)
        return
    }
    ck.That(big.ok && elements.ArrayLength(&*env.h, a) == 0x8000_0001)
    ck.That(ArrayLengthProperty(&*env.h, a, true).value == word.Box(2147483649.0))
    ck.That(ArraySetIndex(mut *env.h, a, 0xFFFF_FFFE, word.Null, true) else { false })
    ck.That(elements.ArrayLength(&*env.h, a) == 0xFFFF_FFFF)
}

/// ArraySetLength on array `a` whose `length` is read-only: its result, false also when it changed the length or asked
/// for a transition.
ReadOnlyLength(env: mut Env, a: u32, len: u32, dw: ?bool): bool {
    before := elements.ArrayLength(&*env.h, a)
    res := ArraySetLength(mut *env.h, a, len, dw, false, shape.ShapeFlagExtensible) else {
        return false
    }
    return res.ok && !res.make_read_only && elements.ArrayLength(&*env.h, a) == before
}

test "L1-25 EX1: array length semantics over the elements kinds" (sys: &System) {
    ck := WithEnv(sys, ArrayBody)
    Assert(ck.failed == 0 && ck.seen > 15)
}

/// EX1's edges: an array made holey by its length stays holey under a store (E8); a store at 2^32 - 1, no array
/// index (PR1), is refused before it stores anything; a length of 2^32 - 1 is an exact Double; lengthening a packed
/// array makes it holey (E5); truncating a holey Double array under sealed flags stops one past its highest element
/// (ArraySetLength step 18.b, S10), and without them clears the tail.
ArrayEdgesBody(env: mut Env, ck: mut Checks) {
    sid := Shape(&*env, cell.InstanceArray, 1, 0, NoAttrs[..]) else {
        ck.That(false)
        return
    }
    rec := env.ss.GetShape(sid)
    h3 := ArrayCreate(mut *env.h, sid, &rec, 3) else {
        ck.That(false)
        return
    }
    ck.That(ArraySetIndex(mut *env.h, h3, 0, word.BoxInt32(1), true) else { false })
    ck.That(env.h.Kind(h3) == elements.KindHoleyInt32 && elements.GetElement(&*env.h, h3, 1).IsNone() && elements.ArrayLength(&*env.h, h3) == 3)
    top := ArrayCreate(mut *env.h, sid, &rec, 0xFFFF_FFFF) else {
        ck.That(false)
        return
    }
    ck.That(elements.ArrayLength(&*env.h, top) == 0xFFFF_FFFF && ArrayLengthProperty(&*env.h, top, true).value == word.Box(4294967295.0))
    set_top := match ArraySetIndex(mut *env.h, top, 0xFFFF_FFFF, word.True, true) {
        ok(_) { false }
        err(_) { true }
    }
    p := elements.Property(value: word.True, attrs: shape.AttrDefaultData)
    define_top := match ArrayDefineIndex(mut *env.h, top, 0xFFFF_FFFF, p, true) {
        ok(_) { false }
        err(_) { true }
    }
    set_h3 := match ArraySetIndex(mut *env.h, h3, 0xFFFF_FFFF, word.True, true) {
        ok(_) { false }
        err(_) { true }
    }
    // Each refused (an error, not a false), and nothing stored.
    ck.That(set_top && define_top && set_h3)
    ck.That(elements.GetElement(&*env.h, h3, 0xFFFF_FFFF).IsNone() && elements.GetElement(&*env.h, top, 0xFFFF_FFFF).IsNone())
    ck.That(elements.ArrayLength(&*env.h, h3) == 3 && elements.ArrayLength(&*env.h, top) == 0xFFFF_FFFF)
    // A packed array lengthened past its elements becomes holey.
    pk := ArrayCreate(mut *env.h, sid, &rec, 0) else {
        ck.That(false)
        return
    }
    for i in [u32(0), 1, 2] {
        ck.That(ArraySetIndex(mut *env.h, pk, i, word.BoxInt32(Trunc[i32](i)), true) else { false })
    }
    ck.That(env.h.Kind(pk) == elements.KindPackedInt32)
    longer := ArraySetLength(mut *env.h, pk, 10, none, true, shape.ShapeFlagExtensible) else {
        ck.That(false)
        return
    }
    ck.That(longer.ok && env.h.Kind(pk) == elements.KindHoleyInt32 && elements.GetElement(&*env.h, pk, 5).IsNone())
    ck.That((elements.GetElement(&*env.h, pk, 2) else { 0 }) == word.BoxInt32(2) && elements.ArrayLength(&*env.h, pk) == 10)
    // A holey Double array: 1 at 0, 2.5 at 2, 3.5 at 4.
    hd := ArrayCreate(mut *env.h, sid, &rec, 0) else {
        ck.That(false)
        return
    }
    ck.That(ArraySetIndex(mut *env.h, hd, 0, word.BoxInt32(1), true) else { false })
    ck.That(ArraySetIndex(mut *env.h, hd, 2, word.Box(2.5), true) else { false })
    ck.That(ArraySetIndex(mut *env.h, hd, 4, word.Box(3.5), true) else { false })
    ck.That(env.h.Kind(hd) == elements.KindHoleyDouble)
    sealed := ArraySetLength(mut *env.h, hd, 1, none, true, shape.ShapeFlagSealed) else {
        ck.That(false)
        return
    }
    ck.That(!sealed.ok && !sealed.make_read_only && elements.ArrayLength(&*env.h, hd) == 5)
    ck.That((elements.GetElement(&*env.h, hd, 4) else { 0 }) == word.Box(3.5) && (elements.GetElement(&*env.h, hd, 2) else { 0 }) == word.Box(2.5))
    open := ArraySetLength(mut *env.h, hd, 1, none, true, shape.ShapeFlagExtensible) else {
        ck.That(false)
        return
    }
    ck.That(open.ok && elements.ArrayLength(&*env.h, hd) == 1 && elements.GetElement(&*env.h, hd, 2).IsNone())
    ck.That(elements.GetElement(&*env.h, hd, 4).IsNone() && (elements.GetElement(&*env.h, hd, 0) else { 0 }) == word.Box(1.0))
}

test "L1-25 EX1: holey kinds, the 2^32 - 1 bounds, and truncation of a sealed holey array" (sys: &System) {
    ck := WithEnv(sys, ArrayEdgesBody)
    Assert(ck.failed == 0 && ck.seen > 15)
}

/// EX2: a bound function's target, `this` and arguments read back; no arguments is an empty view; a non-object target
/// or a wrong instance type is refused.
BoundBody(env: mut Env, ck: mut Checks) {
    tsid := Shape(&*env, cell.InstanceFunction, 3, 0, NoAttrs[..]) else {
        ck.That(false)
        return
    }
    trec := env.ss.GetShape(tsid)
    target := closure.NewFunction(mut *env.h, tsid, &trec, 77, word.Undefined, NoWords[..]) else {
        ck.That(false)
        return
    }
    tw := word.EncodeObjectUnchecked(target)
    sid := Shape(&*env, cell.InstanceBoundFunction, 3, 2, [u8(0), shape.AttrConfigurable][..]) else {
        ck.That(false)
        return
    }
    rec := env.ss.GetShape(sid)
    f := BoundFunctionCreate(mut *env.h, sid, &rec, tw, word.Null, [word.BoxInt32(1), word.Box(2.5), tw][..]) else {
        ck.That(false)
        return
    }
    ck.That(BoundTarget(&*env.h, f) == tw && BoundThis(&*env.h, f) == word.Null)
    sv := BoundArguments(&*env.h, f)
    ck.That(sv.len == 3 && (elements.ReadSlot(&*env.h, &sv, 1) else { 0 }) == word.Box(2.5) && (elements.ReadSlot(&*env.h, &sv, 2) else { 0 }) == tw)
    g := BoundFunctionCreate(mut *env.h, sid, &rec, word.EncodeObjectUnchecked(f), word.Undefined, NoWords[..]) else {
        ck.That(false)
        return
    }
    ck.That(BoundArguments(&*env.h, g).len == 0 && BoundTarget(&*env.h, g) == word.EncodeObjectUnchecked(f))
    ck.That((BoundFunctionCreate(mut *env.h, sid, &rec, word.BoxInt32(1), word.Null, NoWords[..]) else { 0 }) == 0)
    ck.That((BoundFunctionCreate(mut *env.h, tsid, &trec, tw, word.Null, NoWords[..]) else { 0 }) == 0)
    // V7: a special 4 to 7 is no JavaScript `this`.
    ck.That((BoundFunctionCreate(mut *env.h, sid, &rec, tw, word.Hole, NoWords[..]) else { 0 }) == 0)
}

test "L1-25 EX2: bound function layout" (sys: &System) {
    ck := WithEnv(sys, BoundBody)
    Assert(ck.failed == 0 && ck.seen >= 5)
}

/// The shape of an arguments object of type `t`: `length`, `callee` and @@iterator, non-enumerable (ECMA-262 10.4.4.6,
/// 10.4.4.7).
ArgsShape(env: &Env, t: u16, words: u32): ?u32 {
    na := shape.AttrWritable | shape.AttrConfigurable
    return Shape(env, t, words, 3, [na, na, na][..])
}

/// EX4 unmapped: an ordinary object with an Any store; its properties fill the shape's slots.
UnmappedBody(env: mut Env, ck: mut Checks) {
    sid := ArgsShape(&*env, cell.InstanceUnmappedArguments, UnmappedInternalWords) else {
        ck.That(false)
        return
    }
    rec := env.ss.GetShape(sid)
    args := [word.BoxInt32(1), word.True, word.Null]
    u := CreateUnmappedArguments(mut *env.h, sid, &rec, args[..], [word.BoxInt32(3), word.Undefined, word.Undefined][..]) else {
        ck.That(false)
        return
    }
    ck.That(env.h.Kind(u) == elements.KindPackedAny && (elements.GetElement(&*env.h, u, 2) else { 0 }) == word.Null)
    ck.That(MappedCell(&*env.h, u, 0) == 0)
    size := cell.ObjectCellSize(UnmappedInternalWords, 3)
    ck.That(env.h.LoadValue(u, size, cell.InlineSlotOffset(UnmappedInternalWords, 0)) == word.BoxInt32(3))
    e := CreateUnmappedArguments(mut *env.h, sid, &rec, NoWords[..], NoWords[..]) else {
        ck.That(false)
        return
    }
    ck.That(elements.GetElement(&*env.h, e, 0).IsNone())
    // An internal special never reaches an element (V7), and the shape must be the unmapped type's.
    ck.That((CreateUnmappedArguments(mut *env.h, sid, &rec, [word.Hole][..], NoWords[..]) else { 0 }) == 0)
    // An unmapped object is ordinary (10.4.4.6): its first element gives the empty one an Int32 store, which the
    // exotic store functions never read as an Any store, and they write neither object (O4: a lattice kind keeps a
    // lattice store).
    var stored := true
    elements.SetElement(mut *env.h, e, 0, word.BoxInt32(5)) else {
        stored = false
    }
    ck.That(stored && ArgumentsGetElement(&*env.h, e, 0).IsNone() && ExoticStoreFind(&*env.h, e, 0).IsNone())
    for obj in [e, u] {
        kind := env.h.Kind(obj)
        var define_refused := false
        ArgumentsDefineElement(mut *env.h, obj, 0, elements.Property(value: word.True, attrs: shape.AttrWritable), true) else {
            define_refused = true
        }
        delete_refused := match ArgumentsDeleteElement(mut *env.h, obj, 0, shape.ShapeFlagExtensible) {
            ok(_) { false }
            err(_) { true }
        }
        ck.That(define_refused && delete_refused)
        ck.That(env.h.Kind(obj) == kind && elements.IsLatticeKind(kind))
    }
    ck.That((elements.GetElement(&*env.h, e, 0) else { 0 }) == word.BoxInt32(5) && (elements.GetElement(&*env.h, u, 0) else { 0 }) == word.BoxInt32(1))
}

test "L1-25 EX4: unmapped arguments" (sys: &System) {
    ck := WithEnv(sys, UnmappedBody)
    Assert(ck.failed == 0 && ck.seen > 4)
}

/// EX4 mapped, over `function f(a, a, b)` called with four arguments, so index 0 maps none (the first `a`), index 1
/// the second `a`, index 2 `b`, and index 3 none: reads and writes share the parameter cells both ways; a define that
/// makes an index non-writable or an accessor, and a delete, break its mapping.
MappedBody(env: mut Env, ck: mut Checks) {
    sid := ArgsShape(&*env, cell.InstanceMappedArguments, MappedInternalWords) else {
        ck.That(false)
        return
    }
    rec := env.ss.GetShape(sid)
    a1 := closure.NewCell(mut *env.h, word.BoxInt32(11)) else { 0 }
    b := closure.NewCell(mut *env.h, word.BoxInt32(12)) else { 0 }
    args := [word.BoxInt32(10), word.BoxInt32(11), word.BoxInt32(12), word.BoxInt32(13)]
    m := CreateMappedArguments(mut *env.h, sid, &rec, args[..], [u32(0), a1, b][..], [word.BoxInt32(4), word.Undefined, word.Undefined][..]) else {
        ck.That(false)
        return
    }
    ck.That(a1 != 0 && b != 0 && env.h.Kind(m) == elements.KindMappedArguments)
    ck.That(MappedCell(&*env.h, m, 0) == 0 && MappedCell(&*env.h, m, 1) == a1 && MappedCell(&*env.h, m, 2) == b && MappedCell(&*env.h, m, 3) == 0)
    // The kind byte keeps the object off the lattice paths (O4): elements' own reads see no element.
    ck.That(elements.GetElement(&*env.h, m, 0).IsNone())
    ck.That(Get(&*env, m, 0) == word.BoxInt32(10) && Get(&*env, m, 3) == word.BoxInt32(13))
    // A parameter write is seen through arguments[1], and arguments[2] = v is seen by the parameter.
    ck.That(closure.StoreCell(mut *env.h, a1, word.BoxInt32(21)) && Get(&*env, m, 1) == word.BoxInt32(21))
    ck.That(ArgumentsSetMapped(mut *env.h, m, 2, word.BoxInt32(22)) && closure.LoadCell(&*env.h, b) == word.BoxInt32(22))
    ck.That(!ArgumentsSetMapped(mut *env.h, m, 0, word.True) && !ArgumentsSetMapped(mut *env.h, m, 3, word.True))
    // V7: no special 4 to 7 reaches a parameter's cell through `arguments[i] = v`.
    ck.That(!ArgumentsSetMapped(mut *env.h, m, 2, word.Hole) && closure.LoadCell(&*env.h, b) == word.BoxInt32(22))
    own := ArgumentsGetOwnElement(&*env.h, m, 1, shape.ShapeFlagExtensible) else {
        ck.That(false)
        return
    }
    ck.That(own.value == word.BoxInt32(21) && own.attrs == shape.AttrDefaultData)
    // Step 4.a: [[Writable]] false with no [[Value]] keeps the cell's value, then breaks the mapping (7.b.ii).
    ro := elements.Property(value: word.Undefined, attrs: shape.AttrEnumerable | shape.AttrConfigurable)
    ArgumentsDefineElement(mut *env.h, m, 1, ro, false) else {
        ck.That(false)
    }
    ck.That(MappedCell(&*env.h, m, 1) == 0 && Get(&*env, m, 1) == word.BoxInt32(21))
    ck.That(closure.StoreCell(mut *env.h, a1, word.BoxInt32(31)) && Get(&*env, m, 1) == word.BoxInt32(21))
    ro_own := ArgumentsGetOwnElement(&*env.h, m, 1, shape.ShapeFlagExtensible) else {
        ck.That(false)
        return
    }
    ck.That(ro_own.attrs == (shape.AttrEnumerable | shape.AttrConfigurable))
    // A value define on a mapped index writes the cell and keeps the mapping (7.b.i).
    ArgumentsDefineElement(mut *env.h, m, 2, elements.Property(value: word.False, attrs: shape.AttrDefaultData), true) else {
        ck.That(false)
    }
    ck.That(MappedCell(&*env.h, m, 2) == b && closure.LoadCell(&*env.h, b) == word.False)
    // Delete breaks the mapping (10.4.4.5 step 4); a frozen object's element is not deleted.
    ck.That(!(ArgumentsDeleteElement(mut *env.h, m, 2, shape.ShapeFlagFrozen) else { true }) && MappedCell(&*env.h, m, 2) == b)
    ck.That((ArgumentsDeleteElement(mut *env.h, m, 2, shape.ShapeFlagExtensible) else { false }) && MappedCell(&*env.h, m, 2) == 0)
    ck.That(ArgumentsGetElement(&*env.h, m, 2).IsNone() && closure.LoadCell(&*env.h, b) == word.False)
    // A new index past the arguments: an element of the store, listed in order with the others.
    ArgumentsDefineElement(mut *env.h, m, 9, elements.Property(value: word.True, attrs: shape.AttrDefaultData), true) else {
        ck.That(false)
    }
    ck.That(Get(&*env, m, 9) == word.True)
    var keys := List[u32].New(env.a)
    ExoticStoreIndexes(&*env.h, m, 0, mut keys) else {
        ck.That(false)
    }
    ck.That(keys.Len() == 4 && keys.Items()[0] == 0 && keys.Items()[1] == 1 && keys.Items()[2] == 3 && keys.Items()[3] == 9)
    // An accessor define breaks the mapping (7.a).
    m2 := CreateMappedArguments(mut *env.h, sid, &rec, args[0..2], [a1][..], NoWords[..]) else {
        ck.That(false)
        return
    }
    acc := elements.Property(value: word.Undefined, attrs: shape.AttrAccessor | shape.AttrConfigurable)
    ArgumentsDefineElement(mut *env.h, m2, 0, acc, true) else {
        ck.That(false)
    }
    ck.That(MappedCell(&*env.h, m2, 0) == 0)
    // More mapped parameters than arguments, or a mapped entry that is no cell, are refused.
    ck.That((CreateMappedArguments(mut *env.h, sid, &rec, args[0..1], [a1, b][..], NoWords[..]) else { 0 }) == 0)
    ck.That((CreateMappedArguments(mut *env.h, sid, &rec, args[0..1], [m][..], NoWords[..]) else { 0 }) == 0)
    // No formals: nothing is mapped, so no map is allocated (word 0), and the elements are the store's.
    m0 := CreateMappedArguments(mut *env.h, sid, &rec, args[..], NoCells[..], NoWords[..]) else {
        ck.That(false)
        return
    }
    ck.That(env.h.LoadU32(m0, cell.ObjectCellSize(MappedInternalWords, 3), OffParameterMap) == 0 && MappedCell(&*env.h, m0, 0) == 0)
    ck.That(Get(&*env, m0, 3) == word.BoxInt32(13) && !ArgumentsSetMapped(mut *env.h, m0, 0, word.True))
}

const NoCells: [0]u32 = []

/// A freeze unmaps first (`ArgumentsUnmapAll`): each mapped element takes its cell's value and keeps its attributes,
/// the parameters stop aliasing the elements, and a second call does nothing.
UnmapAllBody(env: mut Env, ck: mut Checks) {
    sid := ArgsShape(&*env, cell.InstanceMappedArguments, MappedInternalWords) else {
        ck.That(false)
        return
    }
    rec := env.ss.GetShape(sid)
    a := closure.NewCell(mut *env.h, word.BoxInt32(1)) else { 0 }
    b := closure.NewCell(mut *env.h, word.BoxInt32(2)) else { 0 }
    m := CreateMappedArguments(mut *env.h, sid, &rec, [word.BoxInt32(1), word.BoxInt32(2)][..], [a, b][..], NoWords[..]) else {
        ck.That(false)
        return
    }
    // Index 1 made non-enumerable: still mapped (still writable), its element now in a Dictionary store.
    wc := shape.AttrWritable | shape.AttrConfigurable
    ArgumentsDefineElement(mut *env.h, m, 1, elements.Property(value: word.Undefined, attrs: wc), false) else {
        ck.That(false)
    }
    ck.That(a != 0 && b != 0 && MappedCell(&*env.h, m, 0) == a && MappedCell(&*env.h, m, 1) == b)
    ck.That(closure.StoreCell(mut *env.h, a, word.BoxInt32(21)) && closure.StoreCell(mut *env.h, b, word.BoxInt32(22)))
    ArgumentsUnmapAll(mut *env.h, m) else {
        ck.That(false)
    }
    ck.That(MappedCell(&*env.h, m, 0) == 0 && MappedCell(&*env.h, m, 1) == 0)
    ck.That(Get(&*env, m, 0) == word.BoxInt32(21) && Get(&*env, m, 1) == word.BoxInt32(22))
    own := ArgumentsGetOwnElement(&*env.h, m, 1, shape.ShapeFlagExtensible) else {
        ck.That(false)
        return
    }
    ck.That(own.attrs == wc)
    ck.That(closure.StoreCell(mut *env.h, a, word.BoxInt32(31)) && Get(&*env, m, 0) == word.BoxInt32(21))
    ck.That(!ArgumentsSetMapped(mut *env.h, m, 0, word.True) && closure.LoadCell(&*env.h, a) == word.BoxInt32(31))
    ArgumentsUnmapAll(mut *env.h, m) else {
        ck.That(false)
    }
    ck.That(Get(&*env, m, 0) == word.BoxInt32(21))
    // The same over an Any store, written in place: the element takes the cell's value, then stops following it.
    c := closure.NewCell(mut *env.h, word.BoxInt32(7)) else { 0 }
    any := CreateMappedArguments(mut *env.h, sid, &rec, [word.BoxInt32(7), word.True][..], [c][..], NoWords[..]) else {
        ck.That(false)
        return
    }
    ck.That(c != 0 && closure.StoreCell(mut *env.h, c, word.BoxInt32(70)) && Get(&*env, any, 0) == word.BoxInt32(70))
    ArgumentsUnmapAll(mut *env.h, any) else {
        ck.That(false)
    }
    ck.That(MappedCell(&*env.h, any, 0) == 0 && closure.StoreCell(mut *env.h, c, word.BoxInt32(71)))
    ck.That(Get(&*env, any, 0) == word.BoxInt32(70) && Get(&*env, any, 1) == word.True)
}

test "L1-25 EX4: a freeze breaks every mapping, keeping each element's value and attributes" (sys: &System) {
    ck := WithEnv(sys, UnmapAllBody)
    Assert(ck.failed == 0 && ck.seen == 11)
}

/// Reads element `index` of arguments object `m`, `word.Hole` for none.
Get(env: &Env, m: u32, index: u32): word.Value {
    return ArgumentsGetElement(&*env.h, m, index) else { word.Hole }
}

test "L1-25 EX4: mapped arguments share the parameter cells (Q-R25's cell run)" (sys: &System) {
    ck := WithEnv(sys, MappedBody)
    Assert(ck.failed == 0 && ck.seen > 15)
}

/// EX5: [[StringData]] and `length`; string indices are own and refuse a define and a delete; other indices live in
/// the Dictionary store and list after the string's, ascending.
StringBody(env: mut Env, ck: mut Checks) {
    sid := Shape(&*env, cell.InstanceStringWrapper, 1, 1, [u8(0)][..]) else {
        ck.That(false)
        return
    }
    rec := env.ss.GetShape(sid)
    s := FakeString(mut *env, 3)
    w := StringCreate(mut *env.h, sid, &rec, s) else {
        ck.That(false)
        return
    }
    ck.That(StringData(&*env.h, w) == s && env.h.Kind(w) == elements.KindStringWrapper)
    ck.That(env.h.LoadValue(w, cell.ObjectCellSize(1, 1), cell.InlineSlotOffset(1, 0)) == word.BoxInt32(3))
    ck.That(IsStringIndex(&*env.h, w, 2) && !IsStringIndex(&*env.h, w, 3) && StringIndexAttrs == shape.AttrEnumerable)
    ck.That(!(StringWrapperDefineElement(mut *env.h, w, 1, elements.Property(value: word.True, attrs: shape.AttrDefaultData)) else { true }))
    ck.That(!(StringWrapperDeleteElement(mut *env.h, w, 0, shape.ShapeFlagExtensible) else { true }))
    for i in [u32(7), 4] {
        ck.That(StringWrapperDefineElement(mut *env.h, w, i, elements.Property(value: word.BoxInt32(Trunc[i32](i)), attrs: shape.AttrDefaultData)) else { false })
    }
    p := StringWrapperOwnElement(&*env.h, w, 7, shape.ShapeFlagFrozen) else {
        ck.That(false)
        return
    }
    ck.That(p.value == word.BoxInt32(7) && p.attrs == shape.AttrEnumerable && StringWrapperOwnElement(&*env.h, w, 5, 0).IsNone())
    var keys := List[u32].New(env.a)
    StringWrapperIndexes(&*env.h, w, mut keys) else {
        ck.That(false)
    }
    ck.That(keys.Len() == 5 && keys.Items()[2] == 2 && keys.Items()[3] == 4 && keys.Items()[4] == 7)
    ck.That((StringWrapperDeleteElement(mut *env.h, w, 4, shape.ShapeFlagExtensible) else { false }) && StringWrapperOwnElement(&*env.h, w, 4, 0).IsNone())
    ck.That((StringCreate(mut *env.h, sid, &rec, word.BoxInt32(1)) else { 0 }) == 0)
}

test "L1-25 EX5: String wrapper indices from [[StringData]] and the extra-index store" (sys: &System) {
    ck := WithEnv(sys, StringBody)
    Assert(ck.failed == 0 && ck.seen > 10)
}
