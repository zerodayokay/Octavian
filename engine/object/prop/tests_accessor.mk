// Why: accessor pairs must remain immutable across redefinition and integrity transitions, pass heap verification, and track exotic-get flags.
// What: tests for ReplacedPair behavior across freeze/dictionary transitions, heap-walk validation of accessor vs data slots, and ShapeFlagExoticGet propagation.
// How: runs accessor and exotic-type transitions on a test heap and verifies cell invariants via heap walks.

import cell
import elements
import oct_heap.cx
import oct_heap.trusted
import oct_heap.walk
import oct_heap.word
import oct_platform.vm
import shape

/// Attributes of an enumerable, configurable accessor property.
const AttrAccessorDefault: u8 = shape.AttrAccessor | shape.AttrEnumerable | shape.AttrConfigurable

/// PR2: an accessor property's slot holds a pair cell; a define that changes a function makes a new pair and leaves the
/// old one as it was, a define of the same functions keeps the pair; freezing and dictionary mode keep the pair.
AccessorBody(h: mut elements.ObjectHeap, ck: mut Checks, ss: &shape.ShapeSpace, env: &Env, sys: &System) {
    _ = sys
    o := NewObj(h, ck, env)
    getter := word.EncodeObjectUnchecked(NewObj(h, ck, env))
    setter := word.EncodeObjectUnchecked(NewObj(h, ck, env))
    pair := NewAccessorPair(h, getter, word.Undefined) else {
        ck.That(false)
        return
    }
    ck.That(word.IsObject(pair) && PairGetter(&*h, pair) == getter && PairSetter(&*h, pair) == word.Undefined)
    ck.That(h.ShapeId(word.RefIndex(pair)) == u32(cell.InstanceInternalAccessorPair))
    Add(h, ck, ss, env, o, 1, 10)
    AddGrowing[TestKeys](h, ss, none, &env.keys, o, Key(env, 5), pair, AttrAccessorDefault) else {
        ck.That(false)
    }
    // The add is an accessor edge (S11), and the slot reads back the pair with the accessor bit.
    ck.That(ss.GetShape(h.ShapeId(o)).transition_kind == shape.EdgeAddAccessor)
    p := GetOwnProperty[TestKeys](&*h, ss, &env.keys, o, Key(env, 5)) else {
        ck.That(false)
        return
    }
    ck.That(p.value == pair && p.attrs == AttrAccessorDefault)

    // Replacing the setter makes a new pair; the old pair a stub may hold is unchanged.
    pair2 := ReplacedPair(h, pair, none, some(setter)) else {
        ck.That(false)
        return
    }
    ck.That(pair2 != pair && PairGetter(&*h, pair2) == getter && PairSetter(&*h, pair2) == setter)
    ck.That(PairGetter(&*h, pair) == getter && PairSetter(&*h, pair) == word.Undefined)
    same := ReplacedPair(h, pair2, some(getter), none) else {
        ck.That(false)
        return
    }
    ck.That(same == pair2)
    ck.That(DefineAttributes[TestKeys](h, ss, none, &env.keys, o, Key(env, 5), pair2, AttrAccessorDefault) else { false })
    ck.That(Val(&*h, ss, env, o, 5) == pair2)

    // Freezing keeps the accessor and its pair; it only clears configurable (S10).
    SetIntegrity(h, ss, none, o, shape.EdgeFreeze) else {
        ck.That(false)
    }
    f := GetOwnProperty[TestKeys](&*h, ss, &env.keys, o, Key(env, 5)) else {
        ck.That(false)
        return
    }
    ck.That(f.value == pair2 && (f.attrs & shape.AttrAccessor) != 0 && (f.attrs & shape.AttrConfigurable) == 0)

    // Dictionary mode carries the pair and the accessor bit over (S18).
    d := NewObj(h, ck, env)
    AddGrowing[TestKeys](h, ss, none, &env.keys, d, Key(env, 7), pair, AttrAccessorDefault) else {
        ck.That(false)
    }
    Add(h, ck, ss, env, d, 8, 3)
    ToDictionaryMode[TestKeys](h, ss, none, &env.keys, d) else {
        ck.That(false)
    }
    dp := GetOwnProperty[TestKeys](&*h, ss, &env.keys, d, Key(env, 7)) else {
        ck.That(false)
        return
    }
    ck.That(IsDict(&*h, ss, d) && dp.value == pair && dp.attrs == AttrAccessorDefault && PairGetter(&*h, dp.value) == getter)
}

test "L1-19 PR2 accessor pairs are replaced, never written, and survive freeze and dictionary mode" (sys: &System) {
    var ck := NoChecks
    WithObjects(sys, SecretA, AccessorBody, mut ck)
    Assert(ck.failed == 0 && ck.seen > 0)
}

/// Runs heap verification over the body's heap through the populated instance-type table.
WalkHeap(sys: &System, h: &elements.ObjectHeap, ss: &shape.ShapeSpace): vm.Error!walk.Report {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    try cell.PopulateInstanceTypeTable(mut types)
    // Allocates directly in old space (`elements.ObjectHeap.Alloc`), so no nursery block is open.
    v := walk.HeapView(c: h.Cage(), bt: h.Blocks(), shapes: ss.Table(), types: &types, open_top: 0, open_block: 0)
    hooks := cx.NoVerifyHooks
    return try walk.Walk(&a, &v, &hooks)
}

/// PR2 and V7 (R2): an accessor property's inline slot holds its pair, an Object-tagged word naming a non-object, and
/// HV1 accepts it there because the object's shape marks the slot an accessor; the same word in a data slot fails.
/// Ties `oct_heap.walk`'s copy of the pair layout and of S13's accessor bit to this layer's.
AccessorWalkBody(h: mut elements.ObjectHeap, ck: mut Checks, ss: &shape.ShapeSpace, env: &Env, sys: &System) {
    o := NewObj(h, ck, env)
    getter := word.EncodeObjectUnchecked(NewObj(h, ck, env))
    pair := NewAccessorPair(h, getter, word.Undefined) else {
        ck.That(false)
        return
    }
    AddGrowing[TestKeys](h, ss, none, &env.keys, o, Key(env, 5), pair, AttrAccessorDefault) else {
        ck.That(false)
    }
    Add(h, ck, ss, env, o, 6, 1)
    size := cell.ObjectCellSize(0, 2)
    ck.That(h.LoadValue(o, size, cell.InlineSlotOffset(0, 0)) == pair)
    clean := WalkHeap(sys, &*h, ss) else {
        ck.That(false)
        return
    }
    ck.That(clean.Ok() && clean.cells == 3)
    ck.That(h.StoreValue(o, size, cell.InlineSlotOffset(0, 1), pair))
    planted := WalkHeap(sys, &*h, ss) else {
        ck.That(false)
        return
    }
    ck.That(planted.fault == walk.Fault.NonObjectRef && planted.at == o && planted.failures == 1)
}

test "L1-19 PR2 and V7: HV1 accepts an accessor's pair in its inline slot and rejects it in a data slot" (sys: &System) {
    var ck := NoChecks
    WithObjects(sys, SecretA, AccessorWalkBody, mut ck)
    Assert(ck.failed == 0 && ck.seen > 0)
}

/// The instance types PR4 names exotic-get (3.1), and a sample of ordinary ones.
const ExoticTypes: [9]u16 = [
    cell.InstanceProxy,
    cell.InstanceMappedArguments,
    cell.InstanceStringWrapper,
    cell.InstanceModuleNamespace,
    cell.InstanceGlobalObject,
    cell.InstanceWindowProxy,
    cell.InstanceInt8Array,
    cell.InstanceFloat64Array,
    cell.InstanceBigUint64Array,
]

const PlainTypes: [5]u16 = [cell.InstanceOrdinary, cell.InstanceArray, cell.InstanceFunction, cell.InstanceBoundFunction, cell.InstanceUnmappedArguments]

/// True when shape `s` has the exotic-get flag.
HasExoticGet(ss: &shape.ShapeSpace, s: u32): bool {
    return (ss.GetShape(s).flags & shape.ShapeFlagExoticGet) != 0
}

/// Checks that instance type `t`'s root shape and the shapes reached from it by an add, an attribute change, a freeze,
/// a prototype change and dictionary mode all have the exotic-get flag exactly when `want`.
FlagKept(ck: mut Checks, ss: &shape.ShapeSpace, t: u16, want: bool) {
    root := ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(t, 1, 2, 0, 0, 0)) else {
        ck.That(false)
        return
    }
    added := ss.AddDataProperty(root, 3, shape.AttrDefaultData) else {
        ck.That(false)
        return
    }
    attrs := ss.Transition(none, added, trusted.ShapeEdge(kind: shape.EdgeChangeAttrs, attrs: shape.AttrWritable, key: 0), false) else {
        ck.That(false)
        return
    }
    frozen := ss.Transition(none, attrs, trusted.ShapeEdge(kind: shape.EdgeFreeze, attrs: 0, key: 0), false) else {
        ck.That(false)
        return
    }
    proto := ss.Transition(none, added, trusted.ShapeEdge(kind: shape.EdgeChangeProto, attrs: 0, key: 2), false) else {
        ck.That(false)
        return
    }
    dict := ss.DictionaryShape(none, added) else {
        ck.That(false)
        return
    }
    for s in [root, added, attrs, frozen, proto, dict] {
        ck.That(HasExoticGet(ss, s) == want)
    }
}

/// PR4: the flag follows the instance type through every edge, and `IsExoticGet` reads it from an object.
ExoticBody(h: mut elements.ObjectHeap, ck: mut Checks, ss: &shape.ShapeSpace, env: &Env, sys: &System) {
    _ = sys
    for t in ExoticTypes {
        ck.That(cell.IsExoticGetType(t))
        FlagKept(ck, ss, t, true)
    }
    for t in PlainTypes {
        FlagKept(ck, ss, t, false)
    }
    plain := NewObj(h, ck, env)
    proxy_root := ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceProxy, 1, 2, 0, 0, 0)) else {
        ck.That(false)
        return
    }
    proxy := h.Alloc(cell.ObjectCellSize(0, 2), proxy_root, 0) else {
        ck.That(false)
        return
    }
    ck.That(IsExoticGet(&*h, ss, proxy) && !IsExoticGet(&*h, ss, plain))
}

test "L1-19 PR4 the exotic-get flag follows each exotic instance type through every edge" (sys: &System) {
    var ck := NoChecks
    WithObjects(sys, SecretA, ExoticBody, mut ck)
    Assert(ck.failed == 0 && ck.seen > 0)
}
