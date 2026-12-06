// Why: runtime operators, conversions, property accesses, and store growths must reload
// operands from Temps after user callbacks or allocations relocate heap objects.
// What: unit tests exercising rooted runtime paths under RewriteRoots.
// How: triggers RewriteRoots from valueOf, toString, and getters inside pushed Ray frames
// and verifies operations read the relocated object rather than stale locals.

import oct_heap.word
import oct_object.elements
import oct_object.prop
import oct_object.shape
import oct_object.string

/// An object whose `valueOf` is a mover returning `ret` and moving `from` to `to` (none when `from` is undefined),
/// and that mover.
struct Valued {
    o: word.Value
    m: word.Value
}

ValueOfObj(env: mut Env, from: word.Value, to: word.Value, ret: word.Value): Valued {
    m := Mover(env, from, to, ret)
    return Valued(o: ObjWith(env, "valueOf", m), m: m)
}

/// `l + r`: l's valueOf moves r (valueOf 10) to r2 (valueOf 20); the sum reads the moved r2.
AddMoves(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    ray := PushRayFrame(env) else {
        ck.That(false)
        return
    }
    r := ValueOfObj(env, word.Undefined, word.Undefined, word.BoxInt32(10))
    r2 := ValueOfObj(env, word.Undefined, word.Undefined, word.BoxInt32(20))
    l := ValueOfObj(env, r.o, r2.o, word.BoxInt32(1))
    top := TopOf(env)
    sum := AddValues(env, l.o, r.o)
    ck.That(Moved(env, l.m) && sum == word.BoxInt32(21) && SameTop(env, top))
    // A String and a Number root both while the Number's digits are made; two Numbers reserve nothing.
    s := Str(env, "a") else {
        ck.That(false)
        return
    }
    ck.That(IsStr(env, AddValues(env, s, word.BoxInt32(7)), "a7") && SameTop(env, top))
    ck.That(AddValues(env, word.BoxInt32(2), word.BoxInt32(3)) == word.BoxInt32(5))
    _ = PopFrame(mut *env.s.agent_cx, &*env.vs, ray)
}

test "L-384: a + b reads its right operand from its temporaries after the left valueOf moves it" (sys: &System) {
    Assert(WithEnv(sys, AddMoves).Must())
}

/// `l < r`: l's valueOf (5) moves r (valueOf 10) to r2 (valueOf 0); the comparison reads 0, so 5 < 0 is false.
LessMoves(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    ray := PushRayFrame(env) else {
        ck.That(false)
        return
    }
    r := ValueOfObj(env, word.Undefined, word.Undefined, word.BoxInt32(10))
    r2 := ValueOfObj(env, word.Undefined, word.Undefined, word.BoxInt32(0))
    l := ValueOfObj(env, r.o, r2.o, word.BoxInt32(5))
    top := TopOf(env)
    ck.That(IsLessThan(env, l.o, r.o, true) == word.False && Moved(env, l.m) && SameTop(env, top))
    // LeftFirst false: r's valueOf runs first and moves l (valueOf 1) to l2 (valueOf 9): 9 < 3 is false.
    l3 := ValueOfObj(env, word.Undefined, word.Undefined, word.BoxInt32(1))
    l4 := ValueOfObj(env, word.Undefined, word.Undefined, word.BoxInt32(9))
    r3 := ValueOfObj(env, l3.o, l4.o, word.BoxInt32(3))
    ck.That(IsLessThan(env, l3.o, r3.o, false) == word.False && Moved(env, r3.m) && SameTop(env, top))
    _ = PopFrame(mut *env.s.agent_cx, &*env.vs, ray)
}

test "L-384: a < b reads its operands from its temporaries after a valueOf moves the other" (sys: &System) {
    Assert(WithEnv(sys, LessMoves).Must())
}

/// `s == o`: o's valueOf ("b") moves the String s ("a") to "b"; the comparison reads the moved String.
LooseMoves(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    ray := PushRayFrame(env) else {
        ck.That(false)
        return
    }
    sa := Str(env, "a") else {
        ck.That(false)
        return
    }
    sb := Str(env, "b") else {
        ck.That(false)
        return
    }
    o := ValueOfObj(env, sa, sb, sb)
    top := TopOf(env)
    ck.That(IsLooselyEqual(env, sa, o.o) == word.True && Moved(env, o.m) && SameTop(env, top))
    _ = PopFrame(mut *env.s.agent_cx, &*env.vs, ray)
}

test "L-384: s == o reads the String from its temporaries after o's valueOf moves it" (sys: &System) {
    Assert(WithEnv(sys, LooseMoves).Must())
}

/// `o instanceof C`: C's `prototype` getter moves o (prototype %Object.prototype%) to o2 (prototype P) and returns P,
/// so the chain walked is the moved o2's: true.
InstanceofMoves(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    // Getters run through the seam (PR2): the real Call, not the fixture's stub.
    env.call = Call
    ray := PushRayFrame(env) else {
        ck.That(false)
        return
    }
    p := ObjWith(env, "p", word.True)
    o2i := NewPlain(env, p) else {
        ck.That(false)
        return
    }
    o := ObjWith(env, "o", word.True)
    m := Mover(env, o, word.EncodeObjectUnchecked(o2i), p)
    c := Builtin(env, 0, false)
    d := PropertyDescriptor(present: DescGet | DescEnumerable | DescConfigurable, attrs: shape.AttrConfigurable, value: word.Undefined, get: m, set: word.Undefined)
    ck.That(DefineOwnProperty(env, word.RefIndex(c), NamedKey(env, env.names.prototype), &d) == word.True)
    top := TopOf(env)
    ck.That(InstanceofOperator(env, o, c) == word.True && Moved(env, m) && SameTop(env, top))
    _ = PopFrame(mut *env.s.agent_cx, &*env.vs, ray)
}

test "L-384: instanceof reads its object from its temporaries after a prototype getter moves it" (sys: &System) {
    Assert(WithEnv(sys, InstanceofMoves).Must())
}

/// OrdinaryToPrimitive of o whose `valueOf` is an accessor: its getter moves o to o2 and answers undefined (not
/// callable), so the loop's Get of `toString` must read o2 (toString 2), not o (toString 1).
OrdinaryMoves(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    // Getters run through the seam (PR2): the real Call, not the fixture's stub.
    env.call = Call
    ray := PushRayFrame(env) else {
        ck.That(false)
        return
    }
    o2 := ObjWith(env, "toString", Mover(env, word.Undefined, word.Undefined, word.BoxInt32(2)))
    o := ObjWith(env, "toString", Mover(env, word.Undefined, word.Undefined, word.BoxInt32(1)))
    g := Mover(env, o, o2, word.Undefined)
    d := PropertyDescriptor(present: DescGet | DescEnumerable | DescConfigurable, attrs: shape.AttrConfigurable, value: word.Undefined, get: g, set: word.Undefined)
    ck.That(DefineOwnProperty(env, word.RefIndex(o), NamedKey(env, env.names.value_of), &d) == word.True)
    top := TopOf(env)
    ck.That(OrdinaryToPrimitive(env, o, true) == word.BoxInt32(2) && Moved(env, g) && SameTop(env, top))
    _ = PopFrame(mut *env.s.agent_cx, &*env.vs, ray)
}

test "L-384: OrdinaryToPrimitive reads its object from its temporary after a getter moves it" (sys: &System) {
    Assert(WithEnv(sys, OrdinaryMoves).Must())
}

/// `base[key] = v` with an Object key: the key's toString moves base to base2 and returns "k", so the store lands on
/// base2; the get `base[key]` likewise reads the moved object.
KeyedMoves(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    env.call = Call
    ray := PushRayFrame(env) else {
        ck.That(false)
        return
    }
    base := ObjWith(env, "b", word.BoxInt32(1))
    base2 := ObjWith(env, "b", word.BoxInt32(2))
    k := Str(env, "k") else {
        ck.That(false)
        return
    }
    m := Mover(env, base, base2, k)
    key := ObjWith(env, "toString", m)
    top := TopOf(env)
    ck.That(GenericSetKeyed(env, base, key, word.BoxInt32(7), true) == word.BoxInt32(7) && Moved(env, m) && SameTop(env, top))
    ck.That(Prop(env, base2, "k") == word.BoxInt32(7) && Prop(env, base, "k") == word.Undefined)
    // The get: the mover is armed again, moving base2 to base, whose `b` is 1.
    _ = SetProp(env, m, "from", base2)
    _ = SetProp(env, m, "to", base)
    _ = SetProp(env, m, "ret", Str(env, "b") else { word.Undefined })
    ck.That(GenericGetKeyed(env, base2, key) == word.BoxInt32(1) && SameTop(env, top))
    _ = PopFrame(mut *env.s.agent_cx, &*env.vs, ray)
}

test "L-384: a keyed set and get read their base from temporaries after the key's toString moves it" (sys: &System) {
    Assert(WithEnv(sys, KeyedMoves).Must())
}

/// An object with properties a to d, filling its 4 inline slots, so a fifth needs an overflow store.
Full(env: mut Env, v: word.Value): word.Value {
    o := ObjWith(env, "a", v)
    _ = SetProp(env, o, "b", v)
    _ = SetProp(env, o, "c", v)
    _ = SetProp(env, o, "d", v)
    return o
}

/// A named define that grows the slot store (`AddOwn`'s slow path): the object and the value are read back
/// from their temporaries after the store is made, so a move between the steps lands the property on the moved object
/// with the moved value; and the whole path through GenericDefineNamed adds and reads a fifth and sixth property.
GrowMoves(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    ray := PushRayFrame(env) else {
        ck.That(false)
        return
    }
    o := Full(env, word.BoxInt32(1))
    o2 := Full(env, word.BoxInt32(2))
    v := ObjWith(env, "x", word.BoxInt32(1))
    v2 := ObjWith(env, "x", word.BoxInt32(2))
    e := Key(env, "e") else {
        ck.That(false)
        return
    }
    named := match e {
        .Named(k) { k }
        .Index(i: _) {
            ck.That(false)
            return
        }
    }
    h := HeapOf(mut *env.s)
    cap := prop.OverflowGrowth(&h, word.RefIndex(o2), 1) else {
        ck.That(false)
        return
    }
    top := TopOf(env)
    t := ReserveTopWith(env, [o, v][..]) else {
        ck.That(false)
        return
    }
    ck.That(RewriteRoots(env, o, o2) >= 1 && RewriteRoots(env, v, v2) >= 1)
    ck.That(AddGrown(env, &t, named, shape.AttrDefaultData, cap) == word.True)
    Release(env, t)
    ck.That(SameTop(env, top) && Prop(env, o2, "e") == v2 && Prop(env, o, "e") == word.Undefined)
    // End to end: the fifth and sixth properties of a full object take AddOwn's growth and read back.
    ck.That(SetProp(env, o, "e", v) == v && SetProp(env, o, "f", v2) == v2 && SameTop(env, top))
    ck.That(Prop(env, o, "e") == v && Prop(env, o, "f") == v2 && Prop(env, o, "a") == word.BoxInt32(1))
    _ = PopFrame(mut *env.s.agent_cx, &*env.vs, ray)
}

test "L-384: a named define that grows the slot store reads its object and value back after the store is made" (sys: &System) {
    Assert(WithEnv(sys, GrowMoves).Must())
}

/// A keyed store that grows the element store (`GrowElement`'s steps): the object and the value are read
/// back from their temporaries after the new store is made, so a move between the steps stores into the moved object
/// the moved value; and stores through GenericSetKeyed past each capacity read back.
ElementGrowMoves(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    ray := PushRayFrame(env) else {
        ck.That(false)
        return
    }
    o := ObjWith(env, "o", word.BoxInt32(1))
    o2 := ObjWith(env, "o", word.BoxInt32(2))
    v := ObjWith(env, "x", word.BoxInt32(1))
    v2 := ObjWith(env, "x", word.BoxInt32(2))
    // An object with no elements store: index 0 asks for one, with nothing changed.
    var h := HeapOf(mut *env.s)
    asked := elements.SetElementInPlace(mut h, word.RefIndex(o2), 0, v2) else {
        ck.That(false)
        return
    }
    g := asked else {
        ck.That(false)
        return
    }
    top := TopOf(env)
    t := ReserveTopWith(env, [o, v][..]) else {
        ck.That(false)
        return
    }
    ck.That(RewriteRoots(env, o, o2) >= 1 && RewriteRoots(env, v, v2) >= 1)
    ck.That(GrownElement(env, &t, false, 0, &g) == word.True)
    Release(env, t)
    ck.That(SameTop(env, top) && GenericGetKeyed(env, o2, word.BoxInt32(0)) == v2)
    ck.That(GenericGetKeyed(env, o, word.BoxInt32(0)) == word.Undefined)
    // End to end: 40 stores grow the store several times; each element reads back.
    for i in 0..40 {
        _ = GenericSetKeyed(env, o, word.BoxInt32(Cast[i32](i)), word.BoxInt32(Cast[i32](i) * 3), true)
    }
    ck.That(SameTop(env, top) && GenericGetKeyed(env, o, word.BoxInt32(39)) == word.BoxInt32(117))
    ck.That(GenericGetKeyed(env, o, word.BoxInt32(0)) == word.BoxInt32(0) && GenericGetKeyed(env, o, word.BoxInt32(17)) == word.BoxInt32(51))
    _ = PopFrame(mut *env.s.agent_cx, &*env.vs, ray)
}

test "L-384: a keyed store that grows the element store reads its object and value back after the store is made" (sys: &System) {
    Assert(WithEnv(sys, ElementGrowMoves).Must())
}
