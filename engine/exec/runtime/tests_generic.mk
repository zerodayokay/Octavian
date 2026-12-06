// Why: generic property and global operations must handle primitive receivers, key
// coercion, strict read-only rejections, and all global cell states.
// What: unit tests for GenericGet/Set/Define/Delete/HasKeyed and Generic*Global.
// How: exercises named and keyed paths over objects and boxed primitives plus missing,
// writable, and read-only global property cells.

import oct_heap.word
import oct_object.protector
import oct_object.realm
import oct_object.shape
import oct_object.string

/// The generic named and keyed paths: objects, primitive bases through their prototypes, key conversion (PR1), and
/// the TypeErrors of `undefined` bases, read-only stores in strict code and `in` on a primitive.
GenericBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    o := NewObj(env) else {
        ck.That(false)
        return
    }
    ax := Atom(env, "x") else {
        ck.That(false)
        return
    }
    sx := Str(env, "x") else {
        ck.That(false)
        return
    }
    base := word.EncodeObjectUnchecked(o)
    // Named and keyed stores and loads reach the same property; a numeric key is an index, "1.5" a name (PR1).
    ck.That(GenericSetNamed(env, base, ax, word.BoxInt32(1), true) == word.BoxInt32(1) && GenericGetKeyed(env, base, sx) == word.BoxInt32(1))
    ck.That(GenericSetKeyed(env, base, word.BoxInt32(2), word.True, true) == word.True)
    s2 := Str(env, "2") else {
        ck.That(false)
        return
    }
    ck.That(GenericGetKeyed(env, base, s2) == word.True && GenericGetKeyed(env, base, word.Box(2.0)) == word.True)
    ck.That(GenericSetKeyed(env, base, word.Box(1.5), word.Null, false) == word.Null)
    s15 := Str(env, "1.5") else {
        ck.That(false)
        return
    }
    ck.That(GenericGetKeyed(env, base, s15) == word.Null && GenericHasKeyed(env, base, s15) == word.True)
    // `in` walks the chain; on a primitive it is a TypeError.
    op := env.realm.GetIntrinsic(realm.IntrinsicId.ObjectProto)
    ck.That(GenericSetNamed(env, op, ax, word.False, false) == word.False)
    inh := NewObj(env) else {
        ck.That(false)
        return
    }
    ck.That(GenericHasKeyed(env, word.EncodeObjectUnchecked(inh), sx) == word.True)
    ck.That(GenericHasKeyed(env, sx, sx) == word.Exc && IsErrorOf(env, realm.IntrinsicId.TypeErrorProto))
    // A String base: its length and units are its own; anything else comes from %String.prototype%.
    abc := Str(env, "abc") else {
        ck.That(false)
        return
    }
    al := Atom(env, "length") else {
        ck.That(false)
        return
    }
    a1 := Atom(env, "1") else {
        ck.That(false)
        return
    }
    sp := env.realm.GetIntrinsic(realm.IntrinsicId.StringProto)
    ck.That(GenericSetNamed(env, sp, ax, word.BoxInt32(5), true) == word.BoxInt32(5))
    ck.That(GenericGetNamed(env, abc, al) == word.BoxInt32(3) && IsStr(env, GenericGetNamed(env, abc, a1), "b") && GenericGetNamed(env, abc, ax) == word.BoxInt32(5))
    ck.That(GenericGetNamed(env, word.BoxInt32(7), ax) == word.False)
    // A store to a String's own property fails: silently in sloppy code, a TypeError in strict code.
    ck.That(GenericSetNamed(env, abc, al, word.BoxInt32(0), false) == word.BoxInt32(0))
    ck.That(GenericSetNamed(env, abc, al, word.BoxInt32(0), true) == word.Exc && IsErrorOf(env, realm.IntrinsicId.TypeErrorProto))
    // undefined and null have no properties: a TypeError.
    ck.That(GenericGetNamed(env, word.Undefined, ax) == word.Exc && IsErrorOf(env, realm.IntrinsicId.TypeErrorProto))
    ck.That(GenericSetKeyed(env, word.Null, sx, word.True, false) == word.Exc && GenericDeleteKeyed(env, word.Null, sx, false) == word.Exc)
    // A read-only property: sloppy stores are ignored, strict ones throw; non-configurable deletes likewise.
    ro := Key(env, "ro") else {
        ck.That(false)
        return
    }
    ck.That(DefineOwnProperty(env, o, ro, &DataDescriptor(word.BoxInt32(1), 0)) == word.True)
    sro := Str(env, "ro") else {
        ck.That(false)
        return
    }
    ck.That(GenericSetKeyed(env, base, sro, word.BoxInt32(2), false) == word.BoxInt32(2) && GenericGetKeyed(env, base, sro) == word.BoxInt32(1))
    ck.That(GenericSetKeyed(env, base, sro, word.BoxInt32(2), true) == word.Exc && IsErrorOf(env, realm.IntrinsicId.TypeErrorProto))
    ck.That(GenericDeleteKeyed(env, base, sro, false) == word.False)
    ck.That(GenericDeleteKeyed(env, base, sro, true) == word.Exc && IsErrorOf(env, realm.IntrinsicId.TypeErrorProto))
    ck.That(GenericDeleteKeyed(env, base, sx, true) == word.True && GenericHasKeyed(env, base, sx) == word.True)
    ck.That(GenericDeleteKeyed(env, abc, word.BoxInt32(0), false) == word.False && GenericDeleteKeyed(env, abc, sx, true) == word.True)
    // A store to or a delete of a String's index reads only that it has one: no unit String is made.
    t0 := env.s.agent_cx.alloc_top
    ck.That(GenericSetKeyed(env, abc, word.BoxInt32(1), word.True, false) == word.True && GenericDeleteKeyed(env, abc, word.BoxInt32(2), false) == word.False)
    ck.That(env.s.agent_cx.alloc_top == t0)
    // The named define and delete are the keyed ones for an atom.
    an := Atom(env, "named") else {
        ck.That(false)
        return
    }
    ck.That(GenericDefineNamed(env, base, an, word.True) == word.True && GenericGetNamed(env, base, an) == word.True)
    ck.That(GenericDeleteNamed(env, base, an, true) == word.True && GenericHasKeyed(env, base, word.EncodeStringUnchecked(an)) == word.False)
    ck.That(GenericDeleteNamed(env, word.Undefined, an, false) == word.Exc && IsErrorOf(env, realm.IntrinsicId.TypeErrorProto))
    // A define on a non-extensible object is a TypeError (CreateDataPropertyOrThrow).
    ck.That(GenericDefineKeyed(env, base, s2, word.Null) == word.Null && PreventExtensions(env, o) == word.True)
    ck.That(GenericDefineKeyed(env, base, s15, word.Null) == word.Null)
    sn := Str(env, "new") else {
        ck.That(false)
        return
    }
    ck.That(GenericDefineKeyed(env, base, sn, word.Null) == word.Exc && IsErrorOf(env, realm.IntrinsicId.TypeErrorProto))
}

test "L1-64 generic paths: named and keyed get, set, define, delete and in over objects and primitives" (sys: &System) {
    Assert(try WithEnv(sys, GenericBody))
}

/// The validity cell of global `atom`'s property cell (VC7): InvalidCellId once Mutable.
CellOf(env: mut Env, atom: u32): u32 {
    return env.realm.GetGlobalBinding(atom).validity_cell
}

/// The global paths: VC7's states through the generic set (Constant, ConstantType, Mutable), a missing name's
/// ReferenceError with its name, typeof's undefined, sloppy creation, read-only cells, and the global object's chain.
GlobalsBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    g := Atom(env, "g") else {
        ck.That(false)
        return
    }
    _ = env.realm.DefineGlobalProperty(g, word.BoxInt32(1), shape.AttrDefaultData, 0, 0) else {
        ck.That(false)
        return
    }
    vc0 := CellOf(env, g)
    ck.That(GenericGetGlobal(env, g) == word.BoxInt32(1) && vc0 != protector.InvalidCellId)
    // Constant: the same value keeps the validity cell; a new int32 replaces it (ConstantType), more int32s keep the
    // new one, and a double makes the cell Mutable, which has none (VC7).
    ck.That(GenericSetGlobal(env, g, word.BoxInt32(1), true) == word.BoxInt32(1) && CellOf(env, g) == vc0)
    ck.That(GenericSetGlobal(env, g, word.BoxInt32(2), true) == word.BoxInt32(2))
    vc1 := CellOf(env, g)
    ck.That(vc1 != vc0 && vc1 != protector.InvalidCellId && GenericGetGlobal(env, g) == word.BoxInt32(2))
    ck.That(GenericSetGlobal(env, g, word.BoxInt32(3), true) == word.BoxInt32(3) && CellOf(env, g) == vc1)
    ck.That(GenericSetGlobal(env, g, word.Box(0.5), true) == word.Box(0.5) && CellOf(env, g) == protector.InvalidCellId)
    ck.That(GenericGetGlobal(env, g) == word.Box(0.5))
    // A missing name: a ReferenceError naming it, typeof's undefined, a strict store's ReferenceError, a sloppy store
    // that creates the property.
    m := Atom(env, "missing") else {
        ck.That(false)
        return
    }
    ck.That(GenericGetGlobal(env, m) == word.Exc && IsErrorOf(env, realm.IntrinsicId.ReferenceErrorProto) && PendingMessageIs(env, "missing is not defined"))
    ck.That(GenericTypeOfGlobal(env, m) == word.Undefined)
    ck.That(GenericSetGlobal(env, m, word.True, true) == word.Exc && IsErrorOf(env, realm.IntrinsicId.ReferenceErrorProto))
    ck.That(GenericSetGlobal(env, m, word.True, false) == word.True && GenericGetGlobal(env, m) == word.True)
    // A read-only global ignores a sloppy store and throws on a strict one.
    r := Atom(env, "ro") else {
        ck.That(false)
        return
    }
    _ = env.realm.DefineGlobalProperty(r, word.Null, 0, 0, 0) else {
        ck.That(false)
        return
    }
    ck.That(GenericSetGlobal(env, r, word.True, false) == word.True && GenericGetGlobal(env, r) == word.Null)
    ck.That(GenericSetGlobal(env, r, word.True, true) == word.Exc && IsErrorOf(env, realm.IntrinsicId.TypeErrorProto))
    // A name only the global object's prototype has (EX8: its [[Prototype]] is %Object.prototype% here).
    inh := Atom(env, "inherited") else {
        ck.That(false)
        return
    }
    ck.That(GenericSetNamed(env, env.realm.GetIntrinsic(realm.IntrinsicId.ObjectProto), inh, word.BoxInt32(9), true) == word.BoxInt32(9))
    ck.That(GenericGetGlobal(env, inh) == word.BoxInt32(9) && GenericTypeOfGlobal(env, inh) == word.BoxInt32(9))
}

test "L1-64 global paths: VC7's cell states through the generic set, missing names, read-only cells, the global chain" (sys: &System) {
    Assert(try WithEnv(sys, GlobalsBody))
}
