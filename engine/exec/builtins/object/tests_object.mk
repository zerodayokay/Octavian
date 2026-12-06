// Why: Verify the `Object` constructor, static methods, and `%Object.prototype%` methods end to end through `runtime.Call`.
// What: `Natives`, helpers (`Static`, `Put`, `Get`, `ArrayIs`), and four `test` blocks covering descriptors/accessors, key-walking statics, `freeze`/`seal`/`preventExtensions`, and prototypes/`Object.is`/`hasOwn`/`toString`/`fromEntries`/`groupBy`.
// How: Registers all `Object` natives in `tests_fixture.mk`'s `WithEnv` and checks spec behaviors, descriptor invariants, and error types.

import oct_heap.word
import oct_object.closure
import oct_object.exotic
import oct_object.realm
import oct_object.string
import runtime

/// Test natives. 0: Object. 1: a getter returning 7. 2: `arg0 % 2`, a group key. 3: a mapped arguments object of its
/// frame, index 0 mapping a fresh cell holding 77. 4: Object.prototype.toString. From 5: the family's natives below,
/// which the tests call through runtime.Call, as script does (each reserves its temporaries in its own frame).
const Natives: [33]runtime.NativeFn = [ObjectNative, Seven, Parity, Mapped, ObjectToStringNative, DefinePropertyNative, GetOwnPropertyDescriptorNative, CreateNative, LookupGetterNative, LookupSetterNative, DefineGetterNative, DefineSetterNative, PropertyIsEnumerableNative, KeysNative, ValuesNative, EntriesNative, GetOwnPropertyNamesNative, GetOwnPropertySymbolsNative, AssignNative, GetOwnPropertyDescriptorsNative, DefinePropertiesNative, IsFrozenNative, IsSealedNative, FreezeNative, SealNative, PreventExtensionsNative, SetPrototypeOfNative, ProtoSetterNative, HasOwnNative, HasOwnPropertyNative, FromEntriesNative, GroupByNative, IsPrototypeOfNative]

const NDefineProperty: u32 = 5
const NGetOwnPropertyDescriptor: u32 = 6
const NCreate: u32 = 7
const NLookupGetter: u32 = 8
const NLookupSetter: u32 = 9
const NDefineGetter: u32 = 10
const NDefineSetter: u32 = 11
const NPropertyIsEnumerable: u32 = 12
const NKeys: u32 = 13
const NValues: u32 = 14
const NEntries: u32 = 15
const NGetOwnPropertyNames: u32 = 16
const NGetOwnPropertySymbols: u32 = 17
const NAssign: u32 = 18
const NGetOwnPropertyDescriptors: u32 = 19
const NDefineProperties: u32 = 20
const NIsFrozen: u32 = 21
const NIsSealed: u32 = 22
const NFreeze: u32 = 23
const NSeal: u32 = 24
const NPreventExtensions: u32 = 25
const NSetPrototypeOf: u32 = 26
const NProtoSetter: u32 = 27
const NHasOwn: u32 = 28
const NHasOwnProperty: u32 = 29
const NFromEntries: u32 = 30
const NGroupBy: u32 = 31
const NIsPrototypeOf: u32 = 32

/// Calls static native `i` with `args` (`this` undefined).
Static(env: mut runtime.Env, i: u32, args: []word.Value): word.Value {
    return CallNative(env, i, word.Undefined, args)
}

Seven(env: mut runtime.Env, fp: u64): word.Value {
    _ = env
    _ = fp
    return word.BoxInt32(7)
}

Parity(env: mut runtime.Env, fp: u64): word.Value {
    v := runtime.Arg(&*env, fp, 0)
    return word.BoxInt32(if word.IsInt32(v) { word.UnboxInt32(v) % 2 } else { -1 })
}

Mapped(env: mut runtime.Env, fp: u64): word.Value {
    var h := runtime.HeapOf(mut *env.s)
    c := closure.NewCell(mut h, word.BoxInt32(77)) else {
        return word.Exc
    }
    cells := [c]
    return runtime.CreateArgumentsObject(env, fp, true, cells[..])
}

/// `o.name = v` through the generic define.
Put(env: mut runtime.Env, o: word.Value, name: str, v: word.Value): bool {
    atom := Atom(env, name) else {
        return false
    }
    return !word.IsSentinel(runtime.GenericDefineNamed(env, o, atom, v))
}

/// `o[name]` through the generic get.
GetOf(env: mut runtime.Env, o: word.Value, name: str): word.Value {
    atom := Atom(env, name) else {
        return word.Exc
    }
    return runtime.GenericGetNamed(env, o, atom)
}

/// True when Array `arr` holds Strings `want`, in order.
StrsAre(env: mut runtime.Env, arr: word.Value, want: []str): bool {
    if !word.IsObject(arr) || runtime.GenericGetNamed(env, arr, env.names.length) != word.BoxInt32(Cast[i32](want.Len())) {
        return false
    }
    for i in 0..want.Len() {
        if !IsStr(env, runtime.GenericGetKeyed(env, arr, word.BoxInt32(Cast[i32](i))), want[i]) {
            return false
        }
    }
    return true
}

DescriptorBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    o := NewObj(env) else {
        ck.That(false)
        return
    }
    attrs := NewObj(env) else {
        ck.That(false)
        return
    }
    x := Str(env, "x") else {
        ck.That(false)
        return
    }
    // defineProperty with { value: 5, enumerable: true }: writable and configurable default to false.
    ck.That(Put(env, attrs, "value", word.BoxInt32(5)) && Put(env, attrs, "enumerable", word.True))
    ck.That(Static(env, NDefineProperty, [o, x, attrs][..]) == o)
    d := Static(env, NGetOwnPropertyDescriptor, [o, x][..])
    ck.That(GetOf(env, d, "value") == word.BoxInt32(5) && GetOf(env, d, "writable") == word.False)
    ck.That(GetOf(env, d, "enumerable") == word.True && GetOf(env, d, "configurable") == word.False)
    ck.That(GetOf(env, d, "get") == word.Undefined && word.IsUndefined(Static(env, NGetOwnPropertyDescriptor, [o, word.BoxInt32(9)][..])))
    // Redefining a non-configurable property's value throws; so does a descriptor with both a getter and a value.
    ck.That(Put(env, attrs, "value", word.BoxInt32(6)))
    ck.That(ThrewOf(env, Static(env, NDefineProperty, [o, x, attrs][..]), realm.IntrinsicId.TypeErrorProto))
    getter := NativeFunction(env, 1, false) else {
        ck.That(false)
        return
    }
    ck.That(Put(env, attrs, "get", getter))
    ck.That(ThrewOf(env, Static(env, NDefineProperty, [o, word.BoxInt32(0), attrs][..]), realm.IntrinsicId.TypeErrorProto))
    // A getter that is not callable, and a primitive target, throw.
    acc := NewObj(env) else {
        ck.That(false)
        return
    }
    ck.That(Put(env, acc, "get", word.BoxInt32(1)) && ThrewOf(env, Static(env, NDefineProperty, [o, word.BoxInt32(1), acc][..]), realm.IntrinsicId.TypeErrorProto))
    ck.That(ThrewOf(env, Static(env, NDefineProperty, [word.BoxInt32(1), x, attrs][..]), realm.IntrinsicId.TypeErrorProto))
    // An accessor: its descriptor object has get and set, and a read calls the getter.
    ck.That(Put(env, acc, "get", getter) && Put(env, acc, "configurable", word.True))
    y := Str(env, "y") else {
        ck.That(false)
        return
    }
    ck.That(Static(env, NDefineProperty, [o, y, acc][..]) == o && GetOf(env, o, "y") == word.BoxInt32(7))
    dy := Static(env, NGetOwnPropertyDescriptor, [o, y][..])
    ck.That(GetOf(env, dy, "get") == getter && GetOf(env, dy, "set") == word.Undefined && word.IsUndefined(GetOf(env, dy, "value")))
    // __lookupGetter__ finds it through a child; __defineGetter__ defines an enumerable, configurable one.
    child := Static(env, NCreate, [o, word.Undefined][..])
    ck.That(CallNative(env, NLookupGetter, child, [y][..]) == getter && CallNative(env, NLookupSetter, child, [y][..]) == word.Undefined)
    z := Str(env, "z") else {
        ck.That(false)
        return
    }
    ck.That(CallNative(env, NDefineGetter, child, [z, getter][..]) == word.Undefined && GetOf(env, child, "z") == word.BoxInt32(7))
    ck.That(CallNative(env, NPropertyIsEnumerable, child, [z][..]) == word.True && CallNative(env, NPropertyIsEnumerable, child, [y][..]) == word.False)
    ck.That(ThrewOf(env, CallNative(env, NDefineSetter, child, [z, word.BoxInt32(3)][..]), realm.IntrinsicId.TypeErrorProto))
}

test "L1-71 Object.defineProperty, getOwnPropertyDescriptor and the legacy accessors (ECMA-262 6.2.6, 20.1.2.4, 20.1.3.9)" (sys: &System) {
    Assert(try WithEnv(sys, Natives[..], DescriptorBody))
}

KeysBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    o := NewObj(env) else {
        ck.That(false)
        return
    }
    // Keys in [[OwnPropertyKeys]] order: indexes ascending, then names in creation order; "h" is not enumerable.
    ck.That(Put(env, o, "b", word.BoxInt32(1)) && Put(env, o, "a", word.BoxInt32(2)))
    ck.That(!word.IsSentinel(runtime.GenericDefineKeyed(env, o, word.BoxInt32(2), word.BoxInt32(3))))
    ck.That(!word.IsSentinel(runtime.GenericDefineKeyed(env, o, word.BoxInt32(0), word.BoxInt32(4))))
    h := Str(env, "h") else {
        ck.That(false)
        return
    }
    hidden := NewObj(env) else {
        ck.That(false)
        return
    }
    ck.That(Put(env, hidden, "value", word.Null) && Static(env, NDefineProperty, [o, h, hidden][..]) == o)
    ck.That(StrsAre(env, Static(env, NKeys, [o][..]), ["0", "2", "b", "a"][..]))
    ck.That(StrsAre(env, Static(env, NGetOwnPropertyNames, [o][..]), ["0", "2", "b", "a", "h"][..]))
    vals := Static(env, NValues, [o][..])
    ck.That(runtime.GenericGetKeyed(env, vals, word.BoxInt32(0)) == word.BoxInt32(4) && runtime.GenericGetKeyed(env, vals, word.BoxInt32(3)) == word.BoxInt32(2))
    ents := Static(env, NEntries, [o][..])
    e2 := runtime.GenericGetKeyed(env, ents, word.BoxInt32(2))
    ck.That(IsStr(env, runtime.GenericGetKeyed(env, e2, word.BoxInt32(0)), "b") && runtime.GenericGetKeyed(env, e2, word.BoxInt32(1)) == word.BoxInt32(1))
    ck.That(runtime.GenericGetNamed(env, Static(env, NGetOwnPropertySymbols, [o][..]), env.names.length) == word.BoxInt32(0))
    // Object.keys of a primitive String: its indexes; of null, a TypeError.
    s := Str(env, "hi") else {
        ck.That(false)
        return
    }
    ck.That(StrsAre(env, Static(env, NKeys, [s][..]), ["0", "1"][..]))
    ck.That(ThrewOf(env, Static(env, NKeys, [word.Null][..]), realm.IntrinsicId.TypeErrorProto))
    // assign copies the enumerable own properties, skipping null sources; getOwnPropertyDescriptors has every key.
    t := NewObj(env) else {
        ck.That(false)
        return
    }
    ck.That(Static(env, NAssign, [t, word.Null, o][..]) == t && GetOf(env, t, "a") == word.BoxInt32(2))
    ck.That(word.IsUndefined(GetOf(env, t, "h")) && runtime.GenericGetKeyed(env, t, word.BoxInt32(2)) == word.BoxInt32(3))
    ds := Static(env, NGetOwnPropertyDescriptors, [o][..])
    ck.That(GetOf(env, GetOf(env, ds, "h"), "enumerable") == word.False && GetOf(env, GetOf(env, ds, "b"), "value") == word.BoxInt32(1))
    // defineProperties reads every descriptor first; create(proto, props) defines them on the new object.
    props := NewObj(env) else {
        ck.That(false)
        return
    }
    ck.That(Put(env, props, "q", hidden))
    c := Static(env, NCreate, [word.Null, props][..])
    ck.That(word.IsObject(c) && runtime.GetPrototypeOf(env, word.RefIndex(c)) == word.Null && GetOf(env, c, "q") == word.Null)
    ck.That(ThrewOf(env, Static(env, NCreate, [word.BoxInt32(1), word.Undefined][..]), realm.IntrinsicId.TypeErrorProto))
    ck.That(ThrewOf(env, Static(env, NDefineProperties, [c, word.Undefined][..]), realm.IntrinsicId.TypeErrorProto))
}

test "L1-71 Object.keys, values, entries, getOwnPropertyNames/Symbols/Descriptors, assign, create, defineProperties (ECMA-262 20.1.2)" (sys: &System) {
    Assert(try WithEnv(sys, Natives[..], KeysBody))
}

IntegrityBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    o := NewObj(env) else {
        ck.That(false)
        return
    }
    ck.That(Put(env, o, "p", word.BoxInt32(1)))
    ck.That(Static(env, NIsFrozen, [o][..]) == word.False && IsExtensible(env, o) == word.True)
    ck.That(Static(env, NSeal, [o][..]) == o && Static(env, NIsSealed, [o][..]) == word.True && Static(env, NIsFrozen, [o][..]) == word.False)
    ck.That(Static(env, NFreeze, [o][..]) == o && Static(env, NIsFrozen, [o][..]) == word.True && IsExtensible(env, o) == word.False)
    p := Str(env, "p") else {
        ck.That(false)
        return
    }
    pk := ToPropertyKey(env, p) else {
        ck.That(false)
        return
    }
    ck.That(!SetOrThrow(env, o, pk, word.BoxInt32(2)) && ThrewOf(env, word.Exc, realm.IntrinsicId.TypeErrorProto))
    // Non-extensible with every property made non-configurable and read-only by hand: frozen by the key walk.
    m := NewObj(env) else {
        ck.That(false)
        return
    }
    fixed := NewObj(env) else {
        ck.That(false)
        return
    }
    ck.That(Put(env, fixed, "value", word.True) && Static(env, NDefineProperty, [m, p, fixed][..]) == m)
    ck.That(Static(env, NIsFrozen, [m][..]) == word.False && Static(env, NPreventExtensions, [m][..]) == m)
    ck.That(Static(env, NIsFrozen, [m][..]) == word.True && Static(env, NIsSealed, [m][..]) == word.True)
    // Primitives: freeze returns them, isFrozen is true, isExtensible false.
    ck.That(Static(env, NFreeze, [word.BoxInt32(3)][..]) == word.BoxInt32(3) && Static(env, NIsFrozen, [word.True][..]) == word.True && IsExtensible(env, word.True) == word.False)
    // A frozen mapped arguments object no longer follows its parameter's cell.
    ma := NativeFunction(env, 3, false) else {
        ck.That(false)
        return
    }
    args := runtime.Call(env, ma, word.Undefined, [word.BoxInt32(1)][..])
    ck.That(runtime.GenericGetKeyed(env, args, word.BoxInt32(0)) == word.BoxInt32(77))
    ck.That(Static(env, NFreeze, [args][..]) == args && runtime.GenericGetKeyed(env, args, word.BoxInt32(0)) == word.BoxInt32(77))
    var h := runtime.HeapOf(mut *env.s)
    ck.That(exotic.MappedCell(&h, word.RefIndex(args), 0) == 0)
}

test "L1-71 Object.freeze, seal, preventExtensions and their tests, mapped arguments unmapped by a freeze (ECMA-262 7.3.15, 7.3.16)" (sys: &System) {
    Assert(try WithEnv(sys, Natives[..], IntegrityBody))
}

ProtoBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    op := env.realm.GetIntrinsic(realm.IntrinsicId.ObjectProto)
    o := NewObj(env) else {
        ck.That(false)
        return
    }
    // getPrototypeOf, setPrototypeOf, __proto__, isPrototypeOf.
    ck.That(GetPrototypeOf(env, o) == op && ProtoGetter(env, o) == op && CallNative(env, NIsPrototypeOf, op, [o][..]) == word.True)
    n := OrdinaryObjectCreate(env, word.Null)
    ck.That(Static(env, NSetPrototypeOf, [o, n][..]) == o && GetPrototypeOf(env, o) == n && CallNative(env, NIsPrototypeOf, op, [o][..]) == word.False)
    ck.That(CallNative(env, NProtoSetter, o, [op][..]) == word.Undefined && GetPrototypeOf(env, o) == op)
    ck.That(ThrewOf(env, Static(env, NSetPrototypeOf, [o, word.BoxInt32(1)][..]), realm.IntrinsicId.TypeErrorProto))
    ck.That(ThrewOf(env, Static(env, NSetPrototypeOf, [word.Undefined, n][..]), realm.IntrinsicId.TypeErrorProto) && Static(env, NSetPrototypeOf, [word.True, n][..]) == word.True)
    // A cycle is refused with a TypeError.
    ck.That(ThrewOf(env, Static(env, NSetPrototypeOf, [n, o][..]), realm.IntrinsicId.TypeErrorProto) == false)
    ck.That(ThrewOf(env, Static(env, NSetPrototypeOf, [o, n][..]), realm.IntrinsicId.TypeErrorProto))
    // Object.is and hasOwn.
    nan := word.Box(0.0 / 0.0)
    ck.That(Is(env, nan, nan) == word.True && Is(env, word.BoxInt32(0), word.Box(-0.0)) == word.False)
    s1 := Str(env, "same") else {
        ck.That(false)
        return
    }
    s2 := Str(env, "same") else {
        ck.That(false)
        return
    }
    ck.That(Is(env, s1, s2) == word.True && Static(env, NHasOwn, [s1, word.BoxInt32(3)][..]) == word.True && Static(env, NHasOwn, [s1, word.BoxInt32(4)][..]) == word.False)
    ck.That(CallNative(env, NHasOwnProperty, o, [s1][..]) == word.False && ThrewOf(env, Static(env, NHasOwn, [word.Null, s1][..]), realm.IntrinsicId.TypeErrorProto))
    // Object.prototype.toString's builtinTag, through Call.
    arr := CreateArrayFromList(env, NoValues[..])
    ck.That(IsStr(env, CallNative(env, 4, arr, NoValues[..]), "[object Array]") && IsStr(env, CallNative(env, 4, word.Null, NoValues[..]), "[object Null]"))
    ck.That(IsStr(env, CallNative(env, 4, word.BoxInt32(1), NoValues[..]), "[object Number]") && IsStr(env, CallNative(env, 4, o, NoValues[..]), "[object Object]"))
    // The Object constructor: a new object for undefined, a wrapper for a primitive, the object itself for an object.
    made := CallNative(env, 0, word.Undefined, NoValues[..])
    ck.That(word.IsObject(made) && GetPrototypeOf(env, made) == op && CallNative(env, 0, word.Undefined, [o][..]) == o)
    ck.That(IsStr(env, ObjectToString(env, CallNative(env, 0, word.Undefined, [s1][..])), "[object String]"))
    // fromEntries and groupBy over Arrays.
    e1 := CreateArrayFromList(env, [s1, word.BoxInt32(1)][..])
    fe := Static(env, NFromEntries, [CreateArrayFromList(env, [e1][..])][..])
    ck.That(GetOf(env, fe, "same") == word.BoxInt32(1) && ThrewOf(env, Static(env, NFromEntries, [CreateArrayFromList(env, [word.BoxInt32(1)][..])][..]), realm.IntrinsicId.TypeErrorProto))
    parity := NativeFunction(env, 2, false) else {
        ck.That(false)
        return
    }
    items := CreateArrayFromList(env, [word.BoxInt32(1), word.BoxInt32(2), word.BoxInt32(3)][..])
    g := Static(env, NGroupBy, [items, parity][..])
    odd := runtime.GenericGetKeyed(env, g, word.BoxInt32(1))
    ck.That(runtime.GetPrototypeOf(env, word.RefIndex(g)) == word.Null && runtime.GenericGetNamed(env, odd, env.names.length) == word.BoxInt32(2))
    ck.That(runtime.GenericGetKeyed(env, odd, word.BoxInt32(1)) == word.BoxInt32(3) && ThrewOf(env, Static(env, NGroupBy, [items, word.Null][..]), realm.IntrinsicId.TypeErrorProto))
}

test "L1-71 prototypes, Object.is, hasOwn, the Object constructor, toString tags, fromEntries and groupBy (ECMA-262 20.1)" (sys: &System) {
    Assert(try WithEnv(sys, Natives[..], ProtoBody))
}
