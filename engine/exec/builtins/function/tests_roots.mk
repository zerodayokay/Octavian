// Why: Verifies that `Function.prototype.apply` and `Function.prototype.bind` survive root relocation during argument-list and property getters.
// What: Two `test` blocks verifying `apply` argument list rooting and `bind` frame target reloading under `runtime.RewriteRoots`.
// How: Uses getter callbacks that invoke `runtime.RewriteRoots` mid-native to move target objects/functions and checks that `apply` and `bind` observe the relocated values.

import builtins.object
import oct_heap.word
import oct_object.prop
import oct_object.shape
import oct_object.string
import runtime

/// The natives of these tests: apply, bind, then the callbacks.
const RootNatives: [4]runtime.NativeFn = [ApplyNative, BindNative, First, Mover]
const NApply: u32 = 0
const NBind: u32 = 1
const NFirst: u32 = 2
const NMover: u32 = 3

/// Callback: returns its argument 0.
First(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.Arg(&*env, fp, 0)
}

/// Callback: a getter that, once, moves its function's `from` property to its `to` property across every root,
/// counting the cells moved in `moved`; it returns its function's `ret`.
Mover(env: mut runtime.Env, fp: u64): word.Value {
    from := Prop(env, runtime.CalleeArg(&*env, fp), "from")
    if !word.IsUndefined(from) {
        n := runtime.RewriteRoots(env, from, Prop(env, runtime.CalleeArg(&*env, fp), "to"))
        SetProp(env, runtime.CalleeArg(&*env, fp), "from", word.Undefined)
        SetProp(env, runtime.CalleeArg(&*env, fp), "moved", word.BoxInt32(Cast[i32](n)))
    }
    return Prop(env, runtime.CalleeArg(&*env, fp), "ret")
}

/// Property `name` of object `o`.
Prop(env: mut runtime.Env, o: word.Value, name: str): word.Value {
    atom := object.Atom(env, name) else {
        return word.Exc
    }
    return runtime.GenericGetNamed(env, o, atom)
}

/// Defines data property `name` of object `o` as `v`.
SetProp(env: mut runtime.Env, o: word.Value, name: str, v: word.Value) {
    atom := object.Atom(env, name) else {
        return
    }
    _ = runtime.GenericDefineNamed(env, o, atom, v)
}

/// A mover moving `from` to `to` and returning `ret`.
NewMover(env: mut runtime.Env, from: word.Value, to: word.Value, ret: word.Value): word.Value {
    m := object.NativeFunction(env, NMover, false) else {
        return word.Exc
    }
    SetProp(env, m, "from", from)
    SetProp(env, m, "to", to)
    SetProp(env, m, "ret", ret)
    return m
}

/// Defines accessor property `key` of object `o` with getter `get` (configurable).
DefineGetter(env: mut runtime.Env, o: word.Value, key: prop.PropertyKey, get: word.Value): bool {
    return object.DefinePropertyOrThrow(env, word.RefIndex(o), key, &runtime.AccessorDescriptor(get, word.Undefined, shape.AttrConfigurable))
}

/// True when mover `m` rewrote at least one cell.
Moved(env: mut runtime.Env, m: word.Value): bool {
    n := Prop(env, m, "moved")
    return n != word.Undefined && n != word.BoxInt32(0)
}

/// apply's argument list: element 0 is read, then element 1's getter moves element 0's object to another while the
/// list is half read; the callee must receive the moved object, read from apply's temporaries.
ApplyListMoves(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    x1 := object.NewObj(env) else {
        ck.That(false)
        return
    }
    x2 := object.NewObj(env) else {
        ck.That(false)
        return
    }
    m := NewMover(env, x1, x2, word.BoxInt32(7))
    list := object.CreateArrayFromList(env, [x1][..])
    one := prop.NumberPropertyKey(mut *env.s, env.atoms, 1.0) else {
        ck.That(false)
        return
    }
    ck.That(DefineGetter(env, list, one, m))
    first := object.NativeFunction(env, NFirst, false) else {
        ck.That(false)
        return
    }
    // First.apply(undefined, list) returns the list's element 0 as apply passed it.
    r := object.CallNative(env, NApply, first, [word.Undefined, list][..])
    ck.That(Moved(env, m) && r == x2)
}

test "L-367: Function.prototype.apply keeps its argument list in temporaries across a root rewrite" (sys: &System) {
    Assert(try object.WithEnv(sys, RootNatives[..], ApplyListMoves))
}

/// bind: the target's `length` getter moves the target to another function whose `name` is "two"; bind then reads
/// the name from its `this` cell, so the bound function is "bound two", not "bound one".
BindTargetMoves(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    t1 := object.NativeFunction(env, NFirst, false) else {
        ck.That(false)
        return
    }
    t2 := object.NativeFunction(env, NFirst, false) else {
        ck.That(false)
        return
    }
    name_key := prop.AtomPropertyKey(env.s.Cells(), env.names.name)
    one := object.Str(env, "one") else {
        ck.That(false)
        return
    }
    two := object.Str(env, "two") else {
        ck.That(false)
        return
    }
    ck.That(object.DefinePropertyOrThrow(env, word.RefIndex(t1), name_key, &runtime.DataDescriptor(one, shape.AttrConfigurable)))
    ck.That(object.DefinePropertyOrThrow(env, word.RefIndex(t2), name_key, &runtime.DataDescriptor(two, shape.AttrConfigurable)))
    m := NewMover(env, t1, t2, word.BoxInt32(3))
    ck.That(DefineGetter(env, t1, prop.AtomPropertyKey(env.s.Cells(), env.names.length), m))
    bound := object.CallNative(env, NBind, t1, [word.Undefined, word.BoxInt32(1)][..])
    ck.That(Moved(env, m) && word.IsObject(bound))
    ck.That(object.IsStr(env, runtime.GenericGetNamed(env, bound, env.names.name), "bound two"))
    // length 3 - 1 bound argument; the bound function calls its target with the bound argument first.
    ck.That(runtime.GenericGetNamed(env, bound, env.names.length) == word.BoxInt32(2))
    ck.That(runtime.Call(env, bound, word.Undefined, object.NoValues[..]) == word.BoxInt32(1))
}

test "L-367: Function.prototype.bind reads its target from its frame after a root rewrite" (sys: &System) {
    Assert(try object.WithEnv(sys, RootNatives[..], BindTargetMoves))
}
