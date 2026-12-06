// Why: String natives must keep strings in VM stack frame temporaries rather than stale locals across moving GC collections.
//
// What: Root-rewriting regression tests for String.prototype.padEnd, String.prototype.indexOf, and String.raw Builder subtrees.
//
// How: Uses runtime.RewriteRoots inside a coercive callback to relocate live string words across every scanned stack cell mid-operation.

import oct_heap.word
import oct_object.realm
import oct_object.string
import runtime

/// String.raw's and the mover's indexes in TestNatives.
const NRaw: u32 = 29
const NMover: u32 = 31

/// Callback (TestNatives' last): a toString or valueOf that, when its function has a `from`, moves it to its `to`
/// across every root once, counting the cells moved in `moved`; it returns its function's `ret`.
Mover(env: mut runtime.Env, fp: u64): word.Value {
    from := Prop(env, runtime.CalleeArg(&*env, fp), "from")
    if !word.IsUndefined(from) {
        n := runtime.RewriteRoots(env, from, Prop(env, runtime.CalleeArg(&*env, fp), "to"))
        SetProp(env, runtime.CalleeArg(&*env, fp), "from", word.Undefined)
        SetProp(env, runtime.CalleeArg(&*env, fp), "moved", word.BoxInt32(Cast[i32](n)))
    }
    return Prop(env, runtime.CalleeArg(&*env, fp), "ret")
}

/// The atom of `name` as a String word.
Name(env: mut runtime.Env, name: str): word.Value {
    return NamedString(env, name)
}

/// Property `name` of object `o`.
Prop(env: mut runtime.Env, o: word.Value, name: str): word.Value {
    return runtime.GenericGetKeyed(env, o, Name(env, name))
}

/// Defines data property `name` of object `o` as `v`.
SetProp(env: mut runtime.Env, o: word.Value, name: str, v: word.Value) {
    _ = runtime.GenericDefineKeyed(env, o, Name(env, name), v)
}

/// A new ordinary object.
Obj(env: mut runtime.Env): word.Value {
    return runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
}

/// An object whose method `method` is a mover from `from` to `to` returning `ret` (no move when `from` is
/// undefined); the mover is in the object's `m` too.
WithMover(env: mut runtime.Env, method: str, from: word.Value, to: word.Value, ret: word.Value): word.Value {
    m := NativeObject(env, NMover, false) else {
        return word.Exc
    }
    SetProp(env, m, "from", from)
    SetProp(env, m, "to", to)
    SetProp(env, m, "ret", ret)
    o := Obj(env)
    SetProp(env, o, method, m)
    SetProp(env, o, "m", m)
    return o
}

/// True when the mover of object `o` rewrote at least one cell.
Moved(env: mut runtime.Env, o: word.Value): bool {
    n := Prop(env, Prop(env, o, "m"), "moved")
    return n != word.Undefined && n != word.BoxInt32(0)
}

/// S is ToString(this), a String only a temporary holds; maxLength's valueOf moves it to "xyz": padEnd pads the
/// moved String.
PadMoves(env: mut runtime.Env, ck: mut string.Checks) {
    s1 := Str(env, "abc")
    s2 := Str(env, "xyz")
    this := WithMover(env, "toString", word.Undefined, word.Undefined, s1)
    len := WithMover(env, "valueOf", s1, s2, word.BoxInt32(5))
    r := CallNative(env, NPadEnd, this, [len, Str(env, "-")][..])
    ck.That(Moved(env, len) && StrIs(env, r, "xyz--"))
}

test "L-367: String.prototype.padEnd reads S from its temporary after a root rewrite" (sys: &System) {
    Assert(try WithEnv(sys, PadMoves))
}

/// S is ToString(this) "hello"; position's valueOf moves it to "world": indexOf("l") searches the moved String (3,
/// not 2).
IndexOfMoves(env: mut runtime.Env, ck: mut string.Checks) {
    s1 := Str(env, "hello")
    s2 := Str(env, "world")
    this := WithMover(env, "toString", word.Undefined, word.Undefined, s1)
    pos := WithMover(env, "valueOf", s1, s2, word.BoxInt32(0))
    r := CallNative(env, NIndexOf, this, [Str(env, "l"), pos][..])
    ck.That(Moved(env, pos) && r == word.BoxInt32(3))
}

test "L-367: String.prototype.indexOf reads S from its temporary after a root rewrite" (sys: &System) {
    Assert(try WithEnv(sys, IndexOfMoves))
}

/// String.raw's first literal joins the Builder as a subtree (a String in the Builder's temporaries); the
/// substitution's toString moves it to "QQ": the result starts with the moved String.
BuilderSubtreeMoves(env: mut runtime.Env, ck: mut string.Checks) {
    p1 := Str(env, "ab")
    p2 := Str(env, "cd")
    raw := Obj(env)
    _ = runtime.GenericDefineKeyed(env, raw, word.BoxInt32(0), p1)
    _ = runtime.GenericDefineKeyed(env, raw, word.BoxInt32(1), p2)
    SetProp(env, raw, "length", word.BoxInt32(2))
    template := Obj(env)
    SetProp(env, template, "raw", raw)
    sub := WithMover(env, "toString", p1, Str(env, "QQ"), Str(env, "-"))
    r := CallNative(env, NRaw, word.Undefined, [template, sub][..])
    ck.That(Moved(env, sub) && StrIs(env, r, "QQ-cd"))
}

test "L-367: the String Builder keeps its subtrees in temporaries across a root rewrite (String.raw)" (sys: &System) {
    Assert(try WithEnv(sys, BuilderSubtreeMoves))
}
