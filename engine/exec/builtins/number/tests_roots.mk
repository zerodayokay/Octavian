// Why: Verify that `new Number(...)` keeps `NewTarget` properly rooted across `ToNumeric` when user `valueOf` triggers root relocation.
// What: `RootNatives`, `Mover`, `NewTargetMoves`, and one `test` block.
// How: Uses `runtime.RewriteRoots` inside `valueOf` to relocate `NewTarget` mid-call and checks that the constructed wrapper inherits the relocated target's `.prototype`.

import builtins.object
import oct_heap.word
import oct_object.string
import runtime

/// The natives of these tests: Number, then the mover.
const RootNatives: [2]runtime.NativeFn = [NumberNative, Mover]
const NNumber: u32 = 0
const NMover: u32 = 1

/// Callback: a valueOf that, once, moves its function's `from` property to its `to` property across every root,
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

/// new Number(value) with NewTarget nt1, where value's valueOf moves nt1 to nt2 during ToNumeric: the wrapper's
/// prototype is nt2's `prototype`, read from the frame's NewTarget cell after the call.
NewTargetMoves(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    nt1 := object.NativeFunction(env, NNumber, true) else {
        ck.That(false)
        return
    }
    nt2 := object.NativeFunction(env, NNumber, true) else {
        ck.That(false)
        return
    }
    p1 := object.NewObj(env) else {
        ck.That(false)
        return
    }
    p2 := object.NewObj(env) else {
        ck.That(false)
        return
    }
    SetProp(env, nt1, "prototype", p1)
    SetProp(env, nt2, "prototype", p2)
    m := object.NativeFunction(env, NMover, false) else {
        ck.That(false)
        return
    }
    SetProp(env, m, "from", nt1)
    SetProp(env, m, "to", nt2)
    SetProp(env, m, "ret", word.BoxInt32(5))
    v := object.NewObj(env) else {
        ck.That(false)
        return
    }
    SetProp(env, v, "valueOf", m)
    w := runtime.Construct(env, nt1, [v][..], nt1)
    moved := Prop(env, m, "moved")
    ck.That(moved != word.Undefined && moved != word.BoxInt32(0))
    ck.That(word.IsObject(w) && runtime.GetPrototypeOf(env, word.RefIndex(w)) == p2)
}

test "L-367: new Number reads its NewTarget from its frame after a root rewrite in ToNumeric" (sys: &System) {
    Assert(try object.WithEnv(sys, RootNatives[..], NewTargetMoves))
}
