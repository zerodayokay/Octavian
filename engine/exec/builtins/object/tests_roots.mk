// Why: Verify that `Object.values` and `Object.assign` keep live objects in `runtime.Temps` across getters that trigger root relocation.
// What: `RootNatives`, `CbMoveGetter`, `WithGetter`, `Moved`, `ValuesMoved`, `AssignMoved`, and two `test` blocks.
// How: Calls `runtime.RewriteRoots` inside a property getter during `Object.values` and `Object.assign` and checks that subsequent operations use the relocated object.

import oct_heap.word
import oct_object.string
import runtime

/// The natives of these tests: Object.values, Object.assign, Object.defineProperty, and the mover.
const RootNatives: [4]runtime.NativeFn = [ValuesNative, AssignNative, DefinePropertyNative, CbMoveGetter]

/// Native 3: a getter that moves its function's `from` to its `to` across every root, records the cells moved in
/// `moved`, and returns 7.
CbMoveGetter(env: mut runtime.Env, fp: u64): word.Value {
    from := GetOf(env, runtime.CalleeArg(&*env, fp), "from")
    to := GetOf(env, runtime.CalleeArg(&*env, fp), "to")
    if !word.IsUndefined(from) {
        n := runtime.RewriteRoots(env, from, to)
        _ = Put(env, runtime.CalleeArg(&*env, fp), "moved", word.BoxInt32(Trunc[i32](n)))
        _ = Put(env, runtime.CalleeArg(&*env, fp), "from", word.Undefined)
    }
    return word.BoxInt32(7)
}

/// A new object whose `a` is an enumerable getter moving `from` to `to` (Object.defineProperty, native 2), and whose
/// `b` is 2; the mover function in `mover`.
WithMover(env: mut runtime.Env, from: word.Value, to: word.Value): word.Value {
    o := NewObj(env) else { word.Undefined }
    m := NativeFunction(env, 3, false) else { word.Undefined }
    desc := NewObj(env) else { word.Undefined }
    a := Str(env, "a") else { word.Undefined }
    if !Put(env, m, "from", from) || !Put(env, m, "to", to) || !Put(env, desc, "get", m) || !Put(env, desc, "enumerable", word.True) {
        return word.Undefined
    }
    if word.IsSentinel(CallNative(env, 2, word.Undefined, [o, a, desc][..])) || !Put(env, o, "b", word.BoxInt32(2)) {
        return word.Undefined
    }
    _ = Put(env, o, "mover", m)
    return o
}

/// True when the mover of `o` rewrote at least one cell.
Moved(env: mut runtime.Env, o: word.Value): bool {
    n := GetOf(env, GetOf(env, o, "mover"), "moved")
    return word.IsInt32(n) && word.UnboxInt32(n) > 0
}

/// Object.values keeps its object in a temporary: the getter of `a` moves it to an object whose `b` is 20, so the
/// walk must read `b` from the moved object (a stale local reads 2).
ValuesMoves(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    o2 := NewObj(env) else { word.Undefined }
    ck.That(Put(env, o2, "b", word.BoxInt32(20)))
    // The mover needs `o` as its `from`: made first with no mover, then pointed at itself.
    o := WithMover(env, word.Undefined, o2)
    ck.That(Put(env, GetOf(env, o, "mover"), "from", o))
    r := CallNative(env, 0, word.Undefined, [o][..])
    ck.That(Moved(env, o))
    ck.That(runtime.GenericGetKeyed(env, r, word.BoxInt32(0)) == word.BoxInt32(7) && runtime.GenericGetKeyed(env, r, word.BoxInt32(1)) == word.BoxInt32(20))
}

test "L-367: Object.values reads its object from its temporaries after a root rewrite" (sys: &System) {
    Assert(try WithEnv(sys, RootNatives[..], ValuesMoves))
}

/// Object.assign keeps its target in a temporary: the source's getter moves the target to another object, so `b` must
/// be set on that object and the call must return it.
AssignMoves(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    target := NewObj(env) else { word.Undefined }
    moved_to := NewObj(env) else { word.Undefined }
    src := WithMover(env, target, moved_to)
    r := CallNative(env, 1, word.Undefined, [target, src][..])
    ck.That(Moved(env, src) && r == moved_to)
    ck.That(GetOf(env, moved_to, "a") == word.BoxInt32(7) && GetOf(env, moved_to, "b") == word.BoxInt32(2))
}

test "L-367: Object.assign reads its target from its temporaries after a root rewrite" (sys: &System) {
    Assert(try WithEnv(sys, RootNatives[..], AssignMoves))
}
