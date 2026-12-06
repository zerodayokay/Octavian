// Why: Verifies that `Array` natives survive moving-GC root relocation mid-operation without using stale heap words.
// What: Four `test` blocks covering root rewriting during `map`, `sort`, and `join`, plus multi-chunk `Builder` rooting.
// How: Uses callbacks that trigger `runtime.RewriteRoots` on first invocation to move receiver arrays and checks that subsequent steps read from the relocated targets.

import oct_heap.word
import oct_object.string
import runtime

/// Once, moves the `from` property of the frame's callee to its `to` across every root, counting the cells moved in
/// the callee's `moved`.
MoveOnce(env: mut runtime.Env, fp: u64) {
    from := Prop(env, runtime.CalleeArg(&*env, fp), "from")
    if word.IsUndefined(from) {
        return
    }
    to := Prop(env, runtime.CalleeArg(&*env, fp), "to")
    n := runtime.RewriteRoots(env, from, to)
    _ = SetProp(env, runtime.CalleeArg(&*env, fp), "from", word.Undefined)
    _ = SetProp(env, runtime.CalleeArg(&*env, fp), "moved", word.BoxInt32(Trunc[i32](n)))
}

/// Callback 7: a walker that moves once and returns its first argument (map's identity).
CbMoveFirst(env: mut runtime.Env, fp: u64): word.Value {
    MoveOnce(env, fp)
    return runtime.Arg(&*env, fp, 0)
}

/// Callback 8: a comparator of Int32s (x - y) that moves once.
CbMoveCmp(env: mut runtime.Env, fp: u64): word.Value {
    MoveOnce(env, fp)
    x := runtime.Arg(&*env, fp, 0)
    y := runtime.Arg(&*env, fp, 1)
    if !word.IsInt32(x) || !word.IsInt32(y) {
        return word.BoxInt32(0)
    }
    return word.BoxInt32(word.UnboxInt32(x) -% word.UnboxInt32(y))
}

/// Callback 9: a `toString` that moves once and returns "a".
CbMoveStr(env: mut runtime.Env, fp: u64): word.Value {
    MoveOnce(env, fp)
    return AtomString(env, "a")
}

/// Property `name` of object `o` (undefined when absent or on a failure).
Prop(env: mut runtime.Env, o: word.Value, name: str): word.Value {
    atom := Atom(env, name) else {
        return word.Undefined
    }
    return runtime.GenericGetNamed(env, o, atom)
}

/// Defines property `name` of object `o` as `v`: true when it was defined.
SetProp(env: mut runtime.Env, o: word.Value, name: str, v: word.Value): bool {
    atom := Atom(env, name) else {
        return false
    }
    return !word.IsSentinel(runtime.GenericDefineNamed(env, o, atom, v))
}

/// Callback `j` set to move `from` to `to` on its first call.
Mover(env: mut runtime.Env, j: u32, from: word.Value, to: word.Value): word.Value {
    f := Callback(env, j)
    _ = SetProp(env, f, "from", from) && SetProp(env, f, "to", to)
    return f
}

/// True when mover `f` rewrote at least one cell (so the test moved something).
Moved(env: mut runtime.Env, f: word.Value): bool {
    n := Prop(env, f, "moved")
    return word.IsInt32(n) && word.UnboxInt32(n) > 0
}

/// map keeps O in a temporary: its first callback moves O to an array of other contents, so the later elements are
/// read from the moved array.
MapMoves(env: mut runtime.Env, ck: mut string.Checks) {
    a := Arr(env, [I(1), I(2), I(3)][..])
    to := Arr(env, [I(10), I(20), I(30)][..])
    f := Mover(env, 7, a, to)
    r := CallM(env, "map", a, [f][..])
    ck.That(Moved(env, f))
    ck.That(Holds(env, r, [I(1), I(20), I(30)][..]))
}

test "L-367: Array.prototype.map reads its object from its temporaries after a root rewrite" (sys: &System) {
    Assert(try WithEnv(sys, MapMoves))
}

/// sort keeps obj in a temporary: the comparator moves it, so the sorted items are written to the moved array, which
/// sort returns, and the first array is left as it was.
SortMoves(env: mut runtime.Env, ck: mut string.Checks) {
    a := Arr(env, [I(3), I(1), I(2)][..])
    to := Arr(env, [I(0), I(0), I(0)][..])
    f := Mover(env, 8, a, to)
    r := CallM(env, "sort", a, [f][..])
    ck.That(Moved(env, f))
    ck.That(r == to && Holds(env, to, [I(1), I(2), I(3)][..]) && Holds(env, a, [I(3), I(1), I(2)][..]))
}

test "L-367: Array.prototype.sort reads its object from its temporaries after a root rewrite" (sys: &System) {
    Assert(try WithEnv(sys, SortMoves))
}

/// join keeps O in a temporary: element 0's `toString` moves O to an array whose element 1 is 7, so the join reads
/// 7 there.
JoinMoves(env: mut runtime.Env, ck: mut string.Checks) {
    e := Arr(env, None[..])
    a := Arr(env, [e, I(5)][..])
    to := Arr(env, [e, I(7)][..])
    f := Mover(env, 9, a, to)
    ck.That(SetProp(env, e, "toString", f))
    r := CallM(env, "join", a, None[..])
    ck.That(Moved(env, f))
    ck.That(IsText(env, r, "a,7".AsBytes()))
}

test "L-367: Array.prototype.join reads its object from its temporaries after a root rewrite" (sys: &System) {
    Assert(try WithEnv(sys, JoinMoves))
}

/// join's rooted builder over pieces past a chunk: long Strings join the rope whole and short ones fill the chunk, and
/// the result has every byte (10 x 600 + 10 x 1 + 19 separators).
JoinLongBody(env: mut runtime.Env, ck: mut string.Checks) {
    var x: [600]u8 = [0x78; 600]
    long := NewString(env, x[0..600])
    b := S(env, "b")
    a := Arr(env, None[..])
    for i in 0..10 {
        _ = StoreElement(env, word.RefIndex(a), Trunc[u32](Cast[u64](2 * i)), long)
        _ = StoreElement(env, word.RefIndex(a), Trunc[u32](Cast[u64](2 * i + 1)), b)
    }
    _ = SetLength(env, a, 20)
    ck.That(ArrayLen(env, word.RefIndex(a)) == 20)
    r := CallM(env, "join", a, None[..])
    ck.That(word.IsString(r))
    ck.That(env.s.Cells().ByteLen(env.s.Cells().Unthin(word.RefIndex(r))) == 6029)
}

test "L-367: join's rooted builder keeps every piece of a multi-chunk result" (sys: &System) {
    Assert(try WithEnv(sys, JoinLongBody))
}
