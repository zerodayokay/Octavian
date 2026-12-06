// Why: Verifies that `JSON.parse` and `JSON.stringify` reload all heap values from rooted temporaries across moving collections.
// What: Five `test` blocks exercising `runtime.RewriteRoots` during reviver callbacks, gap handling, and multi-chunk string building.
// How: Uses callback natives that rewrite stack roots mid-execution so stale unrooted locals would fail assertions.

import builtins.array
import oct_heap.word
import oct_object.realm
import oct_object.string
import runtime

// OCT: stands in for moving-GC nursery testing until nursery collection runs natives under gc-every-alloc.

/// Callback 4: a reviver or replacer (its value is argument 1 either way) that, once, moves its own function's `from`
/// property to its `to` property across every root (runtime.RewriteRoots), counting the cells moved in `moved`; it returns its
/// value.
CbMove(env: mut runtime.Env, fp: u64): word.Value {
    f := runtime.CalleeArg(&*env, fp)
    from := Prop(env, f, "from")
    if !word.IsUndefined(from) {
        to := Prop(env, runtime.CalleeArg(&*env, fp), "to")
        n := runtime.RewriteRoots(env, from, to)
        _ = SetProp(env, runtime.CalleeArg(&*env, fp), "from", word.Undefined)
        _ = SetProp(env, runtime.CalleeArg(&*env, fp), "moved", word.BoxInt32(Trunc[i32](n)))
    }
    return runtime.Arg(&*env, fp, 1)
}

/// Defines property `name` of object `o` as `v`.
SetProp(env: mut runtime.Env, o: word.Value, name: str, v: word.Value): word.Value {
    atom := array.Atom(env, name) else {
        return word.Exc
    }
    return runtime.GenericDefineNamed(env, o, atom, v)
}

/// True when mover `m` rewrote at least one cell.
Moved(env: mut runtime.Env, m: word.Value): bool {
    n := Prop(env, m, "moved")
    return n != word.Undefined && n != word.BoxInt32(0)
}

/// The mover with `from` and `to` set.
Mover(env: mut runtime.Env, from: word.Value, to: word.Value): word.Value {
    m := Callback(env, 4)
    _ = SetProp(env, m, "from", from)
    _ = SetProp(env, m, "to", to)
    return m
}

/// The reviver walk (Internalize's levels): the parsed object moves while the reviver runs for key "a"; the walk then
/// reads key "b" from the moved object and defines the revived "a" and "b" on it, never on the old one.
/// The old object keeps b = 2, so a stale local would read 2 and define on it.
ReviverMoves(env: mut runtime.Env, ck: mut string.Checks) {
    // The object the parse makes is known only inside the walk, so the reviver moves its own `this` (CbMoveHolder).
    o2 := CallJ(env, "parse", [T(env, "{}")][..])
    _ = SetProp(env, o2, "b", word.BoxInt32(7))
    m := Callback(env, 5)
    _ = SetProp(env, m, "to", o2)
    r := CallJ(env, "parse", [T(env, "{\"a\":1,\"b\":2}"), m][..])
    to := Prop(env, m, "to")
    // The walk read "b" from the moved object (7, not 2) and defined "a" and "b" there, and the root level's call of
    // the reviver, and so the result, name the moved object.
    ck.That(Moved(env, m) && word.IsObject(to) && r == to)
    ck.That(Prop(env, to, "a") == word.BoxInt32(1) && Prop(env, to, "b") == word.BoxInt32(7))
}

/// Callback 5: a reviver that, at key "a", moves `this` (the parsed object) to its function's `to` across every root,
/// recording the count in `moved`; it returns its value.
CbMoveHolder(env: mut runtime.Env, fp: u64): word.Value {
    if IsText(env, runtime.Arg(&*env, fp, 0), "a".AsBytes()) {
        to := Prop(env, runtime.CalleeArg(&*env, fp), "to")
        n := runtime.RewriteRoots(env, runtime.ThisArg(&*env, fp), to)
        _ = SetProp(env, runtime.CalleeArg(&*env, fp), "moved", word.BoxInt32(Trunc[i32](n)))
    }
    return runtime.Arg(&*env, fp, 1)
}

test "L-367: JSON.parse's reviver walk reads its holder from its temporaries after a root rewrite" (sys: &System) {
    Assert(try WithEnv(sys, ReviverMoves))
}

/// The serializer: the gap String moves while the replacer runs for key ""; every indent after that writes the moved
/// String's contents.
GapMoves(env: mut runtime.Env, ck: mut string.Checks) {
    gap := T(env, "--")
    m := Mover(env, gap, T(env, "**"))
    o := CallJ(env, "parse", [T(env, "{\"a\":1}")][..])
    r := CallJ(env, "stringify", [o, m, gap][..])
    ck.That(Moved(env, m))
    ck.That(IsText(env, r, "{\n**\"a\": 1\n}".AsBytes()))
}

test "L-367: JSON.stringify reads its gap from its temporaries after a root rewrite" (sys: &System) {
    Assert(try WithEnv(sys, GapMoves))
}

/// The bytes of a flushed builder chunk (array/builder.mk's ChunkBytes): the size of the rope pieces RewriteStrings
/// moves.
const ChunkBytes: u64 = 2048

/// Callback 7: a replacer that, at key "10", moves every String of ChunkBytes bytes on the VM stack (the output
/// builder's flushed chunk) to its function's `to`, recording the count in `moved`; it returns its value.
CbMoveChunk(env: mut runtime.Env, fp: u64): word.Value {
    if IsText(env, runtime.Arg(&*env, fp, 0), "10".AsBytes()) {
        to := Prop(env, runtime.CalleeArg(&*env, fp), "to")
        n := runtime.RewriteStrings(env, ChunkBytes, to)
        _ = SetProp(env, runtime.CalleeArg(&*env, fp), "moved", word.BoxInt32(Trunc[i32](n)))
    }
    return runtime.Arg(&*env, fp, 1)
}

/// The output builder across chunks: 20 Strings of 300 bytes serialize to 6,061 bytes, three chunks. At key "10" the
/// first chunk (2,048 bytes, its rope level) moves to a String of 2,048 `Z`s; the output then starts with the moved
/// piece's contents, so a builder that kept its levels in Mk locals shows the old ones.
ChunkMoves(env: mut runtime.Env, ck: mut string.Checks) {
    arr := array.NewArray(env, 0)
    for i in 0..20 {
        _ = array.StoreElement(env, word.RefIndex(arr), Trunc[u32](Cast[u64](i)), Repeated(env, "".AsBytes(), "a".AsBytes(), 300, "".AsBytes()))
    }
    m := Callback(env, 7)
    _ = SetProp(env, m, "to", Repeated(env, "".AsBytes(), "Z".AsBytes(), Cast[int](ChunkBytes), "".AsBytes()))
    r := CallJ(env, "stringify", [arr, m][..])
    // The text before the move: "[", the 20 quoted Strings joined by ",", "]"; then its first chunk replaced.
    var want: [6061]u8 = [0; 6061]
    var at := 0
    want[at] = 0x5B
    at += 1
    for i in 0..20 {
        if i > 0 {
            want[at] = 0x2C
            at += 1
        }
        want[at] = 0x22
        at += 1
        for _ in 0..300 {
            want[at] = 0x61
            at += 1
        }
        want[at] = 0x22
        at += 1
    }
    want[at] = 0x5D
    for j in 0..Cast[int](ChunkBytes) {
        want[j] = 0x5A
    }
    ck.That(Moved(env, m))
    ck.That(IsText(env, r, want[0..6061]))
}

test "L-389: JSON.stringify's output builder keeps its rope pieces in temporaries across chunks" (sys: &System) {
    Assert(try WithEnv(sys, ChunkMoves))
}

/// The parser's slow string path past several chunks, as a value and as a key: `{"(ab\t)*2500": 1}` parses (7,500
/// decoded bytes through the rooted builder) and stringifies back to its text; a control character after 6,000
/// decoded bytes is a SyntaxError, and the parse after it runs on a sound frame (Release checks LIFO).
LongStrings(env: mut runtime.Env, ck: mut string.Checks) {
    text := Repeated(env, "{\"".AsBytes(), "ab\\t".AsBytes(), 2500, "\":1}".AsBytes())
    o := CallJ(env, "parse", [text][..])
    ck.That(word.IsObject(o) && runtime.SameValueZero(env, CallJ(env, "stringify", [o][..]), text) == word.True)
    v := CallJ(env, "parse", [Repeated(env, "\"".AsBytes(), "ab\\t".AsBytes(), 2500, "\"".AsBytes())][..])
    want := Repeated(env, "".AsBytes(), "ab\t".AsBytes(), 2500, "".AsBytes())
    ck.That(word.IsString(v) && runtime.SameValueZero(env, v, want) == word.True)
    bad := Repeated(env, "\"".AsBytes(), "ab\\t".AsBytes(), 2000, [u8(0x01), 0x22][..])
    ck.That(Threw(env, CallJ(env, "parse", [bad][..]), realm.IntrinsicId.SyntaxErrorProto))
    ck.That(CallJ(env, "parse", [T(env, "[1]")][..]) != word.Exc)
    // A short escaped key takes the run buffer straight to an atom (no builder).
    short := CallJ(env, "parse", [T(env, "{\"a\\tb\":1}")][..])
    ck.That(runtime.SameValueZero(env, CallJ(env, "stringify", [short][..]), T(env, "{\"a\\tb\":1}")) == word.True)
}

test "L-389: JSON.parse's long strings and keys go through the rooted builder, its errors release it" (sys: &System) {
    Assert(try WithEnv(sys, LongStrings))
}

/// A token's source text past one read piece (Source's builder path): a 300-byte String element and a 300-digit
/// number, each read back through `context.source` (callback 0).
LongSources(env: mut runtime.Env, ck: mut string.Checks) {
    r := CallJ(env, "parse", [Repeated(env, "[\"".AsBytes(), "a".AsBytes(), 300, "\"]".AsBytes()), Callback(env, 0)][..])
    quoted := Repeated(env, "\"".AsBytes(), "a".AsBytes(), 300, "\"".AsBytes())
    ck.That(runtime.SameValueZero(env, array.GetIndex(env, r, 0), quoted) == word.True)
    digits := Repeated(env, "1".AsBytes(), "0".AsBytes(), 300, "".AsBytes())
    ck.That(runtime.SameValueZero(env, CallJ(env, "parse", [digits, Callback(env, 0)][..]), digits) == word.True)
}
test "L-389: a parse record's source text past one piece goes through the rooted builder" (sys: &System) {
    Assert(try WithEnv(sys, LongSources))
}
