// Why: Verifies `Array.prototype` iteration, search, `at`, `sort`/`toSorted`, `join`/`toString`/`toLocaleString`, by-copy methods, `flat`/`flatMap`, and interrupt termination.
// What: Six `test` blocks covering callback traversal, search edge cases, stable sort/comparator/holes, balanced-rope `join` & surrogates, stack-limited `flat`, and `TERM` polling.
// How: Executes native entry points through `runtime.Call` in `tests_fixture` and asserts exact results, exceptions, and interrupt-poll termination.

import oct_heap.word
import oct_object.string
import runtime

/// forEach, map, filter, some, every, reduce and reduceRight; a callback that shortens the array mid-walk.
IterBody(env: mut runtime.Env, ck: mut string.Checks) {
    a := Arr(env, [I(1), I(2), I(3), I(4)][..])
    ck.That(Holds(env, CallM(env, "map", a, [Callback(env, 3)][..]), [I(2), I(4), I(6), I(8)][..]))
    ck.That(Holds(env, CallM(env, "filter", a, [Callback(env, 2)][..]), [I(2), I(4)][..]))
    ck.That(CallM(env, "some", a, [Callback(env, 2)][..]) == word.True && CallM(env, "every", a, [Callback(env, 2)][..]) == word.False)
    ck.That(CallM(env, "forEach", a, [Callback(env, 0)][..]) == word.Undefined)
    odd := Arr(env, [I(1), I(3)][..])
    ck.That(CallM(env, "some", odd, [Callback(env, 2)][..]) == word.False)
    even := Arr(env, [I(2), I(4)][..])
    ck.That(CallM(env, "every", even, [Callback(env, 2)][..]) == word.True)
    // A hole is skipped: map leaves it a hole.
    h := Arr(env, [I(1), word.Hole, I(3)][..])
    ck.That(Holds(env, CallM(env, "map", h, [Callback(env, 3)][..]), [I(2), word.Hole, I(6)][..]))
    // A callback that sets the length to 2 at index 0: the walk sees no index past 1 (each element is re-read).
    m := Arr(env, [I(1), I(2), I(3), I(4)][..])
    ck.That(Holds(env, CallM(env, "map", m, [Callback(env, 4)][..]), [word.Undefined, word.Undefined, word.Hole, word.Hole][..]))
    // reduce and reduceRight, with and without an initial value; a hole is skipped.
    ck.That(CallM(env, "reduce", a, [Callback(env, 5)][..]) == I(10) && CallM(env, "reduce", a, [Callback(env, 5), I(10)][..]) == I(20))
    ck.That(CallM(env, "reduceRight", h, [Callback(env, 5)][..]) == I(4))
    ck.That(ThrewKind(env, CallM(env, "reduce", Arr(env, None[..]), [Callback(env, 5)][..]), false))
    // A throwing callback's exception passes through; a non-callable one is a TypeError.
    ck.That(ThrewKind(env, CallM(env, "forEach", a, [Callback(env, 1)][..]), false))
    ck.That(ThrewKind(env, CallM(env, "map", a, [I(1)][..]), false))
}

test "L1-73 forEach, map, filter, some, every, reduce and reduceRight" (sys: &System) {
    Assert(try WithEnv(sys, IterBody))
}

/// find, findIndex, findLast, findLastIndex, indexOf, lastIndexOf, includes and at.
SearchBody(env: mut runtime.Env, ck: mut string.Checks) {
    a := Arr(env, [I(1), I(2), I(3), I(4)][..])
    even := Callback(env, 2)
    ck.That(CallM(env, "find", a, [even][..]) == I(2) && CallM(env, "findIndex", a, [even][..]) == I(1))
    ck.That(CallM(env, "findLast", a, [even][..]) == I(4) && CallM(env, "findLastIndex", a, [even][..]) == I(3))
    odd := Arr(env, [I(1), I(3)][..])
    ck.That(CallM(env, "find", odd, [even][..]) == word.Undefined && CallM(env, "findLastIndex", odd, [even][..]) == I(-1))
    b := Arr(env, [I(1), I(2), I(3), I(2)][..])
    ck.That(CallM(env, "indexOf", b, [I(2)][..]) == I(1) && CallM(env, "indexOf", b, [I(2), I(2)][..]) == I(3))
    ck.That(CallM(env, "indexOf", b, [I(9)][..]) == I(-1) && CallM(env, "indexOf", b, [I(2), I(-1)][..]) == I(3))
    ck.That(CallM(env, "lastIndexOf", b, [I(2)][..]) == I(3) && CallM(env, "lastIndexOf", b, [I(2), I(2)][..]) == I(1))
    ck.That(CallM(env, "lastIndexOf", b, [I(1), I(-5)][..]) == I(-1))
    // NaN: includes finds it (SameValueZero), indexOf does not (IsStrictlyEqual); a hole is undefined to includes only.
    nan := Arr(env, [word.Box(0.0 / 0.0), word.Hole][..])
    ck.That(CallM(env, "includes", nan, [word.Box(0.0 / 0.0)][..]) == word.True && CallM(env, "indexOf", nan, [word.Box(0.0 / 0.0)][..]) == I(-1))
    ck.That(CallM(env, "includes", nan, [word.Undefined][..]) == word.True && CallM(env, "indexOf", nan, [word.Undefined][..]) == I(-1))
    // Strings compare by their code units, not their cells.
    strs := Arr(env, [S(env, "a"), NewString(env, "bc".AsBytes())][..])
    ck.That(CallM(env, "indexOf", strs, [NewString(env, "bc".AsBytes())][..]) == I(1))
    ck.That(CallM(env, "at", a, [I(-1)][..]) == I(4) && CallM(env, "at", a, [I(4)][..]) == word.Undefined && CallM(env, "at", a, [I(0)][..]) == I(1))
}

test "L1-73 find, findLast, indexOf, lastIndexOf, includes and at" (sys: &System) {
    Assert(try WithEnv(sys, SearchBody))
}

/// sort: the default String order, a comparator, stability, undefined and holes last, and toSorted.
SortBody(env: mut runtime.Env, ck: mut string.Checks) {
    ck.That(Holds(env, CallM(env, "sort", Arr(env, [I(3), I(1), I(2)][..]), None[..]), [I(1), I(2), I(3)][..]))
    ck.That(Holds(env, CallM(env, "sort", Arr(env, [I(10), I(9), I(1)][..]), None[..]), [I(1), I(10), I(9)][..]))
    // Stable: a comparator on the tens keeps 22 before 21 and 31 before 35.
    st := Arr(env, [I(31), I(22), I(35), I(21), I(12)][..])
    ck.That(Holds(env, CallM(env, "sort", st, [Callback(env, 6)][..]), [I(12), I(22), I(21), I(31), I(35)][..]))
    // undefined then holes go last.
    u := Arr(env, [I(3), word.Undefined, word.Hole, I(1)][..])
    ck.That(Holds(env, CallM(env, "sort", u, None[..]), [I(1), I(3), word.Undefined, word.Hole][..]))
    // 300 numbers in reverse sort by their Strings (the fixture's String heap is one 32 KiB nursery block, so the
    // keys stay few).
    big := Arr(env, None[..])
    for i in 0..300 {
        _ = StoreElement(env, word.RefIndex(big), Trunc[u32](Cast[u64](i)), I(Trunc[i32](299 - i)))
    }
    ck.That(CallM(env, "sort", big, None[..]) == big)
    ck.That(GetIndex(env, big, 0) == I(0) && GetIndex(env, big, 1) == I(1) && GetIndex(env, big, 2) == I(10) && GetIndex(env, big, 3) == I(100) && GetIndex(env, big, 4) == I(101) && GetIndex(env, big, 299) == I(99))
    // A large comparator sort stays stable: 3,000 values in 300 tens, each ten's values in their original order.
    st2 := Arr(env, None[..])
    for i in 0..3000 {
        _ = StoreElement(env, word.RefIndex(st2), Trunc[u32](Cast[u64](i)), I(Trunc[i32]((2999 - i) % 300 * 10 + i / 300)))
    }
    _ = CallM(env, "sort", st2, [Callback(env, 6)][..])
    var ordered := true
    for i in 1..3000 {
        x := word.UnboxInt32(GetIndex(env, st2, Cast[u64](i - 1)))
        y := word.UnboxInt32(GetIndex(env, st2, Cast[u64](i)))
        if x / 10 > y / 10 || (x / 10 == y / 10 && x % 10 >= y % 10) {
            ordered = false
        }
    }
    ck.That(ordered)
    ck.That(ThrewKind(env, CallM(env, "sort", st, [I(1)][..]), false) && ThrewKind(env, CallM(env, "sort", st, [Callback(env, 1)][..]), false))
    // toSorted reads holes as undefined and leaves the array as it was.
    t := Arr(env, [I(3), word.Hole, I(1)][..])
    ck.That(Holds(env, CallM(env, "toSorted", t, None[..]), [I(1), I(3), word.Undefined][..]) && Holds(env, t, [I(3), word.Hole, I(1)][..]))
}

test "L1-73 sort and toSorted: String order, comparator, stability, undefined and holes" (sys: &System) {
    Assert(try WithEnv(sys, SortBody))
}

/// join, toString and toLocaleString; a long join; a surrogate pair split across two elements.
JoinBody(env: mut runtime.Env, ck: mut string.Checks) {
    a := Arr(env, [I(1), S(env, "a"), word.Undefined, word.Null, I(2)][..])
    ck.That(IsText(env, CallM(env, "join", a, [S(env, "-")][..]), "1-a---2".AsBytes()))
    ck.That(IsText(env, CallM(env, "join", a, None[..]), "1,a,,,2".AsBytes()))
    nested := Arr(env, [I(1), Arr(env, [I(2), I(3)][..])][..])
    ck.That(IsText(env, CallM(env, "join", nested, None[..]), "1,2,3".AsBytes()) && IsText(env, CallM(env, "toString", nested, None[..]), "1,2,3".AsBytes()))
    ck.That(IsText(env, CallM(env, "toLocaleString", Arr(env, None[..]), None[..]), "".AsBytes()))
    // 10,000 elements: the balanced rope holds every unit.
    big := Arr(env, None[..])
    for i in 0..10000 {
        _ = StoreElement(env, word.RefIndex(big), Trunc[u32](Cast[u64](i)), S(env, "abc"))
    }
    j := CallM(env, "join", big, [S(env, "")][..])
    ck.That(word.IsString(j) && env.s.Cells().Units(word.RefIndex(j)) == 30000)
    // A lone high surrogate then a lone low one join into one UTF-16 pair.
    hi := NewString(env, [u8(0xED), 0xA0, 0xBD][..])
    lo := NewString(env, [u8(0xED), 0xB8, 0x80][..])
    ck.That(IsText(env, CallM(env, "join", Arr(env, [hi, lo][..]), [S(env, "")][..]), [u8(0xF0), 0x9F, 0x98, 0x80][..]))
}

test "L1-73 join, toString and toLocaleString" (sys: &System) {
    Assert(try WithEnv(sys, JoinBody))
}

/// toReversed, toSpliced, with, flat and flatMap; a deeply nested array throws `RangeError`.
CopyBody(env: mut runtime.Env, ck: mut string.Checks) {
    ck.That(Holds(env, CallM(env, "toReversed", Arr(env, [I(1), word.Hole, I(3)][..]), None[..]), [I(3), word.Undefined, I(1)][..]))
    a := Arr(env, [I(1), I(2), I(3)][..])
    ck.That(Holds(env, CallM(env, "toSpliced", a, [I(1), I(1), I(9), I(8)][..]), [I(1), I(9), I(8), I(3)][..]) && Holds(env, a, [I(1), I(2), I(3)][..]))
    ck.That(Holds(env, CallM(env, "toSpliced", a, [I(-1)][..]), [I(1), I(2)][..]))
    ck.That(Holds(env, CallM(env, "with", a, [I(-1), I(9)][..]), [I(1), I(2), I(9)][..]) && ThrewKind(env, CallM(env, "with", a, [I(3), I(0)][..]), true))
    inner := Arr(env, [I(3), Arr(env, [I(4)][..])][..])
    deep := Arr(env, [I(1), Arr(env, [I(2), inner][..])][..])
    one := CallM(env, "flat", deep, None[..])
    ck.That(ArrayLen(env, word.RefIndex(one)) == 3 && GetIndex(env, one, 1) == I(2) && GetIndex(env, one, 2) == inner)
    ck.That(Holds(env, CallM(env, "flat", deep, [word.Box(1.0 / 0.0)][..]), [I(1), I(2), I(3), I(4)][..]))
    ck.That(Holds(env, CallM(env, "flatMap", Arr(env, [Arr(env, [I(1)][..]), Arr(env, [I(2), I(3)][..])][..]), [Callback(env, 0)][..]), [I(1), I(2), I(3)][..]))
    // 200,000 levels of nesting: flat(Infinity) throws a RangeError before the native stack runs out.
    var nest := Arr(env, [I(0)][..])
    for _ in 0..200000 {
        nest = Arr(env, [nest][..])
    }
    ck.That(ThrewKind(env, CallM(env, "flat", nest, [word.Box(1.0 / 0.0)][..]), true))
}

test "L1-73 toReversed, toSpliced, with, flat and flatMap; deep nesting is a RangeError" (sys: &System) {
    Assert(try WithEnv(sys, CopyBody))
}

/// With TERM raised, sort, join and indexOf over 100,000 elements stop at a poll and return TERM (join over
/// holes, so the separators alone fill the fixture's small String heap).
PollBody73(env: mut runtime.Env, ck: mut string.Checks) {
    a := Arr(env, None[..])
    for i in 0..100000 {
        _ = StoreElement(env, word.RefIndex(a), Trunc[u32](Cast[u64](i)), I(Trunc[i32](i)))
    }
    ck.That(CallM(env, "indexOf", a, [I(99999)][..]) == I(99999))
    // The poll reads the agent's poke record; TERM is raised by the poke protocol and stays pending to
    // the end of the fixture, so the run-to-completion check comes first.
    runtime.RaiseTermForTest(&*env)
    ck.That(CallM(env, "sort", a, None[..]) == word.Term && GetIndex(env, a, 2) == I(2))
    holes := Arr(env, None[..])
    _ = SetLength(env, holes, 100000)
    ck.That(CallM(env, "join", holes, None[..]) == word.Term)
    ck.That(CallM(env, "indexOf", a, [I(-5)][..]) == word.Term)
}

test "L1-73 BI3: sort, join and indexOf poll the interrupt word and stop at TERM" (sys: &System) {
    Assert(try WithEnv(sys, PollBody73))
}
