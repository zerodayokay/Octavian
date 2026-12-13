// Why: Verifies `Array` constructor, statics (`isArray`, `of`, `from`), stack/queue mutators, `splice`, `reverse`, `fill`, `copyWithin`, `concat`, `slice`, and interrupt polls.
// What: Four `test` blocks covering packed, holey, and generic receivers, overlapping `copyWithin`, constructor/static error handling, and `TERM` polling.
// How: Invokes natives via `runtime.Call` over real frames in `tests_fixture` and checks element preservation, hole handling, and early termination.

import oct_heap.word
import oct_object.realm
import oct_object.string
import runtime

/// push, pop, shift and unshift on a packed array, a holey one and an ordinary array-like.
StackBody(env: mut runtime.Env, ck: mut string.Checks) {
    a := Arr(env, &[I(1), I(2)])
    ck.That(CallM(env, "push", a, &[I(3), I(4)]) == I(4) && Holds(env, a, &[I(1), I(2), I(3), I(4)]))
    ck.That(CallM(env, "pop", a, &None) == I(4) && Holds(env, a, &[I(1), I(2), I(3)]))
    ck.That(CallM(env, "shift", a, &None) == I(1) && Holds(env, a, &[I(2), I(3)]))
    ck.That(CallM(env, "unshift", a, &[I(0), I(1)]) == I(4) && Holds(env, a, &[I(0), I(1), I(2), I(3)]))
    // An empty array: pop and shift give undefined and keep length 0.
    e := Arr(env, &None)
    ck.That(CallM(env, "pop", e, &None) == word.Undefined && CallM(env, "shift", e, &None) == word.Undefined && Holds(env, e, &None))
    // A hole reads undefined (no prototype holds elements) and moves as a hole.
    h := Arr(env, &[word.Hole, I(2), word.Hole, I(4)])
    ck.That(CallM(env, "shift", h, &None) == word.Undefined && Holds(env, h, &[I(2), word.Hole, I(4)]))
    ck.That(CallM(env, "pop", h, &None) == I(4) && CallM(env, "pop", h, &None) == word.Undefined && Holds(env, h, &[I(2)]))
    // An ordinary object takes the generic steps: push sets "0" and "length".
    o := word.EncodeObjectUnchecked(NewObjOrZero(env))
    ck.That(CallM(env, "push", o, &[I(7), I(8)]) == I(2) && GetIndex(env, o, 1) == I(8) && runtime.GenericGetNamed(env, o, env.names.length) == I(2))
    ck.That(CallM(env, "shift", o, &None) == I(7) && GetIndex(env, o, 0) == I(8) && HasIndex(env, o, 1) == word.False)
    ck.That(CallM(env, "unshift", o, &[I(6)]) == I(2) && GetIndex(env, o, 0) == I(6) && GetIndex(env, o, 1) == I(8))
    ck.That(CallM(env, "pop", o, &None) == I(8) && runtime.GenericGetNamed(env, o, env.names.length) == I(1))
    // A run of pushes past the store's capacity keeps every element (amortised growth, E10).
    big := Arr(env, &None)
    for i in 0..10000 {
        _ = CallM(env, "push", big, &[I(Trunc[i32](i))])
    }
    ck.That(ArrayLen(env, word.RefIndex(big)) == 10000 && GetIndex(env, big, 9999) == I(9999) && GetIndex(env, big, 0) == I(0))
    // ToObject: undefined is a TypeError.
    ck.That(ThrewKind(env, CallM(env, "push", word.Undefined, &[I(1)]), false))
}

test "L1-72 push, pop, shift and unshift: packed, holey and generic receivers" (sys: &System) {
    Assert(try WithEnv(sys, StackBody))
}

/// An ordinary object over %Object.prototype%, or 0 when the fixture cannot make one (the checks then fail).
NewObjOrZero(env: mut runtime.Env): u32 {
    return NewPlain(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto)) else { 0 }
}

/// splice's removal, insertion and replacement; reverse, fill and copyWithin, holes included.
SpliceBody(env: mut runtime.Env, ck: mut string.Checks) {
    a := Arr(env, &[I(1), I(2), I(3), I(4), I(5)])
    r := CallM(env, "splice", a, &[I(1), I(2), I(9)])
    ck.That(Holds(env, r, &[I(2), I(3)]) && Holds(env, a, &[I(1), I(9), I(4), I(5)]))
    r2 := CallM(env, "splice", a, &[I(1), I(0), I(7), I(8)])
    ck.That(Holds(env, r2, &None) && Holds(env, a, &[I(1), I(7), I(8), I(9), I(4), I(5)]))
    r3 := CallM(env, "splice", a, &[I(-2)])
    ck.That(Holds(env, r3, &[I(4), I(5)]) && Holds(env, a, &[I(1), I(7), I(8), I(9)]))
    r4 := CallM(env, "splice", a, &None)
    ck.That(Holds(env, r4, &None) && Holds(env, a, &[I(1), I(7), I(8), I(9)]))
    // A hole among the removed elements stays a hole in the result.
    h := Arr(env, &[I(1), word.Hole, I(3)])
    ck.That(Holds(env, CallM(env, "splice", h, &[I(0), I(2)]), &[I(1), word.Hole]) && Holds(env, h, &[I(3)]))
    v := Arr(env, &[I(1), word.Hole, I(3), I(4)])
    ck.That(CallM(env, "reverse", v, &None) == v && Holds(env, v, &[I(4), I(3), word.Hole, I(1)]))
    f := Arr(env, &[I(1), I(2), I(3), I(4)])
    ck.That(CallM(env, "fill", f, &[I(0), I(1), I(3)]) == f && Holds(env, f, &[I(1), I(0), I(0), I(4)]))
    ck.That(CallM(env, "fill", f, &[I(5), I(-1)]) == f && Holds(env, f, &[I(1), I(0), I(0), I(5)]))
    c := Arr(env, &[I(1), I(2), I(3), I(4), I(5)])
    ck.That(CallM(env, "copyWithin", c, &[I(0), I(3)]) == c && Holds(env, c, &[I(4), I(5), I(3), I(4), I(5)]))
    // Overlapping with the target after the source copies backward (step 13).
    d := Arr(env, &[I(1), I(2), I(3), I(4), I(5)])
    ck.That(CallM(env, "copyWithin", d, &[I(1), I(0), I(3)]) == d && Holds(env, d, &[I(1), I(1), I(2), I(3), I(5)]))
}

test "L1-72 splice, reverse, fill and copyWithin" (sys: &System) {
    Assert(try WithEnv(sys, SpliceBody))
}

/// concat and slice, the constructor and the statics.
AccessorBody(env: mut runtime.Env, ck: mut string.Checks) {
    a := Arr(env, &[I(1), I(2)])
    b := Arr(env, &[I(3), word.Hole])
    ck.That(Holds(env, CallM(env, "concat", a, &[b, I(5)]), &[I(1), I(2), I(3), word.Hole, I(5)]))
    s := Arr(env, &[I(1), I(2), I(3), I(4)])
    ck.That(Holds(env, CallM(env, "slice", s, &[I(1), I(-1)]), &[I(2), I(3)]))
    ck.That(Holds(env, CallM(env, "slice", s, &None), &[I(1), I(2), I(3), I(4)]) && Holds(env, CallM(env, "slice", s, &[I(9)]), &None))
    array := env.realm.GetIntrinsic(realm.IntrinsicId.Array)
    ck.That(Holds(env, runtime.Call(env, array, word.Undefined, &[I(3)]), &[word.Hole, word.Hole, word.Hole]))
    ck.That(Holds(env, runtime.Construct(env, array, &[I(1), I(2)], array), &[I(1), I(2)]))
    ck.That(Holds(env, runtime.Construct(env, array, &[word.True], array), &[word.True]))
    ck.That(ThrewKind(env, runtime.Call(env, array, word.Undefined, &[I(-1)]), true))
    ck.That(ThrewKind(env, runtime.Call(env, array, word.Undefined, &[word.Box(1.5)]), true))
    ck.That(CallM(env, "isArray", word.Undefined, &[s]) == word.True && CallM(env, "isArray", word.Undefined, &[I(1)]) == word.False)
    ck.That(Holds(env, CallM(env, "of", word.Undefined, &[I(7), I(8)]), &[I(7), I(8)]))
    ck.That(Holds(env, CallM(env, "of", array, &[I(7)]), &[I(7)]))
    ck.That(Holds(env, CallM(env, "from", word.Undefined, &[s, Callback(env, 3)]), &[I(2), I(4), I(6), I(8)]))
    ck.That(ThrewKind(env, CallM(env, "from", word.Undefined, &[s, I(1)]), false))
    // A throwing mapper's exception passes through.
    ck.That(ThrewKind(env, CallM(env, "from", word.Undefined, &[s, Callback(env, 1)]), false))
}

test "L1-72 concat, slice, the Array constructor, isArray, of and from" (sys: &System) {
    Assert(try WithEnv(sys, AccessorBody))
}

/// With TERM raised, splice and fill on an array of 100,000 elements stop at their first poll (within 4,096
/// iterations) and return TERM, leaving the rest of the array untouched.
PollBody(env: mut runtime.Env, ck: mut string.Checks) {
    a := Arr(env, &None)
    for i in 0..100000 {
        _ = StoreElement(env, word.RefIndex(a), Trunc[u32](Cast[u64](i)), I(1))
    }
    ck.That(CallM(env, "fill", a, &[I(2)]) == a && GetIndex(env, a, 99999) == I(2))
    // The poll reads the agent's poke record; TERM is raised by the poke protocol and stays pending to
    // the end of the fixture, so the run-to-completion check comes first.
    runtime.RaiseTermForTest(&*env)
    ck.That(CallM(env, "fill", a, &[I(0)]) == word.Term && GetIndex(env, a, 5000) == I(2) && GetIndex(env, a, 0) == I(0))
    // Widening at a non-zero offset must leave the suffix unchanged too.
    ck.That(CallM(env, "fill", a, &[word.True, I(1)]) == word.Term)
    ck.That(GetIndex(env, a, 0) == I(0) && GetIndex(env, a, PollMask - 1) == word.True)
    ck.That(GetIndex(env, a, PollMask) == I(2) && GetIndex(env, a, 99999) == I(2))
    ck.That(CallM(env, "splice", a, &[I(0), I(100000)]) == word.Term && ArrayLen(env, word.RefIndex(a)) == 100000)
}

test "L1-72 BI3: splice and fill poll the interrupt word and stop at TERM" (sys: &System) {
    Assert(try WithEnv(sys, PollBody))
}
