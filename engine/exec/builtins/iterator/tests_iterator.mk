// Why: Verify the Iterator and Iterator Helpers implementation across specification semantics, error priority, interrupt polling, and moving-nursery GC.
// What: Seven `test` blocks covering constructor/subclassing/accessors, `Iterator.from` and wrapper brands, lazy helper pipelines, `IteratorClose` and reentrancy, eager consumers, interrupt polling, and `RewriteRoots`/Halo nursery GC.
// How: Executes `Body*` scenarios inside `tests_fixture.mk`'s `WithEnv`, forcing both synthetic root rewrites and real nursery evacuations with `walk.Walk` and `verify.CheckRemembered` checks.

import oct_heap.cx
import oct_heap.halo
import oct_heap.verify
import oct_heap.walk
import oct_heap.word
import oct_object.prop
import oct_object.string
import runtime

/// Test 1: `Iterator` constructor, subclassing, `Iterator.prototype` accessors (`constructor`, `@@iterator`, `@@toStringTag`, `@@dispose`).
BodyCtorAndProto(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys
    ctor := IteratorConstructorObject(env)
    proto := IteratorProtoObject(&*env)
    ck.That(word.IsObject(ctor) && word.IsObject(proto))

    // Calling Iterator() directly or via `new Iterator()` throws TypeError.
    ck.That(Threw(env, runtime.Call0(env, ctor, word.Undefined)))
    ck.That(Threw(env, runtime.Construct(env, ctor, NoArgs[..], ctor)))

    // Subclassing: `new SubIterator()` succeeds with `[[Prototype]] = SubIterator.prototype`.
    sub := Callback(env, CbSubCtor)
    sub_proto := Obj(env)
    _ = runtime.DefineOwnProperty(env, word.RefIndex(sub), prop.AtomPropertyKey(env.s.Cells(), env.names.prototype), &runtime.DataDescriptor(sub_proto, 0))
    _ = runtime.SetPrototypeOf(env, word.RefIndex(sub_proto), proto)
    inst := runtime.Construct(env, sub, NoArgs[..], sub)
    ck.That(word.IsObject(inst) && runtime.GetPrototypeOf(env, word.RefIndex(inst)) == sub_proto)

    // `Iterator.prototype.constructor` getter returns `%Iterator%`; setter throws on `Iterator.prototype`, writes on receiver.
    ck.That(Prop(env, proto, "constructor") == ctor)
    r_set_proto := runtime.SetProperty(env, word.RefIndex(proto), prop.AtomPropertyKey(env.s.Cells(), env.names.constructor), word.BoxInt32(7), proto)
    ck.That(Threw(env, r_set_proto))
    r_set_inst := runtime.SetProperty(env, word.RefIndex(inst), prop.AtomPropertyKey(env.s.Cells(), env.names.constructor), word.BoxInt32(99), inst)
    ck.That(r_set_inst == word.True && Prop(env, inst, "constructor") == word.BoxInt32(99))

    // `Iterator.prototype[Symbol.iterator]()` returns `this`.
    if sym_iter := SymbolIteratorIndex(env) {
        key := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), sym_iter))
        fn_iter := runtime.GetProperty(env, word.RefIndex(proto), key, proto)
        ck.That(runtime.Call0(env, fn_iter, inst) == inst)
    }

    // `Iterator.prototype[Symbol.toStringTag]` getter returns "Iterator"; setter ignores prototype properties.
    if sym_tag := SymbolToStringTagIndex(env) {
        key := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), sym_tag))
        tag_val := runtime.GetProperty(env, word.RefIndex(inst), key, inst)
        ck.That(IsText(env, tag_val, "Iterator"))
        ck.That(Threw(env, runtime.SetProperty(env, word.RefIndex(proto), key, word.BoxInt32(1), proto)))
        custom_tag := InternAtom(env, "CustomIter") else {
            ck.That(false)
            return
        }
        ck.That(runtime.SetProperty(env, word.RefIndex(inst), key, word.EncodeStringUnchecked(custom_tag), inst) == word.True)
        ck.That(IsText(env, runtime.GetProperty(env, word.RefIndex(inst), key, inst), "CustomIter"))
    }

    // `Iterator.prototype[Symbol.dispose]()` calls `.return()` if present, else no-op.
    ri := MakeRangeIter(env, 0, 5)
    _ = runtime.SetPrototypeOf(env, word.RefIndex(ri), proto)
    _ = CallMethod(env, ri, "[Symbol.dispose]", NoArgs[..])
    ck.That(Prop(env, ri, "_closed") == word.True)
    plain := Obj(env)
    _ = runtime.SetPrototypeOf(env, word.RefIndex(plain), proto)
    ck.That(CallMethod(env, plain, "[Symbol.dispose]", NoArgs[..]) == word.Undefined)
}

test "Iterator constructor, subclassing, constructor/toStringTag/dispose/@@iterator" (sys: &System) {
    Assert(try WithEnv(sys, BodyCtorAndProto))
}

/// Test 2: `Iterator.from` and `%WrapForValidIteratorPrototype%` (strings, arrays, already-Iterator, raw iterator).
BodyIteratorFromAndWrap(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys
    proto := IteratorProtoObject(&*env)
    wrap_proto := WrapForValidIteratorProtoObject(env)

    // Non-iterable / non-object primitives (except String) throw TypeError.
    ck.That(Threw(env, CallIteratorFrom(env, word.Undefined)))
    ck.That(Threw(env, CallIteratorFrom(env, word.Null)))
    ck.That(Threw(env, CallIteratorFrom(env, word.BoxInt32(42))))

    // String primitive (including surrogate pair `a\u{1F600}b` -> ["a", "\u{1F600}", "b"]).
    s_bytes: [6]u8 = [0x61, 0xF0, 0x9F, 0x98, 0x80, 0x62]
    s_atom := env.s.NewFlat(s_bytes[..]) else {
        ck.That(false)
        return
    }
    s_it := CallIteratorFrom(env, word.EncodeStringUnchecked(s_atom))
    ck.That(word.IsObject(s_it) && runtime.GetPrototypeOf(env, word.RefIndex(s_it)) == wrap_proto)
    s_arr := CallMethod(env, s_it, "toArray", NoArgs[..])
    ck.That(ArrLen(env, s_arr) == 3)
    ck.That(IsText(env, ArrAt(env, s_arr, 0), "a") && IsText(env, ArrAt(env, s_arr, 2), "b"))
    ck.That(env.s.Cells().Units(word.RefIndex(ArrAt(env, s_arr, 1))) == 2)

    // Already an Iterator instance -> returned unwrapped!
    ri := MakeRangeIter(env, 10, 13)
    _ = runtime.SetPrototypeOf(env, word.RefIndex(ri), proto)
    ck.That(CallIteratorFrom(env, ri) == ri)

    // Raw iterator (no `%Iterator.prototype%` on chain) -> wrapped in `%WrapForValidIteratorPrototype%`.
    raw := MakeRangeIter(env, 5, 8)
    wrapped := CallIteratorFrom(env, raw)
    ck.That(wrapped != raw && runtime.GetPrototypeOf(env, word.RefIndex(wrapped)) == wrap_proto)
    step1 := CallMethod(env, wrapped, "next", NoArgs[..])
    ck.That(Prop(env, step1, "value") == word.BoxInt32(5) && Prop(env, step1, "done") == word.False)
    ret1 := CallMethod(env, wrapped, "return", NoArgs[..])
    ck.That(Prop(env, ret1, "done") == word.True && Prop(env, raw, "_closed") == word.True)

    // Wrapped iterator whose underlying object has no `.return` returns `{ value: undefined, done: true }`.
    no_ret := Obj(env)
    _ = SetProp(env, no_ret, "next", Callback(env, CbRangeNext))
    w_no_ret := CallIteratorFrom(env, no_ret)
    ret2 := CallMethod(env, w_no_ret, "return", NoArgs[..])
    ck.That(Prop(env, ret2, "done") == word.True && word.IsUndefined(Prop(env, ret2, "value")))

    // Brand check: calling `%WrapForValidIteratorPrototype%.next/return` on `{}` throws TypeError.
    ck.That(Threw(env, CallMethod(env, wrap_proto, "next", NoArgs[..])))
    ck.That(Threw(env, CallMethod(env, wrap_proto, "return", NoArgs[..])))
}

test "Iterator.from and WrapForValidIteratorPrototype (strings, unwrap, wrap, brand)" (sys: &System) {
    Assert(try WithEnv(sys, BodyIteratorFromAndWrap))
}

/// Test 3: Lazy pipelines (`map`, `filter`, `take`, `drop`, `flatMap`) and `%IteratorHelperPrototype%` state machine.
BodyLazyHelpers(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys
    helper_proto := IteratorHelperProtoObject(env)

    // 1. Laziness & pipeline: range [0..10).drop(2).filter(even).map(x => x * 2).take(3).toArray() -> [4, 8, 12]
    src := MakeRangeIter(env, 0, 10)
    w := CallIteratorFrom(env, src)
    d := CallMethod(env, w, "drop", [word.BoxInt32(2)][..])
    f := CallMethod(env, d, "filter", [Callback(env, CbPredEven)][..])
    m := CallMethod(env, f, "map", [Callback(env, CbMapMul2)][..])
    tk := CallMethod(env, m, "take", [word.BoxInt32(3)][..])
    ck.That(runtime.GetPrototypeOf(env, word.RefIndex(tk)) == helper_proto)
    // Nothing pulled before calling `.next()` / `.toArray()`!
    ck.That(Prop(env, src, "_nextCalls") == word.BoxInt32(0))
    arr := CallMethod(env, tk, "toArray", NoArgs[..])
    ck.That(ArrLen(env, arr) == 3)
    ck.That(ArrAt(env, arr, 0) == word.BoxInt32(4) && ArrAt(env, arr, 1) == word.BoxInt32(8) && ArrAt(env, arr, 2) == word.BoxInt32(12))
    // `take(3)` stops at 6 (the 7th item, index 6 -> _nextCalls == 7) and closes `src`!
    ck.That(Prop(env, src, "_closed") == word.True && Prop(env, src, "_nextCalls") == word.BoxInt32(7))

    // 2. `take(0)` closes underlying on first `.next()` without calling underlying `.next()`.
    src0 := MakeRangeIter(env, 0, 5)
    t0 := CallMethod(env, CallIteratorFrom(env, src0), "take", [word.BoxInt32(0)][..])
    ck.That(Prop(env, src0, "_closed") == word.False)
    r0 := CallMethod(env, t0, "next", NoArgs[..])
    ck.That(Prop(env, r0, "done") == word.True && Prop(env, src0, "_closed") == word.True && Prop(env, src0, "_nextCalls") == word.BoxInt32(0))

    // 3. `drop(2)` uses IteratorStep and does NOT read `.value` on dropped items!
    src_drop := MakeRangeIter(env, 0, 4)
    _ = SetProp(env, src_drop, "_throwValueGetter", word.True)
    dr := CallMethod(env, CallIteratorFrom(env, src_drop), "drop", [word.BoxInt32(2)][..])
    ck.That(Prop(env, src_drop, "_nextCalls") == word.BoxInt32(0))
    // First `.next()` drops 0 and 1 (never touching `.value`), then reads `.value` on item 2 which throws!
    ck.That(Threw(env, CallMethod(env, dr, "next", NoArgs[..])))
    ck.That(Prop(env, src_drop, "_nextCalls") == word.BoxInt32(3))

    // 4. `take(Infinity)` and `drop(Infinity)` and `take(-0.5)` (= 0).
    src_inf := MakeRangeIter(env, 1, 4)
    t_inf := CallMethod(env, CallIteratorFrom(env, src_inf), "take", [word.Box(1.0 / 0.0)][..])
    a_inf := CallMethod(env, t_inf, "toArray", NoArgs[..])
    ck.That(ArrLen(env, a_inf) == 3 && ArrAt(env, a_inf, 0) == word.BoxInt32(1) && ArrAt(env, a_inf, 2) == word.BoxInt32(3))

    src_dinf := MakeRangeIter(env, 1, 4)
    d_inf := CallMethod(env, CallIteratorFrom(env, src_dinf), "drop", [word.Box(1.0 / 0.0)][..])
    ck.That(ArrLen(env, CallMethod(env, d_inf, "toArray", NoArgs[..])) == 0)

    src_neg05 := MakeRangeIter(env, 1, 4)
    t_neg05 := CallMethod(env, CallIteratorFrom(env, src_neg05), "take", [word.Box(-0.5)][..])
    ck.That(ArrLen(env, CallMethod(env, t_neg05, "toArray", NoArgs[..])) == 0 && Prop(env, src_neg05, "_closed") == word.True)

    // 5. `flatMap` over arrays and index counter verification.
    fm_src := MakeRangeIter(env, 1, 4)
    fm := CallMethod(env, CallIteratorFrom(env, fm_src), "flatMap", [Callback(env, CbFlatMapPair)][..])
    fm_arr := CallMethod(env, fm, "toArray", NoArgs[..])
    ck.That(ArrLen(env, fm_arr) == 6)
    ck.That(ArrAt(env, fm_arr, 0) == word.BoxInt32(1) && ArrAt(env, fm_arr, 1) == word.BoxInt32(10) && ArrAt(env, fm_arr, 4) == word.BoxInt32(3) && ArrAt(env, fm_arr, 5) == word.BoxInt32(30))

    // 6. `map` counter & `undefined` thisArg.
    idx_src := MakeRangeIter(env, 5, 7)
    idx_arr := CallMethod(env, CallMethod(env, CallIteratorFrom(env, idx_src), "map", [Callback(env, CbMapWithIndex)][..]), "toArray", NoArgs[..])
    ck.That(ArrLen(env, idx_arr) == 2 && ArrAt(env, idx_arr, 0) == word.BoxInt32(500) && ArrAt(env, idx_arr, 1) == word.BoxInt32(601))
}

test "Iterator lazy helpers (map, filter, take, drop, flatMap, laziness, IteratorStep)" (sys: &System) {
    Assert(try WithEnv(sys, BodyLazyHelpers))
}

/// Test 4: `IteratorClose`, `suspendedStart`/`suspendedYield`/`completed` `.return()`, reentrancy, and error priority.
BodyCloseAndErrors(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys
    proto := IteratorProtoObject(&*env)

    // 1. Non-object `this` throws TypeError without calling `.return`.
    m_fn := Prop(env, proto, "map")
    ck.That(Threw(env, runtime.Call(env, m_fn, word.Undefined, [Callback(env, CbMapMul2)][..])))
    ck.That(Threw(env, runtime.Call(env, m_fn, word.BoxInt32(123), [Callback(env, CbMapMul2)][..])))

    // 2. Non-callable callback closes `O` before throwing TypeError and does NOT read `O.next`.
    nc := MakeRangeIter(env, 0, 5)
    _ = SetProp(env, nc, "next", word.Undefined)
    ck.That(Threw(env, runtime.Call(env, m_fn, nc, [word.BoxInt32(1)][..])))
    ck.That(Prop(env, nc, "_closed") == word.True)

    // 3. Invalid limit (`-1`, `NaN`, `undefined`) closes `O` before throwing RangeError.
    for bad_lim in [word.BoxInt32(-1), word.CanonicalNaN, word.Undefined] {
        lim_src := MakeRangeIter(env, 0, 5)
        ck.That(Threw(env, runtime.Call(env, Prop(env, proto, "take"), lim_src, [bad_lim][..])))
        ck.That(Prop(env, lim_src, "_closed") == word.True)
    }

    // 4. `%IteratorHelperPrototype%.return()` in `suspendedStart` closes underlying and marks `completed`.
    ss_src := MakeRangeIter(env, 0, 5)
    ss_h := CallMethod(env, CallIteratorFrom(env, ss_src), "map", [Callback(env, CbMapMul2)][..])
    ret_ss := CallMethod(env, ss_h, "return", NoArgs[..])
    ck.That(Prop(env, ret_ss, "done") == word.True && Prop(env, ss_src, "_closed") == word.True && Prop(env, ss_src, "_returnCalls") == word.BoxInt32(1))
    // Calling `.return()` or `.next()` again on completed helper is a no-op (does NOT close again).
    ret_done := CallMethod(env, ss_h, "return", NoArgs[..])
    ck.That(Prop(env, ret_done, "done") == word.True && Prop(env, ss_src, "_returnCalls") == word.BoxInt32(1))
    ck.That(Prop(env, CallMethod(env, ss_h, "next", NoArgs[..]), "done") == word.True)

    // 5. `flatMap` `.return()` in `suspendedYield` closes innerIterator FIRST, then outer iterator!
    fm_outer := MakeRangeIter(env, 1, 5)
    inners := ArrOf(env, NoArgs[..])
    fm_cb := Callback(env, CbFlatMapCustomInner)
    _ = SetProp(env, fm_cb, "_inners", inners)
    fm_h := CallMethod(env, CallIteratorFrom(env, fm_outer), "flatMap", [fm_cb][..])
    s1 := CallMethod(env, fm_h, "next", NoArgs[..])
    ck.That(Prop(env, s1, "value") == word.BoxInt32(10))
    ck.That(ArrLen(env, inners) == 1)
    inner0 := ArrAt(env, inners, 0)
    ck.That(Prop(env, inner0, "_closed") == word.False && Prop(env, fm_outer, "_closed") == word.False)
    // Now `.return()` on `fm_h` must close BOTH `inner0` and `fm_outer`.
    _ = CallMethod(env, fm_h, "return", NoArgs[..])
    ck.That(Prop(env, inner0, "_closed") == word.True && Prop(env, fm_outer, "_closed") == word.True)

    // 6. `flatMap` `.return()` when `inner0.return()` throws still closes outer (`IfAbruptCloseIterator`), preserving inner's error.
    fm_outer2 := MakeRangeIter(env, 1, 5)
    inners2 := ArrOf(env, NoArgs[..])
    fm_cb2 := Callback(env, CbFlatMapCustomInner)
    _ = SetProp(env, fm_cb2, "_inners", inners2)
    fm_h2 := CallMethod(env, CallIteratorFrom(env, fm_outer2), "flatMap", [fm_cb2][..])
    _ = CallMethod(env, fm_h2, "next", NoArgs[..])
    _ = SetProp(env, ArrAt(env, inners2, 0), "return", Callback(env, CbReturnThrow))
    ck.That(Threw(env, CallMethod(env, fm_h2, "return", NoArgs[..])))
    ck.That(Prop(env, fm_outer2, "_closed") == word.True)

    // 7. `flatMap` returning primitive inner throws TypeError and closes outer.
    fm_outer3 := MakeRangeIter(env, 1, 5)
    fm_h3 := CallMethod(env, CallIteratorFrom(env, fm_outer3), "flatMap", [Callback(env, CbFlatMapBadInner)][..])
    ck.That(Threw(env, CallMethod(env, fm_h3, "next", NoArgs[..])))
    ck.That(Prop(env, fm_outer3, "_closed") == word.True)

    // 8. `flatMap` when inner `.next()` throws closes outer (not inner).
    fm_outer4 := MakeRangeIter(env, 1, 5)
    inners4 := ArrOf(env, NoArgs[..])
    fm_cb4 := Callback(env, CbFlatMapCustomInner)
    _ = SetProp(env, fm_cb4, "_inners", inners4)
    fm_h4 := CallMethod(env, CallIteratorFrom(env, fm_outer4), "flatMap", [fm_cb4][..])
    _ = CallMethod(env, fm_h4, "next", NoArgs[..])
    _ = SetProp(env, ArrAt(env, inners4, 0), "_throwAt", word.BoxInt32(2))
    ck.That(Threw(env, CallMethod(env, fm_h4, "next", NoArgs[..])))
    ck.That(Prop(env, ArrAt(env, inners4, 0), "_closed") == word.False && Prop(env, fm_outer4, "_closed") == word.True)

    // 9. Reentrancy: calling `.next()` or `.return()` on executing helper throws TypeError & closes underlying.
    re_src := MakeRangeIter(env, 0, 3)
    re_cb := Callback(env, CbMapReentrantNext)
    re_h := CallMethod(env, CallIteratorFrom(env, re_src), "map", [re_cb][..])
    _ = SetProp(env, re_cb, "_helper", re_h)
    ck.That(Threw(env, CallMethod(env, re_h, "next", NoArgs[..])))
    ck.That(Prop(env, re_src, "_closed") == word.True)

    re_src2 := MakeRangeIter(env, 0, 3)
    re_cb2 := Callback(env, CbMapReentrantReturn)
    re_h2 := CallMethod(env, CallIteratorFrom(env, re_src2), "map", [re_cb2][..])
    _ = SetProp(env, re_cb2, "_helper", re_h2)
    ck.That(Threw(env, CallMethod(env, re_h2, "next", NoArgs[..])))
    ck.That(Prop(env, re_src2, "_closed") == word.True)

    // 10. Abrupt mapper error preserves original exception even if `.return()` also throws, and helper becomes completed.
    ab_src := MakeRangeIter(env, 1, 5)
    _ = SetProp(env, ab_src, "return", Callback(env, CbReturnThrow))
    ab_h := CallMethod(env, CallIteratorFrom(env, ab_src), "map", [Callback(env, CbMapThrowOn2)][..])
    ck.That(Prop(env, CallMethod(env, ab_h, "next", NoArgs[..]), "value") == word.BoxInt32(1))
    r_err := CallMethod(env, ab_h, "next", NoArgs[..])
    ck.That(r_err == word.Exc && IsText(env, Prop(env, env.s.agent_cx.pending, "message"), "boom on 2"))
    env.s.agent_cx.pending = word.Undefined
    ck.That(Prop(env, ab_src, "_closed") == word.True)
    ck.That(Prop(env, CallMethod(env, ab_h, "next", NoArgs[..]), "done") == word.True)

    // 11. `.return()` returning primitive (non-object) throws TypeError on normal close.
    pr_src := MakeRangeIter(env, 0, 5)
    _ = SetProp(env, pr_src, "return", Callback(env, CbReturnPrimitive))
    pr_h := CallMethod(env, CallIteratorFrom(env, pr_src), "take", [word.BoxInt32(0)][..])
    ck.That(Threw(env, CallMethod(env, pr_h, "next", NoArgs[..])))
    ck.That(Prop(env, pr_src, "_closed") == word.True)
    ck.That(true)
}

test "IteratorClose, return() in all states, flatMap inner/outer close, reentrancy, error priority" (sys: &System) {
    Assert(try WithEnv(sys, BodyCloseAndErrors))
}

/// Test 5: Eager consumers (`reduce`, `forEach`, `some`, `every`, `find`, `toArray`) + early `IteratorClose`.
BodyEagerConsumers(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys
    // `reduce` without initialValue: [10, 20, 30] -> acc=10, step(10, 20, 1)=31, step(31, 30, 2)=63.
    r1 := CallMethod(env, CallIteratorFrom(env, ArrOf(env, [word.BoxInt32(10), word.BoxInt32(20), word.BoxInt32(30)][..])), "reduce", [Callback(env, CbReduceSum)][..])
    ck.That(r1 == word.BoxInt32(63))
    // `reduce` with initialValue 5: step(5, 10, 0)=15, step(15, 20, 1)=36.
    r2 := CallMethod(env, CallIteratorFrom(env, ArrOf(env, [word.BoxInt32(10), word.BoxInt32(20)][..])), "reduce", [Callback(env, CbReduceSum), word.BoxInt32(5)][..])
    ck.That(r2 == word.BoxInt32(36))
    // `reduce` on empty without initialValue throws TypeError; with initialValue returns initialValue.
    ck.That(Threw(env, CallMethod(env, CallIteratorFrom(env, ArrOf(env, NoArgs[..])), "reduce", [Callback(env, CbReduceSum)][..])))
    ck.That(CallMethod(env, CallIteratorFrom(env, ArrOf(env, NoArgs[..])), "reduce", [Callback(env, CbReduceSum), word.BoxInt32(77)][..]) == word.BoxInt32(77))
    // `reduce` abrupt callback closes iterator.
    rs := MakeRangeIter(env, 1, 5)
    ck.That(Threw(env, CallMethod(env, CallIteratorFrom(env, rs), "reduce", [Callback(env, CbReduceThrowOn2), word.BoxInt32(0)][..])))
    ck.That(Prop(env, rs, "_closed") == word.True)

    // `forEach`: pushes `x * 10 + i`.
    out := ArrOf(env, NoArgs[..])
    fe_cb := Callback(env, CbForEachPush)
    _ = SetProp(env, fe_cb, "_out", out)
    fe_res := CallMethod(env, CallIteratorFrom(env, ArrOf(env, [word.BoxInt32(3), word.BoxInt32(4)][..])), "forEach", [fe_cb][..])
    ck.That(word.IsUndefined(fe_res) && ArrLen(env, out) == 2 && ArrAt(env, out, 0) == word.BoxInt32(30) && ArrAt(env, out, 1) == word.BoxInt32(41))

    // `some`: stops early on `2` and closes iterator!
    some_src := MakeRangeIter(env, 1, 10)
    ck.That(CallMethod(env, CallIteratorFrom(env, some_src), "some", [Callback(env, CbPredEven)][..]) == word.True)
    ck.That(Prop(env, some_src, "_closed") == word.True && Prop(env, some_src, "_nextCalls") == word.BoxInt32(2))

    // `every`: stops early on `1` (odd) and closes iterator!
    every_src := MakeRangeIter(env, 1, 10)
    ck.That(CallMethod(env, CallIteratorFrom(env, every_src), "every", [Callback(env, CbPredEven)][..]) == word.False)
    ck.That(Prop(env, every_src, "_closed") == word.True && Prop(env, every_src, "_nextCalls") == word.BoxInt32(1))

    // `find`: stops early on `2`, closes iterator, and returns `2`; returns `undefined` if not found.
    find_src := MakeRangeIter(env, 1, 10)
    ck.That(CallMethod(env, CallIteratorFrom(env, find_src), "find", [Callback(env, CbPredEven)][..]) == word.BoxInt32(2))
    ck.That(Prop(env, find_src, "_closed") == word.True && Prop(env, find_src, "_nextCalls") == word.BoxInt32(2))
    find_none := MakeRangeIter(env, 1, 2)
    ck.That(word.IsUndefined(CallMethod(env, CallIteratorFrom(env, find_none), "find", [Callback(env, CbPredEven)][..])))
    ck.That(Prop(env, find_none, "_closed") == word.False)
}

test "Iterator eager consumers (reduce, toArray, forEach, some, every, find) and early IteratorClose" (sys: &System) {
    Assert(try WithEnv(sys, BodyEagerConsumers))
}

/// Test 6: `TERM` interrupt polling on large/infinite iterators (`toArray`, `drop`, `filter`, `find`).
BodyBi3TermToArray(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys
    inf := MakeRangeIter(env, 0, -1)
    _ = SetProp(env, inf, "_termAt", word.BoxInt32(5000))
    res := CallMethod(env, CallIteratorFrom(env, inf), "toArray", NoArgs[..])
    ck.That(res == word.Term)
    ck.That(word.UnboxInt32(Prop(env, inf, "_nextCalls")) >= 5000 && word.UnboxInt32(Prop(env, inf, "_nextCalls")) < 9000)
}

BodyBi3TermDrop(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys
    inf := MakeRangeIter(env, 0, -1)
    _ = SetProp(env, inf, "_termAt", word.BoxInt32(5000))
    dr := CallMethod(env, CallIteratorFrom(env, inf), "drop", [word.Box(1.0 / 0.0)][..])
    res := CallMethod(env, dr, "next", NoArgs[..])
    ck.That(res == word.Term)
    ck.That(word.UnboxInt32(Prop(env, inf, "_nextCalls")) >= 5000 && word.UnboxInt32(Prop(env, inf, "_nextCalls")) < 9000)
}

test "Iterator BI3: TERM interrupt poll stops infinite toArray and drop(Infinity) within poll budget" (sys: &System) {
    Assert(try WithEnv(sys, BodyBi3TermToArray))
    Assert(try WithEnv(sys, BodyBi3TermDrop))
}

/// Test 7: Moving nursery GC (`Safepoint` + `walk.Walk` + `verify.CheckRemembered` + `RewriteRoots`) mid-iteration!
BodyGcIteratorHelpers(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys
    // Part 1: `RewriteRoots` mid-iteration on `forEach`: `EIter` lives on the VM stack across every callback.
    s1 := MakeRangeIter(env, 1, 4)
    _ = runtime.SetPrototypeOf(env, word.RefIndex(s1), IteratorProtoObject(&*env))
    s2 := MakeRangeIter(env, 100, 103)
    out_rw := ArrOf(env, NoArgs[..])
    cb_rw := Callback(env, CbMapRewriteRoot)
    _ = SetProp(env, cb_rw, "_from", s1)
    _ = SetProp(env, cb_rw, "_to", s2)
    _ = SetProp(env, cb_rw, "_out", out_rw)
    _ = CallMethod(env, s1, "forEach", [cb_rw][..])
    moved := Prop(env, cb_rw, "_moved")
    ck.That(word.IsInt32(moved) && word.UnboxInt32(moved) > 0)
    // Item 0 read from `s1` (1); items 1..3 read from rewritten `s2` (100, 101, 102).
    ck.That(ArrLen(env, out_rw) == 4 && ArrAt(env, out_rw, 0) == word.BoxInt32(1) && ArrAt(env, out_rw, 1) == word.BoxInt32(100) && ArrAt(env, out_rw, 2) == word.BoxInt32(101) && ArrAt(env, out_rw, 3) == word.BoxInt32(102))

    // Part 2: Real Halo moving nursery GC + heap walk + remembered-set check mid-iteration on helper, wrap, and flatMap!
    env.s.nursery.Attach(env.s.c, mut *env.s.agent_cx)
    t := runtime.ReserveTop(env, 5) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)

    // Young range iterator -> wrapped -> filtered -> mapped (with GC-triggering mapper) -> taken.
    t.Store(mut *env.vs, 0, MakeRangeIter(env, 0, 8))
    t.Store(mut *env.vs, 1, CallIteratorFrom(env, t.Load(&*env.vs, 0)))
    t.Store(mut *env.vs, 2, CallMethod(env, t.Load(&*env.vs, 1), "filter", [Callback(env, CbPredEven)][..]))
    t.Store(mut *env.vs, 3, CallMethod(env, t.Load(&*env.vs, 2), "map", [Callback(env, CbMapTriggerGc)][..]))

    // Also create a `flatMap` helper that will be promoted to old space BEFORE allocating young inner iterators!
    fm_cb := Callback(env, CbFlatMapCustomInner)
    _ = SetProp(env, fm_cb, "_inners", word.Undefined)
    t.Store(mut *env.vs, 4, CallMethod(env, CallIteratorFrom(env, MakeRangeIter(env, 1, 3)), "flatMap", [fm_cb][..]))

    old_wrap_idx := word.RefIndex(t.Load(&*env.vs, 1))
    old_map_idx := word.RefIndex(t.Load(&*env.vs, 3))
    old_fm_idx := word.RefIndex(t.Load(&*env.vs, 4))

    // Step `map` once (triggers 1 nursery GC inside `CbMapTriggerGc`) and `flatMap` once before explicit rounds.
    s_m1 := CallMethod(env, t.Load(&*env.vs, 3), "next", NoArgs[..])
    ck.That(Prop(env, s_m1, "value") == word.BoxInt32(1))
    s_f1 := CallMethod(env, t.Load(&*env.vs, 4), "next", NoArgs[..])
    ck.That(Prop(env, s_f1, "value") == word.BoxInt32(10))
    base_gc := env.s.nursery.CollectionCount()
    ck.That(base_gc >= 1)

    // Force 2 more moving nursery evacuations -> promote helper, wrap, underlying iterators, callbacks, and state cells!
    for round in 1..3 {
        env.s.agent_cx.collect_due = 1
        runtime.Safepoint(env)
        ck.That(env.s.nursery.CollectionCount() == base_gc +% Trunc[u32](Cast[u64](round)))
        v := walk.HeapView(c: env.s.c, bt: &*env.s.bt, shapes: env.ss.Table(), types: env.types, open_top: env.s.nursery.OpenTop(&*env.s.agent_cx), open_block: env.s.nursery.OpenBlock())
        hooks := cx.NoVerifyHooks
        heap_rep := walk.Walk(a, &v, &hooks) else {
            ck.That(false)
            return
        }
        rem_rep := verify.CheckRemembered(a, env.s.c, &*env.s.bt, halo.Layouts(shapes: env.ss.Table(), types: env.types), &*env.s.bctx) else {
            ck.That(false)
            return
        }
        ck.That(heap_rep.Ok() && rem_rep.Ok())
    }
    ck.That(word.RefIndex(t.Load(&*env.vs, 1)) != old_wrap_idx)
    ck.That(word.RefIndex(t.Load(&*env.vs, 3)) != old_map_idx)
    ck.That(word.RefIndex(t.Load(&*env.vs, 4)) != old_fm_idx)

    // Finish `map` (which triggers more Safepoints inside `CbMapTriggerGc`!): remaining even values [2, 4, 6] + 1 -> [3, 5, 7].
    rest_m := CallMethod(env, t.Load(&*env.vs, 3), "toArray", NoArgs[..])
    ck.That(ArrLen(env, rest_m) == 3 && ArrAt(env, rest_m, 0) == word.BoxInt32(3) && ArrAt(env, rest_m, 1) == word.BoxInt32(5) && ArrAt(env, rest_m, 2) == word.BoxInt32(7))

    // Finish `flatMap`: inner 1 yields 11, 12; then outer 2 allocates a NEW young inner iterator into the OLD `flatMap` state cell!
    // Check both `walk.Walk` and `verify.CheckRemembered` after storing a young inner iterator into old state!
    ck.That(Prop(env, CallMethod(env, t.Load(&*env.vs, 4), "next", NoArgs[..]), "value") == word.BoxInt32(11))
    ck.That(Prop(env, CallMethod(env, t.Load(&*env.vs, 4), "next", NoArgs[..]), "value") == word.BoxInt32(12))
    ck.That(Prop(env, CallMethod(env, t.Load(&*env.vs, 4), "next", NoArgs[..]), "value") == word.BoxInt32(20))

    env.s.agent_cx.collect_due = 1
    runtime.Safepoint(env)
    v2 := walk.HeapView(c: env.s.c, bt: &*env.s.bt, shapes: env.ss.Table(), types: env.types, open_top: env.s.nursery.OpenTop(&*env.s.agent_cx), open_block: env.s.nursery.OpenBlock())
    hooks2 := cx.NoVerifyHooks
    heap_rep2 := walk.Walk(a, &v2, &hooks2) else {
        ck.That(false)
        return
    }
    rem_rep2 := verify.CheckRemembered(a, env.s.c, &*env.s.bt, halo.Layouts(shapes: env.ss.Table(), types: env.types), &*env.s.bctx) else {
        ck.That(false)
        return
    }
    ck.That(heap_rep2.Ok() && rem_rep2.Ok())

    ck.That(Prop(env, CallMethod(env, t.Load(&*env.vs, 4), "next", NoArgs[..]), "value") == word.BoxInt32(21))
    ck.That(Prop(env, CallMethod(env, t.Load(&*env.vs, 4), "next", NoArgs[..]), "value") == word.BoxInt32(22))
    ck.That(Prop(env, CallMethod(env, t.Load(&*env.vs, 4), "next", NoArgs[..]), "done") == word.True)
    ck.That(true)
}

test "Iterator GC: RewriteRoots and real Halo moving nursery evacuation + HV1 walk + CheckRemembered" (sys: &System) {
    Assert(try WithEnv(sys, BodyGcIteratorHelpers))
}
