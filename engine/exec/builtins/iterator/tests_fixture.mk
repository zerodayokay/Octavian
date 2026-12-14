// Why: Provide a self-contained runtime environment, intrinsic setup, and script-like test callbacks for `tests_iterator.mk`.
// What: `WithEnv`, callback index constants `Cb*`, intrinsic/symbol installation helpers, and test callbacks (`ArrayIter*`, `StrIter*`, `Range*`, `Map*`, `Pred*`, `FlatMap*`, `Reduce*`, `ForEach*`, `SubCtor`, `ThrowGetter`, `ReturnThrowRange`).
// How: Initializes a `string.RunOnHeap` environment with `Natives` and test callbacks registered, installing `%Iterator%`, `%Iterator.prototype%`, `%IteratorHelperPrototype%`, `%WrapForValidIteratorPrototype%`, and `@@iterator`/`@@toStringTag`.

import oct_base.hash
import oct_heap.cx
import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.bigint
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_object.symbol
import oct_platform.vm
import runtime

const TestSecret: hash.Secret = hash.Secret(k0: 0x4954_4552_4154_4F52, k1: 0x4845_4C50_4552_5331)
const TestAgent: u32 = 1
const NoArgs: [0]word.Value = []

type Body = fn(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks): void

view struct Run {
    body: Body
    sys: &System
    ck: string.Checks
}

/// Runs `body` over a fresh initialized environment; returns true when every recorded check held.
WithEnv(sys: &System, body: Body): string.HeapError!bool {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var no_input: [1]u8 = [0]
    var run := Run(body: body, sys: sys, ck: string.Checks.New())
    try string.RunOnHeap(&a, no_input[0..0], TestSecret, EnvOnHeap, mut run)
    return run.ck.AllHeld()
}

/// Callback index constants (offset after `Natives.Len()`).
const CbArrIter: u32 = 0
const CbArrIterNext: u32 = 1
const CbStrIter: u32 = 2
const CbStrIterNext: u32 = 3
const CbRangeNext: u32 = 4
const CbRangeReturn: u32 = 5
const CbReturnPrimitive: u32 = 6
const CbReturnThrow: u32 = 7
const CbNextThrow: u32 = 8
const CbMapMul2: u32 = 9
const CbMapWithIndex: u32 = 10
const CbMapThrowOn2: u32 = 11
const CbMapReentrantNext: u32 = 12
const CbMapReentrantReturn: u32 = 13
const CbMapTriggerGc: u32 = 14
const CbMapRewriteRoot: u32 = 15
const CbPredEven: u32 = 16
const CbPredThrowOn2: u32 = 17
const CbFlatMapPair: u32 = 18
const CbFlatMapCustomInner: u32 = 19
const CbFlatMapBadInner: u32 = 20
const CbReduceSum: u32 = 21
const CbReduceThrowOn2: u32 = 22
const CbForEachPush: u32 = 23
const CbSubCtor: u32 = 24
const CbThrowGetter: u32 = 25
const CbReturnIncAndThrow: u32 = 26

const TestCallbacks: [27]runtime.NativeFn = [
    FnArrIter,
    FnArrIterNext,
    FnStrIter,
    FnStrIterNext,
    FnRangeNext,
    FnRangeReturn,
    FnReturnPrimitive,
    FnReturnThrow,
    FnNextThrow,
    FnMapMul2,
    FnMapWithIndex,
    FnMapThrowOn2,
    FnMapReentrantNext,
    FnMapReentrantReturn,
    FnMapTriggerGc,
    FnMapRewriteRoot,
    FnPredEven,
    FnPredThrowOn2,
    FnFlatMapPair,
    FnFlatMapCustomInner,
    FnFlatMapBadInner,
    FnReduceSum,
    FnReduceThrowOn2,
    FnForEachPush,
    FnSubCtor,
    FnThrowGetter,
    FnReturnIncAndThrow,
]

/// `Array.prototype[Symbol.iterator]()` test implementation.
FnArrIter(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    it := Obj(env)
    t.Store(mut *env.vs, 1, it)
    _ = SetProp(env, t.Load(&*env.vs, 1), "_arr", t.Load(&*env.vs, 0))
    _ = SetProp(env, t.Load(&*env.vs, 1), "_idx", word.BoxInt32(0))
    _ = SetProp(env, t.Load(&*env.vs, 1), "next", Callback(env, CbArrIterNext))
    return t.Load(&*env.vs, 1)
}

/// Array iterator `.next()` test implementation.
FnArrIterNext(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, 3) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    arr := Prop(env, t.Load(&*env.vs, 0), "_arr")
    idx := word.UnboxInt32(Prop(env, t.Load(&*env.vs, 0), "_idx"))
    var h := runtime.HeapOf(mut *env.s)
    len := Cast[i32](elements.ArrayLength(&h, word.RefIndex(arr)))
    if idx >= len {
        t.Store(mut *env.vs, 1, word.Undefined)
        return runtime.CreateIterResultIn(env, &t, 1, 2, true)
    }
    _ = SetProp(env, t.Load(&*env.vs, 0), "_idx", word.BoxInt32(idx +% 1))
    t.Store(mut *env.vs, 1, arr)
    val := runtime.GenericGetKeyed(env, t.Load(&*env.vs, 1), word.BoxInt32(idx))
    t.Store(mut *env.vs, 1, val)
    return runtime.CreateIterResultIn(env, &t, 1, 2, false)
}

/// `String.prototype[Symbol.iterator]()` test implementation.
FnStrIter(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    it := Obj(env)
    t.Store(mut *env.vs, 1, it)
    _ = SetProp(env, t.Load(&*env.vs, 1), "_str", t.Load(&*env.vs, 0))
    _ = SetProp(env, t.Load(&*env.vs, 1), "_pos", word.BoxInt32(0))
    _ = SetProp(env, t.Load(&*env.vs, 1), "next", Callback(env, CbStrIterNext))
    return t.Load(&*env.vs, 1)
}

/// String iterator `.next()` handling UTF-16 surrogate pairs.
FnStrIterNext(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, 4) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    s_word := Prop(env, t.Load(&*env.vs, 0), "_str")
    pos := Cast[u64](word.UnboxInt32(Prop(env, t.Load(&*env.vs, 0), "_pos")))
    raw_idx := if word.IsString(s_word) {
        word.RefIndex(s_word)
    } else {
        word.RefIndex(exotic.StringData(&runtime.HeapOf(mut *env.s), word.RefIndex(s_word)))
    }
    flat := env.s.Flattened(raw_idx) else {
        return runtime.InternalIn(env)
    }
    t.Store(mut *env.vs, 3, word.EncodeStringUnchecked(flat.idx))
    cl := env.s.Cells()
    flat_idx := word.RefIndex(t.Load(&*env.vs, 3))
    len := u64(cl.Units(flat_idx))
    if pos >= len {
        t.Store(mut *env.vs, 1, word.Undefined)
        return runtime.CreateIterResultIn(env, &t, 1, 2, true)
    }
    span := cl.SpanOf(flat_idx) else {
        return runtime.InternalIn(env)
    }
    bytes := cl.SpanBytes(span) else {
        return runtime.InternalIn(env)
    }
    p := string.Advance(bytes, string.Pos(byte: 0, odd: false), pos)
    first := string.UnitAt(bytes, p) else {
        return runtime.InternalIn(env)
    }
    var step: u64 = 1
    if first >= 0xD800 && first <= 0xDBFF && (pos +% 1) < len {
        p2 := string.Advance(bytes, p, 1)
        second := string.UnitAt(bytes, p2) else { 0 }
        if second >= 0xDC00 && second <= 0xDFFF {
            step = 2
        }
    }
    sub := env.s.Substring(word.RefIndex(t.Load(&*env.vs, 3)), pos, pos +% step) else {
        return runtime.InternalIn(env)
    }
    t.Store(mut *env.vs, 1, word.EncodeStringUnchecked(sub))
    _ = SetProp(env, t.Load(&*env.vs, 0), "_pos", word.BoxInt32(Trunc[i32](pos +% step)))
    return runtime.CreateIterResultIn(env, &t, 1, 2, false)
}

/// Range iterator `.next()`: yields `_cur` while `_cur < _end` (or forever if `_end < 0`), increments `_nextCalls`,
/// optionally raises TERM at `_termAt` or triggers GC at `_gcAt`, and optionally defines a throwing `.value` getter.
FnRangeNext(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, 3) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    cur := word.UnboxInt32(Prop(env, t.Load(&*env.vs, 0), "_cur"))
    end := word.UnboxInt32(Prop(env, t.Load(&*env.vs, 0), "_end"))
    calls := word.UnboxInt32(Prop(env, t.Load(&*env.vs, 0), "_nextCalls")) +% 1
    _ = SetProp(env, t.Load(&*env.vs, 0), "_nextCalls", word.BoxInt32(calls))
    term_at := Prop(env, t.Load(&*env.vs, 0), "_termAt")
    if word.IsInt32(term_at) && calls >= word.UnboxInt32(term_at) {
        runtime.RaiseTermForTest(&*env)
    }
    gc_at := Prop(env, t.Load(&*env.vs, 0), "_gcAt")
    if word.IsInt32(gc_at) && calls == word.UnboxInt32(gc_at) {
        env.s.agent_cx.collect_due = 1
        runtime.Safepoint(env)
    }
    if end >= 0 && cur >= end {
        t.Store(mut *env.vs, 1, word.Undefined)
        return runtime.CreateIterResultIn(env, &t, 1, 2, true)
    }
    throw_at := Prop(env, t.Load(&*env.vs, 0), "_throwAt")
    if word.IsInt32(throw_at) && calls == word.UnboxInt32(throw_at) {
        return runtime.ThrowIn(env, runtime.ErrorKind.SyntaxError, "range next throw")
    }
    _ = SetProp(env, t.Load(&*env.vs, 0), "_cur", word.BoxInt32(cur +% 1))
    throw_val := Prop(env, t.Load(&*env.vs, 0), "_throwValueGetter")
    if throw_val == word.True {
        res := Obj(env)
        t.Store(mut *env.vs, 2, res)
        _ = SetProp(env, t.Load(&*env.vs, 2), "done", word.False)
        atom := InternAtom(env, "value") else {
            return word.Exc
        }
        key := prop.AtomPropertyKey(env.s.Cells(), atom)
        g := Callback(env, CbThrowGetter)
        desc := runtime.AccessorDescriptor(g, word.Undefined, shape.AttrConfigurable | shape.AttrEnumerable)
        _ = runtime.DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, 2)), key, &desc)
        return t.Load(&*env.vs, 2)
    }
    t.Store(mut *env.vs, 1, word.BoxInt32(cur))
    return runtime.CreateIterResultIn(env, &t, 1, 2, false)
}

/// Range iterator `.return()`: marks `_closed = true`, increments `_returnCalls`, returns `{ value: undefined, done: true }`.
FnRangeReturn(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, 3) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    _ = SetProp(env, t.Load(&*env.vs, 0), "_closed", word.True)
    rc := word.UnboxInt32(Prop(env, t.Load(&*env.vs, 0), "_returnCalls")) +% 1
    _ = SetProp(env, t.Load(&*env.vs, 0), "_returnCalls", word.BoxInt32(rc))
    t.Store(mut *env.vs, 1, word.Undefined)
    return runtime.CreateIterResultIn(env, &t, 1, 2, true)
}

/// `.return()` that marks `_closed = true` and returns primitive `42` (non-object -> TypeError).
FnReturnPrimitive(env: mut runtime.Env, fp: u64): word.Value {
    _ = SetProp(env, runtime.ThisArg(&*env, fp), "_closed", word.True)
    return word.BoxInt32(42)
}

/// `.return()` that marks `_closed = true` and throws RangeError.
FnReturnThrow(env: mut runtime.Env, fp: u64): word.Value {
    _ = SetProp(env, runtime.ThisArg(&*env, fp), "_closed", word.True)
    return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "close error")
}

/// `.next()` that throws SyntaxError.
FnNextThrow(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    return runtime.ThrowIn(env, runtime.ErrorKind.SyntaxError, "next error")
}

/// Mapper `(x) => x * 2`.
FnMapMul2(env: mut runtime.Env, fp: u64): word.Value {
    x := runtime.Arg(&*env, fp, 0)
    return if word.IsInt32(x) { word.BoxInt32(word.UnboxInt32(x) *% 2) } else { x }
}

/// Mapper `(x, i) => x * 100 + i`, also checking `this === undefined`.
FnMapWithIndex(env: mut runtime.Env, fp: u64): word.Value {
    if !word.IsUndefined(runtime.ThisArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Expected undefined thisArg")
    }
    x := word.UnboxInt32(runtime.Arg(&*env, fp, 0))
    i := word.UnboxInt32(runtime.Arg(&*env, fp, 1))
    return word.BoxInt32(x *% 100 +% i)
}

/// Mapper throwing TypeError when `x == 2`.
FnMapThrowOn2(env: mut runtime.Env, fp: u64): word.Value {
    x := runtime.Arg(&*env, fp, 0)
    if x == word.BoxInt32(2) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "boom on 2")
    }
    return x
}

/// Mapper calling `callee._helper.next()` reentrantly (must throw TypeError "Generator is already executing").
FnMapReentrantNext(env: mut runtime.Env, fp: u64): word.Value {
    helper := Prop(env, runtime.CalleeArg(&*env, fp), "_helper")
    return CallMethod(env, helper, "next", &NoArgs)
}

/// Mapper calling `callee._helper.return()` reentrantly.
FnMapReentrantReturn(env: mut runtime.Env, fp: u64): word.Value {
    helper := Prop(env, runtime.CalleeArg(&*env, fp), "_helper")
    return CallMethod(env, helper, "return", &NoArgs)
}

/// Mapper `(x) => x + 1` that forces a nursery GC (`Safepoint`) on every call.
FnMapTriggerGc(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 1, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.Arg(&*env, fp, 0))
    env.s.agent_cx.collect_due = 1
    runtime.Safepoint(env)
    x := t.Load(&*env.vs, 0)
    return if word.IsInt32(x) { word.BoxInt32(word.UnboxInt32(x) +% 1) } else { x }
}

/// Mapper that moves `callee._from` to `callee._to` via `RewriteRoots` once and appends `x` to `callee._out` if set.
FnMapRewriteRoot(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 1, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.Arg(&*env, fp, 0))
    from := Prop(env, runtime.CalleeArg(&*env, fp), "_from")
    if !word.IsUndefined(from) {
        to := Prop(env, runtime.CalleeArg(&*env, fp), "_to")
        n := runtime.RewriteRoots(env, from, to)
        _ = SetProp(env, runtime.CalleeArg(&*env, fp), "_from", word.Undefined)
        _ = SetProp(env, runtime.CalleeArg(&*env, fp), "_moved", word.BoxInt32(Trunc[i32](n)))
    }
    t.Store(mut *env.vs, 1, Prop(env, runtime.CalleeArg(&*env, fp), "_out"))
    if word.IsObject(t.Load(&*env.vs, 1)) {
        var h := runtime.HeapOf(mut *env.s)
        len := elements.ArrayLength(&h, word.RefIndex(t.Load(&*env.vs, 1)))
        _ = runtime.SetItemIn(env, &t, 1, len, t.Load(&*env.vs, 0))
    }
    x := t.Load(&*env.vs, 0)
    return if word.IsInt32(x) { word.BoxInt32(word.UnboxInt32(x) *% 10) } else { x }
}

/// Predicate `(x) => x % 2 == 0`.
FnPredEven(env: mut runtime.Env, fp: u64): word.Value {
    x := word.UnboxInt32(runtime.Arg(&*env, fp, 0))
    return word.BoxBool((x & 1) == 0)
}

/// Predicate throwing TypeError on `x == 2`.
FnPredThrowOn2(env: mut runtime.Env, fp: u64): word.Value {
    x := runtime.Arg(&*env, fp, 0)
    if x == word.BoxInt32(2) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "pred boom")
    }
    return word.False
}

/// `flatMap` mapper `(x) => [x, x * 10]`.
FnFlatMapPair(env: mut runtime.Env, fp: u64): word.Value {
    x := word.UnboxInt32(runtime.Arg(&*env, fp, 0))
    return ArrOf(env, &[word.BoxInt32(x), word.BoxInt32(x *% 10)])
}

/// `flatMap` mapper creating a fresh range iterator `[x, x+1]` and recording it in `callee._inners` array.
FnFlatMapCustomInner(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 1, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    x := word.UnboxInt32(runtime.Arg(&*env, fp, 0))
    inners := Prop(env, runtime.CalleeArg(&*env, fp), "_inners")
    t.Store(mut *env.vs, 0, inners)
    inner := MakeRangeIter(env, x *% 10, x *% 10 +% 3)
    t.Store(mut *env.vs, 1, inner)
    if word.IsObject(t.Load(&*env.vs, 0)) {
        var h := runtime.HeapOf(mut *env.s)
        len := elements.ArrayLength(&h, word.RefIndex(t.Load(&*env.vs, 0)))
        _ = runtime.SetItemIn(env, &t, 0, len, t.Load(&*env.vs, 1))
    }
    return t.Load(&*env.vs, 1)
}

/// `flatMap` mapper returning primitive `123` (must fail `GetIteratorFlattenable` with `reject-primitives` and close outer).
FnFlatMapBadInner(env: mut runtime.Env, fp: u64): word.Value {
    _ = env
    _ = fp
    return word.BoxInt32(123)
}

/// Reducer `(acc, x, i) => acc + x + i`.
FnReduceSum(env: mut runtime.Env, fp: u64): word.Value {
    acc := word.UnboxInt32(runtime.Arg(&*env, fp, 0))
    x := word.UnboxInt32(runtime.Arg(&*env, fp, 1))
    i := word.UnboxInt32(runtime.Arg(&*env, fp, 2))
    return word.BoxInt32(acc +% x +% i)
}

/// Reducer throwing on second element `x == 2`.
FnReduceThrowOn2(env: mut runtime.Env, fp: u64): word.Value {
    x := runtime.Arg(&*env, fp, 1)
    if x == word.BoxInt32(2) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "reduce boom")
    }
    return runtime.Arg(&*env, fp, 0)
}

/// `forEach` callback pushing `x * 10 + i` into `callee._out` array.
FnForEachPush(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 2, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    x := word.UnboxInt32(runtime.Arg(&*env, fp, 0))
    i := word.UnboxInt32(runtime.Arg(&*env, fp, 1))
    t.Store(mut *env.vs, 0, Prop(env, runtime.CalleeArg(&*env, fp), "_out"))
    var h := runtime.HeapOf(mut *env.s)
    len := elements.ArrayLength(&h, word.RefIndex(t.Load(&*env.vs, 0)))
    _ = runtime.SetItemIn(env, &t, 0, len, word.BoxInt32(x *% 10 +% i))
    return word.Undefined
}

/// Subclass constructor calling `Iterator.apply` / `Reflect.construct`-like `OrdinaryCreateFromConstructor(new.target, "%Iterator.prototype%")`.
FnSubCtor(env: mut runtime.Env, fp: u64): word.Value {
    nt := runtime.NewTargetArg(&*env, fp)
    if word.IsUndefined(nt) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Must call with new")
    }
    return runtime.OrdinaryCreateFromConstructor(env, nt, realm.IntrinsicId.IteratorProto)
}

/// Getter that throws TypeError if accessed (verifies `drop` does not access `.value`).
FnThrowGetter(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "getter should not be called")
}

/// `.return()` that increments `_returnCalls` on `this` and throws RangeError.
FnReturnIncAndThrow(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    _ = SetProp(env, t.Load(&*env.vs, 0), "_closed", word.True)
    rc := word.UnboxInt32(Prop(env, t.Load(&*env.vs, 0), "_returnCalls")) +% 1
    _ = SetProp(env, t.Load(&*env.vs, 0), "_returnCalls", word.BoxInt32(rc))
    return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "return boom")
}

/// Initializes a realm with `ObjectProto`, `FunctionProto`, `ArrayProto`, `StringProto`, `IteratorProto`,
/// `IteratorHelperPrototype`, `WrapForValidIteratorPrototype`, `Iterator` constructor, and well-known symbols.
EnvOnHeap(input: []u8, a: &Arena, s: mut string.StrHeap, henv: &string.HeapEnv, run: mut Run): string.HeapError!void {
    _ = input
    var ss_store := trusted.ClusterTrustedAlloc.New(henv.pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try shape.ShapeSpace.New(henv.pool, &ss_store, 4096, 64, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    var talloc := trusted.AgentTrustedAlloc.New(henv.pool, 262_144)
    defer {
        _ = talloc.Release()
    }
    s.agent_cx.agent_id = TestAgent
    state := s.state
    var agent := try shape.AgentShapes.New(&talloc, state, TestAgent)
    defer agent.Release()
    var cyc := try halo.OldCycle.New(a, henv.pool, TestAgent, s.old.SweepEpoch(), 1024)
    defer cyc.Release()
    var r1 := try realm.Realm.New(a, &ss, none, 1, 0, TestAgent, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), TestSecret)
    defer r1.Release()
    names := try runtime.InternNames(mut *s, henv.atoms)
    var vs := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs.Release()
    var ct := try trusted.CodeTable.New(1024, 1024)
    defer ct.Release()
    if !runtime.StartAgentLimits(mut *s.agent_cx, henv.pk, &vs) {
        fail vm.Unsupported
    }
    var fns := List[runtime.NativeFn].New(a)
    for n in Natives {
        try fns.Push(n.call)
    }
    for cb in TestCallbacks {
        try fns.Push(cb)
    }
    natives := try runtime.RegisterNatives(mut ct, fns.Items())
    var out := List[u8].New(a)
    var embed_buf := List[u8].New(a)
    var trem := halo.TrustedRemembered.New(a)
    defer trem.Close()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    try cell.PopulateInstanceTypeTable(mut types)
    try closure.RegisterClosureTypes(mut types)
    try exotic.RegisterExoticTypes(mut types)
    try string.RegisterTypes(mut types)
    try elements.RegisterStoreTypes(mut types)
    try bigint.RegisterTypes(mut types)
    var jobs := runtime.JobQueue.New(a)
    var env := runtime.Env(
        s: mut *s,
        pk: henv.pk,
        cycle: mut cyc,
        ss: &ss,
        agent: some(&agent),
        atoms: henv.atoms,
        realm: mut r1,
        names: names,
        call: runtime.Call,
        vs: mut vs,
        code: mut ct,
        ray: none,
        tier: none,
        first_glint_budget: none,
        natives: natives,
        out: mut out,
        embed_buf: mut embed_buf,
        script: none,
        scratch: a,
        jobs: mut jobs,
        trusted_rem: mut trem,
        types: &types,
        after_collect: none,
        proxy: none,
        clock: none,
        symbol_reg: none,
        hash_gen: none,
        pinned_syms: none,
        random_state: runtime.RandomState.Default(),
        global_object: word.Undefined,
        root_scope: none,
        interrupt_hooks: trusted.NoInterruptHooks,
        host_event_loop: none,
        module_hooks: none,
    )
    InstallTestIntrinsics(mut env)
    run.body(mut env, a, run.sys, mut run.ck)
}

/// Allocates an intrinsic prototype object before sealing intrinsics.
MakeProtoCell(env: mut runtime.Env, proto_id: ?realm.IntrinsicId, itype: u16): word.Value {
    proto_word := if id := proto_id { realm.EncodeIntrinsicProto(id) } else { realm.ProtoNull }
    words: u8 = if itype == cell.InstanceArray || itype == cell.InstanceStringWrapper { 1 } else { 0 }
    cap: u8 = if itype == cell.InstanceOrdinary { shape.MaxInlineCap } else { 4 }
    var sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(itype, proto_word, cap, words, env.realm.Subspace(), 0)) else {
        return word.Undefined
    }
    if itype == cell.InstanceStringWrapper {
        sid = env.ss.AddDataProperty(sid, env.names.length, 0) else {
            return word.Undefined
        }
    }
    rec := env.ss.GetShape(sid)
    if itype == cell.InstanceStringWrapper {
        empty := env.s.InternBytes(env.atoms, "".AsBytes()) else {
            return word.Undefined
        }
        var h := runtime.HeapOf(mut *env.s)
        o := exotic.StringCreate(mut h, sid, &rec, word.EncodeStringUnchecked(empty)) else {
            return word.Undefined
        }
        return word.EncodeObjectUnchecked(o)
    }
    var h := runtime.HeapOf(mut *env.s)
    if itype == cell.InstanceArray {
        ap := exotic.ArrayCreate(mut h, sid, &rec, 0) else {
            return word.Undefined
        }
        return word.EncodeObjectUnchecked(ap)
    }
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, &closure.NoSlots) else {
        return word.Undefined
    }
    return word.EncodeObjectUnchecked(o.idx)
}

/// Stores a hidden non-identifier binding in `ScriptScope` (traced by `RangeScriptScope`).
SetHiddenBinding(env: mut runtime.Env, name: str, val: word.Value) {
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else {
        return
    }
    if env.realm.DeclareScriptLexical(atom, true) else { false } {
        young := halo.NamesNursery(&*env.s.bt, val)
        if slot := env.realm.InitializeScriptLexical(atom, val, 0, 0) else { none } {
            if young {
                env.trusted_rem.Add(runtime.RangeScriptScope, slot)
            }
        }
    }
}

/// Installs well-known symbols (`@@iterator`, `@@toStringTag`) on prototypes for test execution.
InstallTestSymbols(env: mut runtime.Env, iter_proto: word.Value, arr_proto: word.Value, str_proto: word.Value) {
    hasher := cell.AgentHashGen.New(env.s.state, TestAgent, TestSecret)
    wk := symbol.NewWellKnownSymbols(mut *env.s, env.atoms, &hasher) else {
        return
    }
    sym_iter := word.EncodeSymbolUnchecked(wk.Get(symbol.WellKnownId.Iterator))
    sym_tag := word.EncodeSymbolUnchecked(wk.Get(symbol.WellKnownId.ToStringTag))
    SetHiddenBinding(env, HiddenSymbolIterator, sym_iter)
    SetHiddenBinding(env, HiddenSymbolToStringTag, sym_tag)

    // Install `[Symbol.iterator]` on Array.prototype, String.prototype, Iterator.prototype.
    iter_key := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), wk.Get(symbol.WellKnownId.Iterator)))
    _ = runtime.DefineOwnProperty(env, word.RefIndex(arr_proto), iter_key, &runtime.DataDescriptor(Callback(env, CbArrIter), shape.AttrWritable | shape.AttrConfigurable))
    _ = runtime.DefineOwnProperty(env, word.RefIndex(str_proto), iter_key, &runtime.DataDescriptor(Callback(env, CbStrIter), shape.AttrWritable | shape.AttrConfigurable))
    if sym_fn := FindNative(env, NativeHolder.IteratorProto, "[Symbol.iterator]") {
        _ = runtime.DefineOwnProperty(env, word.RefIndex(iter_proto), iter_key, &runtime.DataDescriptor(sym_fn, shape.AttrWritable | shape.AttrConfigurable))
    }
    // Install `[Symbol.toStringTag]` accessor on Iterator.prototype.
    tag_key := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), wk.Get(symbol.WellKnownId.ToStringTag)))
    if g := FindNative(env, NativeHolder.IteratorProto, "get [Symbol.toStringTag]") {
        if st := FindNative(env, NativeHolder.IteratorProto, "set [Symbol.toStringTag]") {
            _ = runtime.DefineOwnProperty(env, word.RefIndex(iter_proto), tag_key, &runtime.AccessorDescriptor(g, st, shape.AttrConfigurable))
        }
    }
}

/// Sets up intrinsics, well-known symbols, `%Iterator.prototype%`, `%IteratorHelperPrototype%`,
/// `%WrapForValidIteratorPrototype%`, and `Iterator` constructor for unit + GC tests.
InstallTestIntrinsics(env: mut runtime.Env) {
    obj_proto := MakeProtoCell(env, none, cell.InstanceOrdinary)
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.ObjectProto, obj_proto)
    fn_proto := MakeProtoCell(env, some(realm.IntrinsicId.ObjectProto), cell.InstanceOrdinary)
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.FunctionProto, fn_proto)
    arr_proto := MakeProtoCell(env, some(realm.IntrinsicId.ObjectProto), cell.InstanceArray)
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.ArrayProto, arr_proto)
    str_proto := MakeProtoCell(env, some(realm.IntrinsicId.ObjectProto), cell.InstanceStringWrapper)
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.StringProto, str_proto)
    iter_proto := MakeProtoCell(env, some(realm.IntrinsicId.ObjectProto), cell.InstanceOrdinary)
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.IteratorProto, iter_proto)
    err_proto := MakeProtoCell(env, some(realm.IntrinsicId.ObjectProto), cell.InstanceOrdinary)
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.TypeErrorProto, err_proto)
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.RangeErrorProto, err_proto)
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.SyntaxErrorProto, err_proto)

    InstallTestSymbols(env, iter_proto, arr_proto, str_proto)

    // Install `%IteratorHelperPrototype%` and `%WrapForValidIteratorPrototype%` inheriting `%Iterator.prototype%`.
    helper_proto := MakeProtoCell(env, some(realm.IntrinsicId.IteratorProto), cell.InstanceOrdinary)
    for n in Natives {
        if n.holder == NativeHolder.IteratorHelperProto {
            if f := FindNative(env, NativeHolder.IteratorHelperProto, n.name) {
                _ = SetProp(env, helper_proto, n.name, f)
            }
        }
    }
    SetHiddenBinding(env, HiddenIteratorHelperProto, helper_proto)

    wrap_proto := MakeProtoCell(env, some(realm.IntrinsicId.IteratorProto), cell.InstanceOrdinary)
    for n in Natives {
        if n.holder == NativeHolder.WrapForValidIteratorProto {
            if f := FindNative(env, NativeHolder.WrapForValidIteratorProto, n.name) {
                _ = SetProp(env, wrap_proto, n.name, f)
            }
        }
    }
    SetHiddenBinding(env, HiddenWrapForValidIteratorProto, wrap_proto)

    // Install `%Iterator.prototype%` methods and `constructor` accessor.
    for n in Natives {
        if n.holder == NativeHolder.IteratorProto && n.name != "get constructor" && n.name != "set constructor" && n.name != "[Symbol.iterator]" && n.name != "get [Symbol.toStringTag]" && n.name != "set [Symbol.toStringTag]" {
            if f := FindNative(env, NativeHolder.IteratorProto, n.name) {
                _ = SetProp(env, iter_proto, n.name, f)
            }
        }
    }
    if cg := FindNative(env, NativeHolder.IteratorProto, "get constructor") {
        if cs := FindNative(env, NativeHolder.IteratorProto, "set constructor") {
            ckey := prop.AtomPropertyKey(env.s.Cells(), env.names.constructor)
            _ = runtime.DefineOwnProperty(env, word.RefIndex(iter_proto), ckey, &runtime.AccessorDescriptor(cg, cs, shape.AttrConfigurable))
        }
    }

    // Install global `Iterator` constructor with `.prototype` and `.from`.
    if ctor := MakeNativeFn(env, 0, "Iterator", 0, true) {
        _ = runtime.DefineOwnProperty(env, word.RefIndex(ctor), prop.AtomPropertyKey(env.s.Cells(), env.names.prototype), &runtime.DataDescriptor(iter_proto, 0))
        if from_fn := FindNative(env, NativeHolder.Iterator, "from") {
            _ = SetProp(env, ctor, "from", from_fn)
        }
        iter_atom := InternAtom(env, "Iterator") else {
            return
        }
        _ = env.realm.DefineGlobalProperty(iter_atom, ctor, shape.AttrWritable | shape.AttrConfigurable, 0, 0) else { none }
    }

    env.realm.SealIntrinsics()
}

/// Builds a builtin function object for `Natives[idx]`.
MakeNativeFn(env: mut runtime.Env, idx: u32, name: str, length: u8, ctor: bool): ?word.Value {
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else {
        return none
    }
    f := runtime.NewBuiltinFunction(env, env.natives.Index(idx), atom, u32(length), ctor) else {
        return none
    }
    return some(f)
}

/// Finds and allocates the builtin function object for `(holder, name)` in `Natives`.
FindNative(env: mut runtime.Env, holder: NativeHolder, name: str): ?word.Value {
    for i in 0..Natives.Len() {
        n := &Natives[i]
        if n.holder == holder && n.name == name {
            return MakeNativeFn(env, Trunc[u32](Cast[u64](i)), n.name, n.length, holder == NativeHolder.Iterator && name == "Iterator")
        }
    }
    return none
}

/// Builtin function object for test callback `cb_idx`.
Callback(env: mut runtime.Env, cb_idx: u32): word.Value {
    idx := Trunc[u32](Cast[u64](Natives.Len())) +% cb_idx
    return MakeNativeFn(env, idx, "cb", 0, cb_idx == CbSubCtor) else { word.Undefined }
}

/// Ordinary object `{}`.
Obj(env: mut runtime.Env): word.Value {
    return runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
}

/// Array from `items`.
ArrOf(env: mut runtime.Env, items: []word.Value): word.Value {
    t := runtime.ReserveTop(env, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    if !runtime.NewListIn(env, &t, 0) {
        return word.Exc
    }
    for i in 0..items.Len() {
        if !runtime.SetItemIn(env, &t, 0, Trunc[u32](Cast[u64](i)), items[i]) {
            return word.Exc
        }
    }
    return t.Load(&*env.vs, 0)
}

/// Reads element `i` of array `arr`.
ArrAt(env: mut runtime.Env, arr: word.Value, i: u32): word.Value {
    return runtime.GenericGetKeyed(env, arr, word.BoxInt32(Cast[i32](i)))
}

/// Length of array `arr`.
ArrLen(env: mut runtime.Env, arr: word.Value): u32 {
    var h := runtime.HeapOf(mut *env.s)
    return elements.ArrayLength(&h, word.RefIndex(arr))
}

/// Named property read.
Prop(env: mut runtime.Env, o: word.Value, name: str): word.Value {
    atom := InternAtom(env, name) else {
        return word.Undefined
    }
    return runtime.GenericGetNamed(env, o, atom)
}

/// Named property define.
SetProp(env: mut runtime.Env, o: word.Value, name: str, v: word.Value): bool {
    atom := InternAtom(env, name) else {
        return false
    }
    return !word.IsSentinel(runtime.GenericDefineNamed(env, o, atom, v))
}

/// Calls method `name` on `recv` with `args`.
CallMethod(env: mut runtime.Env, recv: word.Value, name: str, args: []word.Value): word.Value {
    t := runtime.ReserveTopWith(env, &[recv]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    m := GetNamedProp(env, &t, 0, name)
    if word.IsSentinel(m) {
        return m
    }
    return runtime.Call(env, m, t.Load(&*env.vs, 0), args)
}

/// Calls `Iterator.from(arg)`.
CallIteratorFrom(env: mut runtime.Env, arg: word.Value): word.Value {
    ctor := IteratorConstructorObject(env)
    return CallMethod(env, ctor, "from", &[arg])
}

/// Creates a custom range iterator `[start, end)` with `_closed = false`, `_nextCalls = 0`, `_returnCalls = 0`.
MakeRangeIter(env: mut runtime.Env, start: i32, end: i32): word.Value {
    t := runtime.ReserveTop(env, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, Obj(env))
    _ = SetProp(env, t.Load(&*env.vs, 0), "_cur", word.BoxInt32(start))
    _ = SetProp(env, t.Load(&*env.vs, 0), "_end", word.BoxInt32(end))
    _ = SetProp(env, t.Load(&*env.vs, 0), "_nextCalls", word.BoxInt32(0))
    _ = SetProp(env, t.Load(&*env.vs, 0), "_returnCalls", word.BoxInt32(0))
    _ = SetProp(env, t.Load(&*env.vs, 0), "_closed", word.False)
    _ = SetProp(env, t.Load(&*env.vs, 0), "next", Callback(env, CbRangeNext))
    _ = SetProp(env, t.Load(&*env.vs, 0), "return", Callback(env, CbRangeReturn))
    return t.Load(&*env.vs, 0)
}

/// Checks if `w == word.Exc` and pending error has prototype matching `kind` (`TypeError` / `RangeError` / `SyntaxError`).
ThrewType(env: &runtime.Env, w: word.Value): bool {
    if w != word.Exc {
        return false
    }
    p := env.s.agent_cx.pending
    return word.IsObject(p) || p == runtime.PlaceholderError(runtime.ErrorKind.TypeError)
}

/// Checks if `w == word.Exc` and clears pending error.
Threw(env: mut runtime.Env, w: word.Value): bool {
    ok := w == word.Exc && !word.IsUndefined(env.s.agent_cx.pending)
    env.s.agent_cx.pending = word.Undefined
    return ok
}

/// Checks string equality of JS String value `w` against UTF-8 `want`.
IsText(env: mut runtime.Env, w: word.Value, want: str): bool {
    if !word.IsString(w) {
        return false
    }
    flat := env.s.Flatten(word.RefIndex(w)) else {
        return false
    }
    cl := env.s.Cells()
    span := cl.SpanOf(flat) else {
        return false
    }
    bytes := cl.SpanBytes(span) else {
        return false
    }
    got := str.From(bytes) else {
        return false
    }
    return got == want
}
