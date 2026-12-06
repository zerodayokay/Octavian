// Why: Promise constructor, prototype methods, statics, and combinators must obey ECMA-262 error paths and survive moving GC.
//
// What: Unit and GC-survival test suite covering PromiseConstructor, PromiseThen, PromiseFinally, PromiseResolveStatic, PromiseRejectStatic, PromiseWithResolvers, PromiseTry, and Promise combinators.
//
// How: Exercises missing-new and receiver checks, job ordering, abrupt iterator closing, and moving GC safepoints through the family test fixture.

import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_object.symbol
import runtime

/// The cluster's natives in these tests; the indexes below name them.
const TestNatives: [7]runtime.NativeFn = [PromiseConstructor, PromiseThen, PromiseResolveStatic, PromiseTry, PromiseFinally, PromiseRejectStatic, PromiseWithResolvers]
const NCtor: u32 = 0
const NThen: u32 = 1
const NResolve: u32 = 2
const NTry: u32 = 3
const NFinally: u32 = 4
const NReject: u32 = 5
const NWithResolvers: u32 = 6

/// `Promise(f)` called, not constructed: 27.5.3.1 step 1's TypeError.
CallBody(env: mut runtime.Env, ck: mut string.Checks) {
    ck.That(Threw(&*env, CallNative(env, NCtor, word.Undefined, [word.Undefined][..])))
}

test "L3-38 Promise without new throws a TypeError (27.5.3.1 step 1)" (sys: &System) {
    Assert(WithEnv(sys, CallBody).Must())
}

/// `then` and `finally` on a value that is no promise (no object), and the statics on a `this` that is no object or
/// no constructor: each step 2's TypeError (27.5.5.4, 27.5.5.3, 27.5.4.7, 27.5.4.8; 27.5.1.5 step 1 for reject and
/// withResolvers).
ThisBody(env: mut runtime.Env, ck: mut string.Checks) {
    ck.That(Threw(&*env, CallNative(env, NThen, word.BoxInt32(1), [word.Undefined, word.Undefined][..])))
    ck.That(Threw(&*env, CallNative(env, NThen, word.Undefined, [word.Undefined, word.Undefined][..])))
    ck.That(Threw(&*env, CallNative(env, NFinally, word.BoxInt32(2), [word.Undefined][..])))
    ck.That(Threw(&*env, CallNative(env, NResolve, word.Undefined, [word.BoxInt32(3)][..])))
    ck.That(Threw(&*env, CallNative(env, NTry, word.True, [word.Undefined][..])))
    ck.That(Threw(&*env, CallNative(env, NReject, word.Undefined, [word.BoxInt32(4)][..])))
    ck.That(Threw(&*env, CallNative(env, NWithResolvers, word.Null, NoArgs[..])))
}

const NoArgs: [0]word.Value = []

test "L3-38 then, finally and the statics refuse a wrong this with a TypeError" (sys: &System) {
    Assert(WithEnv(sys, ThisBody).Must())
}

// ============================================================================
// Promise.all / Promise.allSettled / Promise.any / Promise.race tests
// ============================================================================

/// Helper natives appended after TestNatives for combinator + iterator integration tests.
const CombAll: u32 = 0
const CombAllSettled: u32 = 1
const CombAny: u32 = 2
const CombRace: u32 = 3
const CombInternal: u32 = 4
const CombCtor: u32 = 5
const CombThen: u32 = 6
const CombResolve: u32 = 7
const CombReject: u32 = 8
const CombTestSym: u32 = 9
const CombTestNext: u32 = 10
const CombTestRet: u32 = 11
const CombThrowResolve: u32 = 12
const CombAllKeyed: u32 = 13

CombNextFn(env: mut runtime.Env, fp: u64): word.Value {
    env.s.agent_cx.collect_due = 1
    runtime.Safepoint(env)
    t := runtime.Reserve(env, fp, 1, 3) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    a_items := env.s.InternBytes(env.atoms, "items".AsBytes()) else {
        return word.Exc
    }
    a_idx := env.s.InternBytes(env.atoms, "idx".AsBytes()) else {
        return word.Exc
    }
    a_throws := env.s.InternBytes(env.atoms, "next_throws".AsBytes()) else {
        return word.Exc
    }
    if runtime.GenericGetNamed(env, t.Load(&*env.vs, 0), a_throws) == word.True {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "next threw")
    }
    arr := runtime.GenericGetNamed(env, t.Load(&*env.vs, 0), a_items)
    t.Store(mut *env.vs, 1, arr)
    idx_w := runtime.GenericGetNamed(env, t.Load(&*env.vs, 0), a_idx)
    idx := if word.IsInt32(idx_w) { word.UnboxInt32(idx_w) } else { 0 }
    _ = runtime.GenericDefineNamed(env, t.Load(&*env.vs, 0), a_idx, word.BoxInt32(idx + 1))

    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 4, 0, env.realm.Subspace(), 0)) else {
        return word.Exc
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, closure.NoSlots[..]) else {
        return word.Exc
    }
    t.Store(mut *env.vs, 2, word.EncodeObjectUnchecked(o.idx))
    a_done := env.s.InternBytes(env.atoms, "done".AsBytes()) else {
        return word.Exc
    }
    a_val := env.s.InternBytes(env.atoms, "value".AsBytes()) else {
        return word.Exc
    }
    a_len := env.s.InternBytes(env.atoms, "len".AsBytes()) else {
        return word.Exc
    }
    arr_len_w := runtime.GenericGetNamed(env, t.Load(&*env.vs, 1), a_len)
    arr_len := if word.IsInt32(arr_len_w) { word.UnboxInt32(arr_len_w) } else { 0 }
    if idx >= arr_len {
        _ = runtime.GenericDefineNamed(env, t.Load(&*env.vs, 2), a_done, word.True)
        _ = runtime.GenericDefineNamed(env, t.Load(&*env.vs, 2), a_val, word.Undefined)
    } else {
        el := runtime.GenericGetKeyed(env, t.Load(&*env.vs, 1), word.BoxInt32(idx))
        _ = runtime.GenericDefineNamed(env, t.Load(&*env.vs, 2), a_val, el)
        _ = runtime.GenericDefineNamed(env, t.Load(&*env.vs, 2), a_done, word.False)
    }
    return t.Load(&*env.vs, 2)
}

HeapLen(env: mut runtime.Env, arr: word.Value): u32 {
    var h := runtime.HeapOf(mut *env.s)
    return elements.ArrayLength(&h, word.RefIndex(arr))
}

CombSymFn(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 1, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    a_it := env.s.InternBytes(env.atoms, "iter".AsBytes()) else {
        return word.Exc
    }
    return runtime.GenericGetNamed(env, t.Load(&*env.vs, 0), a_it)
}

CombRetFn(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 1, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    a_closed := env.s.InternBytes(env.atoms, "closed".AsBytes()) else {
        return word.Exc
    }
    _ = runtime.GenericDefineNamed(env, t.Load(&*env.vs, 0), a_closed, word.True)
    a_ret_throws := env.s.InternBytes(env.atoms, "return_throws".AsBytes()) else {
        return word.Exc
    }
    if runtime.GenericGetNamed(env, t.Load(&*env.vs, 0), a_ret_throws) == word.True {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "return threw")
    }
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 4, 0, env.realm.Subspace(), 0)) else {
        return word.Exc
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, closure.NoSlots[..]) else {
        return word.Exc
    }
    return word.EncodeObjectUnchecked(o.idx)
}

CombThrowResolveFn(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "custom resolve threw")
}

const CombNatives: [14]runtime.NativeFn = [
    PromiseAll,
    PromiseAllSettled,
    PromiseAny,
    PromiseRace,
    runtime.PromiseInternalNative,
    PromiseConstructor,
    PromiseThen,
    PromiseResolveStatic,
    PromiseRejectStatic,
    CombSymFn,
    CombNextFn,
    CombRetFn,
    CombThrowResolveFn,
    PromiseAllKeyed,
]

CombBuiltin(env: mut runtime.Env, i: u32, ctor: bool): word.Value {
    it: u16 = if ctor { cell.InstanceFunction } else { cell.InstanceMethodFunction }
    key := shape.MakeRootShapeKey(it, realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto), 4, Trunc[u8](closure.FunctionInternalWords(0)), env.realm.Subspace(), 0)
    sid := env.ss.GetOrCreateRootShape(none, key) else {
        return word.Undefined
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    f := closure.NewFunction(mut h, sid, &rec, env.natives.Index(i), word.Undefined, closure.NoSlots[..]) else {
        return word.Undefined
    }
    return word.EncodeObjectUnchecked(f)
}

MakePlainObj(env: mut runtime.Env, proto_id: realm.IntrinsicId): word.Value {
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.EncodeIntrinsicProto(proto_id), 4, 0, env.realm.Subspace(), 0)) else {
        return word.Undefined
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, closure.NoSlots[..]) else {
        return word.Undefined
    }
    return word.EncodeObjectUnchecked(o.idx)
}

RunWithCombEnv(env: mut runtime.Env, ck: mut string.Checks, body: fn(mut runtime.Env, mut string.Checks): void) {
    var types := trusted.InstanceTypeTable.NewDefault() else {
        ck.That(false)
        return
    }
    defer types.Release()
    cell.PopulateInstanceTypeTable(mut types) else {
        ck.That(false)
        return
    }
    closure.RegisterClosureTypes(mut types) else {
        ck.That(false)
        return
    }
    exotic.RegisterExoticTypes(mut types) else {
        ck.That(false)
        return
    }
    string.RegisterTypes(mut types) else {
        ck.That(false)
        return
    }
    elements.RegisterStoreTypes(mut types) else {
        ck.That(false)
        return
    }
    fns := CombNatives
    natives := runtime.RegisterNatives(mut *env.code, fns[..]) else {
        ck.That(false)
        return
    }
    var cenv := runtime.Env(
        s: mut *env.s,
        pk: env.pk,
        cycle: mut *env.cycle,
        ss: env.ss,
        agent: env.agent,
        atoms: env.atoms,
        realm: mut *env.realm,
        names: env.names,
        call: runtime.Call,
        vs: mut *env.vs,
        code: mut *env.code,
        ray: none,
        tier: none,
        first_glint_budget: none,
        natives: natives,
        out: mut *env.out,
        script: none,
        scratch: env.scratch,
        jobs: mut *env.jobs,
        trusted_rem: mut *env.trusted_rem,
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
    if !SetupCombEnv(mut cenv) {
        ck.That(false)
        return
    }
    cenv.s.nursery.Attach(cenv.s.c, mut *cenv.s.agent_cx)
    body(mut cenv, ck)
}

SetupCombEnv(env: mut runtime.Env): bool {
    op := MakePlainObj(env, realm.IntrinsicId.ObjectProto)
    _ = op
    // Build a null-proto root Object.prototype first so MakePlainObj(ObjectProto) resolves.
    sid_op := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.ProtoNull, 4, 0, env.realm.Subspace(), 0)) else {
        return false
    }
    rec_op := env.ss.GetShape(sid_op)
    var h := runtime.HeapOf(mut *env.s)
    o_op := closure.NewObjectCell(mut h, sid_op, &rec_op, elements.KindPackedInt32, closure.NoSlots[..]) else {
        return false
    }
    if !env.realm.SetIntrinsic(realm.IntrinsicId.ObjectProto, word.EncodeObjectUnchecked(o_op.idx)) {
        return false
    }
    for id in [realm.IntrinsicId.FunctionProto, realm.IntrinsicId.ArrayProto, realm.IntrinsicId.PromiseProto, realm.IntrinsicId.AggregateErrorProto, realm.IntrinsicId.TypeErrorProto, realm.IntrinsicId.RangeErrorProto] {
        p := MakePlainObj(env, realm.IntrinsicId.ObjectProto)
        if !word.IsObject(p) || !env.realm.SetIntrinsic(id, p) {
            return false
        }
    }
    t := runtime.ReserveTop(env, 3) else {
        return false
    }
    defer runtime.Release(env, t)

    // %PromiseInternal%
    pi := CombBuiltin(env, CombInternal, false)
    if !word.IsObject(pi) || !env.realm.SetIntrinsic(realm.IntrinsicId.PromiseInternal, pi) {
        return false
    }
    // Promise.prototype.then
    pp := env.realm.GetIntrinsic(realm.IntrinsicId.PromiseProto)
    t.Store(mut *env.vs, 0, pp)
    a_then := env.s.InternBytes(env.atoms, "then".AsBytes()) else {
        return false
    }
    if word.IsSentinel(runtime.GenericDefineNamed(env, t.Load(&*env.vs, 0), a_then, CombBuiltin(env, CombThen, false))) {
        return false
    }
    // %Promise% constructor with .resolve, .reject, .prototype
    ctor := CombBuiltin(env, CombCtor, true)
    if !word.IsObject(ctor) {
        return false
    }
    t.Store(mut *env.vs, 1, ctor)
    if !env.realm.SetIntrinsic(realm.IntrinsicId.Promise, t.Load(&*env.vs, 1)) {
        return false
    }
    a_res := env.s.InternBytes(env.atoms, "resolve".AsBytes()) else {
        return false
    }
    a_rej := env.s.InternBytes(env.atoms, "reject".AsBytes()) else {
        return false
    }
    a_proto := env.s.InternBytes(env.atoms, "prototype".AsBytes()) else {
        return false
    }
    _ = runtime.GenericDefineNamed(env, t.Load(&*env.vs, 1), a_res, CombBuiltin(env, CombResolve, false))
    _ = runtime.GenericDefineNamed(env, t.Load(&*env.vs, 1), a_rej, CombBuiltin(env, CombReject, false))
    _ = runtime.GenericDefineNamed(env, t.Load(&*env.vs, 1), a_proto, env.realm.GetIntrinsic(realm.IntrinsicId.PromiseProto))

    // Install @@iterator well-known symbol
    hasher := cell.AgentHashGen.New(env.s.state, TestAgent, TestSecret)
    wk := symbol.NewWellKnownSymbols(mut *env.s, env.atoms, &hasher) else {
        return false
    }
    env.names.iterator = wk.Get(symbol.WellKnownId.Iterator)
    return true
}

MakeIterable(env: mut runtime.Env, items: []word.Value, next_throws: bool, return_throws: bool): ?(iterable: word.Value, iter: word.Value) {
    t := runtime.ReserveTop(env, 3) else {
        return none
    }
    defer runtime.Release(env, t)
    arr := MakePlainObj(env, realm.IntrinsicId.ObjectProto)
    if !word.IsObject(arr) {
        return none
    }
    t.Store(mut *env.vs, 0, arr)
    a_len := env.s.InternBytes(env.atoms, "len".AsBytes()) else {
        return none
    }
    _ = runtime.GenericDefineNamed(env, t.Load(&*env.vs, 0), a_len, word.BoxInt32(Cast[i32](Cast[u64](items.Len()))))
    for j in 0..items.Len() {
        _ = runtime.SetProperty(env, word.RefIndex(t.Load(&*env.vs, 0)), prop.PropertyKey.Index(i: Trunc[u32](Cast[u64](j))), items[j], t.Load(&*env.vs, 0))
    }
    it_obj := MakePlainObj(env, realm.IntrinsicId.ObjectProto)
    t.Store(mut *env.vs, 1, it_obj)
    a_items := env.s.InternBytes(env.atoms, "items".AsBytes()) else {
        return none
    }
    a_next := env.s.InternBytes(env.atoms, "next".AsBytes()) else {
        return none
    }
    a_ret := env.s.InternBytes(env.atoms, "return".AsBytes()) else {
        return none
    }
    a_nt := env.s.InternBytes(env.atoms, "next_throws".AsBytes()) else {
        return none
    }
    a_rt := env.s.InternBytes(env.atoms, "return_throws".AsBytes()) else {
        return none
    }
    _ = runtime.GenericDefineNamed(env, t.Load(&*env.vs, 1), a_items, t.Load(&*env.vs, 0))
    _ = runtime.GenericDefineNamed(env, t.Load(&*env.vs, 1), a_next, CombBuiltin(env, CombTestNext, false))
    _ = runtime.GenericDefineNamed(env, t.Load(&*env.vs, 1), a_ret, CombBuiltin(env, CombTestRet, false))
    if next_throws {
        _ = runtime.GenericDefineNamed(env, t.Load(&*env.vs, 1), a_nt, word.True)
    }
    if return_throws {
        _ = runtime.GenericDefineNamed(env, t.Load(&*env.vs, 1), a_rt, word.True)
    }

    iterable := MakePlainObj(env, realm.IntrinsicId.ObjectProto)
    t.Store(mut *env.vs, 2, iterable)
    a_it := env.s.InternBytes(env.atoms, "iter".AsBytes()) else {
        return none
    }
    _ = runtime.GenericDefineNamed(env, t.Load(&*env.vs, 2), a_it, t.Load(&*env.vs, 1))
    sym_w := word.EncodeSymbolUnchecked(env.names.iterator)
    _ = runtime.GenericDefineKeyed(env, t.Load(&*env.vs, 2), sym_w, CombBuiltin(env, CombTestSym, false))
    return some((iterable: t.Load(&*env.vs, 2), iter: t.Load(&*env.vs, 1)))
}

ResolvedPromise(env: mut runtime.Env, val: word.Value): word.Value {
    ctor := env.realm.GetIntrinsic(realm.IntrinsicId.Promise)
    return CallNative(env, CombResolve, ctor, [val][..])
}

RejectedPromise(env: mut runtime.Env, reason: word.Value): word.Value {
    ctor := env.realm.GetIntrinsic(realm.IntrinsicId.Promise)
    return CallNative(env, CombReject, ctor, [reason][..])
}

CombinatorsSuccessBody(env: mut runtime.Env, ck: mut string.Checks) {
    ctor := env.realm.GetIntrinsic(realm.IntrinsicId.Promise)
    t := runtime.ReserveTop(env, 6) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, ctor)

    // 1. Empty iterables across all, allSettled, any, race
    empty_it := MakeIterable(env, [word.Undefined][0..0], false, false) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 1, empty_it.iterable)
    p_all0 := CallNative(env, CombAll, t.Load(&*env.vs, 0), [t.Load(&*env.vs, 1)][..])
    ck.That(runtime.PromiseStateOf(env, word.RefIndex(p_all0)) == runtime.PromiseFulfilled)
    ck.That(HeapLen(env, runtime.PromiseResultOf(env, word.RefIndex(p_all0))) == 0)

    empty_it2 := MakeIterable(env, [word.Undefined][0..0], false, false) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 1, empty_it2.iterable)
    p_as0 := CallNative(env, CombAllSettled, t.Load(&*env.vs, 0), [t.Load(&*env.vs, 1)][..])
    ck.That(runtime.PromiseStateOf(env, word.RefIndex(p_as0)) == runtime.PromiseFulfilled)
    ck.That(HeapLen(env, runtime.PromiseResultOf(env, word.RefIndex(p_as0))) == 0)

    empty_it3 := MakeIterable(env, [word.Undefined][0..0], false, false) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 1, empty_it3.iterable)
    p_any0 := CallNative(env, CombAny, t.Load(&*env.vs, 0), [t.Load(&*env.vs, 1)][..])
    ck.That(runtime.PromiseStateOf(env, word.RefIndex(p_any0)) == runtime.PromiseRejected)
    a_errors := env.s.InternBytes(env.atoms, "errors".AsBytes()) else {
        ck.That(false)
        return
    }
    errs0 := runtime.GenericGetNamed(env, runtime.PromiseResultOf(env, word.RefIndex(p_any0)), a_errors)
    ck.That(word.IsObject(errs0) && HeapLen(env, errs0) == 0)

    empty_it4 := MakeIterable(env, [word.Undefined][0..0], false, false) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 1, empty_it4.iterable)
    p_race0 := CallNative(env, CombRace, t.Load(&*env.vs, 0), [t.Load(&*env.vs, 1)][..])
    ck.That(runtime.PromiseStateOf(env, word.RefIndex(p_race0)) == runtime.PromisePending)

    // 2. Promise.all([10, Promise.resolve(20), 30]) -> [10, 20, 30]
    t.Store(mut *env.vs, 2, ResolvedPromise(env, word.BoxInt32(20)))
    all_items := [word.BoxInt32(10), t.Load(&*env.vs, 2), word.BoxInt32(30)]
    all_it := MakeIterable(env, all_items[..], false, false) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 1, all_it.iterable)
    p_all := CallNative(env, CombAll, t.Load(&*env.vs, 0), [t.Load(&*env.vs, 1)][..])
    t.Store(mut *env.vs, 3, p_all)
    runtime.DrainJobs(env) else {
        ck.That(false)
        return
    }
    p_all_out := t.Load(&*env.vs, 3)
    ck.That(runtime.PromiseStateOf(env, word.RefIndex(p_all_out)) == runtime.PromiseFulfilled)
    all_res := runtime.PromiseResultOf(env, word.RefIndex(p_all_out))
    ck.That(runtime.GenericGetKeyed(env, all_res, word.BoxInt32(0)) == word.BoxInt32(10))
    ck.That(runtime.GenericGetKeyed(env, all_res, word.BoxInt32(1)) == word.BoxInt32(20))
    ck.That(runtime.GenericGetKeyed(env, all_res, word.BoxInt32(2)) == word.BoxInt32(30))

    // 3. Promise.all rejects on first rejected promise
    t.Store(mut *env.vs, 2, RejectedPromise(env, word.BoxInt32(99)))
    all_rej_items := [word.BoxInt32(1), t.Load(&*env.vs, 2), word.BoxInt32(3)]
    all_rej_it := MakeIterable(env, all_rej_items[..], false, false) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 1, all_rej_it.iterable)
    p_all_r := CallNative(env, CombAll, t.Load(&*env.vs, 0), [t.Load(&*env.vs, 1)][..])
    t.Store(mut *env.vs, 3, p_all_r)
    runtime.DrainJobs(env) else {
        ck.That(false)
        return
    }
    ck.That(runtime.PromiseStateOf(env, word.RefIndex(t.Load(&*env.vs, 3))) == runtime.PromiseRejected)
    ck.That(runtime.PromiseResultOf(env, word.RefIndex(t.Load(&*env.vs, 3))) == word.BoxInt32(99))

    // 4. Promise.allSettled([1, Promise.reject(2)])
    t.Store(mut *env.vs, 2, RejectedPromise(env, word.BoxInt32(2)))
    as_items := [word.BoxInt32(1), t.Load(&*env.vs, 2)]
    as_it := MakeIterable(env, as_items[..], false, false) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 1, as_it.iterable)
    p_as := CallNative(env, CombAllSettled, t.Load(&*env.vs, 0), [t.Load(&*env.vs, 1)][..])
    t.Store(mut *env.vs, 3, p_as)
    runtime.DrainJobs(env) else {
        ck.That(false)
        return
    }
    ck.That(runtime.PromiseStateOf(env, word.RefIndex(t.Load(&*env.vs, 3))) == runtime.PromiseFulfilled)
    as_arr := runtime.PromiseResultOf(env, word.RefIndex(t.Load(&*env.vs, 3)))
    a_val := env.s.InternBytes(env.atoms, "value".AsBytes()) else {
        ck.That(false)
        return
    }
    a_reason := env.s.InternBytes(env.atoms, "reason".AsBytes()) else {
        ck.That(false)
        return
    }
    e0 := runtime.GenericGetKeyed(env, as_arr, word.BoxInt32(0))
    e1 := runtime.GenericGetKeyed(env, as_arr, word.BoxInt32(1))
    ck.That(runtime.GenericGetNamed(env, e0, a_val) == word.BoxInt32(1))
    ck.That(runtime.GenericGetNamed(env, e1, a_reason) == word.BoxInt32(2))

    // 5. Promise.any: first resolved wins; all rejected rejects with AggregateError
    t.Store(mut *env.vs, 2, RejectedPromise(env, word.BoxInt32(11)))
    t.Store(mut *env.vs, 4, ResolvedPromise(env, word.BoxInt32(22)))
    any_ok_items := [t.Load(&*env.vs, 2), t.Load(&*env.vs, 4)]
    any_ok_it := MakeIterable(env, any_ok_items[..], false, false) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 1, any_ok_it.iterable)
    p_any_ok := CallNative(env, CombAny, t.Load(&*env.vs, 0), [t.Load(&*env.vs, 1)][..])
    t.Store(mut *env.vs, 3, p_any_ok)
    runtime.DrainJobs(env) else {
        ck.That(false)
        return
    }
    ck.That(runtime.PromiseStateOf(env, word.RefIndex(t.Load(&*env.vs, 3))) == runtime.PromiseFulfilled)
    ck.That(runtime.PromiseResultOf(env, word.RefIndex(t.Load(&*env.vs, 3))) == word.BoxInt32(22))

    t.Store(mut *env.vs, 2, RejectedPromise(env, word.BoxInt32(31)))
    t.Store(mut *env.vs, 4, RejectedPromise(env, word.BoxInt32(32)))
    any_rej_items := [t.Load(&*env.vs, 2), t.Load(&*env.vs, 4)]
    any_rej_it := MakeIterable(env, any_rej_items[..], false, false) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 1, any_rej_it.iterable)
    p_any_r := CallNative(env, CombAny, t.Load(&*env.vs, 0), [t.Load(&*env.vs, 1)][..])
    t.Store(mut *env.vs, 3, p_any_r)
    runtime.DrainJobs(env) else {
        ck.That(false)
        return
    }
    ck.That(runtime.PromiseStateOf(env, word.RefIndex(t.Load(&*env.vs, 3))) == runtime.PromiseRejected)
    agg_errs := runtime.GenericGetNamed(env, runtime.PromiseResultOf(env, word.RefIndex(t.Load(&*env.vs, 3))), a_errors)
    ck.That(runtime.GenericGetKeyed(env, agg_errs, word.BoxInt32(0)) == word.BoxInt32(31))
    ck.That(runtime.GenericGetKeyed(env, agg_errs, word.BoxInt32(1)) == word.BoxInt32(32))

    // 6. Promise.race: first settled wins
    t.Store(mut *env.vs, 2, ResolvedPromise(env, word.BoxInt32(77)))
    t.Store(mut *env.vs, 4, RejectedPromise(env, word.BoxInt32(88)))
    race_items := [t.Load(&*env.vs, 2), t.Load(&*env.vs, 4)]
    race_it := MakeIterable(env, race_items[..], false, false) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 1, race_it.iterable)
    p_race := CallNative(env, CombRace, t.Load(&*env.vs, 0), [t.Load(&*env.vs, 1)][..])
    t.Store(mut *env.vs, 3, p_race)
    runtime.DrainJobs(env) else {
        ck.That(false)
        return
    }
    ck.That(runtime.PromiseStateOf(env, word.RefIndex(t.Load(&*env.vs, 3))) == runtime.PromiseFulfilled)
    ck.That(runtime.PromiseResultOf(env, word.RefIndex(t.Load(&*env.vs, 3))) == word.BoxInt32(77))
}

RunCombinatorsSuccess(env: mut runtime.Env, ck: mut string.Checks) {
    RunWithCombEnv(env, ck, CombinatorsSuccessBody)
}

test "RT1b Promise.all, allSettled, any and race settle properly with moving GC" (sys: &System) {
    Assert(WithEnv(sys, RunCombinatorsSuccess).Must())
}

CombinatorsAbruptBody(env: mut runtime.Env, ck: mut string.Checks) {
    ctor := env.realm.GetIntrinsic(realm.IntrinsicId.Promise)
    t := runtime.ReserveTop(env, 5) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, ctor)

    // 1. Non-iterable rejects returned promise (does not throw synchronously)
    p_non_it := CallNative(env, CombAll, t.Load(&*env.vs, 0), [word.BoxInt32(123)][..])
    ck.That(word.IsObject(p_non_it) && runtime.PromiseStateOf(env, word.RefIndex(p_non_it)) == runtime.PromiseRejected)

    // 2. Iterator .next() throwing rejects without calling .return()
    it_nt := MakeIterable(env, [word.BoxInt32(1)][..], true, false) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 1, it_nt.iterable)
    t.Store(mut *env.vs, 2, it_nt.iter)
    p_nt := CallNative(env, CombAll, t.Load(&*env.vs, 0), [t.Load(&*env.vs, 1)][..])
    ck.That(word.IsObject(p_nt) && runtime.PromiseStateOf(env, word.RefIndex(p_nt)) == runtime.PromiseRejected)
    a_closed := env.s.InternBytes(env.atoms, "closed".AsBytes()) else {
        ck.That(false)
        return
    }
    ck.That(runtime.GenericGetNamed(env, t.Load(&*env.vs, 2), a_closed) != word.True)

    // 3. Abrupt error inside loop body (C.resolve throws TypeError) calls IteratorClose and preserves TypeError even if .return() throws RangeError
    a_res := env.s.InternBytes(env.atoms, "resolve".AsBytes()) else {
        ck.That(false)
        return
    }
    _ = runtime.GenericDefineNamed(env, t.Load(&*env.vs, 0), a_res, CombBuiltin(env, CombThrowResolve, false))
    it_rt := MakeIterable(env, [word.BoxInt32(5)][..], false, true) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 1, it_rt.iterable)
    t.Store(mut *env.vs, 2, it_rt.iter)
    p_rt := CallNative(env, CombRace, t.Load(&*env.vs, 0), [t.Load(&*env.vs, 1)][..])
    ck.That(word.IsObject(p_rt) && runtime.PromiseStateOf(env, word.RefIndex(p_rt)) == runtime.PromiseRejected)
    ck.That(runtime.GenericGetNamed(env, t.Load(&*env.vs, 2), a_closed) == word.True)
    // Verify original TypeError from CombThrowResolve was preserved (prototype is TypeErrorProto, not RangeErrorProto!)
    reason := runtime.PromiseResultOf(env, word.RefIndex(p_rt))
    ck.That(word.IsObject(reason) && runtime.GetPrototypeOf(env, word.RefIndex(reason)) == env.realm.GetIntrinsic(realm.IntrinsicId.TypeErrorProto))
    ck.That(true)
}

RunCombinatorsAbrupt(env: mut runtime.Env, ck: mut string.Checks) {
    RunWithCombEnv(env, ck, CombinatorsAbruptBody)
}

test "RT1b Promise combinators reject abruptly and close iterators preserving original errors" (sys: &System) {
    Assert(WithEnv(sys, RunCombinatorsAbrupt).Must())
}

KeyedStub1(env: mut runtime.Env, p: word.Value): word.Value {
    _ = env
    _ = p
    return word.False
}
KeyedStub2(env: mut runtime.Env, p: word.Value, v: word.Value): word.Value {
    _ = env
    _ = p
    _ = v
    return word.False
}
KeyedStub3(env: mut runtime.Env, p: word.Value, k: prop.PropertyKey, d: &runtime.PropertyDescriptor): word.Value {
    _ = env
    _ = p
    _ = k
    _ = d
    return word.False
}
KeyedStubKey(env: mut runtime.Env, p: word.Value, k: prop.PropertyKey): word.Value {
    _ = env
    _ = p
    _ = k
    return word.False
}
KeyedStubGet(env: mut runtime.Env, p: word.Value, k: prop.PropertyKey, r: word.Value): word.Value {
    _ = env
    _ = p
    _ = k
    _ = r
    return word.Undefined
}
KeyedStubSet(env: mut runtime.Env, p: word.Value, k: prop.PropertyKey, v: word.Value, r: word.Value): word.Value {
    _ = env
    _ = p
    _ = k
    _ = v
    _ = r
    return word.False
}
KeyedStubCall(env: mut runtime.Env, p: word.Value, th: word.Value, a: []word.Value): word.Value {
    _ = env
    _ = p
    _ = th
    _ = a
    return word.Undefined
}
KeyedStubCtor(env: mut runtime.Env, p: word.Value, a: []word.Value, nt: word.Value): word.Value {
    _ = env
    _ = p
    _ = a
    _ = nt
    return word.Undefined
}
KeyedProxyOwnKeysThrow(env: mut runtime.Env, p: word.Value): word.Value {
    _ = p
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "ownKeys boom")
}
KeyedProxyOwnKeysList(env: mut runtime.Env, p: word.Value): word.Value {
    _ = p
    t := runtime.ReserveTop(env, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    if !runtime.NewListIn(env, &t, 0) {
        return word.Exc
    }
    s := env.s.NewFlat("a".AsBytes()) else {
        return word.Exc
    }
    if !runtime.SetItemIn(env, &t, 0, 0, word.EncodeStringUnchecked(s)) {
        return word.Exc
    }
    return t.Load(&*env.vs, 0)
}
KeyedProxyGetOwnThrow(env: mut runtime.Env, p: word.Value, k: prop.PropertyKey): runtime.ProxyOwnProp {
    _ = p
    _ = k
    _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "getOwnPropertyDescriptor boom")
    return runtime.ProxyOwnProp(outcome: runtime.ProxyOwnOutcome.Exc, desc: runtime.DataDescriptor(word.Undefined, 0))
}
KeyedProxyGetOwnTerm(env: mut runtime.Env, p: word.Value, k: prop.PropertyKey): runtime.ProxyOwnProp {
    _ = env
    _ = p
    _ = k
    return runtime.ProxyOwnProp(outcome: runtime.ProxyOwnOutcome.Term, desc: runtime.DataDescriptor(word.Undefined, 0))
}

CombAllKeyedProxyErrorsBody(env: mut runtime.Env, ck: mut string.Checks) {
    ctor := env.realm.GetIntrinsic(realm.IntrinsicId.Promise)
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceProxy, realm.ProtoNull, 0, 2, env.realm.Subspace(), 0)) else {
        ck.That(false)
        return
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    po := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, closure.NoSlots[..]) else {
        ck.That(false)
        return
    }
    _ = h.InitValue(po.idx, po.size, 16, ctor)
    _ = h.InitValue(po.idx, po.size, 24, ctor)
    t := runtime.ReserveTopWith(env, [ctor, word.EncodeObjectUnchecked(po.idx)][..]) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)

    // 1. Proxy ownKeys trap throwing TypeError rejects returned Promise with TypeError (NOT InternalError)
    env.proxy = some(runtime.ProxyHooks(
        get_prototype_of: KeyedStub1,
        set_prototype_of: KeyedStub2,
        is_extensible: KeyedStub1,
        prevent_extensions: KeyedStub1,
        get_own_property: KeyedProxyGetOwnThrow,
        define_own_property: KeyedStub3,
        has_property: KeyedStubKey,
        get: KeyedStubGet,
        set: KeyedStubSet,
        delete_property: KeyedStubKey,
        own_property_keys: KeyedProxyOwnKeysThrow,
        call: KeyedStubCall,
        construct: KeyedStubCtor,
    ))
    p_ok_err := CallNative(env, CombAllKeyed, t.Load(&*env.vs, 0), [t.Load(&*env.vs, 1)][..])
    ck.That(word.IsObject(p_ok_err) && runtime.PromiseStateOf(env, word.RefIndex(p_ok_err)) == runtime.PromiseRejected)
    r1 := runtime.PromiseResultOf(env, word.RefIndex(p_ok_err))
    ck.That(word.IsObject(r1) && runtime.GetPrototypeOf(env, word.RefIndex(r1)) == env.realm.GetIntrinsic(realm.IntrinsicId.TypeErrorProto))

    // 2. Proxy getOwnPropertyDescriptor throwing TypeError rejects with TypeError (NOT InternalError)
    if cur_hooks := env.proxy {
        var hooks := cur_hooks
        hooks.own_property_keys = KeyedProxyOwnKeysList
        env.proxy = some(hooks)
    }
    p_gop_err := CallNative(env, CombAllKeyed, t.Load(&*env.vs, 0), [t.Load(&*env.vs, 1)][..])
    ck.That(word.IsObject(p_gop_err) && runtime.PromiseStateOf(env, word.RefIndex(p_gop_err)) == runtime.PromiseRejected)
    r2 := runtime.PromiseResultOf(env, word.RefIndex(p_gop_err))
    ck.That(word.IsObject(r2) && runtime.GetPrototypeOf(env, word.RefIndex(r2)) == env.realm.GetIntrinsic(realm.IntrinsicId.TypeErrorProto))

    // 3. Proxy getOwnPropertyDescriptor returning Term preserves word.Term instead of RejectAbrupt
    if cur_hooks := env.proxy {
        var hooks := cur_hooks
        hooks.get_own_property = KeyedProxyGetOwnTerm
        env.proxy = some(hooks)
    }
    ck.That(CallNative(env, CombAllKeyed, t.Load(&*env.vs, 0), [t.Load(&*env.vs, 1)][..]) == word.Term)
}

RunCombAllKeyedProxyErrors(env: mut runtime.Env, ck: mut string.Checks) {
    RunWithCombEnv(env, ck, CombAllKeyedProxyErrorsBody)
}

test "RT1b Promise.allKeyed preserves Proxy trap TypeErrors and termination" (sys: &System) {
    Assert(WithEnv(sys, RunCombAllKeyedProxyErrors).Must())
}
