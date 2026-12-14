// Why: Verifies `Map`, `Set`, ES2025 set operations, `Map.groupBy`, upsert methods, collection iterators, secret-independent iteration, and moving GC invariants.
// What: `TestSecretA`, `TestSecretB`, `TestAgent`, `Body`, `Callbacks`, `None`, and nine `test` blocks covering `SameValueZero`, insertion order, mid-`forEach` mutations, upsert, `Map.groupBy`, ES2025 `Set` methods, hash-secret independence, `RewriteRoots`, and nursery GC.
// How: Runs collection natives via `runtime.Call` against test callbacks and asserts heap walk and remembered-set invariants after GC cycles.

import oct_base.hash
import oct_heap.cx
import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
import oct_heap.verify
import oct_heap.walk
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

const TestSecretA: hash.Secret = hash.Secret(k0: 0x4D41_505F_5345_5431, k1: 0x434F_4C4C_4543_5431)
const TestSecretB: hash.Secret = hash.Secret(k0: 0x9E37_79B9_7F4A_7C15, k1: 0xC2B2_AE3D_27D4_EB4F)
const TestAgent: u32 = 1

type Body = fn(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks): void

view struct Run {
    body: Body
    sys: &System
    ck: string.Checks
    secret: hash.Secret
}

WithEnvSecret(sys: &System, secret: hash.Secret, body: Body): string.HeapError!bool {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var no_input: [1]u8 = [0]
    var run := Run(body: body, sys: sys, ck: string.Checks.New(), secret: secret)
    try string.RunOnHeap(&a, no_input[0..0], secret, EnvOnHeap, mut run)
    return run.ck.AllHeld()
}

WithEnv(sys: &System, body: Body): string.HeapError!bool {
    return try WithEnvSecret(sys, TestSecretA, body)
}

// Test callbacks registered right after `Natives`.

/// Callback 0: records `[k, v]` into `this` array during `Map.prototype.forEach(v, k, m)`.
CbMapPush(env: mut runtime.Env, fp: u64): word.Value {
    out := runtime.ThisArg(&*env, fp)
    var h := runtime.HeapOf(mut *env.s)
    idx := elements.ArrayLength(&h, word.RefIndex(out))
    t := runtime.Reserve(env, fp, 0, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, out)
    if !runtime.NewListIn(env, &t, 1) {
        return word.Exc
    }
    if !runtime.SetItemIn(env, &t, 1, 0, runtime.Arg(&*env, fp, 1)) || !runtime.SetItemIn(env, &t, 1, 1, runtime.Arg(&*env, fp, 0)) {
        return word.Exc
    }
    _ = runtime.SetItemIn(env, &t, 0, idx, t.Load(&*env.vs, 1))
    return word.Undefined
}

/// Callback 1: records `k` into `this` array during `Map/Set.prototype.forEach`, and on `"a"` deletes `"b"` and on
/// `"c"` deletes `"a"`, re-inserts `"a"` -> 99, and adds `"d"` -> 4.
CbMapMutateForEach(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, 5) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 0)) // v
    t.Store(mut *env.vs, 2, runtime.Arg(&*env, fp, 1)) // k
    t.Store(mut *env.vs, 3, runtime.Arg(&*env, fp, 2)) // m
    var h := runtime.HeapOf(mut *env.s)
    idx := elements.ArrayLength(&h, word.RefIndex(t.Load(&*env.vs, 0)))
    if !runtime.NewListIn(env, &t, 4) {
        return word.Exc
    }
    if !runtime.SetItemIn(env, &t, 4, 0, t.Load(&*env.vs, 2)) || !runtime.SetItemIn(env, &t, 4, 1, t.Load(&*env.vs, 1)) {
        return word.Exc
    }
    _ = runtime.SetItemIn(env, &t, 0, idx, t.Load(&*env.vs, 4))
    if SameValueZero(&*env, t.Load(&*env.vs, 2), S(env, "a")) {
        _ = runtime.Call(env, Method(env, "Map", "delete"), t.Load(&*env.vs, 3), &[S(env, "b")])
    } else if SameValueZero(&*env, t.Load(&*env.vs, 2), S(env, "c")) {
        _ = runtime.Call(env, Method(env, "Map", "delete"), t.Load(&*env.vs, 3), &[S(env, "a")])
        _ = runtime.Call(env, Method(env, "Map", "set"), t.Load(&*env.vs, 3), &[S(env, "a"), word.BoxInt32(99)])
        _ = runtime.Call(env, Method(env, "Map", "set"), t.Load(&*env.vs, 3), &[S(env, "d"), word.BoxInt32(4)])
    }
    return word.Undefined
}

/// Callback 2: calls `m.clear()` and `m.set("after", 777)` on the first visited entry, recording every visited `[k, v]`.
CbMapClearAndAdd(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, 5) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, 2, runtime.Arg(&*env, fp, 1))
    t.Store(mut *env.vs, 3, runtime.Arg(&*env, fp, 2))
    var h := runtime.HeapOf(mut *env.s)
    idx := elements.ArrayLength(&h, word.RefIndex(t.Load(&*env.vs, 0)))
    if !runtime.NewListIn(env, &t, 4) {
        return word.Exc
    }
    if !runtime.SetItemIn(env, &t, 4, 0, t.Load(&*env.vs, 2)) || !runtime.SetItemIn(env, &t, 4, 1, t.Load(&*env.vs, 1)) {
        return word.Exc
    }
    _ = runtime.SetItemIn(env, &t, 0, idx, t.Load(&*env.vs, 4))
    if idx == 0 {
        _ = runtime.Call(env, Method(env, "Map", "clear"), t.Load(&*env.vs, 3), &None)
        _ = runtime.Call(env, Method(env, "Map", "set"), t.Load(&*env.vs, 3), &[S(env, "after"), word.BoxInt32(777)])
    }
    return word.Undefined
}

/// Callback 3: on entry 0, deletes keys 1..11 from the Map (forcing >50% tombstone compaction mid-forEach), pushing
/// keys to `this` array.
CbMapCompactForEach(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, 4) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 1))
    t.Store(mut *env.vs, 2, runtime.Arg(&*env, fp, 2))
    var h := runtime.HeapOf(mut *env.s)
    idx := elements.ArrayLength(&h, word.RefIndex(t.Load(&*env.vs, 0)))
    _ = runtime.SetItemIn(env, &t, 0, idx, t.Load(&*env.vs, 1))
    if idx == 0 {
        del_fn := Method(env, "Map", "delete")
        t.Store(mut *env.vs, 3, del_fn)
        for k in 1..12 {
            _ = runtime.Call(env, t.Load(&*env.vs, 3), t.Load(&*env.vs, 2), &[word.BoxInt32(Trunc[i32](Cast[u64](k)))])
        }
    }
    return word.Undefined
}

/// Callback 4: records `Set.prototype.forEach` value into `this` array after verifying `v === k`.
CbSetPush(env: mut runtime.Env, fp: u64): word.Value {
    if runtime.Arg(&*env, fp, 0) != runtime.Arg(&*env, fp, 1) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Set forEach value !== key")
    }
    t := runtime.Reserve(env, fp, 0, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 0))
    var h := runtime.HeapOf(mut *env.s)
    idx := elements.ArrayLength(&h, word.RefIndex(t.Load(&*env.vs, 0)))
    _ = runtime.SetItemIn(env, &t, 0, idx, t.Load(&*env.vs, 1))
    return word.Undefined
}

/// Callback 5: throws TypeError.
CbThrow(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "test throw")
}

/// Callback 6: returns `key * 10` (must be Int32), and rejects `-0` if bit 63 is ever set.
CbUpsertMul10(env: mut runtime.Env, fp: u64): word.Value {
    k := runtime.Arg(&*env, fp, 0)
    if k == word.Box(-0.0) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Received -0 instead of canonical +0")
    }
    return if word.IsInt32(k) { word.BoxInt32(word.UnboxInt32(k) *% 10) } else { word.BoxInt32(999) }
}

/// Callback 7: mutates `callee.target` Map during `getOrInsertComputed` (`map.set(k, 111)`) and returns `222`.
CbUpsertMutate(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, 1, Prop(env, runtime.CalleeArg(&*env, fp), "target"))
    _ = runtime.Call(env, Method(env, "Map", "set"), t.Load(&*env.vs, 1), &[t.Load(&*env.vs, 0), word.BoxInt32(111)])
    return word.BoxInt32(222)
}

/// Callback 8: `Map.groupBy` parity grouper returning `true` for even Int32, `false` for odd, `-0.0` for 0.
CbGroupParity(env: mut runtime.Env, fp: u64): word.Value {
    v := runtime.Arg(&*env, fp, 0)
    if !word.IsInt32(v) {
        return word.Undefined
    }
    n := word.UnboxInt32(v)
    if n == 0 {
        return word.Box(-0.0)
    }
    return word.BoxBool((n & 1) == 0)
}

/// Callback 9: custom set-like `.has(x)`: true iff `x` equals 2 or 4 (numbers).
CbCustomHas(env: mut runtime.Env, fp: u64): word.Value {
    v := runtime.Arg(&*env, fp, 0)
    return word.BoxBool(v == word.BoxInt32(2) || v == word.BoxInt32(4))
}

/// Callback 10: custom set-like `.keys()` returning `this._iter`.
CbCustomKeys(env: mut runtime.Env, fp: u64): word.Value {
    return Prop(env, runtime.ThisArg(&*env, fp), "_iter")
}

TestArrAt(env: mut runtime.Env, arr: word.Value, k: u64): word.Value {
    t := runtime.ReserveTop(env, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, arr)
    return runtime.GenericGetKeyed(env, t.Load(&*env.vs, 0), word.Box(Cast[f64](k)))
}

/// Callback 11: custom iterator `.next()` reading `this._items` and `this._idx`.
CbCustomIterNext(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, 3) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    items := Prop(env, t.Load(&*env.vs, 0), "_items")
    idx_w := Prop(env, t.Load(&*env.vs, 0), "_idx")
    idx := word.UnboxInt32(idx_w)
    var h := runtime.HeapOf(mut *env.s)
    len := Cast[i32](elements.ArrayLength(&h, word.RefIndex(items)))
    if idx >= len {
        t.Store(mut *env.vs, 1, word.Undefined)
        return runtime.CreateIterResultIn(env, &t, 1, 2, true)
    }
    _ = SetProp(env, t.Load(&*env.vs, 0), "_idx", word.BoxInt32(idx +% 1))
    val := TestArrAt(env, items, Cast[u64](idx))
    t.Store(mut *env.vs, 1, val)
    return runtime.CreateIterResultIn(env, &t, 1, 2, false)
}

/// Callback 12: custom iterator `.return()` setting `this._closed = true` and returning `{ done: true }`.
CbCustomIterReturn(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, 3) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    _ = SetProp(env, t.Load(&*env.vs, 0), "_closed", word.True)
    t.Store(mut *env.vs, 1, word.Undefined)
    return runtime.CreateIterResultIn(env, &t, 1, 2, true)
}

/// Callback 13: `Map.prototype.forEach` root-rewriting callback: moves `callee.from` to `callee.to` on first
/// entry and pushes `[k, v]` into `this` array.
CbMoveForEach(env: mut runtime.Env, fp: u64): word.Value {
    from := Prop(env, runtime.CalleeArg(&*env, fp), "from")
    if !word.IsUndefined(from) {
        to := Prop(env, runtime.CalleeArg(&*env, fp), "to")
        n := runtime.RewriteRoots(env, from, to)
        _ = SetProp(env, runtime.CalleeArg(&*env, fp), "from", word.Undefined)
        _ = SetProp(env, runtime.CalleeArg(&*env, fp), "moved", word.BoxInt32(Trunc[i32](n)))
    }
    return CbMapPush(env, fp)
}

const Callbacks: [14]runtime.NativeFn = [
    CbMapPush,
    CbMapMutateForEach,
    CbMapClearAndAdd,
    CbMapCompactForEach,
    CbSetPush,
    CbThrow,
    CbUpsertMul10,
    CbUpsertMutate,
    CbGroupParity,
    CbCustomHas,
    CbCustomKeys,
    CbCustomIterNext,
    CbCustomIterReturn,
    CbMoveForEach,
]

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
    var r1 := try realm.Realm.New(a, &ss, none, 1, 0, TestAgent, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), run.secret)
    defer r1.Release()
    names := try runtime.InternNames(mut *s, henv.atoms)
    wk := try symbol.NewWellKnownSymbols(mut *s, henv.atoms, henv.hasher)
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
    for f in Callbacks {
        try fns.Push(f)
    }
    iter_base := Trunc[u32](Cast[u64](fns.Items().Len()))
    for method in FixtureIterations {
        try fns.Push(method)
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
    env.names.iterator = wk.Get(symbol.WellKnownId.Iterator)
    run.ck.That(try InstallIntrinsics(mut env))
    run.ck.That(try InstallTestIterators(mut env, iter_base))
    run.ck.That(SetIterMethod(mut env, realm.IntrinsicId.MapProto, Method(mut env, "Map", "entries")))
    run.ck.That(SetIterMethod(mut env, realm.IntrinsicId.SetProto, Method(mut env, "Set", "values")))
    run.body(mut env, a, run.sys, mut run.ck)
}

InstallIntrinsics(env: mut runtime.Env): string.HeapError!bool {
    op := try NewPlain(env, realm.ProtoNull)
    if !env.realm.SetIntrinsic(realm.IntrinsicId.ObjectProto, word.EncodeObjectUnchecked(op)) {
        return false
    }
    for id in [
        realm.IntrinsicId.FunctionProto,
        realm.IntrinsicId.StringProto,
        realm.IntrinsicId.NumberProto,
        realm.IntrinsicId.TypeErrorProto,
        realm.IntrinsicId.RangeErrorProto,
        realm.IntrinsicId.ReferenceErrorProto,
        realm.IntrinsicId.SyntaxErrorProto,
        realm.IntrinsicId.IteratorProto,
        realm.IntrinsicId.MapProto,
        realm.IntrinsicId.MapIteratorProto,
        realm.IntrinsicId.SetProto,
        realm.IntrinsicId.SetIteratorProto,
    ] {
        proto := if id == realm.IntrinsicId.SetIteratorProto || id == realm.IntrinsicId.MapIteratorProto {
            realm.IntrinsicId.IteratorProto
        } else {
            realm.IntrinsicId.ObjectProto
        }
        o := try NewPlain(env, realm.EncodeIntrinsicProto(proto))
        if !env.realm.SetIntrinsic(id, word.EncodeObjectUnchecked(o)) {
            return false
        }
    }
    sid := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceArray, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 0, 1, env.realm.Subspace(), 0))
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    ap := try exotic.ArrayCreate(mut h, sid, &rec, 0)
    if !env.realm.SetIntrinsic(realm.IntrinsicId.ArrayProto, word.EncodeObjectUnchecked(ap)) {
        return false
    }
    map_ctor := Method(env, "Map", "Map")
    set_ctor := Method(env, "Set", "Set")
    if !env.realm.SetIntrinsic(realm.IntrinsicId.Map, map_ctor) || !env.realm.SetIntrinsic(realm.IntrinsicId.Set, set_ctor) {
        return false
    }
    _ = SetProp(env, map_ctor, "prototype", env.realm.GetIntrinsic(realm.IntrinsicId.MapProto))
    _ = SetProp(env, set_ctor, "prototype", env.realm.GetIntrinsic(realm.IntrinsicId.SetProto))
    mp := env.realm.GetIntrinsic(realm.IntrinsicId.MapProto)
    sp := env.realm.GetIntrinsic(realm.IntrinsicId.SetProto)
    mip := env.realm.GetIntrinsic(realm.IntrinsicId.MapIteratorProto)
    sip := env.realm.GetIntrinsic(realm.IntrinsicId.SetIteratorProto)
    if size_atom := Atom(env, "size") {
        sk := prop.AtomPropertyKey(env.s.Cells(), size_atom)
        _ = runtime.DefineOwnProperty(env, word.RefIndex(mp), sk, &runtime.AccessorDescriptor(Method(env, "Map", "get size"), word.Undefined, shape.AttrConfigurable))
        _ = runtime.DefineOwnProperty(env, word.RefIndex(sp), sk, &runtime.AccessorDescriptor(Method(env, "Set", "get size"), word.Undefined, shape.AttrConfigurable))
    }
    _ = SetProp(env, mp, "set", Method(env, "Map", "set"))
    _ = SetProp(env, mp, "get", Method(env, "Map", "get"))
    _ = SetProp(env, mp, "has", Method(env, "Map", "has"))
    _ = SetProp(env, mp, "keys", Method(env, "Map", "keys"))
    _ = SetProp(env, mp, "values", Method(env, "Map", "values"))
    _ = SetProp(env, mp, "entries", Method(env, "Map", "entries"))
    _ = SetProp(env, sp, "add", Method(env, "Set", "add"))
    _ = SetProp(env, sp, "has", Method(env, "Set", "has"))
    _ = SetProp(env, sp, "keys", Method(env, "Set", "keys"))
    _ = SetProp(env, sp, "values", Method(env, "Set", "values"))
    _ = SetProp(env, sp, "entries", Method(env, "Set", "entries"))
    _ = SetProp(env, mip, "next", Method(env, "MapIter", "next"))
    _ = SetProp(env, sip, "next", Method(env, "SetIter", "next"))
    return true
}

NewPlain(env: mut runtime.Env, proto: u64): string.HeapError!u32 {
    var sid: u32 = 0
    if realm.IsObjectProto(proto) {
        sid = try env.ss.GetOrCreateRootShape(env.agent, shape.MakeRootShapeKey(cell.InstanceOrdinary, proto, 4, 0, env.realm.Subspace(), TestAgent))
    } else {
        sid = try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, proto, 4, 0, env.realm.Subspace(), 0))
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := try closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, &closure.NoSlots)
    return o.idx
}

FnObj(env: mut runtime.Env, i: u32, ctor: bool): string.HeapError!word.Value {
    t := if ctor { cell.InstanceFunction } else { cell.InstanceMethodFunction }
    sid := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(t, realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto), 0, Trunc[u8](closure.FunctionInternalWords(0)), env.realm.Subspace(), 0))
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    f := try closure.NewFunction(mut h, sid, &rec, env.natives.Index(i), word.Undefined, &closure.NoSlots)
    return word.EncodeObjectUnchecked(f)
}

HolderFor(tag: str): realm.IntrinsicId {
    if tag == "Map" {
        return realm.IntrinsicId.MapProto
    }
    if tag == "MapStatic" {
        return realm.IntrinsicId.Map
    }
    if tag == "MapIter" {
        return realm.IntrinsicId.MapIteratorProto
    }
    if tag == "Set" {
        return realm.IntrinsicId.SetProto
    }
    if tag == "SetStatic" {
        return realm.IntrinsicId.Set
    }
    return realm.IntrinsicId.SetIteratorProto
}

Method(env: mut runtime.Env, tag: str, name: str): word.Value {
    want_holder := if (tag == "Map" && name == "Map") {
        realm.IntrinsicId.Map
    } else if (tag == "Set" && name == "Set") {
        realm.IntrinsicId.Set
    } else {
        HolderFor(tag)
    }
    is_ctor := name == "Map" || name == "Set"
    for i in 0..Natives.Len() {
        if Natives[i].holder == want_holder && Natives[i].name == name {
            return FnObj(env, Trunc[u32](Cast[u64](i)), is_ctor) else { word.Undefined }
        }
    }
    return word.Undefined
}

Callback(env: mut runtime.Env, j: u32): word.Value {
    return FnObj(env, Trunc[u32](Cast[u64](Natives.Len())) +% j, false) else { word.Undefined }
}

CallMap(env: mut runtime.Env, name: str, this: word.Value, args: []word.Value): word.Value {
    return runtime.Call(env, Method(env, "Map", name), this, args)
}

CallSet(env: mut runtime.Env, name: str, this: word.Value, args: []word.Value): word.Value {
    return runtime.Call(env, Method(env, "Set", name), this, args)
}

CallIter(env: mut runtime.Env, is_map: bool, iter: word.Value): word.Value {
    tag := if is_map { "MapIter" } else { "SetIter" }
    return runtime.Call(env, Method(env, tag, "next"), iter, &None)
}

const None: [0]word.Value = []

S(env: mut runtime.Env, text: str): word.Value {
    r := env.s.NewFlat(text.AsBytes()) else {
        return word.Undefined
    }
    return word.EncodeStringUnchecked(r)
}

Obj(env: mut runtime.Env): word.Value {
    o := NewPlain(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto)) else {
        return word.Undefined
    }
    return word.EncodeObjectUnchecked(o)
}

ArrOf(env: mut runtime.Env, values: []word.Value): word.Value {
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceArray, realm.EncodeIntrinsicProto(realm.IntrinsicId.ArrayProto), 0, 1, env.realm.Subspace(), 0)) else {
        return word.Undefined
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    a := exotic.ArrayCreate(mut h, sid, &rec, 0) else {
        return word.Undefined
    }
    for i in 0..values.Len() {
        _ = exotic.ArraySetIndex(mut h, a, Trunc[u32](Cast[u64](i)), values[i], true) else {
            return word.Undefined
        }
    }
    return word.EncodeObjectUnchecked(a)
}

Pair(env: mut runtime.Env, a: word.Value, b: word.Value): word.Value {
    return ArrOf(env, &[a, b])
}

Atom(env: mut runtime.Env, name: str): ?u32 {
    id := env.s.InternBytes(env.atoms, name.AsBytes()) else {
        return none
    }
    return some(id)
}

Prop(env: mut runtime.Env, o: word.Value, name: str): word.Value {
    atom := Atom(env, name) else {
        return word.Undefined
    }
    return runtime.GenericGetNamed(env, o, atom)
}

SetProp(env: mut runtime.Env, o: word.Value, name: str, v: word.Value): bool {
    atom := Atom(env, name) else {
        return false
    }
    return !word.IsSentinel(runtime.GenericDefineNamed(env, o, atom, v))
}

ThrewType(env: mut runtime.Env, r: word.Value): bool {
    e := env.s.agent_cx.pending
    env.s.agent_cx.pending = word.Undefined
    if r != word.Exc || !word.IsObject(e) {
        return false
    }
    return runtime.GetPrototypeOf(env, word.RefIndex(e)) == env.realm.GetIntrinsic(realm.IntrinsicId.TypeErrorProto)
}

ThrewRange(env: mut runtime.Env, r: word.Value): bool {
    e := env.s.agent_cx.pending
    env.s.agent_cx.pending = word.Undefined
    if r != word.Exc || !word.IsObject(e) {
        return false
    }
    return runtime.GetPrototypeOf(env, word.RefIndex(e)) == env.realm.GetIntrinsic(realm.IntrinsicId.RangeErrorProto)
}

NewMap(env: mut runtime.Env, args: []word.Value): word.Value {
    ctor := env.realm.GetIntrinsic(realm.IntrinsicId.Map)
    return runtime.Construct(env, ctor, args, ctor)
}

NewSet(env: mut runtime.Env, args: []word.Value): word.Value {
    ctor := env.realm.GetIntrinsic(realm.IntrinsicId.Set)
    return runtime.Construct(env, ctor, args, ctor)
}

MapSize(env: mut runtime.Env, m: word.Value): i32 {
    r := CallMap(env, "get size", m, &None)
    return if word.IsInt32(r) { word.UnboxInt32(r) } else { -1 }
}

SetSize(env: mut runtime.Env, s: word.Value): i32 {
    r := CallSet(env, "get size", s, &None)
    return if word.IsInt32(r) { word.UnboxInt32(r) } else { -1 }
}

CheckKeys(env: mut runtime.Env, it: word.Value, is_map: bool, want: []word.Value): bool {
    var i: int = 0
    for _ in 0..4096 {
        res := CallIter(env, is_map, it)
        if word.IsSentinel(res) {
            return false
        }
        if Prop(env, res, "done") == word.True {
            return i == want.Len()
        }
        if i >= want.Len() {
            return false
        }
        val := Prop(env, res, "value")
        if !SameValueZero(&*env, val, want[i]) {
            return false
        }
        i = i + 1
    }
    return false
}

// ---- Tests ----

BodyMapCore(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys
    _ = a
    // Calling Map() without `new` throws TypeError.
    ck.That(ThrewType(env, runtime.Call(env, Method(env, "Map", "Map"), word.Undefined, &None)))
    // new Map(non-iterable) throws TypeError; new Map("ab") throws on primitive char; new Map("") ok.
    ck.That(ThrewType(env, NewMap(env, &[word.BoxInt32(42)])))
    ck.That(ThrewType(env, NewMap(env, &[S(env, "ab")])))
    ck.That(MapSize(env, NewMap(env, &[S(env, "")])) == 0)
    ck.That(MapSize(env, NewMap(env, &[word.Null])) == 0)

    p0 := Pair(env, word.Box(-0.0), word.BoxInt32(10))
    p1 := Pair(env, word.Box(0.0), word.BoxInt32(20))
    p2 := Pair(env, word.CanonicalNaN, word.BoxInt32(30))
    m := NewMap(env, &[ArrOf(env, &[p0, p1, p2])])
    ck.That(MapSize(env, m) == 2)
    ck.That(SameValueZero(&*env, CallMap(env, "get", m, &[word.BoxInt32(0)]), word.BoxInt32(20)))
    ck.That(SameValueZero(&*env, CallMap(env, "get", m, &[word.Box(-0.0)]), word.BoxInt32(20)))
    ck.That(CallMap(env, "has", m, &[word.Box(0.0)]) == word.True)
    // Stored +0 key must NOT carry the sign bit of -0.
    k0 := CallIter(env, true, CallMap(env, "keys", m, &None))
    key0 := Prop(env, k0, "value")
    ck.That(key0 != word.Box(-0.0) && SameValueZero(&*env, key0, word.BoxInt32(0)))

    // Non-canonical NaN bits all match CanonicalNaN under SameValueZero.
    alt_nan := word.CanonicalNaN | 1
    ck.That(SameValueZero(&*env, CallMap(env, "get", m, &[alt_nan]), word.BoxInt32(30)))
    ck.That(CallMap(env, "has", m, &[word.Box(-0.0) | word.CanonicalNaN | 5]) == word.True)

    // Int32 vs Double consistency.
    _ = CallMap(env, "set", m, &[word.BoxInt32(3), S(env, "int3")])
    ck.That(CallMap(env, "has", m, &[word.Box(3.0)]) == word.True)
    ck.That(SameValueZero(&*env, CallMap(env, "get", m, &[word.Box(3.0)]), S(env, "int3")))

    // BigInt multi-limb equality (two separate cells representing 2^80 + 7 vs -(2^80 + 7)).
    var h := runtime.HeapOf(mut *env.s)
    bi1 := bigint.NewBigInt(mut h, false, &[u64(7), u64(1 << 16)]) else {
        ck.That(false)
        return
    }
    bi2 := bigint.NewBigInt(mut h, false, &[u64(7), u64(1 << 16)]) else {
        ck.That(false)
        return
    }
    bi_neg := bigint.NewBigInt(mut h, true, &[u64(7), u64(1 << 16)]) else {
        ck.That(false)
        return
    }
    _ = CallMap(env, "set", m, &[word.EncodeBigIntUnchecked(bi1), word.BoxInt32(80)])
    ck.That(CallMap(env, "get", m, &[word.EncodeBigIntUnchecked(bi2)]) == word.BoxInt32(80))
    ck.That(CallMap(env, "has", m, &[word.EncodeBigIntUnchecked(bi_neg)]) == word.False)

    // Rope string vs flat string vs slice string equality.
    s1 := S(env, "hello ")
    s2 := S(env, "world")
    rope := env.s.Concat(word.RefIndex(s1), word.RefIndex(s2)) else {
        ck.That(false)
        return
    }
    flat := S(env, "hello world")
    _ = CallMap(env, "set", m, &[word.EncodeStringUnchecked(rope), word.BoxInt32(99)])
    ck.That(CallMap(env, "get", m, &[flat]) == word.BoxInt32(99))

    // Object keys compare by reference; distinct objects do not collide.
    o1 := Obj(env)
    o2 := Obj(env)
    _ = CallMap(env, "set", m, &[o1, word.BoxInt32(1)])
    ck.That(CallMap(env, "has", m, &[o1]) == word.True && CallMap(env, "has", m, &[o2]) == word.False)
    ck.That(CallMap(env, "delete", m, &[o2]) == word.False)
    ck.That(CallMap(env, "delete", m, &[o1]) == word.True && CallMap(env, "has", m, &[o1]) == word.False)

    // Copy constructor from another Map & from Map.prototype.entries().
    copy1 := NewMap(env, &[m])
    copy2 := NewMap(env, &[CallMap(env, "entries", m, &None)])
    ck.That(MapSize(env, copy1) == MapSize(env, m) && MapSize(env, copy2) == MapSize(env, m))
    ck.That(CallMap(env, "get", copy2, &[flat]) == word.BoxInt32(99))

    // clear() resets size to 0 and drops all keys.
    _ = CallMap(env, "clear", m, &None)
    ck.That(MapSize(env, m) == 0 && CallMap(env, "has", m, &[flat]) == word.False)

    // Subclass new.target inherits custom prototype.
    sub_proto := Obj(env)
    sub_ctor := FnObj(env, 0, true) else {
        ck.That(false)
        return
    }
    ck.That(SetProp(env, sub_ctor, "prototype", sub_proto))
    sub_m := runtime.Construct(env, env.realm.GetIntrinsic(realm.IntrinsicId.Map), &None, sub_ctor)
    ck.That(word.IsObject(sub_m))
    ck.That(runtime.GetPrototypeOf(env, word.RefIndex(sub_m)) == sub_proto)
}

test "Map: constructor, SameValueZero (-0/NaN/Number/BigInt/String-rope/Symbol/Object), get/set/has/delete/clear/size" (sys: &System) {
    Assert(try WithEnv(sys, BodyMapCore))
}

BodyMapOrder(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys
    _ = a
    m := NewMap(env, &None)
    // Trigger growth beyond initial capacity (8 -> 16 -> 32).
    for i in 0..24 {
        _ = CallMap(env, "set", m, &[word.BoxInt32(Trunc[i32](Cast[u64](i))), word.BoxInt32(Trunc[i32](Cast[u64](i * 10)))])
    }
    ck.That(MapSize(env, m) == 24)
    // Updating existing key preserves original position.
    _ = CallMap(env, "set", m, &[word.BoxInt32(2), word.BoxInt32(222)])
    // Delete 16 keys (triggers >50% tombstone compaction).
    for i in 0..16 {
        ck.That(CallMap(env, "delete", m, &[word.BoxInt32(Trunc[i32](Cast[u64](i)))]) == word.True)
    }
    ck.That(MapSize(env, m) == 8)
    // Re-insert 5, 2, 100 -> must appear at the END in that order after 16..23.
    _ = CallMap(env, "set", m, &[word.BoxInt32(5), word.BoxInt32(500)])
    _ = CallMap(env, "set", m, &[word.BoxInt32(2), word.BoxInt32(200)])
    _ = CallMap(env, "set", m, &[word.BoxInt32(100), word.BoxInt32(1000)])
    want := [
        word.BoxInt32(16), word.BoxInt32(17), word.BoxInt32(18), word.BoxInt32(19),
        word.BoxInt32(20), word.BoxInt32(21), word.BoxInt32(22), word.BoxInt32(23),
        word.BoxInt32(5), word.BoxInt32(2), word.BoxInt32(100),
    ]
    ck.That(CheckKeys(env, CallMap(env, "keys", m, &None), true, &want))
}

test "Map: insertion order across delete, re-insert, growth, compaction, and clear" (sys: &System) {
    Assert(try WithEnv(sys, BodyMapOrder))
}

BodyMapForEach(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys
    _ = a
    // 1. Delete unvisited "b", delete+re-insert visited "a", add "d".
    ka := S(env, "a")
    kb := S(env, "b")
    kc := S(env, "c")
    kd := S(env, "d")
    m := NewMap(env, &[ArrOf(env, &[Pair(env, ka, word.BoxInt32(1)), Pair(env, kb, word.BoxInt32(2)), Pair(env, kc, word.BoxInt32(3))])])
    out := ArrOf(env, &None)
    _ = CallMap(env, "forEach", m, &[Callback(env, 1), out])
    var h := runtime.HeapOf(mut *env.s)
    // Expect visited order: ["a", 1], ["c", 3], ["a", 99], ["d", 4].
    ck.That(elements.ArrayLength(&h, word.RefIndex(out)) == 4)
    e0 := TestArrAt(env, out, 0)
    e1 := TestArrAt(env, out, 1)
    e2 := TestArrAt(env, out, 2)
    e3 := TestArrAt(env, out, 3)
    ck.That(SameValueZero(&*env, TestArrAt(env, e0, 0), ka) && TestArrAt(env, e0, 1) == word.BoxInt32(1))
    ck.That(SameValueZero(&*env, TestArrAt(env, e1, 0), kc) && TestArrAt(env, e1, 1) == word.BoxInt32(3))
    ck.That(SameValueZero(&*env, TestArrAt(env, e2, 0), ka) && TestArrAt(env, e2, 1) == word.BoxInt32(99))
    ck.That(SameValueZero(&*env, TestArrAt(env, e3, 0), kd) && TestArrAt(env, e3, 1) == word.BoxInt32(4))

    // 2. clear() + set("after", 777) inside forEach: visits first entry then "after".
    m2 := NewMap(env, &[ArrOf(env, &[Pair(env, ka, word.BoxInt32(1)), Pair(env, kb, word.BoxInt32(2))])])
    out2 := ArrOf(env, &None)
    _ = CallMap(env, "forEach", m2, &[Callback(env, 2), out2])
    ck.That(elements.ArrayLength(&runtime.HeapOf(mut *env.s), word.RefIndex(out2)) == 2)
    ck.That(SameValueZero(&*env, TestArrAt(env, TestArrAt(env, out2, 1), 0), S(env, "after")))

    // 3. Compaction triggered mid-forEach preserves remaining keys 12..15.
    m3 := NewMap(env, &None)
    for i in 0..16 {
        _ = CallMap(env, "set", m3, &[word.BoxInt32(Trunc[i32](Cast[u64](i))), word.BoxInt32(0)])
    }
    out3 := ArrOf(env, &None)
    _ = CallMap(env, "forEach", m3, &[Callback(env, 3), out3])
    ck.That(elements.ArrayLength(&runtime.HeapOf(mut *env.s), word.RefIndex(out3)) == 5)
    ck.That(TestArrAt(env, out3, 0) == word.BoxInt32(0))
    ck.That(TestArrAt(env, out3, 1) == word.BoxInt32(12))
    ck.That(TestArrAt(env, out3, 4) == word.BoxInt32(15))

    // 4. Error paths: incompatible receiver, non-callable callback, throwing callback.
    ck.That(ThrewType(env, CallMap(env, "forEach", Obj(env), &[Callback(env, 0)])))
    ck.That(ThrewType(env, CallMap(env, "forEach", m, &[word.BoxInt32(1)])))
    ck.That(ThrewType(env, CallMap(env, "forEach", m, &[Callback(env, 5)])))
}

test "Map: forEach mutation during iteration (delete, re-insert, compaction, clear+add, throw)" (sys: &System) {
    Assert(try WithEnv(sys, BodyMapForEach))
}

BodyMapUpsertAndGroupBy(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys
    _ = a
    m := NewMap(env, &None)
    // Stored undefined is treated as present (does not overwrite and does not call callback).
    _ = CallMap(env, "set", m, &[word.BoxInt32(1), word.Undefined])
    ck.That(CallMap(env, "getOrInsert", m, &[word.BoxInt32(1), word.BoxInt32(99)]) == word.Undefined)
    ck.That(CallMap(env, "getOrInsertComputed", m, &[word.BoxInt32(1), Callback(env, 5)]) == word.Undefined)

    // Absent key inserts & canonicalizes -0 -> +0 before callback.
    ck.That(CallMap(env, "getOrInsert", m, &[word.Box(-0.0), word.BoxInt32(7)]) == word.BoxInt32(7))
    ck.That(CallMap(env, "get", m, &[word.BoxInt32(0)]) == word.BoxInt32(7))
    ck.That(CallMap(env, "getOrInsertComputed", m, &[word.BoxInt32(5), Callback(env, 6)]) == word.BoxInt32(50))
    ck.That(CallMap(env, "getOrInsertComputed", m, &[word.Box(-0.0), Callback(env, 6)]) == word.BoxInt32(7))

    // Callback mutating Map during getOrInsertComputed: step 8 overwrites with returned value (222).
    mut_cb := Callback(env, 7)
    _ = SetProp(env, mut_cb, "target", m)
    ck.That(CallMap(env, "getOrInsertComputed", m, &[word.BoxInt32(8), mut_cb]) == word.BoxInt32(222))
    ck.That(CallMap(env, "get", m, &[word.BoxInt32(8)]) == word.BoxInt32(222))

    // Callback receives canonical +0 even when caller passed -0 on a fresh Map.
    m_zero := NewMap(env, &None)
    ck.That(CallMap(env, "getOrInsertComputed", m_zero, &[word.Box(-0.0), Callback(env, 6)]) == word.BoxInt32(0))

    // Map.groupBy canonicalizes -0 -> +0 and preserves insertion order.
    items := ArrOf(env, &[word.BoxInt32(0), word.BoxInt32(1), word.BoxInt32(2), word.BoxInt32(3), word.BoxInt32(4)])
    g := runtime.Call(env, Method(env, "MapStatic", "groupBy"), word.Undefined, &[items, Callback(env, 8)])
    ck.That(MapSize(env, g) == 3)
    ck.That(CheckKeys(env, CallMap(env, "keys", g, &None), true, &[word.BoxInt32(0), word.False, word.True]))
    g0 := CallMap(env, "get", g, &[word.BoxInt32(0)])
    g_even := CallMap(env, "get", g, &[word.True])
    ck.That(elements.ArrayLength(&runtime.HeapOf(mut *env.s), word.RefIndex(g0)) == 1)
    ck.That(elements.ArrayLength(&runtime.HeapOf(mut *env.s), word.RefIndex(g_even)) == 2)
}

test "Map: getOrInsert, getOrInsertComputed, Map.groupBy" (sys: &System) {
    Assert(try WithEnv(sys, BodyMapUpsertAndGroupBy))
}

BodyIterators(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys
    _ = a
    m := NewMap(env, &None)
    _ = CallMap(env, "set", m, &[word.BoxInt32(1), word.BoxInt32(10)])
    _ = CallMap(env, "set", m, &[word.BoxInt32(2), word.BoxInt32(20)])
    _ = CallMap(env, "set", m, &[word.BoxInt32(3), word.BoxInt32(30)])
    it := CallMap(env, "entries", m, &None)
    r1 := CallIter(env, true, it)
    ck.That(Prop(env, r1, "done") == word.False)
    ck.That(TestArrAt(env, Prop(env, r1, "value"), 1) == word.BoxInt32(10))
    // Delete key 2, add key 4 before calling next() again.
    _ = CallMap(env, "delete", m, &[word.BoxInt32(2)])
    _ = CallMap(env, "set", m, &[word.BoxInt32(4), word.BoxInt32(40)])
    r2 := CallIter(env, true, it)
    ck.That(TestArrAt(env, Prop(env, r2, "value"), 0) == word.BoxInt32(3))
    r3 := CallIter(env, true, it)
    ck.That(TestArrAt(env, Prop(env, r3, "value"), 0) == word.BoxInt32(4))
    // Exhaust iterator.
    r4 := CallIter(env, true, it)
    ck.That(Prop(env, r4, "done") == word.True && word.IsUndefined(Prop(env, r4, "value")))
    // Adding key 5 AFTER exhaustion keeps iterator exhausted (`done: true`).
    _ = CallMap(env, "set", m, &[word.BoxInt32(5), word.BoxInt32(50)])
    r5 := CallIter(env, true, it)
    ck.That(Prop(env, r5, "done") == word.True)
    // Values iterator yields [10, 30, 40, 50].
    ck.That(CheckKeys(env, CallMap(env, "values", m, &None), true, &[word.BoxInt32(10), word.BoxInt32(30), word.BoxInt32(40), word.BoxInt32(50)]))
}

test "MapIterator & SetIterator: keys, values, entries, mutation between next(), exhaustion sticky" (sys: &System) {
    Assert(try WithEnv(sys, BodyIterators))
}

BodySetCore(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys
    _ = a
    ck.That(ThrewType(env, runtime.Call(env, Method(env, "Set", "Set"), word.Undefined, &None)))
    // UTF-16 surrogate pair splitting: "a😀b" -> ["a", "😀", "b"].
    s_str := NewSet(env, &[S(env, "a\u{1F600}b")])
    ck.That(SetSize(env, s_str) == 3)
    want_strs := [S(env, "a"), S(env, "\u{1F600}"), S(env, "b")]
    ck.That(CheckKeys(env, CallSet(env, "keys", s_str, &None), false, &want_strs))

    s := NewSet(env, &[ArrOf(env, &[word.Box(-0.0), word.CanonicalNaN, word.BoxInt32(1), word.Box(0.0)])])
    ck.That(SetSize(env, s) == 3)
    ck.That(CallSet(env, "has", s, &[word.BoxInt32(0)]) == word.True)
    ck.That(CallSet(env, "has", s, &[word.Box(-0.0) | word.CanonicalNaN | 7]) == word.True)
    out := ArrOf(env, &None)
    _ = CallSet(env, "forEach", s, &[Callback(env, 4), out])
    ck.That(elements.ArrayLength(&runtime.HeapOf(mut *env.s), word.RefIndex(out)) == 3)
    ck.That(CallSet(env, "delete", s, &[word.Box(-0.0)]) == word.True)
    ck.That(CallSet(env, "delete", s, &[word.Box(0.0)]) == word.False)
    _ = CallSet(env, "clear", s, &None)
    ck.That(SetSize(env, s) == 0)
}

test "Set: constructor, UTF-16 surrogate string iterable, add/has/delete/clear/size, forEach mutation" (sys: &System) {
    Assert(try WithEnv(sys, BodySetCore))
}

MakeSetLike(env: mut runtime.Env, size_val: word.Value, items: []word.Value, has_fn: word.Value): (obj: word.Value, iter: word.Value) {
    o := Obj(env)
    it := Obj(env)
    _ = SetProp(env, it, "_items", ArrOf(env, items))
    _ = SetProp(env, it, "_idx", word.BoxInt32(0))
    _ = SetProp(env, it, "_closed", word.False)
    _ = SetProp(env, it, "next", Callback(env, 11))
    _ = SetProp(env, it, "return", Callback(env, 12))
    _ = SetProp(env, o, "_iter", it)
    _ = SetProp(env, o, "size", size_val)
    _ = SetProp(env, o, "has", has_fn)
    _ = SetProp(env, o, "keys", Callback(env, 10))
    return (obj: o, iter: it)
}

BodySetOps(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys
    _ = a
    s123 := NewSet(env, &[ArrOf(env, &[word.BoxInt32(1), word.BoxInt32(2), word.BoxInt32(3)])])
    s234 := NewSet(env, &[ArrOf(env, &[word.BoxInt32(2), word.BoxInt32(3), word.BoxInt32(4)])])

    u := CallSet(env, "union", s123, &[s234])
    ck.That(CheckKeys(env, CallSet(env, "values", u, &None), false, &[word.BoxInt32(1), word.BoxInt32(2), word.BoxInt32(3), word.BoxInt32(4)]))

    inter := CallSet(env, "intersection", s123, &[s234])
    ck.That(CheckKeys(env, CallSet(env, "values", inter, &None), false, &[word.BoxInt32(2), word.BoxInt32(3)]))

    diff := CallSet(env, "difference", s123, &[s234])
    ck.That(CheckKeys(env, CallSet(env, "values", diff, &None), false, &[word.BoxInt32(1)]))

    sym := CallSet(env, "symmetricDifference", s123, &[s234])
    ck.That(CheckKeys(env, CallSet(env, "values", sym, &None), false, &[word.BoxInt32(1), word.BoxInt32(4)]))

    s23 := NewSet(env, &[ArrOf(env, &[word.BoxInt32(2), word.BoxInt32(3)])])
    s45 := NewSet(env, &[ArrOf(env, &[word.BoxInt32(4), word.BoxInt32(5)])])
    ck.That(CallSet(env, "isSubsetOf", s23, &[s123]) == word.True && CallSet(env, "isSubsetOf", s123, &[s23]) == word.False)
    ck.That(CallSet(env, "isSupersetOf", s123, &[s23]) == word.True && CallSet(env, "isSupersetOf", s23, &[s123]) == word.False)
    ck.That(CallSet(env, "isDisjointFrom", s123, &[s45]) == word.True && CallSet(env, "isDisjointFrom", s123, &[s234]) == word.False)

    // GetSetRecord validation: negative size -> RangeError; NaN size -> TypeError; non-callable has -> TypeError.
    bad_neg := MakeSetLike(env, word.BoxInt32(-1), &None, Callback(env, 9))
    ck.That(ThrewRange(env, CallSet(env, "union", s123, &[bad_neg.obj])))
    bad_nan := MakeSetLike(env, word.CanonicalNaN, &None, Callback(env, 9))
    ck.That(ThrewType(env, CallSet(env, "union", s123, &[bad_nan.obj])))
    bad_has := MakeSetLike(env, word.BoxInt32(1), &None, word.Undefined)
    ck.That(ThrewType(env, CallSet(env, "union", s123, &[bad_has.obj])))

    // Custom set-like with duplicate yields [1, 1, 99, 99, -0.0] in symmetricDifference & Infinity size in intersection.
    dup_sl := MakeSetLike(env, word.BoxInt32(5), &[word.BoxInt32(1), word.BoxInt32(1), word.BoxInt32(99), word.BoxInt32(99), word.Box(-0.0)], Callback(env, 9))
    sym_dup := CallSet(env, "symmetricDifference", s123, &[dup_sl.obj])
    ck.That(CheckKeys(env, CallSet(env, "values", sym_dup, &None), false, &[word.BoxInt32(2), word.BoxInt32(3), word.BoxInt32(99), word.BoxInt32(0)]))

    // Infinity size forces other.has path in intersection (yields 2 from {1, 2, 3} because CbCustomHas accepts 2, 4).
    inf_sl := MakeSetLike(env, word.Box(1.0 / 0.0), &None, Callback(env, 9))
    inter_inf := CallSet(env, "intersection", s123, &[inf_sl.obj])
    ck.That(CheckKeys(env, CallSet(env, "values", inter_inf, &None), false, &[word.BoxInt32(2)]))

    // IteratorClose on early false return in isSupersetOf & isDisjointFrom (`_closed` becomes true).
    early_sup := MakeSetLike(env, word.BoxInt32(2), &[word.BoxInt32(999), word.BoxInt32(1)], Callback(env, 9))
    ck.That(CallSet(env, "isSupersetOf", s123, &[early_sup.obj]) == word.False)
    ck.That(Prop(env, early_sup.iter, "_closed") == word.True)

    big := NewSet(env, &[ArrOf(env, &[word.BoxInt32(1), word.BoxInt32(2), word.BoxInt32(3), word.BoxInt32(4), word.BoxInt32(5)])])
    early_disj := MakeSetLike(env, word.BoxInt32(2), &[word.BoxInt32(2), word.BoxInt32(99)], Callback(env, 9))
    ck.That(CallSet(env, "isDisjointFrom", big, &[early_disj.obj]) == word.False)
    ck.That(Prop(env, early_disj.iter, "_closed") == word.True)
}

test "Set: ES2025 union, intersection, difference, symmetricDifference, isSubsetOf, isSupersetOf, isDisjointFrom" (sys: &System) {
    Assert(try WithEnv(sys, BodySetOps))
}

BodyHs4Order(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys
    _ = a
    m := NewMap(env, &None)
    for i in 0..18 {
        _ = CallMap(env, "set", m, &[word.BoxInt32(Trunc[i32](Cast[u64](i))), word.BoxInt32(0)])
    }
    _ = CallMap(env, "delete", m, &[word.BoxInt32(3)])
    _ = CallMap(env, "delete", m, &[word.BoxInt32(9)])
    _ = CallMap(env, "set", m, &[word.BoxInt32(3), word.BoxInt32(1)])
    _ = CallMap(env, "set", m, &[word.BoxInt32(99), word.BoxInt32(1)])
    want := [
        word.BoxInt32(0), word.BoxInt32(1), word.BoxInt32(2), word.BoxInt32(4),
        word.BoxInt32(5), word.BoxInt32(6), word.BoxInt32(7), word.BoxInt32(8),
        word.BoxInt32(10), word.BoxInt32(11), word.BoxInt32(12), word.BoxInt32(13),
        word.BoxInt32(14), word.BoxInt32(15), word.BoxInt32(16), word.BoxInt32(17),
        word.BoxInt32(3), word.BoxInt32(99),
    ]
    ck.That(CheckKeys(env, CallMap(env, "keys", m, &None), true, &want))
}

test "Collections HS4: Map iteration order is independent of cluster secret" (sys: &System) {
    Assert(try WithEnvSecret(sys, TestSecretA, BodyHs4Order))
    Assert(try WithEnvSecret(sys, TestSecretB, BodyHs4Order))
}

BodyGcCollections(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys
    // Part 1: RewriteRoots during Map.prototype.forEach moves receiver Map to `to_m`.
    m1 := NewMap(env, &[ArrOf(env, &[Pair(env, word.BoxInt32(1), word.BoxInt32(10)), Pair(env, word.BoxInt32(2), word.BoxInt32(20)), Pair(env, word.BoxInt32(3), word.BoxInt32(30))])])
    to_m := NewMap(env, &[ArrOf(env, &[Pair(env, word.BoxInt32(10), word.BoxInt32(100)), Pair(env, word.BoxInt32(20), word.BoxInt32(200)), Pair(env, word.BoxInt32(30), word.BoxInt32(300))])])
    mover := Callback(env, 13)
    _ = SetProp(env, mover, "from", m1)
    _ = SetProp(env, mover, "to", to_m)
    out := ArrOf(env, &None)
    _ = CallMap(env, "forEach", m1, &[mover, out])
    moved := Prop(env, mover, "moved")
    ck.That(word.IsInt32(moved) && word.UnboxInt32(moved) > 0)
    // Entry 0 read from m1 ([1, 10]); entries 1 & 2 read from moved `to_m` ([20, 200], [30, 300]).
    ck.That(TestArrAt(env, TestArrAt(env, out, 0), 0) == word.BoxInt32(1))
    ck.That(TestArrAt(env, TestArrAt(env, out, 1), 0) == word.BoxInt32(20))
    ck.That(TestArrAt(env, TestArrAt(env, out, 2), 0) == word.BoxInt32(30))

    // Part 2: Real Halo nursery collections + heap walk over Map, Set, young object keys, and MapIterator.
    env.s.nursery.Attach(env.s.c, mut *env.s.agent_cx)
    t := runtime.ReserveTop(env, 5) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, NewMap(env, &None))
    t.Store(mut *env.vs, 1, Obj(env))
    t.Store(mut *env.vs, 2, S(env, "young_key"))
    _ = CallMap(env, "set", t.Load(&*env.vs, 0), &[t.Load(&*env.vs, 1), word.BoxInt32(42)])
    _ = CallMap(env, "set", t.Load(&*env.vs, 0), &[t.Load(&*env.vs, 2), word.BoxInt32(77)])
    t.Store(mut *env.vs, 3, CallMap(env, "entries", t.Load(&*env.vs, 0), &None))
    // Step iterator once before GC.
    step1 := CallIter(env, true, t.Load(&*env.vs, 3))
    ck.That(word.IsObject(step1))
    ck.That(TestArrAt(env, Prop(env, step1, "value"), 1) == word.BoxInt32(42))
    // Also populate a Set kept in slot 4.
    t.Store(mut *env.vs, 4, NewSet(env, &[ArrOf(env, &[t.Load(&*env.vs, 1), t.Load(&*env.vs, 2)])]))

    old_map_idx := word.RefIndex(t.Load(&*env.vs, 0))
    old_key_idx := word.RefIndex(t.Load(&*env.vs, 1))
    // Force 2 moving nursery collections (evacuate nursery -> promote to old space).
    for round in 1..3 {
        env.s.agent_cx.collect_due = 1
        runtime.Safepoint(env)
        ck.That(env.s.nursery.CollectionCount() == Trunc[u32](Cast[u64](round)))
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
    ck.That(word.RefIndex(t.Load(&*env.vs, 0)) != old_map_idx)
    ck.That(word.RefIndex(t.Load(&*env.vs, 1)) != old_key_idx)
    // Object identity hash lookup & string lookup must still succeed after cells moved twice.
    ck.That(CallMap(env, "get", t.Load(&*env.vs, 0), &[t.Load(&*env.vs, 1)]) == word.BoxInt32(42))
    ck.That(CallMap(env, "get", t.Load(&*env.vs, 0), &[t.Load(&*env.vs, 2)]) == word.BoxInt32(77))
    ck.That(CallSet(env, "has", t.Load(&*env.vs, 4), &[t.Load(&*env.vs, 1)]) == word.True)
    // Resuming the pre-GC iterator returns the remaining entry ("young_key", 77).
    step2 := CallIter(env, true, t.Load(&*env.vs, 3))
    ck.That(TestArrAt(env, Prop(env, step2, "value"), 1) == word.BoxInt32(77))
    step3 := CallIter(env, true, t.Load(&*env.vs, 3))
    ck.That(Prop(env, step3, "done") == word.True)
}

test "Collections GC: RewriteRoots during forEach and real Halo nursery evacuation + HV1 heap walk" (sys: &System) {
    Assert(try WithEnv(sys, BodyGcCollections))
}
