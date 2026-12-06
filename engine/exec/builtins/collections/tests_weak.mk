// Why: Verifies `CanBeHeldWeakly`, `WeakMap`, `WeakSet`, `WeakRef`, `FinalizationRegistry`, manual weak sweep seams, and moving-GC heap integrity.
// What: `WeakBody`, `WeakTestSyms`, `WeakCallbacks`, and six `test` blocks covering weak key validation, `WeakMap`/`WeakSet` CRUD/upsert/growth/subclassing, `WeakRef.deref`, `FinalizationRegistry`, `RewriteRoots`, and nursery evacuation.
// How: Tests weak builtins through `runtime.Call`, triggers root rewriting and Halo nursery collections, and validates `walk.Walk`, `CheckRemembered`, and `CheckElementsCell`.

import oct_base.hash
import oct_heap.cage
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

type WeakBody = fn(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks, syms: &WeakTestSyms): void

struct WeakTestSyms {
    unreg1: word.Value
    unreg2: word.Value
    reg1: word.Value
    wk_iter: word.Value
    wk_tag: u32
}

view struct WeakRun {
    body: WeakBody
    sys: &System
    ck: string.Checks
    secret: hash.Secret
}

WeakWithEnv(sys: &System, body: WeakBody): string.HeapError!bool {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var no_input: [1]u8 = [0]
    var run := WeakRun(body: body, sys: sys, ck: string.Checks.New(), secret: TestSecretA)
    try string.RunOnHeap(&a, no_input[0..0], TestSecretA, WeakEnvOnHeap, mut run)
    return run.ck.AllHeld()
}

// Test callbacks registered right after `WeakNatives`.

/// Weak callback 0: throws TypeError.
CbWeakThrow(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "weak callback throw")
}

/// Weak callback 1: computes `100` for any key, mutates `callee.target` if set, and tests RewriteRoots if `callee.from` is set.
CbWeakComputed(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 1, 3) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, 1, runtime.CalleeArg(&*env, fp))
    target := Prop(env, t.Load(&*env.vs, 1), "target")
    if !word.IsUndefined(target) {
        t.Store(mut *env.vs, 2, target)
        _ = runtime.Call(env, WeakMethod(env, "WeakMap", "set"), t.Load(&*env.vs, 2), [t.Load(&*env.vs, 0), word.BoxInt32(111)][..])
    }
    from := Prop(env, t.Load(&*env.vs, 1), "from")
    if !word.IsUndefined(from) {
        to := Prop(env, t.Load(&*env.vs, 1), "to")
        n := runtime.RewriteRoots(env, from, to)
        _ = SetProp(env, t.Load(&*env.vs, 1), "from", word.Undefined)
        _ = SetProp(env, t.Load(&*env.vs, 1), "moved", word.BoxInt32(Trunc[i32](n)))
    }
    return word.BoxInt32(222)
}

/// Weak callback 2: pushes `heldValue` into `callee.out` array; throws if `heldValue === 999`.
CbWeakFrCleanup(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 1, 3) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, 1, runtime.CalleeArg(&*env, fp))
    if t.Load(&*env.vs, 0) == word.BoxInt32(999) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "cleanup throw")
    }
    out := Prop(env, t.Load(&*env.vs, 1), "out")
    t.Store(mut *env.vs, 2, out)
    var h := runtime.HeapOf(mut *env.s)
    idx := elements.ArrayLength(&h, word.RefIndex(t.Load(&*env.vs, 2)))
    _ = runtime.SetItemIn(env, &t, 2, idx, t.Load(&*env.vs, 0))
    extra := Prop(env, t.Load(&*env.vs, 1), "re_reg_target")
    reg := Prop(env, t.Load(&*env.vs, 1), "reg")
    if !word.IsUndefined(extra) && !word.IsUndefined(reg) {
        _ = SetProp(env, t.Load(&*env.vs, 1), "re_reg_target", word.Undefined)
        _ = runtime.Call(env, WeakMethod(env, "FinalizationRegistry", "register"), reg, [extra, word.BoxInt32(888)][..])
    }
    return word.Undefined
}

/// Weak callback 3: custom iterator `.next()` reading `this._items` and `this._idx`.
CbWeakIterNext(env: mut runtime.Env, fp: u64): word.Value {
    return CbCustomIterNext(env, fp)
}

/// Weak callback 4: custom iterator `.return()` setting `this._closed = true`.
CbWeakIterReturn(env: mut runtime.Env, fp: u64): word.Value {
    return CbCustomIterReturn(env, fp)
}

const WeakCallbacks: [5]runtime.NativeFn = [
    CbWeakThrow,
    CbWeakComputed,
    CbWeakFrCleanup,
    CbWeakIterNext,
    CbWeakIterReturn,
]

WeakEnvOnHeap(input: []u8, a: &Arena, s: mut string.StrHeap, henv: &string.HeapEnv, run: mut WeakRun): string.HeapError!void {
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
    var vs := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs.Release()
    var ct := try trusted.CodeTable.New(1024, 1024)
    defer ct.Release()
    if !runtime.StartAgentLimits(mut *s.agent_cx, henv.pk, &vs) {
        fail vm.Unsupported
    }
    var fns := List[runtime.NativeFn].New(a)
    for n in WeakNatives {
        try fns.Push(n.call)
    }
    for f in WeakCallbacks {
        try fns.Push(f)
    }
    natives := try runtime.RegisterNatives(mut ct, fns.Items())
    var out := List[u8].New(a)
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

    // Create unregistered, registered, and well-known symbols BEFORE nursery attachment (pinned symbols).
    var pinned := halo.PinnedSymbolAllocator.New(a, TestAgent, 3)
    defer pinned.Close()
    var sym_reg := try symbol.SymbolRegistry.New(henv.pool)
    defer sym_reg.Release(henv.pool)
    unreg1_idx := symbol.NewSymbol(mut *s, mut pinned, henv.hasher, word.Undefined) else {
        fail vm.Unsupported
    }
    unreg2_idx := symbol.NewSymbol(mut *s, mut pinned, henv.hasher, word.Undefined) else {
        fail vm.Unsupported
    }
    reg_key := try s.NewFlat("weak.reg".AsBytes())
    reg1_idx := symbol.SymbolFor(mut *s, henv.atoms, &sym_reg, henv.hasher, reg_key) else {
        fail vm.Unsupported
    }
    wk := try symbol.NewWellKnownSymbols(mut *s, henv.atoms, henv.hasher)
    syms := WeakTestSyms(
        unreg1: word.EncodeSymbolUnchecked(unreg1_idx),
        unreg2: word.EncodeSymbolUnchecked(unreg2_idx),
        reg1: word.EncodeSymbolUnchecked(reg1_idx),
        wk_iter: word.EncodeSymbolUnchecked(wk.Get(symbol.WellKnownId.Iterator)),
        wk_tag: wk.Get(symbol.WellKnownId.ToStringTag),
    )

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
    run.ck.That(try InstallWeakIntrinsics(mut env, &syms))
    run.body(mut env, a, run.sys, mut run.ck, &syms)
}

InstallWeakIntrinsics(env: mut runtime.Env, syms: &WeakTestSyms): string.HeapError!bool {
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
        realm.IntrinsicId.WeakMapProto,
        realm.IntrinsicId.WeakSetProto,
        realm.IntrinsicId.WeakRefProto,
        realm.IntrinsicId.FinalizationRegistryProto,
    ] {
        o := try NewPlain(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto))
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
    wm_ctor := WeakMethod(env, "WeakMap", "WeakMap")
    ws_ctor := WeakMethod(env, "WeakSet", "WeakSet")
    wr_ctor := WeakMethod(env, "WeakRef", "WeakRef")
    fr_ctor := WeakMethod(env, "FinalizationRegistry", "FinalizationRegistry")
    if !env.realm.SetIntrinsic(realm.IntrinsicId.WeakMap, wm_ctor) || !env.realm.SetIntrinsic(realm.IntrinsicId.WeakSet, ws_ctor) || !env.realm.SetIntrinsic(realm.IntrinsicId.WeakRef, wr_ctor) || !env.realm.SetIntrinsic(realm.IntrinsicId.FinalizationRegistry, fr_ctor) {
        return false
    }
    _ = SetProp(env, wm_ctor, "prototype", env.realm.GetIntrinsic(realm.IntrinsicId.WeakMapProto))
    _ = SetProp(env, ws_ctor, "prototype", env.realm.GetIntrinsic(realm.IntrinsicId.WeakSetProto))
    _ = SetProp(env, wr_ctor, "prototype", env.realm.GetIntrinsic(realm.IntrinsicId.WeakRefProto))
    _ = SetProp(env, fr_ctor, "prototype", env.realm.GetIntrinsic(realm.IntrinsicId.FinalizationRegistryProto))
    wmp := env.realm.GetIntrinsic(realm.IntrinsicId.WeakMapProto)
    wsp := env.realm.GetIntrinsic(realm.IntrinsicId.WeakSetProto)
    wrp := env.realm.GetIntrinsic(realm.IntrinsicId.WeakRefProto)
    frp := env.realm.GetIntrinsic(realm.IntrinsicId.FinalizationRegistryProto)
    _ = SetProp(env, wmp, "set", WeakMethod(env, "WeakMap", "set"))
    _ = SetProp(env, wmp, "get", WeakMethod(env, "WeakMap", "get"))
    _ = SetProp(env, wmp, "has", WeakMethod(env, "WeakMap", "has"))
    _ = SetProp(env, wmp, "delete", WeakMethod(env, "WeakMap", "delete"))
    _ = SetProp(env, wmp, "getOrInsert", WeakMethod(env, "WeakMap", "getOrInsert"))
    _ = SetProp(env, wmp, "getOrInsertComputed", WeakMethod(env, "WeakMap", "getOrInsertComputed"))
    _ = SetProp(env, wsp, "add", WeakMethod(env, "WeakSet", "add"))
    _ = SetProp(env, wsp, "has", WeakMethod(env, "WeakSet", "has"))
    _ = SetProp(env, wsp, "delete", WeakMethod(env, "WeakSet", "delete"))
    _ = SetProp(env, wrp, "deref", WeakMethod(env, "WeakRef", "deref"))
    _ = SetProp(env, frp, "register", WeakMethod(env, "FinalizationRegistry", "register"))
    _ = SetProp(env, frp, "unregister", WeakMethod(env, "FinalizationRegistry", "unregister"))
    return InstallWeakToStringTags(env, syms.wk_tag)
}

WeakHolderFor(tag: str): realm.IntrinsicId {
    if tag == "WeakMap" {
        return realm.IntrinsicId.WeakMapProto
    }
    if tag == "WeakSet" {
        return realm.IntrinsicId.WeakSetProto
    }
    if tag == "WeakRef" {
        return realm.IntrinsicId.WeakRefProto
    }
    return realm.IntrinsicId.FinalizationRegistryProto
}

WeakMethod(env: mut runtime.Env, tag: str, name: str): word.Value {
    want_holder := if tag == "WeakMap" && name == "WeakMap" {
        realm.IntrinsicId.WeakMap
    } else if tag == "WeakSet" && name == "WeakSet" {
        realm.IntrinsicId.WeakSet
    } else if tag == "WeakRef" && name == "WeakRef" {
        realm.IntrinsicId.WeakRef
    } else if tag == "FinalizationRegistry" && name == "FinalizationRegistry" {
        realm.IntrinsicId.FinalizationRegistry
    } else {
        WeakHolderFor(tag)
    }
    is_ctor := name == "WeakMap" || name == "WeakSet" || name == "WeakRef" || name == "FinalizationRegistry"
    for i in 0..WeakNatives.Len() {
        if WeakNatives[i].holder == want_holder && WeakNatives[i].name == name {
            return FnObj(env, Trunc[u32](Cast[u64](i)), is_ctor) else { word.Undefined }
        }
    }
    return word.Undefined
}

WeakCallback(env: mut runtime.Env, j: u32): word.Value {
    return FnObj(env, Trunc[u32](Cast[u64](WeakNatives.Len())) +% j, false) else { word.Undefined }
}

CallWeakMap(env: mut runtime.Env, name: str, this: word.Value, args: []word.Value): word.Value {
    return runtime.Call(env, WeakMethod(env, "WeakMap", name), this, args)
}

CallWeakSet(env: mut runtime.Env, name: str, this: word.Value, args: []word.Value): word.Value {
    return runtime.Call(env, WeakMethod(env, "WeakSet", name), this, args)
}

CallWeakRef(env: mut runtime.Env, name: str, this: word.Value, args: []word.Value): word.Value {
    return runtime.Call(env, WeakMethod(env, "WeakRef", name), this, args)
}

CallFr(env: mut runtime.Env, name: str, this: word.Value, args: []word.Value): word.Value {
    return runtime.Call(env, WeakMethod(env, "FinalizationRegistry", name), this, args)
}

NewWeakMap(env: mut runtime.Env, args: []word.Value): word.Value {
    ctor := env.realm.GetIntrinsic(realm.IntrinsicId.WeakMap)
    return runtime.Construct(env, ctor, args, ctor)
}

NewWeakSet(env: mut runtime.Env, args: []word.Value): word.Value {
    ctor := env.realm.GetIntrinsic(realm.IntrinsicId.WeakSet)
    return runtime.Construct(env, ctor, args, ctor)
}

NewWeakRef(env: mut runtime.Env, args: []word.Value): word.Value {
    ctor := env.realm.GetIntrinsic(realm.IntrinsicId.WeakRef)
    return runtime.Construct(env, ctor, args, ctor)
}

NewFr(env: mut runtime.Env, args: []word.Value): word.Value {
    ctor := env.realm.GetIntrinsic(realm.IntrinsicId.FinalizationRegistry)
    return runtime.Construct(env, ctor, args, ctor)
}

MakeWeakIter(env: mut runtime.Env, items: []word.Value): word.Value {
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceMap, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 0, 2, env.realm.Subspace(), 0)) else {
        return word.Undefined
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, closure.NoSlots[..]) else {
        return word.Undefined
    }
    _ = h.StoreRaw32(o.idx, o.size, OffTableRef, 0)
    _ = h.StoreRaw32(o.idx, o.size, OffAux32, 0)
    _ = h.StoreRaw64(o.idx, o.size, OffColTag, TagIterator)
    it := word.EncodeObjectUnchecked(o.idx)
    _ = SetProp(env, it, "_items", ArrOf(env, items))
    _ = SetProp(env, it, "_idx", word.BoxInt32(0))
    _ = SetProp(env, it, "_closed", word.False)
    _ = SetProp(env, it, "next", WeakCallback(env, 3))
    _ = SetProp(env, it, "return", WeakCallback(env, 4))
    return it
}

AliveNever(env: &runtime.Env, v: word.Value): bool {
    _ = env
    _ = v
    return false
}

AliveOnlyObjects(env: &runtime.Env, v: word.Value): bool {
    _ = env
    return word.IsObject(v)
}

CheckWeakHeap(env: mut runtime.Env, a: &Arena, objs: []word.Value, ck: mut string.Checks) {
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
    for o in objs {
        if word.IsObject(o) {
            idx := word.RefIndex(o)
            ck.That(elements.CheckElementsCell(env.s.c, &*env.s.bt, idx) == elements.VerifyOk)
            tbl := env.s.bt.CellLoadRef32(env.s.c, idx, cage.ObjectHeaderBytes, cage.OffElements)
            if tbl != 0 {
                ck.That(elements.CheckElementsCell(env.s.c, &*env.s.bt, tbl) == elements.VerifyOk)
            }
        }
    }
}

// ---- Tests ----

BodyWeakCanBeHeld(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks, syms: &WeakTestSyms) {
    _ = a
    _ = sys
    o := Obj(env)
    arr := ArrOf(env, None[..])
    fn_obj := WeakCallback(env, 0)
    ck.That(CanBeHeldWeakly(&*env, o))
    ck.That(CanBeHeldWeakly(&*env, arr))
    ck.That(CanBeHeldWeakly(&*env, fn_obj))
    ck.That(CanBeHeldWeakly(&*env, syms.unreg1))
    ck.That(CanBeHeldWeakly(&*env, syms.unreg2))
    ck.That(CanBeHeldWeakly(&*env, syms.wk_iter))
    ck.That(!CanBeHeldWeakly(&*env, syms.reg1))
    ck.That(!CanBeHeldWeakly(&*env, word.Undefined))
    ck.That(!CanBeHeldWeakly(&*env, word.Null))
    ck.That(!CanBeHeldWeakly(&*env, word.True))
    ck.That(!CanBeHeldWeakly(&*env, word.False))
    ck.That(!CanBeHeldWeakly(&*env, word.BoxInt32(42)))
    ck.That(!CanBeHeldWeakly(&*env, word.Box(3.5)))
    ck.That(!CanBeHeldWeakly(&*env, word.CanonicalNaN))
    ck.That(!CanBeHeldWeakly(&*env, S(env, "abc")))
    var h := runtime.HeapOf(mut *env.s)
    bi := bigint.NewBigInt(mut h, false, [u64(99)][..]) else {
        ck.That(false)
        return
    }
    ck.That(!CanBeHeldWeakly(&*env, word.EncodeBigIntUnchecked(bi)))
}

test "Weak: CanBeHeldWeakly (Objects, unregistered/well-known Symbols vs registered/primitives)" (sys: &System) {
    Assert(try WeakWithEnv(sys, BodyWeakCanBeHeld))
}

BodyWeakMap(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks, syms: &WeakTestSyms) {
    _ = a
    _ = sys
    // Calling without `new` throws TypeError.
    ck.That(ThrewType(env, runtime.Call(env, WeakMethod(env, "WeakMap", "WeakMap"), word.Undefined, None[..])))
    // Empty / null / undefined iterables succeed; invalid iterable throws TypeError.
    ck.That(word.IsObject(NewWeakMap(env, None[..])))
    ck.That(word.IsObject(NewWeakMap(env, [word.Null][..])))
    ck.That(word.IsObject(NewWeakMap(env, [word.Undefined][..])))
    ck.That(ThrewType(env, NewWeakMap(env, [word.BoxInt32(42)][..])))

    // [Symbol.toStringTag] == "WeakMap" (on prototype, inherited by instances).
    tag_key := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), syms.wk_tag))
    wm0 := NewWeakMap(env, None[..])
    ck.That(SameValueZero(&*env, runtime.GenericGetKeyed(env, wm0, word.EncodeSymbolUnchecked(syms.wk_tag)), S(env, "WeakMap")))
    proto_tag := runtime.GetOwnProperty(env, word.RefIndex(env.realm.GetIntrinsic(realm.IntrinsicId.WeakMapProto)), tag_key) else { none }
    ck.That(proto_tag.IsSome())
    if d := proto_tag {
        ck.That(SameValueZero(&*env, d.value, S(env, "WeakMap")))
        ck.That(d.attrs == shape.AttrConfigurable)
    }

    // Object and unregistered Symbol keys; registered Symbol & primitives rejected on set/upsert, false/undefined on get/has/delete.
    k1 := Obj(env)
    k2 := Obj(env)
    wm := NewWeakMap(env, [ArrOf(env, [Pair(env, k1, word.BoxInt32(10)), Pair(env, syms.unreg1, word.BoxInt32(20))][..])][..])
    ck.That(CallWeakMap(env, "has", wm, [k1][..]) == word.True)
    ck.That(CallWeakMap(env, "get", wm, [k1][..]) == word.BoxInt32(10))
    ck.That(CallWeakMap(env, "has", wm, [syms.unreg1][..]) == word.True)
    ck.That(CallWeakMap(env, "get", wm, [syms.unreg1][..]) == word.BoxInt32(20))
    ck.That(CallWeakMap(env, "has", wm, [k2][..]) == word.False)
    ck.That(word.IsUndefined(CallWeakMap(env, "get", wm, [k2][..])))
    ck.That(CallWeakMap(env, "has", wm, [syms.reg1][..]) == word.False)
    ck.That(CallWeakMap(env, "has", wm, [word.BoxInt32(1)][..]) == word.False)
    ck.That(word.IsUndefined(CallWeakMap(env, "get", wm, [syms.reg1][..])))
    ck.That(word.IsUndefined(CallWeakMap(env, "get", wm, [S(env, "k")][..])))
    ck.That(CallWeakMap(env, "delete", wm, [syms.reg1][..]) == word.False)
    ck.That(CallWeakMap(env, "delete", wm, [word.Null][..]) == word.False)

    // set returns `this`; overwrites existing; rejects primitives and registered Symbols.
    ck.That(CallWeakMap(env, "set", wm, [k1, word.BoxInt32(15)][..]) == wm)
    ck.That(CallWeakMap(env, "get", wm, [k1][..]) == word.BoxInt32(15))
    ck.That(CallWeakMap(env, "set", wm, [syms.unreg2, word.Undefined][..]) == wm)
    ck.That(ThrewType(env, CallWeakMap(env, "set", wm, [syms.reg1, word.BoxInt32(1)][..])))
    ck.That(ThrewType(env, CallWeakMap(env, "set", wm, [word.BoxInt32(5), word.BoxInt32(1)][..])))
    ck.That(ThrewType(env, CallWeakMap(env, "set", wm, [S(env, "x"), word.BoxInt32(1)][..])))

    // getOrInsert & getOrInsertComputed:
    // Stored undefined is preserved (not overwritten, callback not invoked).
    ck.That(word.IsUndefined(CallWeakMap(env, "getOrInsert", wm, [syms.unreg2, word.BoxInt32(99)][..])))
    ck.That(word.IsUndefined(CallWeakMap(env, "getOrInsertComputed", wm, [syms.unreg2, WeakCallback(env, 0)][..])))
    // Absent key inserts default or computed value.
    ck.That(CallWeakMap(env, "getOrInsert", wm, [k2, word.BoxInt32(77)][..]) == word.BoxInt32(77))
    ck.That(CallWeakMap(env, "get", wm, [k2][..]) == word.BoxInt32(77))
    k3 := Obj(env)
    cb := WeakCallback(env, 1)
    _ = SetProp(env, cb, "target", wm)
    ck.That(CallWeakMap(env, "getOrInsertComputed", wm, [k3, cb][..]) == word.BoxInt32(222))
    ck.That(CallWeakMap(env, "get", wm, [k3][..]) == word.BoxInt32(222))
    // Invalid key / non-callable callback / throwing callback.
    ck.That(ThrewType(env, CallWeakMap(env, "getOrInsert", wm, [syms.reg1, word.BoxInt32(1)][..])))
    ck.That(ThrewType(env, CallWeakMap(env, "getOrInsertComputed", wm, [syms.reg1, word.Undefined][..])))
    ck.That(ThrewType(env, CallWeakMap(env, "getOrInsertComputed", wm, [Obj(env), word.BoxInt32(1)][..])))
    k4 := Obj(env)
    ck.That(ThrewType(env, CallWeakMap(env, "getOrInsertComputed", wm, [k4, WeakCallback(env, 0)][..])))
    ck.That(CallWeakMap(env, "has", wm, [k4][..]) == word.False)

    // Delete + re-insert + growth + compaction over 40 keys.
    ck.That(CallWeakMap(env, "delete", wm, [k1][..]) == word.True)
    ck.That(CallWeakMap(env, "delete", wm, [k1][..]) == word.False)
    ck.That(CallWeakMap(env, "has", wm, [k1][..]) == word.False)
    arr_keys := ArrOf(env, None[..])
    var h := runtime.HeapOf(mut *env.s)
    _ = h
    for i in 0..40 {
        ko := Obj(env)
        _ = SetProp(env, arr_keys, "last", ko)
        _ = CallWeakMap(env, "set", wm, [ko, word.BoxInt32(Trunc[i32](Cast[u64](i)))][..])
        ck.That(CallWeakMap(env, "get", wm, [ko][..]) == word.BoxInt32(Trunc[i32](Cast[u64](i))))
    }
    // Check iterator closing when WeakMap constructor fails on primitive key mid-iteration.
    bad_it := MakeWeakIter(env, [Pair(env, Obj(env), word.BoxInt32(1)), Pair(env, word.BoxInt32(9), word.BoxInt32(2))][..])
    ck.That(ThrewType(env, NewWeakMap(env, [bad_it][..])))
    ck.That(Prop(env, bad_it, "_closed") == word.True)

    // Incompatible receiver throws TypeError.
    ck.That(ThrewType(env, CallWeakMap(env, "get", Obj(env), [k2][..])))
    ck.That(ThrewType(env, CallWeakMap(env, "set", Obj(env), [k2, word.BoxInt32(1)][..])))
    ck.That(ThrewType(env, CallWeakMap(env, "has", Obj(env), [k2][..])))
    ck.That(ThrewType(env, CallWeakMap(env, "delete", Obj(env), [k2][..])))

    // Subclass new.target inherits custom prototype.
    sub_proto := Obj(env)
    sub_ctor := FnObj(env, 0, true) else {
        ck.That(false)
        return
    }
    ck.That(SetProp(env, sub_ctor, "prototype", sub_proto))
    sub_wm := runtime.Construct(env, env.realm.GetIntrinsic(realm.IntrinsicId.WeakMap), None[..], sub_ctor)
    ck.That(word.IsObject(sub_wm) && runtime.GetPrototypeOf(env, word.RefIndex(sub_wm)) == sub_proto)
}

test "WeakMap: constructor, get/has/set/delete/getOrInsert/getOrInsertComputed, symbols, rehash, subclassing" (sys: &System) {
    Assert(try WeakWithEnv(sys, BodyWeakMap))
}

BodyWeakSet(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks, syms: &WeakTestSyms) {
    _ = a
    _ = sys
    ck.That(ThrewType(env, runtime.Call(env, WeakMethod(env, "WeakSet", "WeakSet"), word.Undefined, None[..])))
    ck.That(ThrewType(env, NewWeakSet(env, [ArrOf(env, [word.BoxInt32(1)][..])][..])))

    // [Symbol.toStringTag] == "WeakSet".
    tag_key := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), syms.wk_tag))
    proto_tag := runtime.GetOwnProperty(env, word.RefIndex(env.realm.GetIntrinsic(realm.IntrinsicId.WeakSetProto)), tag_key) else { none }
    ck.That(proto_tag.IsSome())
    if d := proto_tag {
        ck.That(SameValueZero(&*env, d.value, S(env, "WeakSet")))
        ck.That(d.attrs == shape.AttrConfigurable)
    }

    o1 := Obj(env)
    o2 := Obj(env)
    ws := NewWeakSet(env, [ArrOf(env, [o1, syms.unreg1][..])][..])
    ck.That(CallWeakSet(env, "has", ws, [o1][..]) == word.True)
    ck.That(CallWeakSet(env, "has", ws, [syms.unreg1][..]) == word.True)
    ck.That(CallWeakSet(env, "has", ws, [o2][..]) == word.False)
    ck.That(CallWeakSet(env, "has", ws, [syms.reg1][..]) == word.False)
    ck.That(CallWeakSet(env, "has", ws, [word.BoxInt32(42)][..]) == word.False)

    ck.That(CallWeakSet(env, "add", ws, [o2][..]) == ws)
    ck.That(CallWeakSet(env, "has", ws, [o2][..]) == word.True)
    ck.That(ThrewType(env, CallWeakSet(env, "add", ws, [syms.reg1][..])))
    ck.That(ThrewType(env, CallWeakSet(env, "add", ws, [word.BoxInt32(7)][..])))

    ck.That(CallWeakSet(env, "delete", ws, [o1][..]) == word.True)
    ck.That(CallWeakSet(env, "delete", ws, [o1][..]) == word.False)
    ck.That(CallWeakSet(env, "has", ws, [o1][..]) == word.False)
    ck.That(CallWeakSet(env, "delete", ws, [syms.reg1][..]) == word.False)

    // Growth & compaction across 32 objects.
    for _ in 0..32 {
        x := Obj(env)
        ck.That(CallWeakSet(env, "add", ws, [x][..]) == ws)
        ck.That(CallWeakSet(env, "has", ws, [x][..]) == word.True)
    }

    // IteratorClose when constructor fails mid-iteration.
    bad_it := MakeWeakIter(env, [Obj(env), syms.reg1][..])
    ck.That(ThrewType(env, NewWeakSet(env, [bad_it][..])))
    ck.That(Prop(env, bad_it, "_closed") == word.True)

    // Incompatible receiver throws TypeError.
    ck.That(ThrewType(env, CallWeakSet(env, "add", Obj(env), [o2][..])))
    ck.That(ThrewType(env, CallWeakSet(env, "has", Obj(env), [o2][..])))
    ck.That(ThrewType(env, CallWeakSet(env, "delete", Obj(env), [o2][..])))
}

test "WeakSet: constructor, add/has/delete, symbols, iterator close, growth" (sys: &System) {
    Assert(try WeakWithEnv(sys, BodyWeakSet))
}

BodyWeakRef(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks, syms: &WeakTestSyms) {
    _ = a
    _ = sys
    ck.That(ThrewType(env, runtime.Call(env, WeakMethod(env, "WeakRef", "WeakRef"), word.Undefined, [Obj(env)][..])))
    ck.That(ThrewType(env, NewWeakRef(env, [word.Undefined][..])))
    ck.That(ThrewType(env, NewWeakRef(env, [word.BoxInt32(1)][..])))
    ck.That(ThrewType(env, NewWeakRef(env, [syms.reg1][..])))

    // [Symbol.toStringTag] == "WeakRef".
    tag_key := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), syms.wk_tag))
    proto_tag := runtime.GetOwnProperty(env, word.RefIndex(env.realm.GetIntrinsic(realm.IntrinsicId.WeakRefProto)), tag_key) else { none }
    ck.That(proto_tag.IsSome())
    if d := proto_tag {
        ck.That(SameValueZero(&*env, d.value, S(env, "WeakRef")))
        ck.That(d.attrs == shape.AttrConfigurable)
    }

    target := Obj(env)
    wr_obj := NewWeakRef(env, [target][..])
    wr_sym := NewWeakRef(env, [syms.unreg1][..])
    ck.That(CallWeakRef(env, "deref", wr_obj, None[..]) == target)
    ck.That(CallWeakRef(env, "deref", wr_sym, None[..]) == syms.unreg1)
    ck.That(ThrewType(env, CallWeakRef(env, "deref", Obj(env), None[..])))

    // SweepWeakRefs seam: `AliveOnlyObjects` keeps `wr_obj` alive and clears `wr_sym`; `AliveNever` clears `wr_obj`.
    refs := [word.RefIndex(wr_obj), word.RefIndex(wr_sym)]
    ck.That(SweepWeakRefs(env, refs[..], AliveOnlyObjects) == 1)
    ck.That(CallWeakRef(env, "deref", wr_obj, None[..]) == target)
    ck.That(word.IsUndefined(CallWeakRef(env, "deref", wr_sym, None[..])))
    ck.That(SweepWeakRefs(env, refs[..], AliveNever) == 1)
    ck.That(word.IsUndefined(CallWeakRef(env, "deref", wr_obj, None[..])))
}

test "WeakRef: constructor, deref, CanBeHeldWeakly, SweepWeakRefs/ClearDeadTarget seam" (sys: &System) {
    Assert(try WeakWithEnv(sys, BodyWeakRef))
}

BodyFinalizationRegistry(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks, syms: &WeakTestSyms) {
    _ = a
    _ = sys
    ck.That(ThrewType(env, runtime.Call(env, WeakMethod(env, "FinalizationRegistry", "FinalizationRegistry"), word.Undefined, [WeakCallback(env, 2)][..])))
    ck.That(ThrewType(env, NewFr(env, [word.Undefined][..])))
    ck.That(ThrewType(env, NewFr(env, [word.BoxInt32(7)][..])))

    // [Symbol.toStringTag] == "FinalizationRegistry".
    tag_key := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), syms.wk_tag))
    proto_tag := runtime.GetOwnProperty(env, word.RefIndex(env.realm.GetIntrinsic(realm.IntrinsicId.FinalizationRegistryProto)), tag_key) else { none }
    ck.That(proto_tag.IsSome())
    if d := proto_tag {
        ck.That(SameValueZero(&*env, d.value, S(env, "FinalizationRegistry")))
        ck.That(d.attrs == shape.AttrConfigurable)
    }

    out := ArrOf(env, None[..])
    cb := WeakCallback(env, 2)
    _ = SetProp(env, cb, "out", out)
    fr := NewFr(env, [cb][..])
    _ = SetProp(env, cb, "reg", fr)

    t1 := Obj(env)
    t2 := Obj(env)
    tok1 := Obj(env)
    tok2 := syms.unreg2

    // Invalid register/unregister arguments throw TypeError.
    ck.That(ThrewType(env, CallFr(env, "register", fr, [word.BoxInt32(1), word.BoxInt32(2)][..])))
    ck.That(ThrewType(env, CallFr(env, "register", fr, [syms.reg1, word.BoxInt32(2)][..])))
    ck.That(ThrewType(env, CallFr(env, "register", fr, [t1, t1][..])))
    ck.That(ThrewType(env, CallFr(env, "register", fr, [syms.unreg1, syms.unreg1][..])))
    ck.That(ThrewType(env, CallFr(env, "register", fr, [t1, word.BoxInt32(1), word.BoxInt32(5)][..])))
    ck.That(ThrewType(env, CallFr(env, "register", fr, [t1, word.BoxInt32(1), syms.reg1][..])))
    ck.That(ThrewType(env, CallFr(env, "unregister", fr, [word.Undefined][..])))
    ck.That(ThrewType(env, CallFr(env, "unregister", fr, [syms.reg1][..])))

    // Duplicate unregister tokens + symbol token + no token.
    ck.That(word.IsUndefined(CallFr(env, "register", fr, [t1, word.BoxInt32(10), tok1][..])))
    ck.That(word.IsUndefined(CallFr(env, "register", fr, [t2, word.BoxInt32(20), tok1][..])))
    ck.That(word.IsUndefined(CallFr(env, "register", fr, [syms.unreg1, word.BoxInt32(30), tok2][..])))
    ck.That(word.IsUndefined(CallFr(env, "register", fr, [t1, word.BoxInt32(40)][..])))
    ck.That(FrActiveCount(&*env, word.RefIndex(fr)) == 4)

    // Unregistering tok1 removes both entries sharing tok1 and returns true; second call returns false.
    ck.That(CallFr(env, "unregister", fr, [tok1][..]) == word.True)
    ck.That(CallFr(env, "unregister", fr, [tok1][..]) == word.False)
    ck.That(FrActiveCount(&*env, word.RefIndex(fr)) == 2)

    // Grow & compact across >16 registrations.
    tok_bulk := Obj(env)
    for k in 0..16 {
        _ = CallFr(env, "register", fr, [Obj(env), word.BoxInt32(Trunc[i32](Cast[u64](k))), tok_bulk][..])
    }
    ck.That(FrActiveCount(&*env, word.RefIndex(fr)) == 18)
    ck.That(CallFr(env, "unregister", fr, [tok_bulk][..]) == word.True)
    ck.That(FrActiveCount(&*env, word.RefIndex(fr)) == 2)

    // Sweep marks unregistered Symbol cell as pending while keeping Object cell live.
    ck.That(SweepFinalizationRegistry(env, fr, AliveOnlyObjects) == 1)
    ck.That(FrPendingCount(&*env, word.RefIndex(fr)) == 1)
    // Re-entrant registration during cleanup callback.
    _ = SetProp(env, cb, "re_reg_target", t2)
    ck.That(word.IsUndefined(CleanupFinalizationRegistry(env, fr, word.Undefined)))
    ck.That(FrPendingCount(&*env, word.RefIndex(fr)) == 0)
    var h := runtime.HeapOf(mut *env.s)
    ck.That(elements.ArrayLength(&h, word.RefIndex(out)) == 1)
    ck.That(TestArrAt(env, out, 0) == word.BoxInt32(30))
    // Re-registered entry (`888`) + remaining `40` entry stay live.
    ck.That(FrActiveCount(&*env, word.RefIndex(fr)) == 2)

    // Callback exception: popped cell is consumed, remaining pending cell stays queued for next cleanup.
    _ = CallFr(env, "register", fr, [Obj(env), word.BoxInt32(999)][..])
    _ = CallFr(env, "register", fr, [Obj(env), word.BoxInt32(555)][..])
    ck.That(SweepFinalizationRegistry(env, fr, AliveNever) == 4)
    ck.That(FrPendingCount(&*env, word.RefIndex(fr)) == 4)
    ck.That(ThrewType(env, CleanupFinalizationRegistry(env, fr, word.Undefined)))
    // Pending entries before/at 999 were popped; 555 remains pending and runs cleanly on next invocation!
    ck.That(FrPendingCount(&*env, word.RefIndex(fr)) == 1)
    ck.That(word.IsUndefined(CleanupFinalizationRegistry(env, fr, word.Undefined)))
    ck.That(FrPendingCount(&*env, word.RefIndex(fr)) == 0)
    var h2 := runtime.HeapOf(mut *env.s)
    n_out := elements.ArrayLength(&h2, word.RefIndex(out))
    ck.That(n_out == 4 && TestArrAt(env, out, 3) == word.BoxInt32(555))
}

test "Weak FinalizationRegistry: register/unregister/duplicate tokens, sweep, cleanup & reentrancy/throw" (sys: &System) {
    Assert(try WeakWithEnv(sys, BodyFinalizationRegistry))
}

BodyWeakGcAndVerify(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks, syms: &WeakTestSyms) {
    _ = sys
    // Part 1: RewriteRoots during WeakMap.prototype.getOrInsertComputed moves receiver WeakMap.
    wm_from := NewWeakMap(env, None[..])
    wm_to := NewWeakMap(env, None[..])
    rk := Obj(env)
    cb_move := WeakCallback(env, 1)
    _ = SetProp(env, cb_move, "from", wm_from)
    _ = SetProp(env, cb_move, "to", wm_to)
    ck.That(CallWeakMap(env, "getOrInsertComputed", wm_from, [rk, cb_move][..]) == word.BoxInt32(222))
    moved := Prop(env, cb_move, "moved")
    ck.That(word.IsInt32(moved) && word.UnboxInt32(moved) > 0)
    ck.That(CallWeakMap(env, "get", wm_to, [rk][..]) == word.BoxInt32(222))
    ck.That(CallWeakMap(env, "has", wm_from, [rk][..]) == word.False)

    // Part 2: Real Halo nursery evacuation (2 rounds -> promote to old space) + heap walk + CheckRemembered + CheckElementsCell.
    env.s.nursery.Attach(env.s.c, mut *env.s.agent_cx)
    t := runtime.ReserveTop(env, 9) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)
    // Slots: 0 wm, 1 ws, 2 wr, 3 fr, 4 obj_key, 5 obj_val, 6 tok, 7 out, 8 cb.
    t.Store(mut *env.vs, 0, NewWeakMap(env, None[..]))
    t.Store(mut *env.vs, 1, NewWeakSet(env, None[..]))
    t.Store(mut *env.vs, 4, Obj(env))
    t.Store(mut *env.vs, 5, Obj(env))
    t.Store(mut *env.vs, 6, Obj(env))
    t.Store(mut *env.vs, 2, NewWeakRef(env, [t.Load(&*env.vs, 4)][..]))
    t.Store(mut *env.vs, 7, ArrOf(env, None[..]))
    t.Store(mut *env.vs, 8, WeakCallback(env, 2))
    _ = SetProp(env, t.Load(&*env.vs, 8), "out", t.Load(&*env.vs, 7))
    t.Store(mut *env.vs, 3, NewFr(env, [t.Load(&*env.vs, 8)][..]))

    _ = CallWeakMap(env, "set", t.Load(&*env.vs, 0), [t.Load(&*env.vs, 4), t.Load(&*env.vs, 5)][..])
    _ = CallWeakMap(env, "set", t.Load(&*env.vs, 0), [syms.unreg1, word.BoxInt32(99)][..])
    _ = CallWeakSet(env, "add", t.Load(&*env.vs, 1), [t.Load(&*env.vs, 4)][..])
    _ = CallWeakSet(env, "add", t.Load(&*env.vs, 1), [syms.unreg1][..])
    _ = CallFr(env, "register", t.Load(&*env.vs, 3), [t.Load(&*env.vs, 4), word.BoxInt32(123), t.Load(&*env.vs, 6)][..])
    _ = CallFr(env, "register", t.Load(&*env.vs, 3), [syms.unreg1, word.BoxInt32(456)][..])

    old_wm := word.RefIndex(t.Load(&*env.vs, 0))
    old_ws := word.RefIndex(t.Load(&*env.vs, 1))
    old_wr := word.RefIndex(t.Load(&*env.vs, 2))
    old_fr := word.RefIndex(t.Load(&*env.vs, 3))
    old_key := word.RefIndex(t.Load(&*env.vs, 4))

    for round in 1..3 {
        env.s.agent_cx.collect_due = 1
        runtime.Safepoint(env)
        ck.That(env.s.nursery.CollectionCount() == Trunc[u32](Cast[u64](round)))
        CheckWeakHeap(env, a, [t.Load(&*env.vs, 0), t.Load(&*env.vs, 1), t.Load(&*env.vs, 2), t.Load(&*env.vs, 3)][..], ck)
    }

    // All nursery cells moved and promoted to old space.
    ck.That(word.RefIndex(t.Load(&*env.vs, 0)) != old_wm)
    ck.That(word.RefIndex(t.Load(&*env.vs, 1)) != old_ws)
    ck.That(word.RefIndex(t.Load(&*env.vs, 2)) != old_wr)
    ck.That(word.RefIndex(t.Load(&*env.vs, 3)) != old_fr)
    ck.That(word.RefIndex(t.Load(&*env.vs, 4)) != old_key)

    // Post-evacuation lookups, deref, sweep, and cleanup remain sound.
    ck.That(CallWeakMap(env, "get", t.Load(&*env.vs, 0), [t.Load(&*env.vs, 4)][..]) == t.Load(&*env.vs, 5))
    ck.That(CallWeakMap(env, "get", t.Load(&*env.vs, 0), [syms.unreg1][..]) == word.BoxInt32(99))
    ck.That(CallWeakSet(env, "has", t.Load(&*env.vs, 1), [t.Load(&*env.vs, 4)][..]) == word.True)
    ck.That(CallWeakSet(env, "has", t.Load(&*env.vs, 1), [syms.unreg1][..]) == word.True)
    ck.That(CallWeakRef(env, "deref", t.Load(&*env.vs, 2), None[..]) == t.Load(&*env.vs, 4))

    // Mutate promoted old-space weak collections with newly allocated young objects, then collect again (exercises remembered set!).
    t.Store(mut *env.vs, 5, Obj(env))
    _ = CallWeakMap(env, "set", t.Load(&*env.vs, 0), [t.Load(&*env.vs, 5), word.BoxInt32(777)][..])
    _ = CallWeakSet(env, "add", t.Load(&*env.vs, 1), [t.Load(&*env.vs, 5)][..])
    env.s.agent_cx.collect_due = 1
    runtime.Safepoint(env)
    CheckWeakHeap(env, a, [t.Load(&*env.vs, 0), t.Load(&*env.vs, 1), t.Load(&*env.vs, 2), t.Load(&*env.vs, 3)][..], ck)
    ck.That(CallWeakMap(env, "get", t.Load(&*env.vs, 0), [t.Load(&*env.vs, 5)][..]) == word.BoxInt32(777))
    ck.That(CallWeakSet(env, "has", t.Load(&*env.vs, 1), [t.Load(&*env.vs, 5)][..]) == word.True)

    // SweepWeakTable + SweepFinalizationRegistry + CleanupFinalizationRegistry + CheckWeakHeap.
    ck.That(SweepWeakTable(env, t.Load(&*env.vs, 0), WStrideMap, AliveOnlyObjects) == 1)
    ck.That(WeakTableEntryCount(&*env, word.RefIndex(t.Load(&*env.vs, 0)), WStrideMap) == 2)
    ck.That(SweepWeakTable(env, t.Load(&*env.vs, 1), WStrideSet, AliveOnlyObjects) == 1)
    ck.That(WeakTableEntryCount(&*env, word.RefIndex(t.Load(&*env.vs, 1)), WStrideSet) == 2)
    ck.That(SweepFinalizationRegistry(env, t.Load(&*env.vs, 3), AliveOnlyObjects) == 1)
    ck.That(word.IsUndefined(CleanupFinalizationRegistry(env, t.Load(&*env.vs, 3), word.Undefined)))
    ck.That(TestArrAt(env, t.Load(&*env.vs, 7), 0) == word.BoxInt32(456))
    ck.That(CallFr(env, "unregister", t.Load(&*env.vs, 3), [t.Load(&*env.vs, 6)][..]) == word.True)
    CheckWeakHeap(env, a, [t.Load(&*env.vs, 0), t.Load(&*env.vs, 1), t.Load(&*env.vs, 2), t.Load(&*env.vs, 3)][..], ck)
}

test "Weak GC: RewriteRoots, Halo nursery evacuation, remembered set, HV1 Walk & CheckElementsCell" (sys: &System) {
    Assert(try WeakWithEnv(sys, BodyWeakGcAndVerify))
}
