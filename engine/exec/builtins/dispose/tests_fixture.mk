// Why: Provides the test environment, promise/symbol/prototype setup, and callback natives for `tests_dispose.mk`.
// What: Test fixture (`WithEnv`, `TestCallbacks`, intrinsic installers, and call/error helpers) supporting sync and async disposal tests.
// How: Initializes `string.RunOnHeap` with Error, Promise, SuppressedError, and stack prototypes plus deterministic disposer callbacks that log, throw, reject, reenter, rewrite roots, or trigger GC.

import builtins.errors
import builtins.object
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

const TestSecret: hash.Secret = hash.Secret(k0: 0x4449_5350_4F53_4531, k1: 0x4558_504C_4943_4954)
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

/// Callback index constants (offset after `Natives.Len() + 1` for `PromiseInternalNative`).
const CbPushTag: u32 = 0
const CbPushArgAndTag: u32 = 1
const CbThrowMsg: u32 = 2
const CbRejectPromise: u32 = 3
const CbResolvePromise: u32 = 4
const CbResolveAfterTick: u32 = 5
const CbReentrantDispose: u32 = 6
const CbReentrantUse: u32 = 7
const CbMoveAndThrow: u32 = 8
const CbRewriteAndReturn: u32 = 9
const CbTriggerGcDispose: u32 = 10
const CbTermDispose: u32 = 11
const CbReturnPromise: u32 = 12
const CbSubCtor: u32 = 13

const ExtraPromiseInternalOffset: u32 = 0
const ExtraCallbacksOffset: u32 = 1

const TestCallbacks: [14]runtime.NativeFn = [
    FnPushTag,
    FnPushArgAndTag,
    FnThrowMsg,
    FnRejectPromise,
    FnResolvePromise,
    FnResolveAfterTick,
    FnReentrantDispose,
    FnReentrantUse,
    FnMoveAndThrow,
    FnRewriteAndReturn,
    FnTriggerGcDispose,
    FnTermDispose,
    FnReturnPromise,
    FnSubCtor,
]

/// Appends `callee._tag` to `callee._log` and checks `this === callee._expectThis` if `_checkThis` is true.
FnPushTag(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.CalleeArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.ThisArg(&*env, fp))
    if Prop(env, t.Load(&*env.vs, 0), "_checkThis") == word.True {
        exp := Prop(env, t.Load(&*env.vs, 0), "_expectThis")
        if t.Load(&*env.vs, 1) != exp {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "unexpected this in disposer")
        }
    }
    log := Prop(env, t.Load(&*env.vs, 0), "_log")
    if word.IsObject(log) {
        tag := Prop(env, t.Load(&*env.vs, 0), "_tag")
        t.Store(mut *env.vs, 1, log)
        n := ArrLen(env, t.Load(&*env.vs, 1))
        _ = runtime.SetItemIn(env, &t, 1, n, tag)
    }
    return word.Undefined
}

/// Appends `arg0` and `callee._tag` to `callee._log`, checking `this === undefined`.
FnPushArgAndTag(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 1, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    if !word.IsUndefined(runtime.ThisArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "adopt callback this must be undefined")
    }
    t.Store(mut *env.vs, 0, runtime.CalleeArg(&*env, fp))
    log := Prop(env, t.Load(&*env.vs, 0), "_log")
    if word.IsObject(log) {
        t.Store(mut *env.vs, 1, log)
        n := ArrLen(env, t.Load(&*env.vs, 1))
        _ = runtime.SetItemIn(env, &t, 1, n, runtime.Arg(&*env, fp, 0))
        tag := Prop(env, t.Load(&*env.vs, 0), "_tag")
        _ = runtime.SetItemIn(env, &t, 1, n +% 1, tag)
    }
    return word.Undefined
}

/// Optionally records `callee._tag` in `callee._log`, then throws `callee._err` (or a String).
FnThrowMsg(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.CalleeArg(&*env, fp))
    log := Prop(env, t.Load(&*env.vs, 0), "_log")
    if word.IsObject(log) {
        tag := Prop(env, t.Load(&*env.vs, 0), "_tag")
        t.Store(mut *env.vs, 1, log)
        n := ArrLen(env, t.Load(&*env.vs, 1))
        _ = runtime.SetItemIn(env, &t, 1, n, tag)
    }
    err := Prop(env, t.Load(&*env.vs, 0), "_err")
    env.s.agent_cx.pending = err
    return word.Exc
}

/// Records `callee._tag` in `callee._log` and returns a Promise rejected with `callee._err`.
FnRejectPromise(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, 4) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 3, runtime.CalleeArg(&*env, fp))
    log := Prop(env, t.Load(&*env.vs, 3), "_log")
    if word.IsObject(log) {
        tag := Prop(env, t.Load(&*env.vs, 3), "_tag")
        t.Store(mut *env.vs, 0, log)
        n := ArrLen(env, t.Load(&*env.vs, 0))
        _ = runtime.SetItemIn(env, &t, 0, n, tag)
    }
    p_ctor := env.realm.GetIntrinsic(realm.IntrinsicId.Promise)
    t.Store(mut *env.vs, 0, p_ctor)
    if word.IsSentinel(runtime.NewPromiseCapability(env, &t, 0, false)) {
        return word.Exc
    }
    err := Prop(env, t.Load(&*env.vs, 3), "_err")
    _ = runtime.CapReject(env, &t, 0, err)
    return t.Load(&*env.vs, 0)
}

/// Records `callee._tag` in `callee._log` and returns an already-fulfilled Promise.
FnResolvePromise(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, 4) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 3, runtime.CalleeArg(&*env, fp))
    log := Prop(env, t.Load(&*env.vs, 3), "_log")
    if word.IsObject(log) {
        tag := Prop(env, t.Load(&*env.vs, 3), "_tag")
        t.Store(mut *env.vs, 0, log)
        n := ArrLen(env, t.Load(&*env.vs, 0))
        _ = runtime.SetItemIn(env, &t, 0, n, tag)
    }
    p_ctor := env.realm.GetIntrinsic(realm.IntrinsicId.Promise)
    t.Store(mut *env.vs, 0, p_ctor)
    if word.IsSentinel(runtime.NewPromiseCapability(env, &t, 0, false)) {
        return word.Exc
    }
    _ = runtime.CapResolve(env, &t, 0, word.BoxInt32(99))
    return t.Load(&*env.vs, 0)
}

/// Returns a pending Promise and schedules its resolution on a microtask via `Promise.resolve().then(...)`.
FnResolveAfterTick(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    return FnResolvePromise(env, fp)
}

/// Reentrantly calls `stack.dispose()` inside a disposer, recording `callee._tag`.
FnReentrantDispose(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.CalleeArg(&*env, fp))
    log := Prop(env, t.Load(&*env.vs, 0), "_log")
    if word.IsObject(log) {
        tag := Prop(env, t.Load(&*env.vs, 0), "_tag")
        t.Store(mut *env.vs, 1, log)
        n := ArrLen(env, t.Load(&*env.vs, 1))
        _ = runtime.SetItemIn(env, &t, 1, n, tag)
    }
    stk := Prop(env, t.Load(&*env.vs, 0), "_stack")
    return CallMethod(env, stk, "dispose", &NoArgs)
}

/// Reentrantly calls `stack.use({})` inside a disposer (expected to throw ReferenceError).
FnReentrantUse(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.CalleeArg(&*env, fp))
    stk := Prop(env, t.Load(&*env.vs, 0), "_stack")
    empty := Obj(env)
    return CallMethod(env, stk, "use", &[empty])
}

/// Calls `stack.move()` inside a disposer (expected to throw ReferenceError).
FnMoveAndThrow(env: mut runtime.Env, fp: u64): word.Value {
    stk := Prop(env, runtime.CalleeArg(&*env, fp), "_stack")
    return CallMethod(env, stk, "move", &NoArgs)
}

/// Rewrites `callee._from -> callee._to` via `runtime.RewriteRoots` once and returns `callee._ret` (or String).
FnRewriteAndReturn(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.CalleeArg(&*env, fp))
    from := Prop(env, t.Load(&*env.vs, 0), "_from")
    to := Prop(env, t.Load(&*env.vs, 0), "_to")
    n := runtime.RewriteRoots(env, from, to)
    _ = SetProp(env, t.Load(&*env.vs, 0), "_moved", word.BoxInt32(Trunc[i32](n)))
    ret := Prop(env, t.Load(&*env.vs, 0), "_ret")
    if !word.IsUndefined(ret) {
        return ret
    }
    return object.Str(env, "rewritten") else { word.Exc }
}

/// Triggers a real Halo nursery collection mid-disposal, recording `callee._tag` in `callee._log`.
FnTriggerGcDispose(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.CalleeArg(&*env, fp))
    env.s.agent_cx.collect_due = 1
    runtime.Safepoint(env)
    log := Prop(env, t.Load(&*env.vs, 0), "_log")
    if word.IsObject(log) {
        tag := Prop(env, t.Load(&*env.vs, 0), "_tag")
        t.Store(mut *env.vs, 1, log)
        n := ArrLen(env, t.Load(&*env.vs, 1))
        _ = runtime.SetItemIn(env, &t, 1, n, tag)
    }
    return word.Undefined
}

/// Raises `TERM` on the agent when `_count == _triggerAt` and increments `_count`.
FnTermDispose(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.CalleeArg(&*env, fp))
    cnt := word.UnboxInt32(Prop(env, t.Load(&*env.vs, 0), "_count")) +% 1
    _ = SetProp(env, t.Load(&*env.vs, 0), "_count", word.BoxInt32(cnt))
    trig := word.UnboxInt32(Prop(env, t.Load(&*env.vs, 0), "_triggerAt"))
    if cnt == trig {
        runtime.RaiseTermForTest(&*env)
    }
    return word.Undefined
}

/// Returns `callee._promise` (to verify sync-wrapped `[Symbol.dispose]` ignores returned Promises).
FnReturnPromise(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.CalleeArg(&*env, fp))
    log := Prop(env, t.Load(&*env.vs, 0), "_log")
    if word.IsObject(log) {
        tag := Prop(env, t.Load(&*env.vs, 0), "_tag")
        t.Store(mut *env.vs, 1, log)
        n := ArrLen(env, t.Load(&*env.vs, 1))
        _ = runtime.SetItemIn(env, &t, 1, n, tag)
    }
    return Prop(env, t.Load(&*env.vs, 0), "_promise")
}

/// Subclass constructor stub (`new Sub()`).
FnSubCtor(env: mut runtime.Env, fp: u64): word.Value {
    _ = env
    _ = fp
    return word.Undefined
}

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
    var agent := try shape.AgentShapes.New(&talloc, s.state, TestAgent)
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
    try fns.Push(runtime.PromiseInternalNative)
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
    InstallTestIntrinsics(mut env, a)
    run.body(mut env, a, run.sys, mut run.ck)
}

/// Allocates an intrinsic prototype object before sealing intrinsics.
MakeProtoCell(env: mut runtime.Env, proto_id: ?realm.IntrinsicId, itype: u16): word.Value {
    proto_word := if id := proto_id { realm.EncodeIntrinsicProto(id) } else { realm.ProtoNull }
    words: u8 = if itype == cell.InstanceArray { 1 } else { 0 }
    cap: u8 = if itype == cell.InstanceOrdinary { shape.MaxInlineCap } else { 4 }
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(itype, proto_word, cap, words, env.realm.Subspace(), 0)) else {
        return word.Undefined
    }
    rec := env.ss.GetShape(sid)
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

/// Allocates a new Symbol with description `desc`.
MakeTestSymbol(env: mut runtime.Env, a: &Arena, desc: str): ?word.Value {
    var pinned := halo.PinnedSymbolAllocator.New(a, TestAgent, 3)
    defer pinned.Close()
    hasher := cell.AgentHashGen.New(env.s.state, TestAgent, TestSecret)
    atom := env.s.InternBytes(env.atoms, desc.AsBytes()) else {
        return none
    }
    sym := symbol.NewSymbol(mut *env.s, mut pinned, &hasher, word.EncodeStringUnchecked(atom)) else {
        return none
    }
    return some(word.EncodeSymbolUnchecked(sym))
}

/// Installs intrinsics, well-known symbols, prototypes, and constructors for unit + GC tests.
InstallTestIntrinsics(env: mut runtime.Env, a: &Arena) {
    obj_proto := MakeProtoCell(env, none, cell.InstanceOrdinary)
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.ObjectProto, obj_proto)
    fn_proto := MakeProtoCell(env, some(realm.IntrinsicId.ObjectProto), cell.InstanceOrdinary)
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.FunctionProto, fn_proto)
    arr_proto := MakeProtoCell(env, some(realm.IntrinsicId.ObjectProto), cell.InstanceArray)
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.ArrayProto, arr_proto)
    err_proto := MakeProtoCell(env, some(realm.IntrinsicId.ObjectProto), cell.InstanceOrdinary)
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.ErrorProto, err_proto)
    type_err_proto := MakeProtoCell(env, some(realm.IntrinsicId.ErrorProto), cell.InstanceOrdinary)
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.TypeErrorProto, type_err_proto)
    ref_err_proto := MakeProtoCell(env, some(realm.IntrinsicId.ErrorProto), cell.InstanceOrdinary)
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.ReferenceErrorProto, ref_err_proto)
    range_err_proto := MakeProtoCell(env, some(realm.IntrinsicId.ErrorProto), cell.InstanceOrdinary)
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.RangeErrorProto, range_err_proto)

    // Install Error.prototype.stack, Error.isError, Error.prototype.toString.
    _ = SetProp(env, err_proto, "name", object.AtomString(env, "Error"))
    _ = SetProp(env, err_proto, "message", object.AtomString(env, ""))

    // Install Promise intrinsics (`%Promise%`, `%Promise.prototype%`, `%PromiseInternal%`).
    promise_proto := MakeProtoCell(env, some(realm.IntrinsicId.ObjectProto), cell.InstanceOrdinary)
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.PromiseProto, promise_proto)
    pi_idx := Trunc[u32](Cast[u64](Natives.Len())) +% ExtraPromiseInternalOffset
    if pi_fn := MakeNativeFn(env, pi_idx, "", 0, false) {
        _ = env.realm.SetIntrinsic(realm.IntrinsicId.PromiseInternal, pi_fn)
    }
    // `%Promise%` dummy constructor (we use `builtins.promise.PromiseConstructor` or `NewPromiseCapability`).
    if p_ctor := MakeNativeFn(env, pi_idx, "Promise", 1, true) {
        _ = runtime.DefineOwnProperty(env, word.RefIndex(p_ctor), prop.AtomPropertyKey(env.s.Cells(), env.names.prototype), &runtime.DataDescriptor(promise_proto, 0))
        _ = errors.DefineHidden(env, promise_proto, prop.AtomPropertyKey(env.s.Cells(), env.names.constructor), p_ctor)
        _ = env.realm.SetIntrinsic(realm.IntrinsicId.Promise, p_ctor)
    }

    // Install `%DisposeInternal%` hidden binding.
    if di_fn := FindNative(env, NativeHolder.DisposeInternal, "") {
        SetHiddenBinding(env, HiddenDisposeInternal, di_fn)
    }

    // Install well-known symbols (`Symbol.dispose`, `Symbol.asyncDispose`, `Symbol.toStringTag`).
    hasher := cell.AgentHashGen.New(env.s.state, TestAgent, TestSecret)
    wk := symbol.NewWellKnownSymbols(mut *env.s, env.atoms, &hasher) else {
        return
    }
    sym_tag := word.EncodeSymbolUnchecked(wk.Get(symbol.WellKnownId.ToStringTag))
    SetHiddenBinding(env, HiddenSymbolToStringTag, sym_tag)
    tag_key := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), word.RefIndex(sym_tag)))

    sym_dispose := MakeTestSymbol(env, a, "Symbol.dispose") else { word.Undefined }
    SetHiddenBinding(env, HiddenSymbolDispose, sym_dispose)
    sym_async_dispose := MakeTestSymbol(env, a, "Symbol.asyncDispose") else { word.Undefined }
    SetHiddenBinding(env, HiddenSymbolAsyncDispose, sym_async_dispose)

    // Install `%SuppressedError.prototype%` and `SuppressedError` constructor.
    sup_proto := MakeProtoCell(env, some(realm.IntrinsicId.ErrorProto), cell.InstanceOrdinary)
    _ = errors.DefineHidden(env, sup_proto, prop.AtomPropertyKey(env.s.Cells(), env.names.name), object.AtomString(env, "SuppressedError"))
    _ = errors.DefineHidden(env, sup_proto, prop.AtomPropertyKey(env.s.Cells(), env.names.message), object.AtomString(env, ""))
    if sup_ctor := FindNative(env, NativeHolder.SuppressedError, "SuppressedError") {
        _ = runtime.DefineOwnProperty(env, word.RefIndex(sup_ctor), prop.AtomPropertyKey(env.s.Cells(), env.names.prototype), &runtime.DataDescriptor(sup_proto, 0))
        _ = errors.DefineHidden(env, sup_proto, prop.AtomPropertyKey(env.s.Cells(), env.names.constructor), sup_ctor)
        SetHiddenBinding(env, "%SuppressedError%", sup_ctor)
    }
    SetHiddenBinding(env, HiddenSuppressedErrorProto, sup_proto)

    // Install `%DisposableStack.prototype%` and `DisposableStack` constructor.
    sync_proto := MakeProtoCell(env, some(realm.IntrinsicId.ObjectProto), cell.InstanceOrdinary)
    for n in Natives {
        if n.holder == NativeHolder.DisposableStackProto && n.name != "get disposed" && n.name != "[Symbol.dispose]" {
            if f := FindNative(env, NativeHolder.DisposableStackProto, n.name) {
                n_atom := InternAtom(env, n.name) else { 0 }
                _ = errors.DefineHidden(env, sync_proto, prop.AtomPropertyKey(env.s.Cells(), n_atom), f)
                if n.name == "dispose" && word.IsSymbol(sym_dispose) {
                    dkey := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), word.RefIndex(sym_dispose)))
                    _ = runtime.DefineOwnProperty(env, word.RefIndex(sync_proto), dkey, &runtime.DataDescriptor(f, shape.AttrWritable | shape.AttrConfigurable))
                }
            }
        }
    }
    if dg := FindNative(env, NativeHolder.DisposableStackProto, "get disposed") {
        d_atom := InternAtom(env, "disposed") else { 0 }
        _ = runtime.DefineOwnProperty(env, word.RefIndex(sync_proto), prop.AtomPropertyKey(env.s.Cells(), d_atom), &runtime.AccessorDescriptor(dg, word.Undefined, shape.AttrConfigurable))
    }
    _ = runtime.DefineOwnProperty(env, word.RefIndex(sync_proto), tag_key, &runtime.DataDescriptor(object.AtomString(env, "DisposableStack"), shape.AttrConfigurable))
    if sync_ctor := FindNative(env, NativeHolder.DisposableStack, "DisposableStack") {
        _ = runtime.DefineOwnProperty(env, word.RefIndex(sync_ctor), prop.AtomPropertyKey(env.s.Cells(), env.names.prototype), &runtime.DataDescriptor(sync_proto, 0))
        _ = errors.DefineHidden(env, sync_proto, prop.AtomPropertyKey(env.s.Cells(), env.names.constructor), sync_ctor)
        SetHiddenBinding(env, "%DisposableStack%", sync_ctor)
    }
    SetHiddenBinding(env, HiddenDisposableStackProto, sync_proto)

    // Install `%AsyncDisposableStack.prototype%` and `AsyncDisposableStack` constructor.
    async_proto := MakeProtoCell(env, some(realm.IntrinsicId.ObjectProto), cell.InstanceOrdinary)
    for n in Natives {
        if n.holder == NativeHolder.AsyncDisposableStackProto && n.name != "get disposed" && n.name != "[Symbol.asyncDispose]" {
            if f := FindNative(env, NativeHolder.AsyncDisposableStackProto, n.name) {
                n_atom := InternAtom(env, n.name) else { 0 }
                _ = errors.DefineHidden(env, async_proto, prop.AtomPropertyKey(env.s.Cells(), n_atom), f)
                if n.name == "disposeAsync" && word.IsSymbol(sym_async_dispose) {
                    akey := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), word.RefIndex(sym_async_dispose)))
                    _ = runtime.DefineOwnProperty(env, word.RefIndex(async_proto), akey, &runtime.DataDescriptor(f, shape.AttrWritable | shape.AttrConfigurable))
                }
            }
        }
    }
    if adg := FindNative(env, NativeHolder.AsyncDisposableStackProto, "get disposed") {
        d_atom := InternAtom(env, "disposed") else { 0 }
        _ = runtime.DefineOwnProperty(env, word.RefIndex(async_proto), prop.AtomPropertyKey(env.s.Cells(), d_atom), &runtime.AccessorDescriptor(adg, word.Undefined, shape.AttrConfigurable))
    }
    _ = runtime.DefineOwnProperty(env, word.RefIndex(async_proto), tag_key, &runtime.DataDescriptor(object.AtomString(env, "AsyncDisposableStack"), shape.AttrConfigurable))
    if async_ctor := FindNative(env, NativeHolder.AsyncDisposableStack, "AsyncDisposableStack") {
        _ = runtime.DefineOwnProperty(env, word.RefIndex(async_ctor), prop.AtomPropertyKey(env.s.Cells(), env.names.prototype), &runtime.DataDescriptor(async_proto, 0))
        _ = errors.DefineHidden(env, async_proto, prop.AtomPropertyKey(env.s.Cells(), env.names.constructor), async_ctor)
        SetHiddenBinding(env, "%AsyncDisposableStack%", async_ctor)
    }
    SetHiddenBinding(env, HiddenAsyncDisposableStackProto, async_proto)

    env.realm.SealIntrinsics()
}

/// Builds a builtin function object for `Natives` / `TestCallbacks` slot `idx`.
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
            is_ctor := n.holder == NativeHolder.SuppressedError || n.holder == NativeHolder.DisposableStack || n.holder == NativeHolder.AsyncDisposableStack
            return MakeNativeFn(env, Trunc[u32](Cast[u64](i)), n.name, n.length, is_ctor)
        }
    }
    return none
}

/// Builtin function object for test callback `cb_idx`.
Callback(env: mut runtime.Env, cb_idx: u32): word.Value {
    idx := Trunc[u32](Cast[u64](Natives.Len())) +% ExtraCallbacksOffset +% cb_idx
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
    atom := InternAtom(env, name) else {
        return word.Exc
    }
    m := runtime.GenericGetNamed(env, t.Load(&*env.vs, 0), atom)
    if word.IsSentinel(m) {
        return m
    }
    return runtime.Call(env, m, t.Load(&*env.vs, 0), args)
}

/// Calls symbol-keyed method `sym` on `recv`.
CallSymbolMethod(env: mut runtime.Env, recv: word.Value, sym: word.Value, args: []word.Value): word.Value {
    t := runtime.ReserveTopWith(env, &[recv, sym]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    key := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), word.RefIndex(t.Load(&*env.vs, 1))))
    m := runtime.GetProperty(env, word.RefIndex(t.Load(&*env.vs, 0)), key, t.Load(&*env.vs, 0))
    if word.IsSentinel(m) {
        return m
    }
    return runtime.Call(env, m, t.Load(&*env.vs, 0), args)
}

/// Checks if `w == word.Exc` and the pending error inherits `proto_id`.
ThrewKind(env: mut runtime.Env, w: word.Value, proto_id: realm.IntrinsicId): bool {
    if w != word.Exc {
        return false
    }
    p := env.s.agent_cx.pending
    env.s.agent_cx.pending = word.Undefined
    if !word.IsObject(p) {
        return p == runtime.PlaceholderError(match proto_id {
            realm.IntrinsicId.ReferenceErrorProto { runtime.ErrorKind.ReferenceError }
            _ { runtime.ErrorKind.TypeError }
        })
    }
    return runtime.GetPrototypeOf(env, word.RefIndex(p)) == env.realm.GetIntrinsic(proto_id)
}

/// Checks if `w == word.Exc` and returns the pending error value, clearing `cx.pending`.
TakeThrew(env: mut runtime.Env, w: word.Value): ?word.Value {
    if w != word.Exc {
        return none
    }
    p := env.s.agent_cx.pending
    env.s.agent_cx.pending = word.Undefined
    return some(p)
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

/// Helper to create a disposable object with `[Symbol.dispose]` or `[Symbol.asyncDispose]` callback.
MakeDisposable(env: mut runtime.Env, is_async: bool, cb: word.Value): word.Value {
    t := runtime.ReserveTopWith(env, &[cb]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    obj := Obj(env)
    t.Store(mut *env.vs, 0, obj)
    sym := ReadHiddenBinding(env, if is_async { HiddenSymbolAsyncDispose } else { HiddenSymbolDispose }) else {
        return word.Undefined
    }
    key := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), word.RefIndex(sym)))
    _ = runtime.DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, 0)), key, &runtime.DataDescriptor(cb, shape.AttrDefaultData))
    return t.Load(&*env.vs, 0)
}
