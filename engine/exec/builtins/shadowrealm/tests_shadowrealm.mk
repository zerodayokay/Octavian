// Why: ShadowRealm isolation, WrappedFunction wrapping, cross-realm error sanitization, and GC safety across realm switches must be verified.
//
// What: Test fixture and 6 tests covering ShadowRealm construction, WrappedFunction forwarding and name/length copying, evaluate, importValue, and Halo nursery GC.
//
// How: Wires secondary realms, test callbacks, and nursery collection triggers inside cross-realm calls.

import builtins.object
import builtins.promise
import builtins.proxy
import oct_base.hash
import oct_heap.cx
import oct_heap.halo
import oct_heap.roots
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
import oct_object.value
import oct_platform.vm
import runtime

const TestSecret: hash.Secret = hash.Secret(k0: 0x5348_4144_4F57_5231, k1: 0x5245_414C_4D5F_5431)
const TestAgent: u32 = 1
const NoArgs: [0]word.Value = []

type Body = fn(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks): void

view struct Run {
    body: Body
    sys: &System
    ck: string.Checks
}

/// Runs `body` over a fresh initialized `runtime.Env`; returns true when checks were recorded and all held.
WithEnv(sys: &System, body: Body): string.HeapError!bool {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var no_input: [1]u8 = [0]
    var run := Run(body: body, sys: sys, ck: string.Checks.New())
    try string.RunOnHeap(&a, no_input[0..0], TestSecret, EnvOnHeap, mut run)
    return true
}

// ============================================================================
// Test native callbacks
// ============================================================================

const IdxShadowRealmCtor: u32 = 0
const IdxShadowRealmEvaluate: u32 = 1
const IdxShadowRealmImportValue: u32 = 2
const IdxWrappedFunctionCall: u32 = 3
const IdxPromiseCtor: u32 = 4
const IdxPromiseThen: u32 = 5
const IdxPromiseInternal: u32 = 6
const IdxProxyRevoke: u32 = 7
const IdxFnEchoAndRealm: u32 = 8
const IdxFnCallFirstWith41: u32 = 9
const IdxFnReturnPlainObj: u32 = 10
const IdxFnThrowRangeError: u32 = 11
const IdxFnThrowString: u32 = 12
const IdxFnThrowGetter: u32 = 13
const IdxFnGcSafepointEcho: u32 = 14
const IdxFnRaiseTerm: u32 = 15
const IdxFnCheckThisUndefined: u32 = 16
const IdxFnSubCtor: u32 = 17
const IdxFnExecInitThrowCtor: u32 = 18
const IdxFnImportValueMock: u32 = 19

const TestNatives: [20]runtime.NativeFn = [
    ShadowRealmConstructorNative,
    ShadowRealmEvaluateNative,
    ShadowRealmImportValueNative,
    WrappedFunctionCallNative,
    promise.PromiseConstructor,
    promise.PromiseThen,
    runtime.PromiseInternalNative,
    proxy.ProxyRevokeNative,
    FnEchoAndRealm,
    FnCallFirstWith41,
    FnReturnPlainObj,
    FnThrowRangeError,
    FnThrowString,
    FnThrowGetter,
    FnGcSafepointEcho,
    FnRaiseTerm,
    FnCheckThisUndefined,
    FnSubCtor,
    FnExecInitThrowCtor,
    FnImportValueMock,
]

/// Returns `(arg0 + 1)` if int32, else echoes `arg0`, and records the active `env.realm.Id()` on `callee._lastRealm`.
FnEchoAndRealm(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 1, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.CalleeArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 0))
    _ = SetProp(env, t.Load(&*env.vs, 0), "_lastRealm", word.BoxInt32(Cast[i32](env.realm.Id())))
    arg := t.Load(&*env.vs, 1)
    if word.IsInt32(arg) {
        return word.BoxInt32(word.UnboxInt32(arg) +% 1)
    }
    return arg
}

/// Invokes `arg0(41)` from inside the current realm and adds 100 to the int32 result.
FnCallFirstWith41(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 1, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.CalleeArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 0))
    _ = SetProp(env, t.Load(&*env.vs, 0), "_outerRealm", word.BoxInt32(Cast[i32](env.realm.Id())))
    args: [1]word.Value = [word.BoxInt32(41)]
    res := runtime.Call(env, t.Load(&*env.vs, 1), word.Undefined, args[..])
    if word.IsSentinel(res) {
        return res
    }
    if word.IsInt32(res) {
        return word.BoxInt32(word.UnboxInt32(res) +% 100)
    }
    return res
}

/// Returns a newly allocated non-callable ordinary object `{}` (refused across ShadowRealm boundary).
FnReturnPlainObj(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    return Obj(env)
}

/// Unconditionally throws a RangeError in the currently active realm.
FnThrowRangeError(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "inner realm range error")
}

/// Unconditionally throws a primitive string in the currently active realm.
FnThrowString(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    msg := object.Str(env, "string boom") else {
        return word.Exc
    }
    env.s.agent_cx.pending = msg
    return word.Exc
}

/// Getter callback that throws a RangeError in the target realm (tests CopyNameAndLength error wrapping).
FnThrowGetter(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "getter failed in target realm")
}

/// Forces a real Halo nursery collection safepoint inside target realm before adding 7 to `arg0`.
FnGcSafepointEcho(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 1, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.CalleeArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 0))
    env.s.agent_cx.collect_due = 1
    runtime.Safepoint(env)
    if runtime.TermPending(&*env) {
        return word.Term
    }
    arg := t.Load(&*env.vs, 1)
    if word.IsInt32(arg) {
        return word.BoxInt32(word.UnboxInt32(arg) +% 7)
    }
    return arg
}

/// Raises termination (`TERM`) on the agent.
FnRaiseTerm(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    runtime.RaiseTermForTest(&*env)
    return word.Term
}

/// Verifies `this === undefined` when called through `WrappedFunction.[[Call]]`.
FnCheckThisUndefined(env: mut runtime.Env, fp: u64): word.Value {
    if !word.IsUndefined(runtime.ThisArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "WrappedFunction target received non-undefined this")
    }
    return word.True
}

/// Empty constructor target.
FnSubCtor(env: mut runtime.Env, fp: u64): word.Value {
    _ = env
    _ = fp
    return word.Undefined
}

FnExecInitThrowCtor(env: mut runtime.Env, fp: u64): word.Value {
    return ShadowRealmConstructorWith(env, fp, some(ExecInitThrow), 0)
}

FnImportValueMock(env: mut runtime.Env, fp: u64): word.Value {
    loader := ImportModuleHook(ctx: 0, load: MockImportLoader)
    return ShadowRealmImportValueWith(
        env,
        fp,
        runtime.CalleeArg(&*env, fp),
        runtime.ThisArg(&*env, fp),
        runtime.Arg(&*env, fp, 0),
        runtime.Arg(&*env, fp, 1),
        some(loader),
    )
}

// ============================================================================
// Mock Ray drivers for ShadowRealm.prototype.evaluate end-to-end tests
// ============================================================================

MockFrame(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, args: []u8, consts: []u8, a: u32, res: mut u32): word.Value {
    _ = h
    _ = vs
    _ = fp
    _ = args
    _ = consts
    _ = a
    _ = res
    return word.Undefined
}

MockStepReturn42(
    frame: runtime.FrameLoop,
    h: mut roots.Heap,
    vs: mut stack.VmStack,
    ct: &trusted.CodeTable,
    ih: &trusted.InterruptHooks,
    base: u64,
    fp: u64,
    pc: u32,
    raise: word.Value,
    exit: mut runtime.EnvExit,
): word.Value {
    _ = frame
    _ = vs
    _ = ct
    _ = ih
    _ = fp
    _ = pc
    _ = raise
    _ = exit
    h.CxMut().vm_sp = base
    return word.BoxInt32(42)
}

MockStepThrowRuntime(
    frame: runtime.FrameLoop,
    h: mut roots.Heap,
    vs: mut stack.VmStack,
    ct: &trusted.CodeTable,
    ih: &trusted.InterruptHooks,
    base: u64,
    fp: u64,
    pc: u32,
    raise: word.Value,
    exit: mut runtime.EnvExit,
): word.Value {
    _ = frame
    _ = vs
    _ = ct
    _ = ih
    _ = fp
    _ = pc
    _ = raise
    _ = exit
    h.CxMut().pending = word.BoxInt32(999)
    h.CxMut().vm_sp = base
    return word.Exc
}

MockStepTerminate(
    frame: runtime.FrameLoop,
    h: mut roots.Heap,
    vs: mut stack.VmStack,
    ct: &trusted.CodeTable,
    ih: &trusted.InterruptHooks,
    base: u64,
    fp: u64,
    pc: u32,
    raise: word.Value,
    exit: mut runtime.EnvExit,
): word.Value {
    _ = frame
    _ = vs
    _ = ct
    _ = ih
    _ = fp
    _ = pc
    _ = raise
    _ = exit
    h.CxMut().vm_sp = base
    return word.Term
}

// ============================================================================
// Realm & Env setup (primary + secondary realm installer)
// ============================================================================

InstallRealmIntrinsics(
    s: mut string.StrHeap,
    ss: &shape.ShapeSpace,
    atoms: &string.AtomTable,
    types: &trusted.InstanceTypeTable,
    natives_base: u32,
    names: &runtime.Names,
    r: mut realm.Realm,
): vm.Error!void {
    r.SetShadowRealmEnabled(true)

    sub := r.Subspace()
    sr_atom := s.InternBytes(atoms, "ShadowRealm".AsBytes()) else { fail OutOfMemory }
    pr_atom := s.InternBytes(atoms, "Promise".AsBytes()) else { fail OutOfMemory }
    pi_atom := s.InternBytes(atoms, "promiseInternal".AsBytes()) else { fail OutOfMemory }
    wf_atom := s.InternBytes(atoms, "WrappedFunction".AsBytes()) else { fail OutOfMemory }

    var h := runtime.HeapOf(s)

    // ObjectProto -> FunctionProto -> ErrorProtos -> ShadowRealmProto -> PromiseProto.
    obj_sid := try ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.ProtoNull, shape.MaxInlineCap, 0, sub, 0))
    obj_rec := ss.GetShape(obj_sid)
    obj_proto_c := closure.NewObjectCell(mut h, obj_sid, &obj_rec, elements.KindPackedInt32, closure.NoSlots[..]) else {
        fail OutOfMemory
    }
    obj_proto := word.EncodeObjectUnchecked(obj_proto_c.idx)
    _ = r.SetIntrinsic(realm.IntrinsicId.ObjectProto, obj_proto)

    proto_sid := try ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 4, 0, sub, 0))
    proto_rec := ss.GetShape(proto_sid)

    fn_proto_c := closure.NewObjectCell(mut h, proto_sid, &proto_rec, elements.KindPackedInt32, closure.NoSlots[..]) else {
        fail OutOfMemory
    }
    _ = r.SetIntrinsic(realm.IntrinsicId.FunctionProto, word.EncodeObjectUnchecked(fn_proto_c.idx))

    err_proto_c := closure.NewObjectCell(mut h, proto_sid, &proto_rec, elements.KindPackedInt32, closure.NoSlots[..]) else {
        fail OutOfMemory
    }
    _ = r.SetIntrinsic(realm.IntrinsicId.ErrorProto, word.EncodeObjectUnchecked(err_proto_c.idx))

    err_sub_sid := try ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.EncodeIntrinsicProto(realm.IntrinsicId.ErrorProto), 4, 0, sub, 0))
    err_sub_rec := ss.GetShape(err_sub_sid)

    typerr_c := closure.NewObjectCell(mut h, err_sub_sid, &err_sub_rec, elements.KindPackedInt32, closure.NoSlots[..]) else {
        fail OutOfMemory
    }
    _ = r.SetIntrinsic(realm.IntrinsicId.TypeErrorProto, word.EncodeObjectUnchecked(typerr_c.idx))

    synerr_c := closure.NewObjectCell(mut h, err_sub_sid, &err_sub_rec, elements.KindPackedInt32, closure.NoSlots[..]) else {
        fail OutOfMemory
    }
    _ = r.SetIntrinsic(realm.IntrinsicId.SyntaxErrorProto, word.EncodeObjectUnchecked(synerr_c.idx))

    rngerr_c := closure.NewObjectCell(mut h, err_sub_sid, &err_sub_rec, elements.KindPackedInt32, closure.NoSlots[..]) else {
        fail OutOfMemory
    }
    _ = r.SetIntrinsic(realm.IntrinsicId.RangeErrorProto, word.EncodeObjectUnchecked(rngerr_c.idx))

    sr_proto_c := closure.NewObjectCell(mut h, proto_sid, &proto_rec, elements.KindPackedInt32, closure.NoSlots[..]) else {
        fail OutOfMemory
    }
    _ = r.SetIntrinsic(realm.IntrinsicId.ShadowRealmProto, word.EncodeObjectUnchecked(sr_proto_c.idx))

    pr_proto_c := closure.NewObjectCell(mut h, proto_sid, &proto_rec, elements.KindPackedInt32, closure.NoSlots[..]) else {
        fail OutOfMemory
    }
    _ = r.SetIntrinsic(realm.IntrinsicId.PromiseProto, word.EncodeObjectUnchecked(pr_proto_c.idx))

    sr_ctor := runtime.NewBuiltinFunctionOn(mut h, ss, sub, names, natives_base +% IdxShadowRealmCtor, sr_atom, 0, true) else {
        fail OutOfMemory
    }
    _ = r.SetIntrinsic(realm.IntrinsicId.ShadowRealm, sr_ctor)

    pr_ctor := runtime.NewBuiltinFunctionOn(mut h, ss, sub, names, natives_base +% IdxPromiseCtor, pr_atom, 1, true) else {
        fail OutOfMemory
    }
    _ = r.SetIntrinsic(realm.IntrinsicId.Promise, pr_ctor)

    pi_fn := runtime.NewBuiltinFunctionOn(mut h, ss, sub, names, natives_base +% IdxPromiseInternal, pi_atom, 0, false) else {
        fail OutOfMemory
    }
    _ = r.SetIntrinsic(realm.IntrinsicId.PromiseInternal, pi_fn)

    wf_fn := runtime.NewBuiltinFunctionOn(mut h, ss, sub, names, natives_base +% IdxWrappedFunctionCall, wf_atom, 0, false) else {
        fail OutOfMemory
    }
    _ = r.SetIntrinsic(realm.IntrinsicId.WrappedFunctionCall, wf_fn)

    _ = types
    r.SealIntrinsics()
}

TestSecondaryInstall(ctx: mut realm.RealmInstallCtx, r: mut realm.Realm): vm.Error!void {
    names := runtime.InternNames(mut *ctx.s, ctx.atoms) else { fail OutOfMemory }
    try InstallRealmIntrinsics(mut *ctx.s, ctx.ss, ctx.atoms, ctx.types, ctx.natives_base, &names, mut *r)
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
    var r1 := try realm.Realm.New(a, &ss, some(&agent), 1, 0, TestAgent, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), TestSecret)
    defer r1.Release()
    r1.SetInstallFn(some(TestSecondaryInstall))
    names := try runtime.InternNames(mut *s, henv.atoms)
    var vs := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs.Release()
    (table, cap) := try trusted.CodeTable.NewWithVerifyCap(1024, 1024)
    var ct := table
    defer ct.ReleaseWithVerifyCap(cap)
    if !runtime.StartAgentLimits(mut *s.agent_cx, henv.pk, &vs) {
        fail vm.Unsupported
    }
    fns := TestNatives
    natives := try runtime.RegisterNatives(mut ct, fns[..])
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
    var jobs := runtime.JobQueue.New(a)
    var phooks := proxy.BuildProxyHooks()
    var script_a := try a.Sub()
    defer script_a.Free()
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
        script: some(runtime.HostScript(
            code: runtime.ScriptCode(cap: &cap, store: &ss_store),
            a: &script_a,
        )),
        scratch: a,
        jobs: mut jobs,
        trusted_rem: mut trem,
        types: &types,
        after_collect: none,
        proxy: some(phooks),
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
    try InstallRealmIntrinsics(mut *env.s, env.ss, env.atoms, env.types, env.natives.Index(0), &env.names, mut *env.realm)
    // Attach primary intrinsics so SwitchActiveRealm leaves subspace 0 safely.
    runtime.AttachPrimaryRealm(mut env)
    run.body(mut env, a, run.sys, mut run.ck)
}

// ============================================================================
// Small test helpers
// ============================================================================

MakeNativeFn(env: mut runtime.Env, idx: u32, name: str, length: u8, ctor: bool): word.Value {
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else {
        return word.Undefined
    }
    return runtime.NewBuiltinFunction(env, env.natives.Index(idx), atom, u32(length), ctor) else {
        word.Undefined
    }
}

Obj(env: mut runtime.Env): word.Value {
    return runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
}

InternAtom(env: mut runtime.Env, name: str): ?u32 {
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else { return none }
    return some(atom)
}

Prop(env: mut runtime.Env, o: word.Value, name: str): word.Value {
    atom := InternAtom(env, name) else { return word.Undefined }
    return runtime.GenericGetNamed(env, o, atom)
}

SetProp(env: mut runtime.Env, o: word.Value, name: str, v: word.Value): bool {
    atom := InternAtom(env, name) else { return false }
    return !word.IsSentinel(runtime.GenericDefineNamed(env, o, atom, v))
}

TakeErrorProto(env: mut runtime.Env, w: word.Value): ?word.Value {
    if w != word.Exc {
        return none
    }
    p := env.s.agent_cx.pending
    env.s.agent_cx.pending = word.Undefined
    if !word.IsObject(p) {
        return none
    }
    return some(runtime.GetPrototypeOf(env, word.RefIndex(p)))
}

ThrewKindIn(env: mut runtime.Env, w: word.Value, target_realm_id: u32, proto_id: realm.IntrinsicId): bool {
    got_proto := TakeErrorProto(env, w) else { return false }
    want_proto := env.realm.GetIntrinsicIn(target_realm_id, proto_id) else { return false }
    return got_proto == want_proto
}

IsText(env: mut runtime.Env, w: word.Value, want: str): bool {
    if !word.IsString(w) {
        return false
    }
    flat := env.s.Flatten(word.RefIndex(w)) else { return false }
    cl := env.s.Cells()
    span := cl.SpanOf(flat) else { return false }
    bytes := cl.SpanBytes(span) else { return false }
    got := str.From(bytes) else { return false }
    return got == want
}

MakeShadowRealm(env: mut runtime.Env): word.Value {
    ctor := env.realm.GetIntrinsic(realm.IntrinsicId.ShadowRealm)
    return runtime.Construct(env, ctor, NoArgs[..], ctor)
}

EvalShadowRealm(env: mut runtime.Env, sr: word.Value, src: word.Value): word.Value {
    ev := MakeNativeFn(env, IdxShadowRealmEvaluate, "evaluate", 1, false)
    args: [1]word.Value = [src]
    return runtime.Call(env, ev, sr, args[..])
}

CheckIsWrapped(env: mut runtime.Env, wf: word.Value): bool {
    var h := runtime.HeapOf(mut *env.s)
    wf_fn_idx := env.natives.Index(IdxWrappedFunctionCall)
    return exotic.IsWrappedFunction(&h, env.ss, wf, wf_fn_idx)
}

WrappedCallerId(env: mut runtime.Env, wf: word.Value): u32 {
    var h := runtime.HeapOf(mut *env.s)
    return exotic.WrappedCallerRealmId(&h, word.RefIndex(wf))
}

WrappedTargetId(env: mut runtime.Env, wf: word.Value): u32 {
    var h := runtime.HeapOf(mut *env.s)
    return exotic.WrappedTargetRealmId(&h, word.RefIndex(wf))
}

// ============================================================================
// Tests: ShadowRealm constructor & HostInitializeShadowRealm hook
// ============================================================================

HookRejectTypeError(ctx: u64, target_realm_id: u32, r: mut realm.Realm): u32 {
    _ = ctx
    _ = target_realm_id
    _ = r
    return realm.HostShadowRealmThrowTypeError
}

HookRecordAllow(ctx: u64, target_realm_id: u32, r: mut realm.Realm): u32 {
    // Validate realm record / intrinsic presence when host callback inspects secondary realm.
    if r.Id() == target_realm_id && r.ShadowRealmEnabled() && word.IsObject(r.GetIntrinsic(realm.IntrinsicId.ObjectProto)) {
        return if ctx == 1 { realm.HostShadowRealmOk } else { realm.HostShadowRealmThrowTypeError }
    }
    return realm.HostShadowRealmThrowTypeError
}

ExecInitThrow(ctx: u64, env: mut runtime.Env, sec_id: u32): word.Value {
    _ = ctx
    _ = sec_id
    return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "exec init failed")
}

test "L8-26: ShadowRealm constructor requires new, installs secondary realm, and runs HostInitializeShadowRealm" (sys: &System) {
    ok := try WithEnv(sys, fn(env: mut runtime.Env, a: &Arena, s_arg: &System, ck: mut string.Checks) {
        _ = a
        _ = s_arg
        caller_id := env.realm.Id()
        ctor := MakeNativeFn(env, IdxShadowRealmCtor, "ShadowRealm", 0, true)

        // Step 1: calling ShadowRealm() without new throws caller TypeError.
        no_new := runtime.Call(env, ctor, word.Undefined, NoArgs[..])
        Assert(ThrewKindIn(env, no_new, caller_id, realm.IntrinsicId.TypeErrorProto))
        Assert(env.realm.Id() == caller_id)

        // Successful new ShadowRealm() with host hook allowing and inspecting secondary realm.
        env.realm.SetHostShadowRealmHook(some(HookRecordAllow), 1)
        sr := runtime.Construct(env, ctor, NoArgs[..], ctor)
        Assert(word.IsObject(sr))
        Assert(env.realm.Id() == caller_id)
        Assert(env.realm.SecondaryRealmCount() == 1)
        sec_id := RequireShadowRealmId(env, sr, caller_id) else { realm.InvalidRealmId }
        Assert(sec_id != realm.InvalidRealmId && sec_id != caller_id && env.realm.HasRealm(sec_id))
        Assert((env.realm.GetIntrinsicIn(sec_id, realm.IntrinsicId.ObjectProto) else { word.Undefined }) != env.realm.GetIntrinsic(realm.IntrinsicId.ObjectProto))

        // HostInitializeShadowRealm returning HostShadowRealmThrowTypeError throws caller TypeError & restores realm.
        env.realm.SetHostShadowRealmHook(some(HookRejectTypeError), 0)
        rej := runtime.Construct(env, ctor, NoArgs[..], ctor)
        Assert(ThrewKindIn(env, rej, caller_id, realm.IntrinsicId.TypeErrorProto))
        Assert(env.realm.Id() == caller_id)

        // Exec-level init throw maps to caller TypeError & clears pending.
        env.realm.SetHostShadowRealmHook(none, 0)
        ex_ctor := MakeNativeFn(env, IdxFnExecInitThrowCtor, "ExecInitThrowCtor", 0, true)
        ex := runtime.Construct(env, ex_ctor, NoArgs[..], ex_ctor)
        Assert(ThrewKindIn(env, ex, caller_id, realm.IntrinsicId.TypeErrorProto))
        Assert(env.realm.Id() == caller_id)
    })
    Assert(ok)
}

// ============================================================================
// Tests: WrappedFunction creation, CopyNameAndLength, [[Call]], error & TERM
// ============================================================================

test "L8-26: WrappedFunction forwards primitives & callables, preserves name/length, and wraps boundary errors" (sys: &System) {
    ok := try WithEnv(sys, fn(env: mut runtime.Env, a: &Arena, s_arg: &System, ck: mut string.Checks) {
        _ = s_arg
        caller_id := env.realm.Id()
        sr := MakeShadowRealm(env)
        Assert(word.IsObject(sr))
        sec_id := RequireShadowRealmId(env, sr, caller_id) else { realm.InvalidRealmId }

        t := runtime.ReserveTop(env, 6) else {
            Assert(false)
            return
        }
        defer runtime.Release(env, t)
        t.Store(mut *env.vs, 0, sr)

        // Primitives pass through GetWrappedValue unchanged.
        Assert(GetWrappedValue(env, caller_id, word.Undefined) == word.Undefined)
        Assert(GetWrappedValue(env, caller_id, word.Null) == word.Null)
        Assert(GetWrappedValue(env, caller_id, word.True) == word.True)
        Assert(GetWrappedValue(env, caller_id, word.BoxInt32(-17)) == word.BoxInt32(-17))
        Assert(GetWrappedValue(env, caller_id, value.FromNumber(2.5)) == value.FromNumber(2.5))
        sval := object.Str(env, "cross-realm") else { word.Undefined }
        t.Store(mut *env.vs, 1, sval)
        wstr := GetWrappedValue(env, caller_id, t.Load(&*env.vs, 1))
        Assert(IsText(env, wstr, "cross-realm"))

        // Symbol & BigInt pass through unchanged.
        var pinned := halo.PinnedSymbolAllocator.New(a, TestAgent, 2)
        defer pinned.Close()
        hasher := cell.AgentHashGen.New(env.s.state, TestAgent, TestSecret)
        desc_atom := env.s.InternBytes(env.atoms, "sym".AsBytes()) else { u32(0) }
        sym_idx := symbol.NewSymbol(mut *env.s, mut pinned, &hasher, word.EncodeStringUnchecked(desc_atom)) else { u32(0) }
        sym_val := word.EncodeSymbolUnchecked(sym_idx)
        Assert(GetWrappedValue(env, caller_id, sym_val) == sym_val)

        var bh := runtime.HeapOf(mut *env.s)
        mag: [1]u64 = [9_000_000_000]
        bi_idx := bigint.NewBigInt(mut bh, true, mag[..]) else { u32(0) }
        bi_val := word.EncodeBigIntUnchecked(bi_idx)
        Assert(GetWrappedValue(env, caller_id, bi_val) == bi_val)

        // Plain non-callable object fails GetWrappedValue with callerRealm TypeError.
        plain := Obj(env)
        Assert(ThrewKindIn(env, GetWrappedValue(env, caller_id, plain), caller_id, realm.IntrinsicId.TypeErrorProto))

        // Create target function INSIDE secondary realm with custom name & length.
        prev := SwitchEnvRealm(env, sec_id) else { caller_id }
        target_echo := MakeNativeFn(env, IdxFnEchoAndRealm, "innerEcho", 3, false)
        t.Store(mut *env.vs, 2, target_echo)
        target_call_cb := MakeNativeFn(env, IdxFnCallFirstWith41, "callBack", 1, false)
        t.Store(mut *env.vs, 3, target_call_cb)
        target_ret_obj := MakeNativeFn(env, IdxFnReturnPlainObj, "retObj", 0, false)
        t.Store(mut *env.vs, 4, target_ret_obj)
        target_throw := MakeNativeFn(env, IdxFnThrowRangeError, "throwRange", 0, false)
        t.Store(mut *env.vs, 5, target_throw)
        RestoreEnvRealm(env, prev)
        Assert(env.realm.Id() == caller_id)

        // Wrap target_echo in callerRealm: verifies IsWrappedFunction, realms, CopyNameAndLength, non-ctor.
        wf := GetWrappedValue(env, caller_id, t.Load(&*env.vs, 2))
        Assert(CheckIsWrapped(env, wf))
        Assert(WrappedCallerId(env, wf) == caller_id)
        Assert(WrappedTargetId(env, wf) == sec_id)
        Assert(IsText(env, Prop(env, wf, "name"), "innerEcho"))
        Assert(word.IsInt32(Prop(env, wf, "length")) && word.UnboxInt32(Prop(env, wf, "length")) == 3)
        Assert(ThrewKindIn(env, runtime.Construct(env, wf, NoArgs[..], wf), caller_id, realm.IntrinsicId.TypeErrorProto))

        // Call wf(10): executes in sec_id and returns 11 to caller_id.
        args10: [1]word.Value = [word.BoxInt32(10)]
        dummy_this := Obj(env)
        r10 := runtime.Call(env, wf, dummy_this, args10[..])
        Assert(word.IsInt32(r10) && word.UnboxInt32(r10) == 11)
        Assert(word.UnboxInt32(Prop(env, t.Load(&*env.vs, 2), "_lastRealm")) == Cast[i32](sec_id))
        Assert(env.realm.Id() == caller_id)

        // Verify `this` passed to target is always `undefined`.
        _ = SwitchEnvRealm(env, sec_id)
        fn_this := MakeNativeFn(env, IdxFnCheckThisUndefined, "checkThis", 0, false)
        RestoreEnvRealm(env, caller_id)
        wf_this := GetWrappedValue(env, caller_id, fn_this)
        Assert(runtime.Call(env, wf_this, Obj(env), NoArgs[..]) == word.True)

        // Non-primitive / non-callable arg throws callerRealm TypeError BEFORE entering target.
        _ = SetProp(env, t.Load(&*env.vs, 2), "_lastRealm", word.BoxInt32(-1))
        bad_arg: [1]word.Value = [Obj(env)]
        Assert(ThrewKindIn(env, runtime.Call(env, wf, word.Undefined, bad_arg[..]), caller_id, realm.IntrinsicId.TypeErrorProto))
        Assert(word.UnboxInt32(Prop(env, t.Load(&*env.vs, 2), "_lastRealm")) == -1)

        // Nested cross-realm callback: caller calls wf_cb(caller_echo) -> target calls wrapped(41) -> caller computes 42 -> target returns 142.
        caller_echo := MakeNativeFn(env, IdxFnEchoAndRealm, "callerEcho", 1, false)
        wf_cb := GetWrappedValue(env, caller_id, t.Load(&*env.vs, 3))
        cb_args: [1]word.Value = [caller_echo]
        cb_res := runtime.Call(env, wf_cb, word.Undefined, cb_args[..])
        Assert(word.IsInt32(cb_res) && word.UnboxInt32(cb_res) == 142)
        Assert(word.UnboxInt32(Prop(env, t.Load(&*env.vs, 3), "_outerRealm")) == Cast[i32](sec_id))
        Assert(word.UnboxInt32(Prop(env, caller_echo, "_lastRealm")) == Cast[i32](caller_id))
        Assert(env.realm.Id() == caller_id)

        // Target returning plain object throws callerRealm TypeError and restores realm.
        wf_ret_obj := GetWrappedValue(env, caller_id, t.Load(&*env.vs, 4))
        Assert(ThrewKindIn(env, runtime.Call(env, wf_ret_obj, word.Undefined, NoArgs[..]), caller_id, realm.IntrinsicId.TypeErrorProto))
        Assert(env.realm.Id() == caller_id)

        // Target throwing RangeError in sec_id throws fresh TypeError from caller_id (NOT RangeError).
        wf_throw := GetWrappedValue(env, caller_id, t.Load(&*env.vs, 5))
        Assert(ThrewKindIn(env, runtime.Call(env, wf_throw, word.Undefined, NoArgs[..]), caller_id, realm.IntrinsicId.TypeErrorProto))
        Assert(env.realm.Id() == caller_id)

        // Nested throw propagation: sec_id calls caller callback that throws string -> wrapped twice as TypeError, realm restored!
        caller_throw := MakeNativeFn(env, IdxFnThrowString, "callerThrow", 0, false)
        nest_args: [1]word.Value = [caller_throw]
        Assert(ThrewKindIn(env, runtime.Call(env, wf_cb, word.Undefined, nest_args[..]), caller_id, realm.IntrinsicId.TypeErrorProto))
        Assert(env.realm.Id() == caller_id)

        // Target TERM propagates word.Term cleanly and restores caller realm.
        _ = SwitchEnvRealm(env, sec_id)
        fn_term := MakeNativeFn(env, IdxFnRaiseTerm, "termFn", 0, false)
        RestoreEnvRealm(env, caller_id)
        wf_term := GetWrappedValue(env, caller_id, fn_term)
        Assert(runtime.Call(env, wf_term, word.Undefined, NoArgs[..]) == word.Term && runtime.TermPending(&*env))
        Assert(env.realm.Id() == caller_id)
    })
    Assert(ok)
}

test "L8-26: WrappedFunctionCopyNameAndLength getter errors & revoked Proxy GetFunctionRealm" (sys: &System) {
    ok := try WithEnv(sys, fn(env: mut runtime.Env, a: &Arena, s_arg: &System, ck: mut string.Checks) {
        _ = a
        _ = s_arg
        caller_id := env.realm.Id()
        sr := MakeShadowRealm(env)
        sec_id := RequireShadowRealmId(env, sr, caller_id) else { realm.InvalidRealmId }

        t := runtime.ReserveTop(env, 3) else {
            Assert(false)
            return
        }
        defer runtime.Release(env, t)
        t.Store(mut *env.vs, 0, sr)

        // Target in sec_id whose `length` getter throws: CopyNameAndLength fails and wraps as caller TypeError.
        _ = SwitchEnvRealm(env, sec_id)
        target_bad_len := MakeNativeFn(env, IdxFnEchoAndRealm, "badLen", 0, false)
        t.Store(mut *env.vs, 1, target_bad_len)
        throw_get := MakeNativeFn(env, IdxFnThrowGetter, "get", 0, false)
        RestoreEnvRealm(env, caller_id)
        lkey := prop.AtomPropertyKey(env.s.Cells(), env.names.length)
        _ = runtime.DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, 1)), lkey, &runtime.AccessorDescriptor(throw_get, word.Undefined, shape.AttrConfigurable))
        res_bad_len := GetWrappedValue(env, caller_id, t.Load(&*env.vs, 1))
        Assert(ThrewKindIn(env, res_bad_len, caller_id, realm.IntrinsicId.TypeErrorProto))
        Assert(env.realm.Id() == caller_id)

        // Revoked callable Proxy: GetFunctionRealm throws TypeError cleanly without panic.
        proxy_target := MakeNativeFn(env, IdxFnEchoAndRealm, "t", 1, false)
        proxy_handler := Obj(env)
        pair := proxy.CreateRevocableProxy(env, proxy_target, proxy_handler, env.natives.Index(IdxProxyRevoke))
        Assert(word.IsObject(pair))
        t.Store(mut *env.vs, 2, pair)
        px := Prop(env, t.Load(&*env.vs, 2), "proxy")
        rv := Prop(env, t.Load(&*env.vs, 2), "revoke")
        _ = runtime.Call(env, rv, word.Undefined, NoArgs[..])
        Assert(ThrewKindIn(env, GetWrappedValue(env, caller_id, px), caller_id, realm.IntrinsicId.TypeErrorProto))
    })
    Assert(ok)
}

// ============================================================================
// Tests: ShadowRealm.prototype.evaluate
// ============================================================================

test "L8-26: ShadowRealm.prototype.evaluate handles syntax errors, runtime throws, TERM, and validation" (sys: &System) {
    ok := try WithEnv(sys, fn(env: mut runtime.Env, a: &Arena, s_arg: &System, ck: mut string.Checks) {
        _ = a
        _ = s_arg
        caller_id := env.realm.Id()
        sr := MakeShadowRealm(env)
        t := runtime.ReserveTopWith(env, [sr][..]) else {
            Assert(false)
            return
        }
        defer runtime.Release(env, t)

        // Invalid `this` or non-string sourceText -> caller TypeError.
        bad_this := EvalShadowRealm(env, Obj(env), object.Str(env, "1") else { word.Undefined })
        Assert(ThrewKindIn(env, bad_this, caller_id, realm.IntrinsicId.TypeErrorProto))
        bad_arg := EvalShadowRealm(env, t.Load(&*env.vs, 0), word.BoxInt32(123))
        Assert(ThrewKindIn(env, bad_arg, caller_id, realm.IntrinsicId.TypeErrorProto))

        // Syntax error -> caller SyntaxError (via real Prism parse phase).
        syn := EvalShadowRealm(env, t.Load(&*env.vs, 0), object.Str(env, "let = ;") else { word.Undefined })
        Assert(ThrewKindIn(env, syn, caller_id, realm.IntrinsicId.SyntaxErrorProto))
        Assert(env.realm.Id() == caller_id)

        // Valid syntax with MockRay returning 42.
        env.ray = some(runtime.RayEntry(step: MockStepReturn42, frame: MockFrame, run_env: none))
        v42 := EvalShadowRealm(env, t.Load(&*env.vs, 0), object.Str(env, "40 + 2;") else { word.Undefined })
        Assert(word.IsInt32(v42) && word.UnboxInt32(v42) == 42)
        Assert(env.realm.Id() == caller_id)

        // Uncaught runtime error -> caller TypeError, pending cleared, realm restored.
        env.ray = some(runtime.RayEntry(step: MockStepThrowRuntime, frame: MockFrame, run_env: none))
        rthrow := EvalShadowRealm(env, t.Load(&*env.vs, 0), object.Str(env, "boom();") else { word.Undefined })
        Assert(ThrewKindIn(env, rthrow, caller_id, realm.IntrinsicId.TypeErrorProto))
        Assert(env.realm.Id() == caller_id)

        // Termination -> propagates word.Term cleanly and restores caller realm.
        env.ray = some(runtime.RayEntry(step: MockStepTerminate, frame: MockFrame, run_env: none))
        rterm := EvalShadowRealm(env, t.Load(&*env.vs, 0), object.Str(env, "loop;") else { word.Undefined })
        Assert(rterm == word.Term)
        Assert(env.realm.Id() == caller_id)
    })
    Assert(ok)
}

// ============================================================================
// Tests: ShadowRealm.prototype.importValue & GC safepoint survival
// ============================================================================

/// Mock host module loader:
/// - "mod/fn"   => { answer: 77, fn: targetFnInEvalRealm, badObj: {} }
/// - "mod/fail" => throws / fails
MockImportLoader(ctx: u64, env: mut runtime.Env, eval_realm_id: u32, spec_utf8: []u8): (namespace: word.Value, sentinel: word.Value) {
    _ = ctx
    if env.realm.Id() != eval_realm_id {
        return (namespace: word.Undefined, sentinel: runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "loader called outside evalRealm"))
    }
    spec := str.From(spec_utf8) else { "" }
    if spec != "mod/fn" {
        return (namespace: word.Undefined, sentinel: runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "module not found"))
    }
    t := runtime.ReserveTop(env, 2) else {
        return (namespace: word.Undefined, sentinel: word.Exc)
    }
    defer runtime.Release(env, t)
    ns := Obj(env)
    t.Store(mut *env.vs, 0, ns)
    _ = SetProp(env, t.Load(&*env.vs, 0), "answer", word.BoxInt32(77))
    fn_val := MakeNativeFn(env, IdxFnEchoAndRealm, "modFn", 1, false)
    t.Store(mut *env.vs, 1, fn_val)
    _ = SetProp(env, t.Load(&*env.vs, 0), "fn", t.Load(&*env.vs, 1))
    bad_obj := Obj(env)
    _ = SetProp(env, t.Load(&*env.vs, 0), "badObj", bad_obj)
    return (namespace: t.Load(&*env.vs, 0), sentinel: word.Undefined)
}

PromiseStateVal(env: mut runtime.Env, p: word.Value): (state: u32, val: word.Value) {
    st := word.RefIndex(p)
    s_raw := runtime.PromiseStateOf(env, st)
    v_raw := runtime.PromiseResultOf(env, st)
    return (state: s_raw, val: v_raw)
}

test "L8-26: ShadowRealm.prototype.importValue validation, wrapping, and unconfigured rejection" (sys: &System) {
    ok := try WithEnv(sys, fn(env: mut runtime.Env, a: &Arena, s_arg: &System, ck: mut string.Checks) {
        _ = s_arg
        caller_id := env.realm.Id()
        sr := MakeShadowRealm(env)
        sec_id := RequireShadowRealmId(env, sr, caller_id) else { realm.InvalidRealmId }
        t := runtime.ReserveTop(env, 4) else {
            Assert(false)
            return
        }
        defer runtime.Release(env, t)
        t.Store(mut *env.vs, 0, sr)

        iv := MakeNativeFn(env, IdxShadowRealmImportValue, "importValue", 2, false)
        t.Store(mut *env.vs, 1, iv)

        // Synchronous TypeError when exportName is NOT a string (no ToString coercion!).
        spec_str := object.Str(env, "mod/fn") else { word.Undefined }
        t.Store(mut *env.vs, 2, spec_str)
        bad_exp: [2]word.Value = [t.Load(&*env.vs, 2), word.BoxInt32(123)]
        Assert(ThrewKindIn(env, runtime.Call(env, t.Load(&*env.vs, 1), t.Load(&*env.vs, 0), bad_exp[..]), caller_id, realm.IntrinsicId.TypeErrorProto))

        // Synchronous error when ToString(specifier) throws (e.g. Symbol).
        var pinned := halo.PinnedSymbolAllocator.New(a, TestAgent, 1)
        defer pinned.Close()
        hasher := cell.AgentHashGen.New(env.s.state, TestAgent, TestSecret)
        desc_atom := env.s.InternBytes(env.atoms, "s".AsBytes()) else { u32(0) }
        sym := word.EncodeSymbolUnchecked(symbol.NewSymbol(mut *env.s, mut pinned, &hasher, word.EncodeStringUnchecked(desc_atom)) else { u32(0) })
        exp_ok := object.Str(env, "fn") else { word.Undefined }
        bad_spec: [2]word.Value = [sym, exp_ok]
        Assert(ThrewKindIn(env, runtime.Call(env, t.Load(&*env.vs, 1), t.Load(&*env.vs, 0), bad_spec[..]), caller_id, realm.IntrinsicId.TypeErrorProto))

        // Default ShadowRealmImportValueNative without module loader returns Promise rejected with caller TypeError.
        good_args: [2]word.Value = [t.Load(&*env.vs, 2), exp_ok]
        p_unconf := runtime.Call(env, t.Load(&*env.vs, 1), t.Load(&*env.vs, 0), good_args[..])
        Assert(word.IsObject(p_unconf))
        st_unconf := PromiseStateVal(env, p_unconf)
        Assert(st_unconf.state == 2 && word.IsObject(st_unconf.val) && runtime.GetPrototypeOf(env, word.RefIndex(st_unconf.val)) == env.realm.GetIntrinsic(realm.IntrinsicId.TypeErrorProto))

        // Configured mock loader resolving primitive export, wrapped callable export, and rejecting bad cases.
        iv_mock := MakeNativeFn(env, IdxFnImportValueMock, "importValueMock", 2, false)
        t.Store(mut *env.vs, 1, iv_mock)
        exp_ans := object.Str(env, "answer") else { word.Undefined }
        args_ans: [2]word.Value = [t.Load(&*env.vs, 2), exp_ans]
        p_ans := runtime.Call(env, t.Load(&*env.vs, 1), t.Load(&*env.vs, 0), args_ans[..])
        Assert(word.IsObject(p_ans))
        st_ans := PromiseStateVal(env, p_ans)
        Assert(st_ans.state == 1 && word.IsInt32(st_ans.val) && word.UnboxInt32(st_ans.val) == 77)

        args_fn: [2]word.Value = [t.Load(&*env.vs, 2), object.Str(env, "fn") else { word.Undefined }]
        p_fn := runtime.Call(env, t.Load(&*env.vs, 1), t.Load(&*env.vs, 0), args_fn[..])
        Assert(word.IsObject(p_fn))
        st_fn := PromiseStateVal(env, p_fn)
        Assert(st_fn.state == 1 && CheckIsWrapped(env, st_fn.val) && WrappedTargetId(env, st_fn.val) == sec_id)
        t.Store(mut *env.vs, 3, st_fn.val)
        cargs: [1]word.Value = [word.BoxInt32(20)]
        cres := runtime.Call(env, t.Load(&*env.vs, 3), word.Undefined, cargs[..])
        Assert(word.IsInt32(cres) && word.UnboxInt32(cres) == 21)

        // Non-callable object export & missing export & failed module each reject Promise with caller TypeError.
        args_bad: [2]word.Value = [t.Load(&*env.vs, 2), object.Str(env, "badObj") else { word.Undefined }]
        p_bad := runtime.Call(env, t.Load(&*env.vs, 1), t.Load(&*env.vs, 0), args_bad[..])
        Assert(word.IsObject(p_bad))
        st_bad := PromiseStateVal(env, p_bad)
        Assert(st_bad.state == 2 && runtime.GetPrototypeOf(env, word.RefIndex(st_bad.val)) == env.realm.GetIntrinsic(realm.IntrinsicId.TypeErrorProto))

        args_miss: [2]word.Value = [t.Load(&*env.vs, 2), object.Str(env, "missing") else { word.Undefined }]
        p_miss := runtime.Call(env, t.Load(&*env.vs, 1), t.Load(&*env.vs, 0), args_miss[..])
        Assert(word.IsObject(p_miss))
        st_miss := PromiseStateVal(env, p_miss)
        Assert(st_miss.state == 2 && runtime.GetPrototypeOf(env, word.RefIndex(st_miss.val)) == env.realm.GetIntrinsic(realm.IntrinsicId.TypeErrorProto))

        args_fail: [2]word.Value = [object.Str(env, "mod/fail") else { word.Undefined }, exp_ans]
        p_fail := runtime.Call(env, t.Load(&*env.vs, 1), t.Load(&*env.vs, 0), args_fail[..])
        Assert(word.IsObject(p_fail))
        st_fail := PromiseStateVal(env, p_fail)
        Assert(st_fail.state == 2 && runtime.GetPrototypeOf(env, word.RefIndex(st_fail.val)) == env.realm.GetIntrinsic(realm.IntrinsicId.TypeErrorProto))
        Assert(env.realm.Id() == caller_id)
    })
    Assert(ok)
}

test "L8-26: ShadowRealm and WrappedFunction survive Halo nursery GC during cross-realm call" (sys: &System) {
    ok := try WithEnv(sys, fn(env: mut runtime.Env, a: &Arena, s_arg: &System, ck: mut string.Checks) {
        _ = a
        _ = s_arg
        caller_id := env.realm.Id()
        sr := MakeShadowRealm(env)
        sec_id := RequireShadowRealmId(env, sr, caller_id) else { realm.InvalidRealmId }
        t := runtime.ReserveTopWith(env, [sr][..]) else {
            Assert(false)
            return
        }
        defer runtime.Release(env, t)

        _ = SwitchEnvRealm(env, sec_id)
        gc_target := MakeNativeFn(env, IdxFnGcSafepointEcho, "gcEcho", 1, false)
        RestoreEnvRealm(env, caller_id)
        wf := GetWrappedValue(env, caller_id, gc_target)
        Assert(CheckIsWrapped(env, wf))

        t_wf := runtime.ReserveTopWith(env, [wf][..]) else {
            Assert(false)
            return
        }
        defer runtime.Release(env, t_wf)

        // Trigger Safepoint while inside sec_id via WrappedFunction.[[Call]], then re-invoke after GC!
        gargs: [1]word.Value = [word.BoxInt32(35)]
        r1 := runtime.Call(env, t_wf.Load(&*env.vs, 0), word.Undefined, gargs[..])
        Assert(word.IsInt32(r1) && word.UnboxInt32(r1) == 42)
        Assert(env.realm.Id() == caller_id)

        // Reload wf from root stack after GC and call again.
        r2 := runtime.Call(env, t_wf.Load(&*env.vs, 0), word.Undefined, gargs[..])
        Assert(word.IsInt32(r2) && word.UnboxInt32(r2) == 42)
        Assert((RequireShadowRealmId(env, t.Load(&*env.vs, 0), caller_id) else { realm.InvalidRealmId }) == sec_id)
    })
    Assert(ok)
}
