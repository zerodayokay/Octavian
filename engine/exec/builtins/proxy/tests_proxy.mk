// Why: Proxy invariants, trap fallbacks, Reflect methods, and GC rooting across re-entrant traps require end-to-end verification.
//
// What: Test fixture and 13 tests covering Reflect.*, Proxy revocation, undefined/null trap fallbacks, all ECMA-262 proxy invariants, Symbol keys, and moving nursery GC.
//
// How: Installs ProxyHooks on an isolated runtime.Env and triggers nursery collections and RewriteRoots inside JS trap callbacks.

import builtins.object
import oct_base.hash
import oct_heap.cx
import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
import oct_heap.verify
import oct_heap.walk
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_object.symbol
import oct_platform.vm
import runtime

const TestSecret: hash.Secret = hash.Secret(k0: 0x5052_4F58_595F_3031, k1: 0x5245_464C_4543_5431)
const TestAgent: u32 = 1

type EnvBody = fn(env: mut runtime.Env, a: &Arena, ck: mut string.Checks): void

struct TestRun {
    body: EnvBody
    ck: string.Checks
}

/// Test natives table:
/// 0: ProxyConstructor, 1: ProxyRevokeNative, 2: ProxyRevocable
/// 3..15: the 13 Reflect.* methods
/// 16..31: JS-callable test functions / trap implementations
const TestNatives: [33]runtime.NativeFn = [
    ProxyConstructor,
    ProxyRevokeNative,
    ProxyRevocable,
    ReflectApply,
    ReflectConstruct,
    ReflectDefineProperty,
    ReflectDeleteProperty,
    ReflectGet,
    ReflectGetOwnPropertyDescriptor,
    ReflectGetPrototypeOf,
    ReflectHas,
    ReflectIsExtensible,
    ReflectOwnKeys,
    ReflectPreventExtensions,
    ReflectSet,
    ReflectSetPrototypeOf,
    FnAddThisAndArgs,
    FnCtorInit,
    FnGetterReceiverX,
    FnSetterReceiverVal,
    TrapGetProtoNull,
    TrapReturnFalse,
    TrapReturnTrue,
    TrapReturnUndefined,
    TrapReturnNonObj,
    TrapGetPlus42,
    TrapGetZeroNeg,
    TrapOwnKeysFixed,
    TrapOwnKeysWithNum,
    TrapOwnKeysDup,
    TrapGcSafepointGet,
    TrapGcSafepointOwnKeys,
    TrapRewriteReceiver,
]

const NProxyCtor: u32 = 0
const NProxyRevoke: u32 = 1
const NProxyRevocable: u32 = 2
const NReflectApply: u32 = 3
const NReflectConstruct: u32 = 4
const NReflectDefineProperty: u32 = 5
const NReflectDeleteProperty: u32 = 6
const NReflectGet: u32 = 7
const NReflectGetOwnPropertyDescriptor: u32 = 8
const NReflectGetPrototypeOf: u32 = 9
const NReflectHas: u32 = 10
const NReflectIsExtensible: u32 = 11
const NReflectOwnKeys: u32 = 12
const NReflectPreventExtensions: u32 = 13
const NReflectSet: u32 = 14
const NReflectSetPrototypeOf: u32 = 15
const NFnAddThisAndArgs: u32 = 16
const NFnCtorInit: u32 = 17
const NFnGetterReceiverX: u32 = 18
const NFnSetterReceiverVal: u32 = 19
const NTrapGetProtoNull: u32 = 20
const NTrapReturnFalse: u32 = 21
const NTrapReturnTrue: u32 = 22
const NTrapReturnUndefined: u32 = 23
const NTrapReturnNonObj: u32 = 24
const NTrapGetPlus42: u32 = 25
const NTrapGetZeroNeg: u32 = 26
const NTrapOwnKeysFixed: u32 = 27
const NTrapOwnKeysWithNum: u32 = 28
const NTrapOwnKeysDup: u32 = 29
const NTrapGcSafepointGet: u32 = 30
const NTrapGcSafepointOwnKeys: u32 = 31
const NTrapRewriteReceiver: u32 = 32

const NoArgs: [0]word.Value = []

WithEnv(sys: &System, body: EnvBody): string.HeapError!bool {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var no_input: [1]u8 = [0]
    var run := TestRun(body: body, ck: string.Checks.New())
    try string.RunOnHeap(&a, no_input[0..0], TestSecret, EnvOnHeap, mut run)
    return run.ck.AllHeld()
}

EnvOnHeap(input: []u8, a: &Arena, s: mut string.StrHeap, henv: &string.HeapEnv, run: mut TestRun): string.HeapError!void {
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
    run.ck.That(try InstallIntrinsics(mut env))
    run.body(mut env, a, mut run.ck)
}

InstallIntrinsics(env: mut runtime.Env): string.HeapError!bool {
    op := try NewPlain(env, realm.ProtoNull)
    if !env.realm.SetIntrinsic(realm.IntrinsicId.ObjectProto, word.EncodeObjectUnchecked(op)) {
        return false
    }
    for id in [
        realm.IntrinsicId.FunctionProto,
        realm.IntrinsicId.ArrayProto,
        realm.IntrinsicId.StringProto,
        realm.IntrinsicId.BooleanProto,
        realm.IntrinsicId.NumberProto,
        realm.IntrinsicId.SymbolProto,
        realm.IntrinsicId.ErrorProto,
    ] {
        o := try NewPlain(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto))
        if !env.realm.SetIntrinsic(id, word.EncodeObjectUnchecked(o)) {
            return false
        }
    }
    for id in [
        realm.IntrinsicId.EvalErrorProto,
        realm.IntrinsicId.RangeErrorProto,
        realm.IntrinsicId.ReferenceErrorProto,
        realm.IntrinsicId.SyntaxErrorProto,
        realm.IntrinsicId.TypeErrorProto,
        realm.IntrinsicId.UriErrorProto,
        realm.IntrinsicId.AggregateErrorProto,
    ] {
        o := try NewPlain(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.ErrorProto))
        if !env.realm.SetIntrinsic(id, word.EncodeObjectUnchecked(o)) {
            return false
        }
    }
    return true
}

NewPlain(env: mut runtime.Env, proto: u64): string.HeapError!u32 {
    sid := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, proto, 4, 0, env.realm.Subspace(), 0))
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    return (try closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, closure.NoSlots[..])).idx
}

NewObj(env: mut runtime.Env): word.Value {
    idx := NewPlain(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto)) else {
        return word.Undefined
    }
    return word.EncodeObjectUnchecked(idx)
}

NewArr(env: mut runtime.Env, items: []word.Value): word.Value {
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceArray, realm.EncodeIntrinsicProto(realm.IntrinsicId.ArrayProto), 0, 1, env.realm.Subspace(), 0)) else {
        return word.Undefined
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    a := exotic.ArrayCreate(mut h, sid, &rec, 0) else {
        return word.Undefined
    }
    arr := word.EncodeObjectUnchecked(a)
    for i in 0..items.Len() {
        _ = runtime.GenericDefineKeyed(env, arr, object.IndexWord(Trunc[u32](Cast[u64](i))), items[i])
    }
    return arr
}

NativeFnObj(env: mut runtime.Env, i: u32, ctor: bool): word.Value {
    t := if ctor { cell.InstanceFunction } else { cell.InstanceMethodFunction }
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(t, realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto), 0, Trunc[u8](closure.FunctionInternalWords(0)), env.realm.Subspace(), 0)) else {
        return word.Undefined
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    idx := closure.NewFunction(mut h, sid, &rec, env.natives.Index(i), word.Undefined, closure.NoSlots[..]) else {
        return word.Undefined
    }
    return word.EncodeObjectUnchecked(idx)
}

/// Creates a `Proxy.revocable` function object whose capture 0 carries `env.natives.Index(NProxyRevoke)`.
RevocableBuiltinObj(env: mut runtime.Env): word.Value {
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceMethodFunction, realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto), 0, Trunc[u8](closure.FunctionInternalWords(1)), env.realm.Subspace(), 0)) else {
        return word.Undefined
    }
    rec := env.ss.GetShape(sid)
    cap := [word.BoxInt32(Cast[i32](env.natives.Index(NProxyRevoke)))]
    var h := runtime.HeapOf(mut *env.s)
    idx := closure.NewFunction(mut h, sid, &rec, env.natives.Index(NProxyRevocable), word.Undefined, cap[..]) else {
        return word.Undefined
    }
    return word.EncodeObjectUnchecked(idx)
}

CallN(env: mut runtime.Env, i: u32, this: word.Value, args: []word.Value): word.Value {
    f := NativeFnObj(env, i, false)
    return runtime.Call(env, f, this, args)
}

ConstructN(env: mut runtime.Env, i: u32, args: []word.Value, new_target: word.Value): word.Value {
    f := NativeFnObj(env, i, true)
    return runtime.Construct(env, f, args, new_target)
}

Str(env: mut runtime.Env, s: str): word.Value {
    st := env.s.NewFlat(s.AsBytes()) else {
        return word.Undefined
    }
    return word.EncodeStringUnchecked(st)
}

Put(env: mut runtime.Env, o: word.Value, name: str, v: word.Value): bool {
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else {
        return false
    }
    return !word.IsSentinel(runtime.GenericDefineNamed(env, o, atom, v))
}

GetOf(env: mut runtime.Env, o: word.Value, name: str): word.Value {
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else {
        return word.Exc
    }
    return runtime.GenericGetNamed(env, o, atom)
}

IsStr(env: mut runtime.Env, w: word.Value, want_s: str): bool {
    if !word.IsString(w) {
        return false
    }
    want := Str(env, want_s)
    return runtime.SameValue(mut *env.s, w, want) else { false }
}

ThrewTypeError(env: &runtime.Env, w: word.Value): bool {
    e := env.s.agent_cx.pending
    if w != word.Exc || !word.IsObject(e) {
        return false
    }
    sid := env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(e), 16)
    return env.ss.GetShape(sid).prototype == realm.EncodeIntrinsicProto(realm.IntrinsicId.TypeErrorProto)
}

ThrewRangeError(env: &runtime.Env, w: word.Value): bool {
    e := env.s.agent_cx.pending
    if w != word.Exc || !word.IsObject(e) {
        return false
    }
    sid := env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(e), 16)
    return env.ss.GetShape(sid).prototype == realm.EncodeIntrinsicProto(realm.IntrinsicId.RangeErrorProto)
}

NewSym(env: mut runtime.Env, a: &Arena, desc: str): word.Value {
    var pinned := halo.PinnedSymbolAllocator.New(a, 1, 3)
    defer pinned.Close()
    var hasher := cell.AgentHashGen.New(env.s.state, TestAgent, TestSecret)
    s := Str(env, desc)
    idx := symbol.NewSymbol(mut *env.s, mut pinned, &hasher, s) else {
        return word.Undefined
    }
    return word.EncodeSymbolUnchecked(idx)
}

// ============================================================================
// JS-callable helper natives
// ============================================================================

/// Returns `this.base + arg0 + arg1` (or `arg0 + arg1` when `this` has no `base`).
FnAddThisAndArgs(env: mut runtime.Env, fp: u64): word.Value {
    this := runtime.ThisArg(&*env, fp)
    var base: i32 = 0
    if word.IsObject(this) {
        b := GetOf(env, this, "base")
        if word.IsInt32(b) {
            base = word.UnboxInt32(b)
        }
    }
    a0 := runtime.Arg(&*env, fp, 0)
    a1 := runtime.Arg(&*env, fp, 1)
    x := if word.IsInt32(a0) { word.UnboxInt32(a0) } else { 0 }
    y := if word.IsInt32(a1) { word.UnboxInt32(a1) } else { 0 }
    return word.BoxInt32(base + x + y)
}

/// Constructor that returns an object `{ sum: a0 + a1, nt: newTarget }`.
FnCtorInit(env: mut runtime.Env, fp: u64): word.Value {
    o := NewObj(env)
    a0 := runtime.Arg(&*env, fp, 0)
    a1 := runtime.Arg(&*env, fp, 1)
    x := if word.IsInt32(a0) { word.UnboxInt32(a0) } else { 0 }
    y := if word.IsInt32(a1) { word.UnboxInt32(a1) } else { 0 }
    _ = Put(env, o, "sum", word.BoxInt32(x + y))
    _ = Put(env, o, "nt", runtime.NewTargetArg(&*env, fp))
    return o
}

/// Getter returning `this.x` (or `999` if `this` is undefined).
FnGetterReceiverX(env: mut runtime.Env, fp: u64): word.Value {
    this := runtime.ThisArg(&*env, fp)
    if word.IsObject(this) {
        return GetOf(env, this, "x")
    }
    return word.BoxInt32(999)
}

/// Setter writing `this.written = arg0`.
FnSetterReceiverVal(env: mut runtime.Env, fp: u64): word.Value {
    this := runtime.ThisArg(&*env, fp)
    if word.IsObject(this) {
        _ = Put(env, this, "written", runtime.Arg(&*env, fp, 0))
    }
    return word.Undefined
}

TrapGetProtoNull(env: mut runtime.Env, fp: u64): word.Value {
    _ = env
    _ = fp
    return word.Null
}

TrapReturnFalse(env: mut runtime.Env, fp: u64): word.Value {
    _ = env
    _ = fp
    return word.False
}

TrapReturnTrue(env: mut runtime.Env, fp: u64): word.Value {
    _ = env
    _ = fp
    return word.True
}

TrapReturnUndefined(env: mut runtime.Env, fp: u64): word.Value {
    _ = env
    _ = fp
    return word.Undefined
}

TrapReturnNonObj(env: mut runtime.Env, fp: u64): word.Value {
    _ = env
    _ = fp
    return word.BoxInt32(123)
}

TrapGetPlus42(env: mut runtime.Env, fp: u64): word.Value {
    _ = env
    _ = fp
    return word.BoxInt32(42)
}

TrapGetZeroNeg(env: mut runtime.Env, fp: u64): word.Value {
    _ = env
    _ = fp
    return word.Box(-0.0)
}

TrapOwnKeysFixed(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    return NewArr(env, [Str(env, "a"), Str(env, "b")][..])
}

TrapOwnKeysWithNum(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    return NewArr(env, [word.BoxInt32(1)][..])
}

TrapOwnKeysDup(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    return NewArr(env, [Str(env, "a"), Str(env, "a")][..])
}

/// Trap for `get(target, key, receiver)` that triggers a real moving nursery GC mid-trap!
TrapGcSafepointGet(env: mut runtime.Env, fp: u64): word.Value {
    // Verify nursery objects move when Safepoint runs, then return `target.tag`.
    env.s.agent_cx.collect_due = 1
    runtime.Safepoint(env)
    target := runtime.Arg(&*env, fp, 0)
    return GetOf(env, target, "tag")
}

/// Trap for `ownKeys(target)` that triggers a real moving nursery GC mid-trap!
TrapGcSafepointOwnKeys(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    env.s.agent_cx.collect_due = 1
    runtime.Safepoint(env)
    return NewArr(env, [Str(env, "k1"), Str(env, "k2")][..])
}

/// Trap for `set(target, key, val, receiver)` that runs `RewriteRoots(target -> relocated_target)` mid-trap
/// so post-trap invariant check reads the relocated target and val from `Temps`!
TrapRewriteReceiver(env: mut runtime.Env, fp: u64): word.Value {
    callee := runtime.CalleeArg(&*env, fp)
    from := GetOf(env, callee, "from")
    to := GetOf(env, callee, "to")
    if !word.IsUndefined(from) {
        n := runtime.RewriteRoots(env, from, to)
        _ = Put(env, callee, "moved", word.BoxInt32(Trunc[i32](n)))
        _ = Put(env, callee, "from", word.Undefined)
    }
    return word.True
}

HeapHealthy(env: &runtime.Env, a: &Arena): bool {
    v := walk.HeapView(
        c: env.s.c,
        bt: &*env.s.bt,
        shapes: env.ss.Table(),
        types: env.types,
        open_top: env.s.nursery.OpenTop(&*env.s.agent_cx),
        open_block: env.s.nursery.OpenBlock(),
    )
    hooks := cx.NoVerifyHooks
    heap := walk.Walk(a, &v, &hooks) else {
        return false
    }
    rem := verify.CheckRemembered(a, env.s.c, &*env.s.bt, halo.Layouts(shapes: env.ss.Table(), types: env.types), &*env.s.bctx) else {
        return false
    }
    return heap.Ok() && rem.Ok()
}

// ============================================================================
// Tests: Reflect (28.1.1 .. 28.1.13)
// ============================================================================

ReflectApplyConstructBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    fn_add := NativeFnObj(env, NFnAddThisAndArgs, false)
    this_obj := NewObj(env)
    ck.That(Put(env, this_obj, "base", word.BoxInt32(100)))
    args_arr := NewArr(env, [word.BoxInt32(20), word.BoxInt32(3)][..])
    ck.That(CallN(env, NReflectApply, word.Undefined, [fn_add, this_obj, args_arr][..]) == word.BoxInt32(123))

    // Array-like object { length: 2, 0: 7, 1: 8 }.
    alike := NewObj(env)
    ck.That(Put(env, alike, "length", word.BoxInt32(2)) && Put(env, alike, "0", word.BoxInt32(7)) && Put(env, alike, "1", word.BoxInt32(8)))
    ck.That(CallN(env, NReflectApply, word.Undefined, [fn_add, word.Undefined, alike][..]) == word.BoxInt32(15))

    // Reflect.apply TypeError cases: non-callable target, non-object argumentsList.
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectApply, word.Undefined, [word.BoxInt32(1), word.Undefined, args_arr][..])))
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectApply, word.Undefined, [this_obj, word.Undefined, args_arr][..])))
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectApply, word.Undefined, [fn_add, word.Undefined, word.Undefined][..])))
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectApply, word.Undefined, [fn_add, word.Undefined, word.Null][..])))

    // Reflect.construct: default newTarget == target, explicit newTarget, and error checks.
    ctor := NativeFnObj(env, NFnCtorInit, true)
    new_t := NativeFnObj(env, NTrapReturnTrue, true)
    inst1 := CallN(env, NReflectConstruct, word.Undefined, [ctor, args_arr][..])
    ck.That(word.IsObject(inst1) && GetOf(env, inst1, "sum") == word.BoxInt32(23) && GetOf(env, inst1, "nt") == ctor)
    inst2 := CallN(env, NReflectConstruct, word.Undefined, [ctor, args_arr, new_t][..])
    ck.That(word.IsObject(inst2) && GetOf(env, inst2, "sum") == word.BoxInt32(23) && GetOf(env, inst2, "nt") == new_t)

    // Explicit 3rd arg undefined must throw TypeError (different from omitted 3rd arg!).
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectConstruct, word.Undefined, [ctor, args_arr, word.Undefined][..])))
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectConstruct, word.Undefined, [ctor, args_arr, fn_add][..])))
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectConstruct, word.Undefined, [fn_add, args_arr][..])))
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectConstruct, word.Undefined, [ctor, word.Null][..])))
}

test "Reflect.apply and Reflect.construct validate target, newTarget, and array-like arguments" (sys: &System) {
    Assert(try WithEnv(sys, ReflectApplyConstructBody))
}

ReflectGetSetHasDeleteBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    proto := NewObj(env)
    getter := NativeFnObj(env, NFnGetterReceiverX, false)
    setter := NativeFnObj(env, NFnSetterReceiverVal, false)
    acc_desc := NewObj(env)
    ck.That(Put(env, acc_desc, "get", getter) && Put(env, acc_desc, "set", setter) && Put(env, acc_desc, "configurable", word.True))
    ck.That(CallN(env, NReflectDefineProperty, word.Undefined, [proto, Str(env, "acc"), acc_desc][..]) == word.True)
    ck.That(Put(env, proto, "inherited", word.BoxInt32(55)))

    obj := NewObj(env)
    ck.That(CallN(env, NReflectSetPrototypeOf, word.Undefined, [obj, proto][..]) == word.True)
    ck.That(Put(env, obj, "x", word.BoxInt32(77)))

    recv := NewObj(env)
    ck.That(Put(env, recv, "x", word.BoxInt32(88)))

    // Reflect.get: receiver defaults to target when omitted, explicit undefined passes undefined.
    ck.That(CallN(env, NReflectGet, word.Undefined, [obj, Str(env, "acc")][..]) == word.BoxInt32(77))
    ck.That(CallN(env, NReflectGet, word.Undefined, [obj, Str(env, "acc"), recv][..]) == word.BoxInt32(88))
    ck.That(CallN(env, NReflectGet, word.Undefined, [obj, Str(env, "acc"), word.Undefined][..]) == word.BoxInt32(999))
    ck.That(CallN(env, NReflectGet, word.Undefined, [obj, Str(env, "inherited")][..]) == word.BoxInt32(55))
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectGet, word.Undefined, [word.BoxInt32(1), Str(env, "x")][..])))

    // Reflect.set: invokes setter with receiver; returns false when setting non-writable or undefined receiver.
    ck.That(CallN(env, NReflectSet, word.Undefined, [obj, Str(env, "acc"), word.BoxInt32(12), recv][..]) == word.True)
    ck.That(GetOf(env, recv, "written") == word.BoxInt32(12))
    ck.That(CallN(env, NReflectSet, word.Undefined, [obj, Str(env, "data"), word.BoxInt32(9), word.Undefined][..]) == word.False)
    ck.That(CallN(env, NReflectSet, word.Undefined, [obj, Str(env, "data"), word.BoxInt32(9)][..]) == word.True)
    ck.That(GetOf(env, obj, "data") == word.BoxInt32(9))
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectSet, word.Undefined, [word.Null, Str(env, "x"), word.BoxInt32(1)][..])))

    // Reflect.has: own and prototype chain.
    ck.That(CallN(env, NReflectHas, word.Undefined, [obj, Str(env, "x")][..]) == word.True)
    ck.That(CallN(env, NReflectHas, word.Undefined, [obj, Str(env, "inherited")][..]) == word.True)
    ck.That(CallN(env, NReflectHas, word.Undefined, [obj, Str(env, "missing")][..]) == word.False)
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectHas, word.Undefined, [word.Undefined, Str(env, "x")][..])))

    // Reflect.deleteProperty: configurable -> true, non-configurable -> false.
    ck.That(CallN(env, NReflectDeleteProperty, word.Undefined, [obj, Str(env, "data")][..]) == word.True)
    ck.That(CallN(env, NReflectHas, word.Undefined, [obj, Str(env, "data")][..]) == word.False)
    nc_desc := NewObj(env)
    ck.That(Put(env, nc_desc, "value", word.BoxInt32(1)) && Put(env, nc_desc, "configurable", word.False))
    ck.That(CallN(env, NReflectDefineProperty, word.Undefined, [obj, Str(env, "locked"), nc_desc][..]) == word.True)
    ck.That(CallN(env, NReflectDeleteProperty, word.Undefined, [obj, Str(env, "locked")][..]) == word.False)
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectDeleteProperty, word.Undefined, [word.True, Str(env, "x")][..])))
}

test "Reflect.get, Reflect.set, Reflect.has, and Reflect.deleteProperty follow ECMA-262" (sys: &System) {
    Assert(try WithEnv(sys, ReflectGetSetHasDeleteBody))
}

ReflectDescriptorsKeysProtoExtBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    obj := NewObj(env)
    d1 := NewObj(env)
    ck.That(Put(env, d1, "value", word.BoxInt32(5)) && Put(env, d1, "writable", word.True) && Put(env, d1, "enumerable", word.True) && Put(env, d1, "configurable", word.False))
    ck.That(CallN(env, NReflectDefineProperty, word.Undefined, [obj, Str(env, "p"), d1][..]) == word.True)
    got_d := CallN(env, NReflectGetOwnPropertyDescriptor, word.Undefined, [obj, Str(env, "p")][..])
    ck.That(GetOf(env, got_d, "value") == word.BoxInt32(5) && GetOf(env, got_d, "configurable") == word.False)
    ck.That(word.IsUndefined(CallN(env, NReflectGetOwnPropertyDescriptor, word.Undefined, [obj, Str(env, "none")][..])))

    // Redefining non-configurable property as configurable returns false (does not throw).
    d2 := NewObj(env)
    ck.That(Put(env, d2, "configurable", word.True))
    ck.That(CallN(env, NReflectDefineProperty, word.Undefined, [obj, Str(env, "p"), d2][..]) == word.False)

    // Invalid descriptor throws TypeError.
    bad := NewObj(env)
    ck.That(Put(env, bad, "value", word.BoxInt32(1)) && Put(env, bad, "get", NativeFnObj(env, NFnGetterReceiverX, false)))
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectDefineProperty, word.Undefined, [obj, Str(env, "q"), bad][..])))

    // Reflect.ownKeys ordering: integer indexes ascending, then string keys in insertion order.
    ck.That(Put(env, obj, "z", word.BoxInt32(1)) && Put(env, obj, "2", word.BoxInt32(2)) && Put(env, obj, "0", word.BoxInt32(3)))
    keys := CallN(env, NReflectOwnKeys, word.Undefined, [obj][..])
    ck.That(GetOf(env, keys, "length") == word.BoxInt32(4))
    ck.That(IsStr(env, runtime.GenericGetKeyed(env, keys, word.BoxInt32(0)), "0"))
    ck.That(IsStr(env, runtime.GenericGetKeyed(env, keys, word.BoxInt32(1)), "2"))
    ck.That(IsStr(env, runtime.GenericGetKeyed(env, keys, word.BoxInt32(2)), "p"))
    ck.That(IsStr(env, runtime.GenericGetKeyed(env, keys, word.BoxInt32(3)), "z"))

    // Prototypes and extensibility.
    ck.That(CallN(env, NReflectGetPrototypeOf, word.Undefined, [obj][..]) == env.realm.GetIntrinsic(realm.IntrinsicId.ObjectProto))
    ck.That(CallN(env, NReflectSetPrototypeOf, word.Undefined, [obj, word.Null][..]) == word.True)
    ck.That(word.IsNull(CallN(env, NReflectGetPrototypeOf, word.Undefined, [obj][..])))
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectSetPrototypeOf, word.Undefined, [obj, word.BoxInt32(42)][..])))
    ck.That(CallN(env, NReflectIsExtensible, word.Undefined, [obj][..]) == word.True)
    ck.That(CallN(env, NReflectPreventExtensions, word.Undefined, [obj][..]) == word.True)
    ck.That(CallN(env, NReflectIsExtensible, word.Undefined, [obj][..]) == word.False)
    // Setting a different prototype on non-extensible object returns false; setting same prototype returns true.
    ck.That(CallN(env, NReflectSetPrototypeOf, word.Undefined, [obj, NewObj(env)][..]) == word.False)
    ck.That(CallN(env, NReflectSetPrototypeOf, word.Undefined, [obj, word.Null][..]) == word.True)
    // Defining new property on non-extensible object returns false.
    ck.That(CallN(env, NReflectDefineProperty, word.Undefined, [obj, Str(env, "extra"), d2][..]) == word.False)

    // Non-object validation for remaining Reflect statics.
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectDefineProperty, word.Undefined, [word.Undefined, Str(env, "a"), d1][..])))
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectGetOwnPropertyDescriptor, word.Undefined, [word.BoxInt32(1), Str(env, "a")][..])))
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectGetPrototypeOf, word.Undefined, [word.Null][..])))
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectIsExtensible, word.Undefined, [word.False][..])))
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectOwnKeys, word.Undefined, [Str(env, "abc")][..])))
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectPreventExtensions, word.Undefined, [word.Undefined][..])))
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectSetPrototypeOf, word.Undefined, [word.BoxInt32(0), word.Null][..])))
}

test "Reflect.defineProperty, Reflect.getOwnPropertyDescriptor, Reflect.ownKeys, and proto/extensibility" (sys: &System) {
    Assert(try WithEnv(sys, ReflectDescriptorsKeysProtoExtBody))
}

// ============================================================================
// Tests: Proxy constructor, Proxy.revocable, revoked refusal, fallbacks
// ============================================================================

ProxyCtorRevocableBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    target := NewObj(env)
    handler := NewObj(env)

    // Calling Proxy without `new` throws TypeError.
    ck.That(ThrewTypeError(&*env, CallN(env, NProxyCtor, word.Undefined, [target, handler][..])))
    // Non-object target or handler throws TypeError.
    ck.That(ThrewTypeError(&*env, ConstructN(env, NProxyCtor, [word.Null, handler][..], NativeFnObj(env, NProxyCtor, true))))
    ck.That(ThrewTypeError(&*env, ConstructN(env, NProxyCtor, [target, word.Undefined][..], NativeFnObj(env, NProxyCtor, true))))

    // Proxy.revocable on callable constructor target.
    ctor_target := NativeFnObj(env, NFnCtorInit, true)
    rev_fn := RevocableBuiltinObj(env)
    ck.That(ThrewTypeError(&*env, runtime.Call(env, rev_fn, word.Undefined, [word.BoxInt32(1), handler][..])))
    ck.That(ThrewTypeError(&*env, runtime.Call(env, rev_fn, word.Undefined, [target, word.BoxInt32(1)][..])))

    pair := runtime.Call(env, rev_fn, word.Undefined, [ctor_target, handler][..])
    ck.That(word.IsObject(pair))
    p := GetOf(env, pair, "proxy")
    revoke := GetOf(env, pair, "revoke")
    ck.That(IsProxy(&*env, p) && runtime.IsCallable(env, revoke) && !runtime.IsConstructor(env, revoke))
    ck.That(runtime.IsCallable(env, p) && runtime.IsConstructor(env, p))

    // Operations work before revocation.
    ck.That(CallN(env, NReflectIsExtensible, word.Undefined, [p][..]) == word.True)
    // Revoke twice (idempotent, returns undefined, ignores `this`).
    ck.That(word.IsUndefined(runtime.Call(env, revoke, word.BoxInt32(99), NoArgs[..])))
    ck.That(word.IsUndefined(runtime.Call(env, revoke, word.Undefined, NoArgs[..])))

    // Creating a Proxy wrapping a revoked Proxy is allowed by ProxyCreate (10.5.15).
    outer := ConstructN(env, NProxyCtor, [p, handler][..], NativeFnObj(env, NProxyCtor, true))
    ck.That(IsProxy(&*env, outer))

    // Every single one of the 13 internal methods on the revoked proxy must throw TypeError.
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectGetPrototypeOf, word.Undefined, [p][..])))
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectSetPrototypeOf, word.Undefined, [p, word.Null][..])))
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectIsExtensible, word.Undefined, [p][..])))
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectPreventExtensions, word.Undefined, [p][..])))
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectGetOwnPropertyDescriptor, word.Undefined, [p, Str(env, "x")][..])))
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectDefineProperty, word.Undefined, [p, Str(env, "x"), NewObj(env)][..])))
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectHas, word.Undefined, [p, Str(env, "x")][..])))
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectGet, word.Undefined, [p, Str(env, "x")][..])))
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectSet, word.Undefined, [p, Str(env, "x"), word.BoxInt32(1)][..])))
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectDeleteProperty, word.Undefined, [p, Str(env, "x")][..])))
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectOwnKeys, word.Undefined, [p][..])))
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectApply, word.Undefined, [p, word.Undefined, NewArr(env, NoArgs[..])][..])))
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectConstruct, word.Undefined, [p, NewArr(env, NoArgs[..])][..])))

    // Forwarding through outer Proxy to revoked inner Proxy also throws TypeError.
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectGet, word.Undefined, [outer, Str(env, "x")][..])))
}

test "Proxy constructor, Proxy.revocable, and all 13 internal methods refuse revoked proxies" (sys: &System) {
    Assert(try WithEnv(sys, ProxyCtorRevocableBody))
}

ProxyFallbackBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    target := NewObj(env)
    ck.That(Put(env, target, "a", word.BoxInt32(10)))
    // Handler with null/undefined traps falls back to target.
    handler := NewObj(env)
    ck.That(Put(env, handler, "get", word.Null) && Put(env, handler, "set", word.Undefined))
    p := ProxyCreate(env, target, handler)
    ck.That(IsProxy(&*env, p))

    ck.That(CallN(env, NReflectGet, word.Undefined, [p, Str(env, "a")][..]) == word.BoxInt32(10))
    // OCT: passing `target` as receiver here because `runtime/access.mk` `SetOnReceiver` does not yet
    // dispatch `receiver.[[DefineOwnProperty]]` through `InstanceProxy` until `runtime/` wiring lands.
    ck.That(CallN(env, NReflectSet, word.Undefined, [p, Str(env, "b"), word.BoxInt32(20), target][..]) == word.True)
    ck.That(GetOf(env, target, "b") == word.BoxInt32(20))
    ck.That(CallN(env, NReflectHas, word.Undefined, [p, Str(env, "b")][..]) == word.True)
    ck.That(CallN(env, NReflectDeleteProperty, word.Undefined, [p, Str(env, "a")][..]) == word.True)
    ck.That(CallN(env, NReflectHas, word.Undefined, [p, Str(env, "a")][..]) == word.False)
    ck.That(CallN(env, NReflectGetPrototypeOf, word.Undefined, [p][..]) == env.realm.GetIntrinsic(realm.IntrinsicId.ObjectProto))
    ck.That(CallN(env, NReflectSetPrototypeOf, word.Undefined, [p, word.Null][..]) == word.True)
    ck.That(word.IsNull(CallN(env, NReflectGetPrototypeOf, word.Undefined, [p][..])))

    keys := CallN(env, NReflectOwnKeys, word.Undefined, [p][..])
    ck.That(GetOf(env, keys, "length") == word.BoxInt32(1) && IsStr(env, runtime.GenericGetKeyed(env, keys, word.BoxInt32(0)), "b"))

    d := NewObj(env)
    ck.That(Put(env, d, "value", word.BoxInt32(33)))
    ck.That(CallN(env, NReflectDefineProperty, word.Undefined, [p, Str(env, "c"), d][..]) == word.True)
    got_d := CallN(env, NReflectGetOwnPropertyDescriptor, word.Undefined, [p, Str(env, "c")][..])
    ck.That(GetOf(env, got_d, "value") == word.BoxInt32(33))

    ck.That(CallN(env, NReflectIsExtensible, word.Undefined, [p][..]) == word.True)
    ck.That(CallN(env, NReflectPreventExtensions, word.Undefined, [p][..]) == word.True)
    ck.That(CallN(env, NReflectIsExtensible, word.Undefined, [p][..]) == word.False)

    // Non-callable non-nullish trap throws TypeError.
    bad_h := NewObj(env)
    ck.That(Put(env, bad_h, "get", word.BoxInt32(7)))
    bad_p := ProxyCreate(env, target, bad_h)
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectGet, word.Undefined, [bad_p, Str(env, "b")][..])))
}

test "Proxy trap fallbacks for undefined and null traps across all object operations" (sys: &System) {
    Assert(try WithEnv(sys, ProxyFallbackBody))
}

// ============================================================================
// Tests: Proxy ECMA-262 Invariants (10.5.1 .. 10.5.13)
// ============================================================================

ProxyProtoExtInvariantsBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    target := NewObj(env)
    // getPrototypeOf returning non-object/non-null throws TypeError.
    h1 := NewObj(env)
    ck.That(Put(env, h1, "getPrototypeOf", NativeFnObj(env, NTrapReturnNonObj, false)))
    p1 := ProxyCreate(env, target, h1)
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectGetPrototypeOf, word.Undefined, [p1][..])))

    // getPrototypeOf on extensible target allows returning null even though target proto is ObjectProto.
    h2 := NewObj(env)
    ck.That(Put(env, h2, "getPrototypeOf", NativeFnObj(env, NTrapGetProtoNull, false)))
    p2 := ProxyCreate(env, target, h2)
    ck.That(word.IsNull(CallN(env, NReflectGetPrototypeOf, word.Undefined, [p2][..])))

    // Once target is non-extensible, returning different proto throws TypeError.
    ck.That(CallN(env, NReflectPreventExtensions, word.Undefined, [target][..]) == word.True)
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectGetPrototypeOf, word.Undefined, [p2][..])))

    // setPrototypeOf truthy on non-extensible target with different proto throws TypeError; same proto succeeds.
    h3 := NewObj(env)
    ck.That(Put(env, h3, "setPrototypeOf", NativeFnObj(env, NTrapReturnTrue, false)))
    p3 := ProxyCreate(env, target, h3)
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectSetPrototypeOf, word.Undefined, [p3, word.Null][..])))
    ck.That(CallN(env, NReflectSetPrototypeOf, word.Undefined, [p3, env.realm.GetIntrinsic(realm.IntrinsicId.ObjectProto)][..]) == word.True)

    // isExtensible trap disagreeing with target throws TypeError.
    h4 := NewObj(env)
    ck.That(Put(env, h4, "isExtensible", NativeFnObj(env, NTrapReturnTrue, false)))
    p4 := ProxyCreate(env, target, h4)
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectIsExtensible, word.Undefined, [p4][..])))

    // preventExtensions trap returning true while target is still extensible throws TypeError.
    ext_target := NewObj(env)
    h5 := NewObj(env)
    ck.That(Put(env, h5, "preventExtensions", NativeFnObj(env, NTrapReturnTrue, false)))
    p5 := ProxyCreate(env, ext_target, h5)
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectPreventExtensions, word.Undefined, [p5][..])))
}

test "Proxy invariants for getPrototypeOf, setPrototypeOf, isExtensible, and preventExtensions" (sys: &System) {
    Assert(try WithEnv(sys, ProxyProtoExtInvariantsBody))
}

ProxyDescDefineInvariantsBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    target := NewObj(env)
    // Define non-configurable writable data property `nw` on target, and configurable `cfg`.
    d_nw := NewObj(env)
    ck.That(Put(env, d_nw, "value", word.BoxInt32(10)) && Put(env, d_nw, "writable", word.True) && Put(env, d_nw, "configurable", word.False))
    ck.That(CallN(env, NReflectDefineProperty, word.Undefined, [target, Str(env, "nw"), d_nw][..]) == word.True)
    ck.That(Put(env, target, "cfg", word.BoxInt32(20)))

    // getOwnPropertyDescriptor: trap returning non-object non-undefined throws TypeError.
    h_bad := NewObj(env)
    ck.That(Put(env, h_bad, "getOwnPropertyDescriptor", NativeFnObj(env, NTrapReturnNonObj, false)))
    p_bad := ProxyCreate(env, target, h_bad)
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectGetOwnPropertyDescriptor, word.Undefined, [p_bad, Str(env, "nw")][..])))

    // getOwnPropertyDescriptor: trap returning undefined for non-configurable prop throws TypeError.
    h_undef := NewObj(env)
    ck.That(Put(env, h_undef, "getOwnPropertyDescriptor", NativeFnObj(env, NTrapReturnUndefined, false)))
    p_undef := ProxyCreate(env, target, h_undef)
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectGetOwnPropertyDescriptor, word.Undefined, [p_undef, Str(env, "nw")][..])))
    // Configurable prop on extensible target can be reported as undefined.
    ck.That(word.IsUndefined(CallN(env, NReflectGetOwnPropertyDescriptor, word.Undefined, [p_undef, Str(env, "cfg")][..])))

    // defineProperty: cannot report true for defining non-configurable prop not on target.
    h_true := NewObj(env)
    ck.That(Put(env, h_true, "defineProperty", NativeFnObj(env, NTrapReturnTrue, false)))
    p_true := ProxyCreate(env, target, h_true)
    d_new_nc := NewObj(env)
    ck.That(Put(env, d_new_nc, "value", word.BoxInt32(1)) && Put(env, d_new_nc, "configurable", word.False))
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectDefineProperty, word.Undefined, [p_true, Str(env, "missing"), d_new_nc][..])))

    // defineProperty: cannot change configurable target prop to non-configurable without target change.
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectDefineProperty, word.Undefined, [p_true, Str(env, "cfg"), d_new_nc][..])))

    // defineProperty 16.c: cannot report non-configurable writable prop as non-writable!
    d_ro := NewObj(env)
    ck.That(Put(env, d_ro, "writable", word.False))
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectDefineProperty, word.Undefined, [p_true, Str(env, "nw"), d_ro][..])))

    // Non-extensible target: cannot report undefined for configurable prop, nor define new prop.
    ck.That(CallN(env, NReflectPreventExtensions, word.Undefined, [target][..]) == word.True)
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectGetOwnPropertyDescriptor, word.Undefined, [p_undef, Str(env, "cfg")][..])))
    d_cfg := NewObj(env)
    ck.That(Put(env, d_cfg, "value", word.BoxInt32(1)) && Put(env, d_cfg, "configurable", word.True))
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectDefineProperty, word.Undefined, [p_true, Str(env, "missing"), d_cfg][..])))
}

test "Proxy invariants for getOwnPropertyDescriptor and defineProperty" (sys: &System) {
    Assert(try WithEnv(sys, ProxyDescDefineInvariantsBody))
}

ProxyHasGetSetDeleteInvariantsBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    target := NewObj(env)
    // Non-configurable, non-writable data property `ro` = +0.
    d_ro := NewObj(env)
    ck.That(Put(env, d_ro, "value", word.BoxInt32(0)) && Put(env, d_ro, "writable", word.False) && Put(env, d_ro, "configurable", word.False))
    ck.That(CallN(env, NReflectDefineProperty, word.Undefined, [target, Str(env, "ro"), d_ro][..]) == word.True)

    // Non-configurable accessor with undefined getter and undefined setter.
    d_acc := NewObj(env)
    ck.That(Put(env, d_acc, "get", word.Undefined) && Put(env, d_acc, "set", word.Undefined) && Put(env, d_acc, "configurable", word.False))
    ck.That(CallN(env, NReflectDefineProperty, word.Undefined, [target, Str(env, "acc"), d_acc][..]) == word.True)

    // has: falsy on non-configurable property throws TypeError.
    h := NewObj(env)
    ck.That(Put(env, h, "has", NativeFnObj(env, NTrapReturnFalse, false)))
    ck.That(Put(env, h, "deleteProperty", NativeFnObj(env, NTrapReturnTrue, false)))
    ck.That(Put(env, h, "get", NativeFnObj(env, NTrapGetPlus42, false)))
    ck.That(Put(env, h, "set", NativeFnObj(env, NTrapReturnTrue, false)))
    p := ProxyCreate(env, target, h)

    ck.That(ThrewTypeError(&*env, CallN(env, NReflectHas, word.Undefined, [p, Str(env, "ro")][..])))
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectDeleteProperty, word.Undefined, [p, Str(env, "ro")][..])))

    // get: non-configurable non-writable data prop returning wrong value throws TypeError.
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectGet, word.Undefined, [p, Str(env, "ro")][..])))
    // get: non-configurable accessor with undefined getter returning non-undefined throws TypeError.
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectGet, word.Undefined, [p, Str(env, "acc")][..])))

    // SameValue(-0, +0) is false: returning -0 for +0 non-configurable non-writable prop throws TypeError.
    h_neg0 := NewObj(env)
    ck.That(Put(env, h_neg0, "get", NativeFnObj(env, NTrapGetZeroNeg, false)))
    p_neg0 := ProxyCreate(env, target, h_neg0)
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectGet, word.Undefined, [p_neg0, Str(env, "ro")][..])))

    // set: non-configurable non-writable data prop with different value throws TypeError; same value (+0) succeeds.
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectSet, word.Undefined, [p, Str(env, "ro"), word.BoxInt32(9)][..])))
    ck.That(CallN(env, NReflectSet, word.Undefined, [p, Str(env, "ro"), word.BoxInt32(0)][..]) == word.True)
    // set: non-configurable accessor with undefined setter throws TypeError.
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectSet, word.Undefined, [p, Str(env, "acc"), word.BoxInt32(1)][..])))

    // Non-extensible target: configurable property cannot be hidden by `has` or deleted by `deleteProperty`.
    ck.That(Put(env, target, "cfg", word.BoxInt32(1)))
    ck.That(CallN(env, NReflectPreventExtensions, word.Undefined, [target][..]) == word.True)
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectHas, word.Undefined, [p, Str(env, "cfg")][..])))
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectDeleteProperty, word.Undefined, [p, Str(env, "cfg")][..])))
}

test "Proxy invariants for has, get, set, and deleteProperty" (sys: &System) {
    Assert(try WithEnv(sys, ProxyHasGetSetDeleteInvariantsBody))
}

ProxyOwnKeysInvariantsBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    // Non-string/symbol element throws TypeError.
    target := NewObj(env)
    ck.That(Put(env, target, "a", word.BoxInt32(1)))
    h_num := NewObj(env)
    ck.That(Put(env, h_num, "ownKeys", NativeFnObj(env, NTrapOwnKeysWithNum, false)))
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectOwnKeys, word.Undefined, [ProxyCreate(env, target, h_num)][..])))

    // Duplicate keys throw TypeError.
    h_dup := NewObj(env)
    ck.That(Put(env, h_dup, "ownKeys", NativeFnObj(env, NTrapOwnKeysDup, false)))
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectOwnKeys, word.Undefined, [ProxyCreate(env, target, h_dup)][..])))

    // Valid extensible target with non-configurable `a` and configurable `c`: trap returns ["a", "b"] (extra key allowed on extensible target).
    d_nc := NewObj(env)
    ck.That(Put(env, d_nc, "value", word.BoxInt32(1)) && Put(env, d_nc, "configurable", word.False))
    t2 := NewObj(env)
    ck.That(CallN(env, NReflectDefineProperty, word.Undefined, [t2, Str(env, "a"), d_nc][..]) == word.True)
    h_fixed := NewObj(env)
    ck.That(Put(env, h_fixed, "ownKeys", NativeFnObj(env, NTrapOwnKeysFixed, false)))
    p2 := ProxyCreate(env, t2, h_fixed)
    res := CallN(env, NReflectOwnKeys, word.Undefined, [p2][..])
    ck.That(GetOf(env, res, "length") == word.BoxInt32(2))

    // If `t2` becomes non-extensible and has extra/missing keys relative to ["a", "b"], it throws TypeError!
    ck.That(CallN(env, NReflectPreventExtensions, word.Undefined, [t2][..]) == word.True)
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectOwnKeys, word.Undefined, [p2][..])))

    // Omitting a non-configurable property `c` throws TypeError even when extensible.
    t3 := NewObj(env)
    ck.That(CallN(env, NReflectDefineProperty, word.Undefined, [t3, Str(env, "c"), d_nc][..]) == word.True)
    p3 := ProxyCreate(env, t3, h_fixed)
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectOwnKeys, word.Undefined, [p3][..])))
}

test "Proxy invariants for ownKeys: element types, duplicates, non-configurable, and non-extensible" (sys: &System) {
    Assert(try WithEnv(sys, ProxyOwnKeysInvariantsBody))
}

ProxyCallConstructNestedBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    fn_target := NativeFnObj(env, NFnAddThisAndArgs, false)
    ctor_target := NativeFnObj(env, NFnCtorInit, true)

    // Non-constructor Proxy over function target: Reflect.apply works, Reflect.construct throws TypeError.
    h_fn := NewObj(env)
    p_fn := ProxyCreate(env, fn_target, h_fn)
    ck.That(CallN(env, NReflectApply, word.Undefined, [p_fn, word.Undefined, NewArr(env, [word.BoxInt32(4), word.BoxInt32(5)][..])][..]) == word.BoxInt32(9))
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectConstruct, word.Undefined, [p_fn, NewArr(env, NoArgs[..])][..])))

    // Construct trap returning non-object throws TypeError.
    h_bad_ctor := NewObj(env)
    ck.That(Put(env, h_bad_ctor, "construct", NativeFnObj(env, NTrapReturnNonObj, false)))
    p_bad_ctor := ProxyCreate(env, ctor_target, h_bad_ctor)
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectConstruct, word.Undefined, [p_bad_ctor, NewArr(env, NoArgs[..])][..])))

    // Proxy-as-handler: outer proxy's handler is itself a proxy with a `get` trap supplying TrapGetPlus42!
    meta_h := NewObj(env)
    ck.That(Put(env, meta_h, "get", NativeFnObj(env, NTrapGetPlus42, false)))
    // wait: NTrapGetPlus42 returns 42 (not callable), so for handler proxy use a fallback to target handler!
    inner_handler := NewObj(env)
    ck.That(Put(env, inner_handler, "get", NativeFnObj(env, NTrapGetPlus42, false)))
    proxy_handler := ProxyCreate(env, inner_handler, NewObj(env))
    p_meta := ProxyCreate(env, NewObj(env), proxy_handler)
    ck.That(CallN(env, NReflectGet, word.Undefined, [p_meta, Str(env, "anything")][..]) == word.BoxInt32(42))

    // Deep nested trap-less Proxy chain (20 levels) forwards in a loop cleanly.
    var cur := NewObj(env)
    ck.That(Put(env, cur, "deep", word.BoxInt32(777)))
    for _ in 0..20 {
        cur = ProxyCreate(env, cur, NewObj(env))
    }
    ck.That(CallN(env, NReflectGet, word.Undefined, [cur, Str(env, "deep")][..]) == word.BoxInt32(777))
}

test "Proxy call/construct traps, Proxy-as-handler, and nested Proxy chains" (sys: &System) {
    Assert(try WithEnv(sys, ProxyCallConstructNestedBody))
}

// ============================================================================
// Tests: Real Moving Nursery GC Mid-Trap (Safepoint + Walk + CheckRemembered)
// ============================================================================

ProxyMovingGcMidTrapBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    // Attach moving nursery so all allocations go to nursery and Safepoint evacuates them!
    ck.That(!env.s.nursery.Attached())
    env.s.nursery.Attach(env.s.c, mut *env.s.agent_cx)

    target := NewObj(env)
    ck.That(Put(env, target, "tag", word.BoxInt32(909)))
    handler := NewObj(env)
    ck.That(Put(env, handler, "get", NativeFnObj(env, NTrapGcSafepointGet, false)))
    ck.That(Put(env, handler, "ownKeys", NativeFnObj(env, NTrapGcSafepointOwnKeys, false)))

    p := ProxyCreate(env, target, handler)
    ck.That(halo.NamesNursery(&*env.s.bt, p) && halo.NamesNursery(&*env.s.bt, target) && halo.NamesNursery(&*env.s.bt, handler))
    // Root `p` in a scope frame (`ReserveTop`) across the outer Mk test calls so `p` is relocated by moving nursery GC.
    t_root := runtime.ReserveTop(env, 2) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t_root)
    t_root.Store(mut *env.vs, 0, p)

    before_gc := env.s.nursery.CollectionCount()
    got := CallN(env, NReflectGet, word.Undefined, [t_root.Load(&*env.vs, 0), Str(env, "tag")][..])
    ck.That(env.s.nursery.CollectionCount() == before_gc + 1)
    ck.That(got == word.BoxInt32(909))
    ck.That(HeapHealthy(&*env, a))

    // Also run Reflect.ownKeys with moving nursery GC inside the `ownKeys` trap!
    keys := CallN(env, NReflectOwnKeys, word.Undefined, [t_root.Load(&*env.vs, 0)][..])
    ck.That(env.s.nursery.CollectionCount() == before_gc + 2)
    ck.That(GetOf(env, keys, "length") == word.BoxInt32(2))
    ck.That(IsStr(env, runtime.GenericGetKeyed(env, keys, word.BoxInt32(0)), "k1"))
    ck.That(IsStr(env, runtime.GenericGetKeyed(env, keys, word.BoxInt32(1)), "k2"))
    ck.That(HeapHealthy(&*env, a))
}

test "Proxy and Reflect survive moving nursery GC mid-trap (Safepoint, Walk, CheckRemembered)" (sys: &System) {
    Assert(try WithEnv(sys, ProxyMovingGcMidTrapBody))
}

ProxyRewriteRootsMidTrapBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    // Test RewriteRoots mid-trap on `Reflect.set`: target moves from `old_t` (configurable)
    // to `new_t` (non-configurable, non-writable `x = 1`), so post-trap invariant check sees `new_t` and throws!
    old_t := NewObj(env)
    new_t := NewObj(env)
    d_nc := NewObj(env)
    ck.That(Put(env, d_nc, "value", word.BoxInt32(1)) && Put(env, d_nc, "writable", word.False) && Put(env, d_nc, "configurable", word.False))
    ck.That(CallN(env, NReflectDefineProperty, word.Undefined, [new_t, Str(env, "x"), d_nc][..]) == word.True)
    mover := NativeFnObj(env, NTrapRewriteReceiver, false)
    ck.That(Put(env, mover, "from", old_t) && Put(env, mover, "to", new_t))
    h_rw := NewObj(env)
    ck.That(Put(env, h_rw, "set", mover))
    p_rw := ProxyCreate(env, old_t, h_rw)
    t_root := runtime.ReserveTop(env, 1) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t_root)
    t_root.Store(mut *env.vs, 0, mover)
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectSet, word.Undefined, [p_rw, Str(env, "x"), word.BoxInt32(99)][..])))
    moved := GetOf(env, t_root.Load(&*env.vs, 0), "moved")
    ck.That(word.IsInt32(moved) && word.UnboxInt32(moved) > 0)
}

test "Proxy and Reflect survive RewriteRoots mid-trap" (sys: &System) {
    Assert(try WithEnv(sys, ProxyRewriteRootsMidTrapBody))
}

ProxySymbolKeysBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    sym1 := NewSym(env, a, "s1")
    sym2 := NewSym(env, a, "s2")
    ck.That(word.IsSymbol(sym1) && word.IsSymbol(sym2))

    obj := NewObj(env)
    d := NewObj(env)
    ck.That(Put(env, d, "value", word.BoxInt32(55)) && Put(env, d, "configurable", word.False))
    ck.That(CallN(env, NReflectDefineProperty, word.Undefined, [obj, sym1, d][..]) == word.True)
    ck.That(CallN(env, NReflectGet, word.Undefined, [obj, sym1][..]) == word.BoxInt32(55))
    ck.That(CallN(env, NReflectHas, word.Undefined, [obj, sym1][..]) == word.True)

    // Reflect.ownKeys includes symbol keys after string keys.
    ck.That(Put(env, obj, "a", word.BoxInt32(1)))
    keys := CallN(env, NReflectOwnKeys, word.Undefined, [obj][..])
    ck.That(GetOf(env, keys, "length") == word.BoxInt32(2))
    ck.That(IsStr(env, runtime.GenericGetKeyed(env, keys, word.BoxInt32(0)), "a"))
    ck.That(runtime.GenericGetKeyed(env, keys, word.BoxInt32(1)) == sym1)

    // Proxy wrapping Symbol-keyed target forwards and enforces non-configurable invariant on Symbol key!
    p := ProxyCreate(env, obj, NewObj(env))
    ck.That(CallN(env, NReflectGet, word.Undefined, [p, sym1][..]) == word.BoxInt32(55))
    ck.That(CallN(env, NReflectDeleteProperty, word.Undefined, [p, sym1][..]) == word.False)

    h_bad := NewObj(env)
    ck.That(Put(env, h_bad, "has", NativeFnObj(env, NTrapReturnFalse, false)))
    p_bad := ProxyCreate(env, obj, h_bad)
    ck.That(ThrewTypeError(&*env, CallN(env, NReflectHas, word.Undefined, [p_bad, sym1][..])))
}

test "Proxy and Reflect handle Symbol property keys and Symbol invariants" (sys: &System) {
    Assert(try WithEnv(sys, ProxySymbolKeysBody))
}
