// Why: Provide the shared test runtime environment and object/string/error helpers for builtin family unit tests.
// What: `EnvBody`, `WithEnv`, `NewPlain`, `NewObj`, `NativeFunction`, `CallNative`, `Atom`, `Str`, `IsStr`, `ThrewOf`, `NumOf`, `CreateArrayFromList`, and `OrdinaryObjectCreate`.
// How: Boots a single-agent `string.RunOnHeap` environment, registers the test's `Natives` slice, and installs plain intrinsic prototypes for `runtime.Call` testing.

import oct_base.hash
import oct_heap.cx
import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_object.value
import oct_platform.vm
import runtime

const TestSecret: hash.Secret = hash.Secret(k0: 0x4255_494C_5449_4E53, k1: 0x5F41_5F46_4958_5455)
const TestAgent: u32 = 1

/// A test body: the environment, the arena it lives in, and the checks it records.
export type EnvBody = fn(env: mut runtime.Env, a: &Arena, ck: mut string.Checks): void

struct Run {
    body: EnvBody
    natives: []runtime.NativeFn
    ck: string.Checks
}

/// Runs `body` over a fresh environment whose natives are `natives` (function entry `env.natives.Index(i)` calls
/// `natives[i]`). True when the body recorded checks and every one held.
export WithEnv(sys: &System, natives: []runtime.NativeFn, body: EnvBody): string.HeapError!bool {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var no_input: [1]u8 = [0]
    var run := Run(body: body, natives: natives, ck: string.Checks.New())
    try string.RunOnHeap(&a, no_input[0..0], TestSecret, EnvOnHeap, mut run)
    return run.ck.AllHeld()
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
    // The agent's old-space cycle beside its one old allocator; a small worklist, no cycle runs.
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
    natives := try runtime.RegisterNatives(mut ct, run.natives)
    var out := List[u8].New(a)
    var embed_buf := List[u8].New(a)
    var trem := halo.TrustedRemembered.New(a)
    defer trem.Close()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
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
    run.ck.That(try InstallTestIntrinsics(mut env))
    run.body(mut env, a, mut run.ck)
}

/// The intrinsics the families' tests read, made as plain objects of the current realm (the installer is above this
/// layer): %Object.prototype% with prototype null, and the rest over it.
InstallTestIntrinsics(env: mut runtime.Env): string.HeapError!bool {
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

/// A new ordinary object with prototype word `proto` (an intrinsic number or null) and no properties.
export NewPlain(env: mut runtime.Env, proto: u64): string.HeapError!u32 {
    sid := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, proto, 4, 0, env.realm.Subspace(), 0))
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    return (try closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, &closure.NoSlots)).idx
}

/// A new ordinary object whose prototype is %Object.prototype%, as a value word.
export NewObj(env: mut runtime.Env): string.HeapError!word.Value {
    return word.EncodeObjectUnchecked(try NewPlain(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto)))
}

/// A builtin function object calling native `i` of the environment's table: a constructor when `ctor`.
export NativeFunction(env: mut runtime.Env, i: u32, ctor: bool): string.HeapError!word.Value {
    t := if ctor { cell.InstanceFunction } else { cell.InstanceMethodFunction }
    sid := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(t, realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto), 0, Trunc[u8](closure.FunctionInternalWords(0)), env.realm.Subspace(), 0))
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    return word.EncodeObjectUnchecked(try closure.NewFunction(mut h, sid, &rec, env.natives.Index(i), word.Undefined, &closure.NoSlots))
}

/// Calls native `i` through `runtime.Call` with `this` and `args`, as script calls a builtin.
export CallNative(env: mut runtime.Env, i: u32, this: word.Value, args: []word.Value): word.Value {
    f := NativeFunction(env, i, false) else {
        return word.Exc
    }
    return runtime.Call(env, f, this, args)
}

/// The atom of `b`.
export Atom(env: mut runtime.Env, b: str): string.StrError!u32 {
    return try env.s.InternBytes(env.atoms, b.AsBytes())
}

/// A String of `b`.
export Str(env: mut runtime.Env, b: str): string.StrError!word.Value {
    return word.EncodeStringUnchecked(try env.s.NewFlat(b.AsBytes()))
}

/// True when `w` is a String holding exactly `b`.
export IsStr(env: mut runtime.Env, w: word.Value, b: str): bool {
    if !word.IsString(w) {
        return false
    }
    want := Str(env, b) else {
        return false
    }
    return runtime.SameValue(mut *env.s, w, want) else { false }
}

/// True when the pending exception is an object whose prototype is the current realm's intrinsic `proto`; clears it.
export ThrewOf(env: mut runtime.Env, w: word.Value, proto: realm.IntrinsicId): bool {
    e := env.s.agent_cx.pending
    env.s.agent_cx.pending = word.Undefined
    if w != word.Exc || !word.IsObject(e) {
        return false
    }
    return runtime.GetPrototypeOf(env, word.RefIndex(e)) == env.realm.GetIntrinsic(proto)
}

/// A Number word's value, NaN for any other word.
export NumOf(w: word.Value): f64 {
    if !word.IsNumber(w) {
        return 0.0 / 0.0
    }
    return value.NumberValue(w)
}

// Unrooted conveniences for test bodies, which run at the top level with no native frame (the fixture never collects there):
// the natives build their lists and objects on the rooting route instead (runtime.NewListIn, ObjectCreateIn).

/// A new Array of the current realm holding `elements` in order (CreateArrayFromList, ECMA-262 7.3.17), or a sentinel.
export CreateArrayFromList(env: mut runtime.Env, elements: []word.Value): word.Value {
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceArray, realm.EncodeIntrinsicProto(realm.IntrinsicId.ArrayProto), 0, 1, env.realm.Subspace(), 0)) else {
        return runtime.InternalIn(env)
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    a := exotic.ArrayCreate(mut h, sid, &rec, 0) else {
        return runtime.InternalIn(env)
    }
    arr := word.EncodeObjectUnchecked(a)
    for i in 0..elements.Len() {
        r := runtime.GenericDefineKeyed(env, arr, IndexWord(Trunc[u32](Cast[u64](i))), elements[i])
        if word.IsSentinel(r) {
            return r
        }
    }
    return arr
}

/// A new ordinary object whose prototype is `proto` (an object or null; OrdinaryObjectCreate, ECMA-262 10.1.12), or a
/// sentinel.
export OrdinaryObjectCreate(env: mut runtime.Env, proto: word.Value): word.Value {
    o := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(o) || proto == env.realm.GetIntrinsic(realm.IntrinsicId.ObjectProto) {
        return o
    }
    r := runtime.SetPrototypeOf(env, word.RefIndex(o), proto)
    return if word.IsSentinel(r) { r } else { o }
}
