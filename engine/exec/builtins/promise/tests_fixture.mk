// Why: Promise unit tests need a self-contained single-agent runtime.Env with registered native functions and a job queue.
//
// What: WithEnv, NativeObject, CallNative, and Threw.
//
// How: Bootstraps a heap, shape space, realm, VM stack, and code table through string.RunOnHeap so each test invokes natives over real args-only frames.

import oct_base.hash
import oct_heap.cx
import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_platform.vm
import runtime

const TestSecret: hash.Secret = hash.Secret(k0: 0x5052_4F4D_4953_4531, k1: 0x4649_5854_5552_4531)
const TestAgent: u32 = 1

/// A test body: the environment and the checks it records.
type EnvBody = fn(env: mut runtime.Env, ck: mut string.Checks): void

struct EnvRun {
    body: EnvBody
    ck: string.Checks
}

/// Runs `body` over a fresh environment; true when the body recorded checks and every one held.
WithEnv(sys: &System, body: EnvBody): string.HeapError!bool {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var no_input: [1]u8 = [0]
    var run := EnvRun(body: body, ck: string.Checks.New())
    try string.RunOnHeap(&a, no_input[0..0], TestSecret, EnvOnHeap, mut run)
    return run.ck.AllHeld()
}

EnvOnHeap(input: []u8, a: &Arena, s: mut string.StrHeap, henv: &string.HeapEnv, run: mut EnvRun): string.HeapError!void {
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
    natives := try runtime.RegisterNatives(mut ct, &fns)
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
    run.body(mut env, mut run.ck)
}

/// A builtin function object (no constructor) for TestNatives[i]: a method-function cell with no captures, whose
/// function index names the native's entry.
NativeObject(env: mut runtime.Env, i: u32): ?word.Value {
    key := shape.MakeRootShapeKey(cell.InstanceMethodFunction, realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto), 4, Trunc[u8](closure.FunctionInternalWords(0)), env.realm.Subspace(), 0)
    sid := env.ss.GetOrCreateRootShape(none, key) else {
        return none
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    f := closure.NewFunction(mut h, sid, &rec, env.natives.Index(i), word.Undefined, &closure.NoSlots) else {
        return none
    }
    return word.EncodeObject(f)
}

/// Calls TestNatives[i] with `this` and `args` through runtime.Call; EXC when the object cannot be made.
CallNative(env: mut runtime.Env, i: u32, this: word.Value, args: []word.Value): word.Value {
    f := NativeObject(env, i) else {
        return word.Exc
    }
    return runtime.Call(env, f, this, args)
}

/// True when a call threw: EXC with an Error object pending.
Threw(env: &runtime.Env, w: word.Value): bool {
    return w == word.Exc && word.IsObject(env.s.agent_cx.pending)
}
