// Why: octavian.test.* natives and checking host helpers must work both from Mk callers and live JS scripts.
// What: tests for OctTestSentinel, DefaultCheckOptions, VerifyInsideClean, and JS execution of octavian.test.{gc,verifyHeap,shapeOf,elementsKind,tierOf,stress}.
// How: runs standalone env harnesses and live Cluster.Enter checks to verify JS round-trips and error reporting.

import octavian
import oct_base.hash
import oct_exec.ray
import oct_exec.ray_gen
import oct_exec.runtime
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
import oct_platform.vm
import std.atomic
import stress

const OctTestSecret: hash.Secret = hash.Secret(k0: 0x4C55_5854_4553_5431, k1: 0x4C33_3534_484F_5354)
const OctTestAgent: u32 = 1

type OctTestBody = fn(env: mut runtime.Env, sc: &runtime.ScriptCode, a: &Arena, ck: mut string.Checks): void

struct OctTestRun {
    body: OctTestBody
    ck: string.Checks
}

WithOctTestEnv(sys: &System, body: OctTestBody): string.HeapError!bool {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var no_input: [1]u8 = [0]
    var run := OctTestRun(body: body, ck: string.Checks.New())
    try string.RunOnHeap(&a, no_input[0..0], OctTestSecret, OctTestEnvOnHeap, mut run)
    return run.ck.AllHeld()
}

OctTestEnvOnHeap(input: []u8, a: &Arena, s: mut string.StrHeap, henv: &string.HeapEnv, run: mut OctTestRun): string.HeapError!void {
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
    s.agent_cx.agent_id = OctTestAgent
    var agent := try shape.AgentShapes.New(&talloc, s.state, OctTestAgent)
    defer agent.Release()
    var cyc := try halo.OldCycle.New(a, henv.pool, OctTestAgent, s.old.SweepEpoch(), 1024)
    defer cyc.Release()
    var r1 := try realm.Realm.New(a, &ss, none, 1, 0, OctTestAgent, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), OctTestSecret)
    defer r1.Release()
    names := try runtime.InternNames(mut *s, henv.atoms)
    var vs := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs.Release()
    (table, cap) := try trusted.CodeTable.NewWithVerifyCap(1024, 1024)
    var ct := table
    defer ct.ReleaseWithVerifyCap(cap)
    if !runtime.StartAgentLimits(mut *s.agent_cx, henv.pk, &vs) {
        fail vm.Unsupported
    }
    oct_fns := OctTestNatives
    natives := try runtime.RegisterNatives(mut ct, &oct_fns)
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
        ray: some(runtime.RayEntry(step: ray.Step, frame: ray_gen.RunFrame, run_env: some(ray.RunInEnv))),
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
    proto_sid := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.ProtoNull, 4, 0, env.realm.Subspace(), 0))
    proto_rec := env.ss.GetShape(proto_sid)
    var h := runtime.HeapOf(mut *env.s)
    proto_obj := try closure.NewObjectCell(mut h, proto_sid, &proto_rec, elements.KindPackedInt32, &closure.NoSlots)
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.ObjectProto, word.EncodeObjectUnchecked(proto_obj.idx))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.FunctionProto, word.EncodeObjectUnchecked(proto_obj.idx))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.ErrorProto, word.EncodeObjectUnchecked(proto_obj.idx))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.TypeErrorProto, word.EncodeObjectUnchecked(proto_obj.idx))
    sc := runtime.ScriptCode(cap: &cap, store: &ss_store)
    run.body(mut env, &sc, a, mut run.ck)
}

struct InsideProbe {
    passed: atomic.Atomic[u32]
}

InsideCheckBody(w: mut octavian.Inside, p: mut &InsideProbe) {
    res := w.Eval("octtest.js", "1 + 2;") else {
        return
    }
    if res == word.BoxInt32(3) && VerifyInsideClean(&*w) {
        // relaxed; read after octavian.Run joins
        p.passed.Store(1, atomic.Relaxed)
    }
}

view struct InsideCase {
    probe: &InsideProbe
    a: &Arena
}

InsideEngineBody(e: mut octavian.Engine, sc: &Scope, c: &InsideCase into sc) {
    _ = sc
    var cl := e.NewCluster(c.a, octavian.ClusterOptions.Default()) else {
        return
    }
    var p := c.probe
    _ = cl.Enter(&*e, c.a, some(11), mut p, InsideCheckBody) else {
        cl.Close(e)
        return
    }
    cl.Close(e)
}

test "octtest layer witness, sentinel, DefaultCheckOptions, and octavian.Inside integration" (sys: &System) {
    Assert(Layer() > 0)
    Assert(OctTestSentinel == "OCT_CHECKING_OCTTEST_L3_54")
    opts := DefaultCheckOptions(stress.StressRopes, 8)
    Assert(opts.checks.slot == stress.CoarseChecksSlot)
    Assert((opts.checks.stress & stress.StressVerifyHeap) != 0)
    Assert((opts.checks.stress & stress.StressRopes) != 0)
    Assert(opts.nursery_blocks == 8)

    Assert(ParseGcKind("nursery").Must() == GcKind.Nursery)
    Assert(ParseGcKind("full").Must() == GcKind.Full)
    Assert(ParseGcKind("evacuate").Must() == GcKind.Evacuate)
    Assert(ParseGcKind("bogus").IsNone())

    Assert(ElementsKindName(elements.KindPackedInt32) == "PackedInt32")
    Assert(ElementsKindName(elements.KindDictionary) == "Dictionary")
    Assert(TierName(trusted.CodeKindRay) == "ray")
    Assert(TierName(trusted.CodeKindFnGlint) == "glint")

    probe := InsideProbe(passed: atomic.Atomic[u32].New(0))
    c := InsideCase(probe: &probe, a: sys.arena)
    octavian.Run[&InsideCase](sys.arena, sys.io, opts, &c, InsideEngineBody).Must()
    // relaxed; octavian.Run joined InsideEngineBody
    Assert(probe.passed.Load(atomic.Relaxed) == 1)
}

JsStrEq(env: mut runtime.Env, a: &Arena, v: word.Value, want: str): bool {
    if !word.IsString(v) {
        return false
    }
    flat := env.s.Flatten(word.RefIndex(v)) else {
        return false
    }
    cl := env.s.Cells()
    span := cl.SpanOf(flat) else {
        return false
    }
    buf := a.Slice[u8](Cast[int](span.len)) else {
        return false
    }
    cl.ReadBytes(span.idx, span.size, span.off, mut buf[..])
    got := str.From(buf[..]) else {
        return false
    }
    return got == want
}

test "octtest native functions install as octavian.test.* and run from JavaScript (L3-54)" (sys: &System) {
    ok := WithOctTestEnv(sys, fn(env: mut runtime.Env, sc: &runtime.ScriptCode, a: &Arena, ck: mut string.Checks) {
        InstallOctTestWith(env, env.natives, 0) else {
            ck.That(false)
            return
        }

        // shapeOf({}) returns a non-empty numeric string.
        sh := runtime.ScriptEvaluation(env, sc, a, "t1.js", "octavian.test.shapeOf({});") else {
            ck.That(false)
            return
        }
        ck.That(word.IsString(sh))

        // elementsKind({}) returns "PackedInt32" (default object kind).
        ek := runtime.ScriptEvaluation(env, sc, a, "t2.js", "octavian.test.elementsKind({});") else {
            ck.That(false)
            return
        }
        ck.That(JsStrEq(env, a, ek, "PackedInt32"))

        // tierOf(octavian.test.gc) returns "native"; tierOf(function{}) returns "ray".
        tn := runtime.ScriptEvaluation(env, sc, a, "t3.js", "octavian.test.tierOf(octavian.test.gc);") else {
            ck.That(false)
            return
        }
        ck.That(JsStrEq(env, a, tn, "native"))
        tr := runtime.ScriptEvaluation(env, sc, a, "t4.js", "function f() {} octavian.test.tierOf(f);") else {
            ck.That(false)
            return
        }
        ck.That(JsStrEq(env, a, tr, "ray"))

        // gc("nursery"), gc("full"), gc("evacuate"), and verifyHeap succeed cleanly.
        _ = runtime.ScriptEvaluation(env, sc, a, "t5.js", "octavian.test.gc('nursery'); octavian.test.gc('full'); octavian.test.gc('evacuate'); octavian.test.verifyHeap();") else {
            ck.That(false)
            return
        }

        // stress("ropes", true) sets StressRopes and returns true; false clears it.
        s_on := runtime.ScriptEvaluation(env, sc, a, "t6.js", "octavian.test.stress('ropes', true);") else {
            ck.That(false)
            return
        }
        ck.That(s_on == word.True && (env.s.agent_cx.stress & stress.StressRopes) != 0)
        s_off := runtime.ScriptEvaluation(env, sc, a, "t7.js", "octavian.test.stress('ropes', false);") else {
            ck.That(false)
            return
        }
        ck.That(s_off == word.False && (env.s.agent_cx.stress & stress.StressRopes) == 0)

        // Bad argument types throw TypeError cleanly without panicking (G1).
        for bad_src in [
            "octavian.test.shapeOf(42);",
            "octavian.test.elementsKind('x');",
            "octavian.test.tierOf({});",
            "octavian.test.gc('bogus');",
            "octavian.test.stress('no-such-hook', true);",
        ] {
            var threw := false
            _ = runtime.ScriptEvaluation(env, sc, a, "err.js", bad_src) else {
                threw = true
            }
            ck.That(threw)
            env.s.agent_cx.pending = word.Undefined
        }
    }).Must()
    Assert(ok)
}
