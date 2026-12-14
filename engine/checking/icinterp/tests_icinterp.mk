// Why: IC wire-op interpretation and cross-check verification must handle empty, megamorphic, hit, miss, and invalid stubs.
// What: tests for IcInterpretSentinel, CheckOpIcCases, InterpretSite, and VerifyStubMatchesSpec.
// How: constructs a live heap/stub environment to exercise valid GetNamed hits, misses, megamorphic caps, and mismatched op kinds.

import oct_base.hash
import oct_exec.ic
import oct_exec.ic.attach
import oct_exec.runtime
import oct_front.spectrum.ops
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

const InterpTestSecret: hash.Secret = hash.Secret(k0: 0x4943_494E_5445_5250, k1: 0x5837_5445_5354_4943)
const InterpTestAgent: u32 = 1

type InterpEnvBody = fn(env: mut runtime.Env, a: &Arena, ck: mut string.Checks): void

struct InterpRun {
    body: InterpEnvBody
    ck: string.Checks
}

StubInterpCall(env: mut runtime.Env, f: word.Value, this: word.Value, args: []word.Value): word.Value {
    _ = env
    _ = f
    _ = this
    _ = args
    return word.Undefined
}

WithInterpEnv(sys: &System, body: InterpEnvBody): string.HeapError!bool {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var no_input: [1]u8 = [0]
    var run := InterpRun(body: body, ck: string.Checks.New())
    try string.RunOnHeap(&a, no_input[0..0], InterpTestSecret, InterpEnvOnHeap, mut run)
    return run.ck.AllHeld()
}

InterpEnvOnHeap(input: []u8, a: &Arena, s: mut string.StrHeap, henv: &string.HeapEnv, run: mut InterpRun): string.HeapError!void {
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
    s.agent_cx.agent_id = InterpTestAgent
    var agent := try shape.AgentShapes.New(&talloc, s.state, InterpTestAgent)
    defer agent.Release()
    var cyc := try halo.OldCycle.New(a, henv.pool, InterpTestAgent, s.old.SweepEpoch(), 1024)
    defer cyc.Release()
    var r1 := try realm.Realm.New(a, &ss, none, 1, 0, InterpTestAgent, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), InterpTestSecret)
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
    var no_fns: [0]runtime.NativeFn = []
    natives := try runtime.RegisterNatives(mut ct, &no_fns)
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
        call: StubInterpCall,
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
    proto_idx := try NewPlainObj(mut env, realm.ProtoNull)
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.ObjectProto, word.EncodeObjectUnchecked(proto_idx))
    run.body(mut env, a, mut run.ck)
}

NewPlainObj(env: mut runtime.Env, proto: u64): string.HeapError!u32 {
    sid := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, proto, 4, 0, env.realm.Subspace(), 0))
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := try closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, &closure.NoSlots)
    return o.idx
}

test "icinterp layer witness, sentinel, hooks, and Spectrum IC case checks" (sys: &System) {
    Assert(Layer() > 0)
    Assert(IcInterpretSentinel == "OCT_CHECKING_ICINTERP_L3_70")
    hooks := DefaultIcInterpretHooks()
    Assert(hooks.sentinel == IcInterpretSentinel)
    Assert(StubKindForOp(ops.Op.GetNamed).Must() == ic.StubKindGet)
    Assert(StubKindForOp(ops.Op.SetKeyed).Must() == ic.StubKindSet)
    Assert(StubKindForOp(ops.Op.HasKeyed).Must() == ic.StubKindHas)
    Assert(StubKindForOp(ops.Op.Add).IsNone())

    for op in [ops.Op.GetNamed, ops.Op.SetNamed, ops.Op.GetKeyed, ops.Op.SetKeyed, ops.Op.HasKeyed] {
        Assert(CheckOpIcCases(sys.arena, op))
    }
}

test "icinterp InterpretSite handles empty, megamorphic, valid hit, miss, and X7 verification" (sys: &System) {
    ok := WithInterpEnv(sys, fn(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
        var tbl_get := ic.StubTable.New(ic.StubKindGet, 16, 256) else {
            ck.That(false)
            return
        }
        defer {
            _ = tbl_get.Release()
        }
        obj_idx := NewPlainObj(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto)) else {
            ck.That(false)
            return
        }
        other_idx := NewPlainObj(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto)) else {
            ck.That(false)
            return
        }
        obj := word.EncodeObjectUnchecked(obj_idx)
        other := word.EncodeObjectUnchecked(other_idx)
        ax := env.s.InternBytes(env.atoms, "a".AsBytes()) else {
            ck.That(false)
            return
        }
        ay := env.s.InternBytes(env.atoms, "b".AsBytes()) else {
            ck.That(false)
            return
        }
        sx := word.EncodeStringUnchecked(ax)
        _ = runtime.GenericSetNamed(env, obj, ax, word.BoxInt32(77), true)
        _ = runtime.GenericSetNamed(env, other, ay, word.BoxInt32(11), true)

        head := atomic.Atomic[u32].New(ic.GenericStub)
        get_ops: [2]word.Value = [obj, sx]

        // Empty site -> Miss.
        r0 := InterpretSite(env, &tbl_get, &head, &get_ops)
        ck.That(r0.status == InterpretStatus.Miss && r0.hops == 0)

        // Attach GetNamed stub and interpret it.
        att := attach.AttachGetNamed(a, &*env, &tbl_get, &head, obj, ax)
        ck.That(att.kind == attach.AttachOutcomeKind.Attached)
        r1 := InterpretSite(env, &tbl_get, &head, &get_ops)
        ck.That(r1.status == InterpretStatus.Hit && r1.value == word.BoxInt32(77) && r1.stub_index == att.stub_index && r1.hops == 1)

        // X7 verification passes for GetNamed, fails for SetNamed or out-of-range case_id.
        rec := tbl_get.Record(att.stub_index)
        ck.That(VerifyStubMatchesSpec(a, ops.Op.GetNamed, &tbl_get, &rec))
        ck.That(!VerifyStubMatchesSpec(a, ops.Op.SetNamed, &tbl_get, &rec))
        var bad_rec := rec
        bad_rec.case_id = ic.CaseMegamorphic
        ck.That(!VerifyStubMatchesSpec(a, ops.Op.GetNamed, &tbl_get, &bad_rec))
        ck.That(!IsValidStubRecord(&bad_rec, none))

        // Different shape misses without panicking.
        miss_ops: [2]word.Value = [other, sx]
        r2 := InterpretSite(env, &tbl_get, &head, &miss_ops)
        ck.That(r2.status == InterpretStatus.Miss && r2.hops == 1)

        // Megamorphic head reports Megamorphic.
        _ = tbl_get.Replace(&head, ic.LoadHead(&head), ic.MegamorphicStub)
        r3 := InterpretSite(env, &tbl_get, &head, &get_ops)
        ck.That(r3.status == InterpretStatus.Megamorphic)
    }).Must()
    Assert(ok)
}
