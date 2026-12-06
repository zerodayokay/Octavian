// Why: compiled IC wire bytes, attacher fast paths, SharedStruct/WindowProxy guards, and stub op-list execution must match generic runtime behavior and remain panic-free.
// What: test harness (WithAttachEnv, AttachEnvOnHeap) and 8 tests covering layer witness, CompileIcCase, AttachGetNamed/SetNamed/HasKeyed/GetKeyed/SetKeyed, SharedStruct/SharedArray exclusions, WindowProxy forwarding, and stub fuzzing.
// How: executes Spectrum IC cases against live heap objects in StubTable chains, verifies wire equivalence via VerifyIcStubInTableX7, and compares stub results with generic runtime helpers.

import ic
import oct_base.hash
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.cx
import oct_heap.halo
import oct_heap.stack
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
import oct_platform.vm
import runtime
import std.atomic

const AttachTestSecret: hash.Secret = hash.Secret(k0: 0x4943_4154_5441_4348, k1: 0x5445_5354_5345_4352)
const AttachTestAgent: u32 = 1

type AttachEnvBody = fn(env: mut runtime.Env, a: &Arena, ck: mut string.Checks): void

struct AttachRun {
    body: AttachEnvBody
    ck: string.Checks
}

StubAttachCall(env: mut runtime.Env, f: word.Value, this: word.Value, args: []word.Value): word.Value {
    _ = env
    _ = f
    _ = this
    _ = args
    return word.Undefined
}

WithAttachEnv(sys: &System, body: AttachEnvBody): string.HeapError!bool {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var no_input: [1]u8 = [0]
    var run := AttachRun(body: body, ck: string.Checks.New())
    try string.RunOnHeap(&a, no_input[0..0], AttachTestSecret, AttachEnvOnHeap, mut run)
    return run.ck.AllHeld()
}

AttachEnvOnHeap(input: []u8, a: &Arena, s: mut string.StrHeap, henv: &string.HeapEnv, run: mut AttachRun): string.HeapError!void {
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
    s.agent_cx.agent_id = AttachTestAgent
    var agent := try shape.AgentShapes.New(&talloc, s.state, AttachTestAgent)
    defer agent.Release()
    var cyc := try halo.OldCycle.New(a, henv.pool, AttachTestAgent, s.old.SweepEpoch(), 1024)
    defer cyc.Release()
    var r1 := try realm.Realm.New(a, &ss, none, 1, 0, AttachTestAgent, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), AttachTestSecret)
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
    natives := try runtime.RegisterNatives(mut ct, no_fns[..])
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
        call: StubAttachCall,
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
    op_idx := try NewPlainObj(mut env, realm.ProtoNull)
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.ObjectProto, word.EncodeObjectUnchecked(op_idx))
    run.body(mut env, a, mut run.ck)
}

NewPlainObj(env: mut runtime.Env, proto: u64): string.HeapError!u32 {
    sid := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, proto, 4, 0, env.realm.Subspace(), 0))
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := try closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, closure.NoSlots[..])
    return o.idx
}

NewArrayObj(env: mut runtime.Env): string.HeapError!u32 {
    proto := realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto)
    sid := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(shape.InstanceArray, proto, 4, 1, env.realm.Subspace(), 0))
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := try closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, closure.NoSlots[..])
    return o.idx
}

FailCk(ck: mut string.Checks) {
    ck.That(false)
}

test "ic/attach layer witness connects ic, gens, rt, and runtime" {
    Assert(Layer() >= 1)
}

test "CompileIcCase compiles all property IC cases within 03 3.7 limits and rejects invalid cases" (sys: &System) {
    ic_ops := [ops.Op.GetNamed, ops.Op.SetNamed, ops.Op.GetKeyed, ops.Op.SetKeyed, ops.Op.HasKeyed]
    for op in ic_ops {
        compiled := CompileIcOpCases(sys.arena, op).Must()
        Assert(compiled.Len() >= 1)
        for ci in 0..compiled.Len() {
            c := &compiled[ci]
            Assert(c.case_id < ic.CaseMegamorphic)
            Assert(Cast[int](c.op_count) >= 1 && Cast[int](c.op_count) <= ic.MaxStubOps)
            Assert(Cast[int](c.param_count) <= ic.MaxStubParams)
            Assert(Cast[int](c.reg_count) <= MaxStubRegs)
            Assert(c.Wire().Len() >= 3)
            // X13 determinism: compiling the same case again produces identical bytes.
            again := CompileIcCase(sys.arena, op, c.case_id).Must()
            Assert(again.op_count == c.op_count && again.param_count == c.param_count && again.Wire().Len() == c.Wire().Len())
            for i in 0..c.Wire().Len() {
                Assert(again.Wire()[i] == c.Wire()[i])
            }
        }
    }

    // Reserved case ids and non-IC operations fail cleanly with BadIcCase.
    for bad_id in [ic.CaseMegamorphic, ic.CaseGeneric, u16(99)] {
        var failed := false
        _ = CompileIcCase(sys.arena, ops.Op.GetNamed, bad_id) else {
            failed = true
        }
        Assert(failed)
    }
    var non_ic_failed := false
    _ = CompileIcCase(sys.arena, ops.Op.Add, 0) else {
        non_ic_failed = true
    }
    Assert(non_ic_failed)
}

test "AttachGetNamed, AttachSetNamed, AttachHasKeyed attach, verify X7, and match Generic paths (X9)" (sys: &System) {
    ok := WithAttachEnv(sys, fn(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
        var tbl_get := ic.StubTable.New(ic.StubKindGet, 16, 256) else {
            FailCk(ck)
            return
        }
        defer {
            _ = tbl_get.Release()
        }
        var tbl_set := ic.StubTable.New(ic.StubKindSet, 16, 256) else {
            FailCk(ck)
            return
        }
        defer {
            _ = tbl_set.Release()
        }
        var tbl_has := ic.StubTable.New(ic.StubKindHas, 16, 256) else {
            FailCk(ck)
            return
        }
        defer {
            _ = tbl_has.Release()
        }

        obj_idx := NewPlainObj(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto)) else {
            FailCk(ck)
            return
        }
        obj := word.EncodeObjectUnchecked(obj_idx)
        ax := env.s.InternBytes(env.atoms, "x".AsBytes()) else {
            FailCk(ck)
            return
        }
        sx := word.EncodeStringUnchecked(ax)
        _ = runtime.GenericSetNamed(env, obj, ax, word.BoxInt32(42), true)

        head_get := atomic.Atomic[u32].New(ic.GenericStub)
        head_set := atomic.Atomic[u32].New(ic.GenericStub)
        head_has := atomic.Atomic[u32].New(ic.GenericStub)

        // Attach GetNamed own-inline-slot, verify X7, and execute via RunIcChain.
        res_get := AttachGetNamed(a, &*env, &tbl_get, &head_get, obj, ax)
        ck.That(res_get.kind == AttachOutcomeKind.Attached && res_get.case_id == 0)
        rec_get := tbl_get.Record(res_get.stub_index)
        ck.That(VerifyIcStubInTableX7(a, ops.Op.GetNamed, &tbl_get, &rec_get))
        get_ops: [2]word.Value = [obj, sx]
        ck.That((RunIcChain(env, &tbl_get, &head_get, get_ops[..]) else { word.Undefined }) == word.BoxInt32(42))

        // Attach SetNamed own-inline-slot-set, verify X7, store 99, and confirm GenericGetNamed sees 99.
        res_set := AttachSetNamed(a, &*env, &tbl_set, &head_set, obj, ax)
        ck.That(res_set.kind == AttachOutcomeKind.Attached && res_set.case_id == 0)
        rec_set := tbl_set.Record(res_set.stub_index)
        ck.That(VerifyIcStubInTableX7(a, ops.Op.SetNamed, &tbl_set, &rec_set))
        set_ops: [3]word.Value = [obj, sx, word.BoxInt32(99)]
        ck.That((RunIcChain(env, &tbl_set, &head_set, set_ops[..]) else { word.Undefined }) == word.BoxInt32(99))
        ck.That(runtime.GenericGetNamed(env, obj, ax) == word.BoxInt32(99))
        ck.That((RunIcChain(env, &tbl_get, &head_get, get_ops[..]) else { word.Undefined }) == word.BoxInt32(99))

        // Attach HasKeyed own-has-keyed, verify X7, and confirm True matches GenericHasKeyed.
        res_has := AttachHasKeyed(a, env, &tbl_has, &head_has, obj, sx)
        ck.That(res_has.kind == AttachOutcomeKind.Attached && res_has.case_id == 0)
        rec_has := tbl_has.Record(res_has.stub_index)
        ck.That(VerifyIcStubInTableX7(a, ops.Op.HasKeyed, &tbl_has, &rec_has))
        ck.That((RunIcChain(env, &tbl_has, &head_has, get_ops[..]) else { word.Undefined }) == word.True)
        ck.That(runtime.GenericHasKeyed(env, obj, sx) == word.True)

        // Shape mismatch misses cleanly to none.
        other_idx := NewPlainObj(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto)) else {
            FailCk(ck)
            return
        }
        other := word.EncodeObjectUnchecked(other_idx)
        ay := env.s.InternBytes(env.atoms, "y".AsBytes()) else {
            FailCk(ck)
            return
        }
        _ = runtime.GenericSetNamed(env, other, ay, word.BoxInt32(7), true)
        miss_ops: [2]word.Value = [other, sx]
        ck.That(RunIcChain(env, &tbl_get, &head_get, miss_ops[..]).IsNone())

        // Non-object and read-only own property refuse attach cleanly.
        ck.That(AttachGetNamed(a, &*env, &tbl_get, &head_get, word.BoxInt32(1), ax).kind == AttachOutcomeKind.Refused)
        ro_atom := env.s.InternBytes(env.atoms, "ro".AsBytes()) else {
            FailCk(ck)
            return
        }
        ro_key := prop.AtomPropertyKey(env.s.Cells(), ro_atom)
        _ = runtime.DefineOwnProperty(env, obj_idx, ro_key, &runtime.DataDescriptor(word.BoxInt32(5), 0))
        ck.That(AttachSetNamed(a, &*env, &tbl_set, &head_set, obj, ro_atom).kind == AttachOutcomeKind.Refused)
        // Array.length is an internal word (E10), never an inline slot.
        arr_idx := NewArrayObj(env) else {
            FailCk(ck)
            return
        }
        arr := word.EncodeObjectUnchecked(arr_idx)
        ck.That(AttachGetNamed(a, &*env, &tbl_get, &head_get, arr, env.names.length).kind == AttachOutcomeKind.Refused)
    }).Must()
    Assert(ok)
}

test "AttachGetKeyed and AttachSetKeyed handle dense elements, bounds checks, and megamorphic / table-full limits" (sys: &System) {
    ok := WithAttachEnv(sys, fn(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
        var tbl_get := ic.StubTable.New(ic.StubKindGet, 16, 256) else {
            FailCk(ck)
            return
        }
        defer {
            _ = tbl_get.Release()
        }
        var tbl_set := ic.StubTable.New(ic.StubKindSet, 16, 256) else {
            FailCk(ck)
            return
        }
        defer {
            _ = tbl_set.Release()
        }

        arr_idx := NewArrayObj(env) else {
            FailCk(ck)
            return
        }
        arr := word.EncodeObjectUnchecked(arr_idx)
        _ = runtime.GenericSetKeyed(env, arr, word.BoxInt32(0), word.BoxInt32(10), true)
        _ = runtime.GenericSetKeyed(env, arr, word.BoxInt32(1), word.BoxInt32(20), true)

        head_get := atomic.Atomic[u32].New(ic.GenericStub)
        head_set := atomic.Atomic[u32].New(ic.GenericStub)

        // Attach GetKeyed & SetKeyed on dense Int32 elements, verify X7, and run.
        rg := AttachGetKeyed(a, &*env, &tbl_get, &head_get, arr, word.BoxInt32(1))
        ck.That(rg.kind == AttachOutcomeKind.Attached && rg.case_id == 0)
        rec_g := tbl_get.Record(rg.stub_index)
        ck.That(VerifyIcStubInTableX7(a, ops.Op.GetKeyed, &tbl_get, &rec_g))
        g_ops: [2]word.Value = [arr, word.BoxInt32(1)]
        ck.That((RunIcChain(env, &tbl_get, &head_get, g_ops[..]) else { word.Undefined }) == word.BoxInt32(20))

        rs := AttachSetKeyed(a, &*env, &tbl_set, &head_set, arr, word.BoxInt32(1))
        ck.That(rs.kind == AttachOutcomeKind.Attached && rs.case_id == 0)
        rec_s := tbl_set.Record(rs.stub_index)
        ck.That(VerifyIcStubInTableX7(a, ops.Op.SetKeyed, &tbl_set, &rec_s))
        s_ops: [3]word.Value = [arr, word.BoxInt32(1), word.BoxInt32(77)]
        ck.That((RunIcChain(env, &tbl_set, &head_set, s_ops[..]) else { word.Undefined }) == word.BoxInt32(77))
        ck.That(runtime.GenericGetKeyed(env, arr, word.BoxInt32(1)) == word.BoxInt32(77))

        // Out-of-bounds index and negative index miss cleanly without panicking (G1).
        oob_ops: [2]word.Value = [arr, word.BoxInt32(5)]
        neg_ops: [2]word.Value = [arr, word.BoxInt32(-1)]
        ck.That(RunIcChain(env, &tbl_get, &head_get, oob_ops[..]).IsNone())
        ck.That(RunIcChain(env, &tbl_get, &head_get, neg_ops[..]).IsNone())
        ck.That(AttachGetKeyed(a, &*env, &tbl_get, &head_get, arr, word.BoxInt32(-1)).kind == AttachOutcomeKind.Refused)

        // Polymorphic chain limit (4 stubs) transitions the 5th shape to MegamorphicStub (CT7.3).
        ax := env.s.InternBytes(env.atoms, "x".AsBytes()) else {
            FailCk(ck)
            return
        }
        sx := word.EncodeStringUnchecked(ax)
        poly_head := atomic.Atomic[u32].New(ic.GenericStub)
        var last_obj := word.Undefined
        for i in 0..4 {
            p_idx := NewPlainObj(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto)) else {
                FailCk(ck)
                return
            }
            p := word.EncodeObjectUnchecked(p_idx)
            tag_name := a.Fmt("k{n}", (n: i)) else {
                FailCk(ck)
                return
            }
            ak := env.s.InternBytes(env.atoms, tag_name.AsBytes()) else {
                FailCk(ck)
                return
            }
            _ = runtime.GenericSetNamed(env, p, ak, word.BoxInt32(Trunc[i32](i)), true)
            _ = runtime.GenericSetNamed(env, p, ax, word.BoxInt32(Trunc[i32](100 + i)), true)
            att := AttachGetNamed(a, &*env, &tbl_get, &poly_head, p, ax)
            ck.That(att.kind == AttachOutcomeKind.Attached)
            last_obj = p
        }
        ck.That(tbl_get.Record(ic.LoadHead(&poly_head)).chain_len == Trunc[u8](MaxChainStubs))
        // Executing chain hits the 4th attached shape.
        hit_last: [2]word.Value = [last_obj, sx]
        ck.That((RunIcChain(env, &tbl_get, &poly_head, hit_last[..]) else { word.Undefined }) == word.BoxInt32(103))

        // 5th distinct shape pushes site to megamorphic.
        p5_idx := NewPlainObj(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto)) else {
            FailCk(ck)
            return
        }
        p5 := word.EncodeObjectUnchecked(p5_idx)
        ak5 := env.s.InternBytes(env.atoms, "k5".AsBytes()) else {
            FailCk(ck)
            return
        }
        _ = runtime.GenericSetNamed(env, p5, ak5, word.BoxInt32(5), true)
        _ = runtime.GenericSetNamed(env, p5, ax, word.BoxInt32(105), true)
        mega := AttachGetNamed(a, &*env, &tbl_get, &poly_head, p5, ax)
        ck.That(mega.kind == AttachOutcomeKind.Megamorphic && ic.LoadHead(&poly_head) == ic.MegamorphicStub)
        ck.That(RunIcChain(env, &tbl_get, &poly_head, hit_last[..]).IsNone())

        // Full StubTable leaves the site generic (TableFull, IC1 Q3).
        var tiny := ic.StubTable.New(ic.StubKindGet, 4, 8) else {
            FailCk(ck)
            return
        }
        defer {
            _ = tiny.Release()
        }
        tiny_head := atomic.Atomic[u32].New(ic.GenericStub)
        tf := AttachGetKeyed(a, &*env, &tiny, &tiny_head, arr, word.BoxInt32(0))
        ck.That(tf.kind == AttachOutcomeKind.TableFull && ic.LoadHead(&tiny_head) == ic.GenericStub)

        // Corrupted wire bytes in ExecIcStub fail cleanly without panicking (G1).
        bad_ops: [3]u8 = [0xFE, 0, 0]
        var bad_tbl := ic.StubTable.New(ic.StubKindGet, 4, 16) else {
            FailCk(ck)
            return
        }
        defer {
            _ = bad_tbl.Release()
        }
        bad_head := atomic.Atomic[u32].New(ic.GenericStub)
        bad_ps: [0]u64 = []
        _ = bad_tbl.Append(&bad_head, 0, 1, bad_ops[..], bad_ps[..], 4) else {
            FailCk(ck)
            return
        }
        bad_rec := bad_tbl.Record(ic.LoadHead(&bad_head))
        ck.That(ExecIcStub(env, &bad_tbl, &bad_rec, g_ops[..]).IsNone())
        ck.That(!VerifyIcStubInTableX7(a, ops.Op.GetNamed, &bad_tbl, &bad_rec))
    }).Must()
    Assert(ok)
}

AttachTestAccessCheck(
    ctx: u64,
    caller_realm: u32,
    target_realm: u32,
    proxy_val: word.Value,
    target_val: word.Value,
): bool {
    _ = caller_realm
    _ = target_realm
    if !word.IsObject(proxy_val) || !word.IsObject(target_val) {
        return false
    }
    return ctx == 0xA110
}

NewPlainObjInSubspace(env: mut runtime.Env, subspace: u16, proto: u64): string.HeapError!u32 {
    sid := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, proto, 4, 0, subspace, 0))
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := try closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, closure.NoSlots[..])
    return o.idx
}

test "L6-28: SharedStruct and SharedArray IC exclusions, shared-struct-get attach, and A9 acquire loads" (sys: &System) {
    ok := WithAttachEnv(sys, fn(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
        ax := env.s.InternBytes(env.atoms, "x".AsBytes()) else {
            FailCk(ck)
            return
        }
        aref := env.s.InternBytes(env.atoms, "ref".AsBytes()) else {
            FailCk(ck)
            return
        }
        azero := env.s.InternBytes(env.atoms, "0".AsBytes()) else {
            FailCk(ck)
            return
        }
        keys: [2]u32 = [ax, aref]
        ss_sid := env.ss.CreateSharedStructShape(0x4C36_2801, word.Null, keys[..], shape.AttrWritable | shape.AttrEnumerable) else {
            FailCk(ck)
            return
        }
        ss_rec := env.ss.GetShape(ss_sid)
        ss_idx := exotic.SharedStructCreate(
            mut *env.s.public,
            env.s.c,
            env.s.tbl,
            env.s.pool,
            mut *env.s.bt,
            mut *env.s.chunks,
            &*env.s.agent_cx,
            ss_sid,
            &ss_rec,
        ) else {
            FailCk(ck)
            return
        }
        ss_val := word.EncodeObjectUnchecked(ss_idx)
        ss_size := exotic.SharedStructCellSize(2)
        // Publish primitive and public object reference fields on the SharedStruct (`A12`, `A9`).
        pub_str := word.EncodeStringUnchecked(ax)
        ck.That(env.s.c.StoreAlignedWordRelaxed(ss_idx, ss_size, exotic.SharedStructFieldOffset(0), word.BoxInt32(42)))
        atomic.Fence(atomic.Release)
        ck.That(env.s.c.StoreAlignedWordRelaxed(ss_idx, ss_size, exotic.SharedStructFieldOffset(1), pub_str))

        sa_sid := env.ss.GetOrCreateSharedArrayShape(word.Null) else {
            FailCk(ck)
            return
        }
        sa_rec := env.ss.GetShape(sa_sid)
        sa_idx := exotic.SharedArrayCreate(
            mut *env.s.public,
            env.s.c,
            env.s.tbl,
            env.s.pool,
            mut *env.s.bt,
            mut *env.s.chunks,
            &*env.s.agent_cx,
            sa_sid,
            &sa_rec,
            2,
        ) else {
            FailCk(ck)
            return
        }
        sa_val := word.EncodeObjectUnchecked(sa_idx)

        var tbl_get := ic.StubTable.New(ic.StubKindGet, 16, 256) else {
            FailCk(ck)
            return
        }
        defer { _ = tbl_get.Release() }
        var tbl_set := ic.StubTable.New(ic.StubKindSet, 16, 256) else {
            FailCk(ck)
            return
        }
        defer { _ = tbl_set.Release() }
        var tbl_has := ic.StubTable.New(ic.StubKindHas, 16, 256) else {
            FailCk(ck)
            return
        }
        defer { _ = tbl_has.Release() }
        head_get := atomic.Atomic[u32].New(ic.GenericStub)
        head_set := atomic.Atomic[u32].New(ic.GenericStub)
        head_has := atomic.Atomic[u32].New(ic.GenericStub)

        // 1. SetNamed and ExecStoreSlotRaw MUST refuse SharedStruct and SharedArray (`A13` + `04 3.2`).
        ck.That(AttachSetNamed(a, &*env, &tbl_set, &head_set, ss_val, ax).kind == AttachOutcomeKind.Refused)
        ck.That(AttachSetNamed(a, &*env, &tbl_set, &head_set, sa_val, azero).kind == AttachOutcomeKind.Refused)
        ck.That(!ExecStoreSlotRaw(env, ss_idx, exotic.SharedStructFieldOffset(0), word.BoxInt32(99)))
        ck.That(!ExecStoreSlotRaw(env, sa_idx, exotic.OffSharedArrayElements, word.BoxInt32(99)))
        ck.That(AttachGetNamed(a, &*env, &tbl_get, &head_get, sa_val, azero).kind == AttachOutcomeKind.Refused)
        ck.That(AttachGetKeyed(a, &*env, &tbl_get, &head_get, sa_val, word.BoxInt32(0)).kind == AttachOutcomeKind.Refused)
        ck.That(AttachSetKeyed(a, &*env, &tbl_set, &head_set, sa_val, word.BoxInt32(0)).kind == AttachOutcomeKind.Refused)
        ck.That(AttachHasKeyed(a, env, &tbl_has, &head_has, sa_val, word.BoxInt32(0)).kind == AttachOutcomeKind.Refused)

        // 2. GetNamed attaches case 2 (`shared-struct-get`), passes X7, and loads primitive + reference fields (`A9`).
        ag_x := AttachGetNamed(a, &*env, &tbl_get, &head_get, ss_val, ax)
        ck.That(ag_x.kind == AttachOutcomeKind.Attached && ag_x.case_id == 2)
        rec_x := tbl_get.Record(ag_x.stub_index)
        ck.That(VerifyIcStubInTableX7(a, ops.Op.GetNamed, &tbl_get, &rec_x))
        ops_x: [2]word.Value = [ss_val, word.EncodeStringUnchecked(ax)]
        ck.That((RunIcChain(env, &tbl_get, &head_get, ops_x[..]) else { word.Undefined }) == word.BoxInt32(42))

        head_ref := atomic.Atomic[u32].New(ic.GenericStub)
        ag_ref := AttachGetNamed(a, &*env, &tbl_get, &head_ref, ss_val, aref)
        ck.That(ag_ref.kind == AttachOutcomeKind.Attached && ag_ref.case_id == 2)
        ops_ref: [2]word.Value = [ss_val, word.EncodeStringUnchecked(aref)]
        ck.That((RunIcChain(env, &tbl_get, &head_ref, ops_ref[..]) else { word.Undefined }) == pub_str)
    }).Must()
    Assert(ok)
}

test "L8-27 EX9 PR4: WindowProxy forwarding stubs forward across target swap and enforce origin_key hook" (sys: &System) {
    ok := WithAttachEnv(sys, fn(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
        rid2 := env.realm.CreateSecondaryRealm(env.ss, none, 0x8000_0002, AttachTestSecret) else {
            FailCk(ck)
            return
        }
        sub2 := env.realm.RealmSubspaceId(rid2).Must()
        ax := env.s.InternBytes(env.atoms, "x".AsBytes()) else {
            FailCk(ck)
            return
        }
        aro := env.s.InternBytes(env.atoms, "ro".AsBytes()) else {
            FailCk(ck)
            return
        }
        sx := word.EncodeStringUnchecked(ax)

        proto := realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto)
        _ = env.realm.SwitchActiveRealm(rid2).Must()
        op2_idx := NewPlainObj(env, realm.ProtoNull) else {
            FailCk(ck)
            return
        }
        _ = env.realm.SetIntrinsic(realm.IntrinsicId.ObjectProto, word.EncodeObjectUnchecked(op2_idx))
        _ = env.realm.SwitchActiveRealm(1).Must()

        win1_idx := NewPlainObjInSubspace(env, 0, proto) else {
            FailCk(ck)
            return
        }
        win1b_idx := NewPlainObjInSubspace(env, 0, proto) else {
            FailCk(ck)
            return
        }
        win2_idx := NewPlainObjInSubspace(env, sub2, proto) else {
            FailCk(ck)
            return
        }
        win1 := word.EncodeObjectUnchecked(win1_idx)
        win1b := word.EncodeObjectUnchecked(win1b_idx)
        win2 := word.EncodeObjectUnchecked(win2_idx)
        _ = runtime.GenericSetNamed(env, win1, ax, word.BoxInt32(11), true)
        _ = runtime.GenericSetNamed(env, win1b, ax, word.BoxInt32(22), true)
        _ = env.realm.SwitchActiveRealm(rid2).Must()
        _ = runtime.GenericSetNamed(env, win2, ax, word.BoxInt32(33), true)
        _ = env.realm.SwitchActiveRealm(1).Must()
        _ = runtime.DefineOwnProperty(env, win1_idx, prop.AtomPropertyKey(env.s.Cells(), aro), &runtime.DataDescriptor(word.BoxInt32(5), 0))
        _ = runtime.DefineOwnProperty(env, win1b_idx, prop.AtomPropertyKey(env.s.Cells(), aro), &runtime.DataDescriptor(word.BoxInt32(6), 0))

        wp_sid := env.ss.GetOrCreateRootShape(none, exotic.WindowProxyShapeKey(word.Null, 0, 0)) else {
            FailCk(ck)
            return
        }
        wp_rec := env.ss.GetShape(wp_sid)
        var h := runtime.HeapOf(mut *env.s)
        wp_idx := exotic.WindowProxyAlloc(mut h, wp_sid, &wp_rec) else {
            FailCk(ck)
            return
        }
        var h_init := runtime.HeapOf(mut *env.s)
        exotic.WindowProxySwapTarget(mut h_init, env.ss, wp_idx, win1) else {
            FailCk(ck)
            return
        }
        wp := word.EncodeObjectUnchecked(wp_idx)

        var tbl_get := ic.StubTable.New(ic.StubKindGet, 16, 256) else {
            FailCk(ck)
            return
        }
        defer { _ = tbl_get.Release() }
        var tbl_set := ic.StubTable.New(ic.StubKindSet, 16, 256) else {
            FailCk(ck)
            return
        }
        defer { _ = tbl_set.Release() }
        var tbl_has := ic.StubTable.New(ic.StubKindHas, 16, 256) else {
            FailCk(ck)
            return
        }
        defer { _ = tbl_has.Release() }
        head_get := atomic.Atomic[u32].New(ic.GenericStub)
        head_set := atomic.Atomic[u32].New(ic.GenericStub)
        head_has := atomic.Atomic[u32].New(ic.GenericStub)

        // 1. Attach GetNamed (3), SetNamed (1), HasKeyed (2) on WindowProxy and verify X7.
        ag := AttachGetNamed(a, &*env, &tbl_get, &head_get, wp, ax)
        ck.That(ag.kind == AttachOutcomeKind.Attached && ag.case_id == 3)
        rec_g := tbl_get.Record(ag.stub_index)
        ck.That(VerifyIcStubInTableX7(a, ops.Op.GetNamed, &tbl_get, &rec_g))

        as := AttachSetNamed(a, &*env, &tbl_set, &head_set, wp, ax)
        ck.That(as.kind == AttachOutcomeKind.Attached && as.case_id == 1)
        rec_s := tbl_set.Record(as.stub_index)
        ck.That(VerifyIcStubInTableX7(a, ops.Op.SetNamed, &tbl_set, &rec_s))

        ah := AttachHasKeyed(a, env, &tbl_has, &head_has, wp, sx)
        ck.That(ah.kind == AttachOutcomeKind.Attached && ah.case_id == 2)
        rec_h := tbl_has.Record(ah.stub_index)
        ck.That(VerifyIcStubInTableX7(a, ops.Op.HasKeyed, &tbl_has, &rec_h))

        // Read-only Window property and dense keyed ops refuse forwarding IC cleanly.
        ck.That(AttachSetNamed(a, &*env, &tbl_set, &head_set, wp, aro).kind == AttachOutcomeKind.Refused)
        ck.That(AttachGetKeyed(a, &*env, &tbl_get, &head_get, wp, word.BoxInt32(0)).kind == AttachOutcomeKind.Refused)
        ck.That(AttachSetKeyed(a, &*env, &tbl_set, &head_set, wp, word.BoxInt32(0)).kind == AttachOutcomeKind.Refused)

        g_ops: [2]word.Value = [wp, sx]
        s_ops: [3]word.Value = [wp, sx, word.BoxInt32(111)]
        ck.That((RunIcChain(env, &tbl_get, &head_get, g_ops[..]) else { word.Undefined }) == word.BoxInt32(11))
        ck.That((RunIcChain(env, &tbl_set, &head_set, s_ops[..]) else { word.Undefined }) == word.BoxInt32(111))
        ck.That(runtime.GenericGetNamed(env, win1, ax) == word.BoxInt32(111))
        ck.That((RunIcChain(env, &tbl_has, &head_has, g_ops[..]) else { word.Undefined }) == word.True)
        Assert(ck.AllHeld())

        // 2. EX9 + BW3: swap WindowProxy target to win1b (same shape in subspace 0) without clearing cached stubs.
        var h_swap := runtime.HeapOf(mut *env.s)
        exotic.WindowProxySwapTarget(mut h_swap, env.ss, wp_idx, win1b) else {
            FailCk(ck)
            return
        }
        ck.That((RunIcChain(env, &tbl_get, &head_get, g_ops[..]) else { word.Undefined }) == word.BoxInt32(22))
        s_ops2: [3]word.Value = [wp, sx, word.BoxInt32(222)]
        ck.That((RunIcChain(env, &tbl_set, &head_set, s_ops2[..]) else { word.Undefined }) == word.BoxInt32(222))
        ck.That(runtime.GenericGetNamed(env, win1b, ax) == word.BoxInt32(222))
        ck.That(runtime.GenericGetNamed(env, win1, ax) == word.BoxInt32(111))
        ck.That((RunIcChain(env, &tbl_has, &head_has, g_ops[..]) else { word.Undefined }) == word.True)
        Assert(ck.AllHeld())

        // 3. BW5: swap to win2 in secondary realm rid2 (initially same-origin origin_key == 0), attach poly forwarding
        // stubs, confirm denying hook is NOT invoked while origin keys match, then change origin_key and verify the
        // VERY NEXT cached stub hit runs the access-check hook!
        var h_swap2 := runtime.HeapOf(mut *env.s)
        exotic.WindowProxySwapTarget(mut h_swap2, env.ss, wp_idx, win2) else {
            FailCk(ck)
            return
        }
        ag2 := AttachGetNamed(a, &*env, &tbl_get, &head_get, wp, ax)
        ck.That(ag2.kind == AttachOutcomeKind.Attached && ag2.case_id == 3)
        Assert(ck.AllHeld())
        as2 := AttachSetNamed(a, &*env, &tbl_set, &head_set, wp, ax)
        ck.That(as2.kind == AttachOutcomeKind.Attached && as2.case_id == 1)
        Assert(ck.AllHeld())
        ah2 := AttachHasKeyed(a, env, &tbl_has, &head_has, wp, sx)
        ck.That(ah2.kind == AttachOutcomeKind.Attached && ah2.case_id == 2)
        Assert(ck.AllHeld())

        env.realm.SetAccessCheckHook(some(AttachTestAccessCheck), 0xDEAD)
        ck.That((RunIcChain(env, &tbl_get, &head_get, g_ops[..]) else { word.Undefined }) == word.BoxInt32(33))
        s_ops3: [3]word.Value = [wp, sx, word.BoxInt32(333)]
        ck.That((RunIcChain(env, &tbl_set, &head_set, s_ops3[..]) else { word.Undefined }) == word.BoxInt32(333))
        _ = env.realm.SwitchActiveRealm(rid2).Must()
        ck.That(runtime.GenericGetNamed(env, win2, ax) == word.BoxInt32(333))
        _ = env.realm.SwitchActiveRealm(1).Must()
        ck.That((RunIcChain(env, &tbl_has, &head_has, g_ops[..]) else { word.Undefined }) == word.True)
        Assert(ck.AllHeld())

        ck.That(env.realm.SetOriginKeyIn(rid2, 77))
        ck.That(RunIcChain(env, &tbl_get, &head_get, g_ops[..]).IsNone())
        s_ops_deny: [3]word.Value = [wp, sx, word.BoxInt32(444)]
        ck.That(RunIcChain(env, &tbl_set, &head_set, s_ops_deny[..]).IsNone())
        _ = env.realm.SwitchActiveRealm(rid2).Must()
        ck.That(runtime.GenericGetNamed(env, win2, ax) == word.BoxInt32(333))
        _ = env.realm.SwitchActiveRealm(1).Must()
        ck.That(RunIcChain(env, &tbl_has, &head_has, g_ops[..]).IsNone())
        Assert(ck.AllHeld())

        // Cross-origin attach is also refused while the access-check hook returns false.
        tmp_head := atomic.Atomic[u32].New(ic.GenericStub)
        ck.That(AttachGetNamed(a, &*env, &tbl_get, &tmp_head, wp, ax).kind == AttachOutcomeKind.Refused)
        ck.That(AttachSetNamed(a, &*env, &tbl_set, &tmp_head, wp, ax).kind == AttachOutcomeKind.Refused)
        ck.That(AttachHasKeyed(a, env, &tbl_has, &tmp_head, wp, sx).kind == AttachOutcomeKind.Refused)

        // Allowing hook permits the cached PR4 forwarding stubs to succeed cross-origin.
        env.realm.SetAccessCheckHook(some(AttachTestAccessCheck), 0xA110)
        ck.That((RunIcChain(env, &tbl_get, &head_get, g_ops[..]) else { word.Undefined }) == word.BoxInt32(333))
        ck.That((RunIcChain(env, &tbl_set, &head_set, s_ops_deny[..]) else { word.Undefined }) == word.BoxInt32(444))
        _ = env.realm.SwitchActiveRealm(rid2).Must()
        ck.That(runtime.GenericGetNamed(env, win2, ax) == word.BoxInt32(444))
        _ = env.realm.SwitchActiveRealm(1).Must()
        ck.That((RunIcChain(env, &tbl_has, &head_has, g_ops[..]) else { word.Undefined }) == word.True)
    }).Must()
    Assert(ok)
}

test "PR4 G1: WindowProxy IC attach and execution fuzz loop runs with zero panics" (sys: &System) {
    ok := WithAttachEnv(sys, fn(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
        rid2 := env.realm.CreateSecondaryRealm(env.ss, none, 0x8000_0002, AttachTestSecret) else {
            FailCk(ck)
            return
        }
        sub2 := env.realm.RealmSubspaceId(rid2).Must()
        ax := env.s.InternBytes(env.atoms, "x".AsBytes()) else {
            FailCk(ck)
            return
        }
        ay := env.s.InternBytes(env.atoms, "y".AsBytes()) else {
            FailCk(ck)
            return
        }
        sx := word.EncodeStringUnchecked(ax)
        sy := word.EncodeStringUnchecked(ay)

        proto := realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto)
        _ = env.realm.SwitchActiveRealm(rid2).Must()
        op2_idx := NewPlainObj(env, realm.ProtoNull) else {
            FailCk(ck)
            return
        }
        _ = env.realm.SetIntrinsic(realm.IntrinsicId.ObjectProto, word.EncodeObjectUnchecked(op2_idx))
        _ = env.realm.SwitchActiveRealm(1).Must()

        win1_idx := NewPlainObjInSubspace(env, 0, proto) else {
            FailCk(ck)
            return
        }
        win2_idx := NewPlainObjInSubspace(env, sub2, proto) else {
            FailCk(ck)
            return
        }
        win3_idx := NewPlainObjInSubspace(env, sub2, proto) else {
            FailCk(ck)
            return
        }
        win1 := word.EncodeObjectUnchecked(win1_idx)
        win2 := word.EncodeObjectUnchecked(win2_idx)
        win3 := word.EncodeObjectUnchecked(win3_idx)
        _ = runtime.GenericSetNamed(env, win1, ax, word.BoxInt32(1), true)
        _ = env.realm.SwitchActiveRealm(rid2).Must()
        _ = runtime.GenericSetNamed(env, win2, ax, word.BoxInt32(2), true)
        _ = runtime.GenericSetNamed(env, win3, ay, word.BoxInt32(3), true)
        _ = runtime.GenericSetNamed(env, win3, ax, word.BoxInt32(4), true)
        _ = env.realm.SwitchActiveRealm(1).Must()

        wp_sid := env.ss.GetOrCreateRootShape(none, exotic.WindowProxyShapeKey(word.Null, 0, 0)) else {
            FailCk(ck)
            return
        }
        wp_rec := env.ss.GetShape(wp_sid)
        var h := runtime.HeapOf(mut *env.s)
        wp_idx := exotic.WindowProxyAlloc(mut h, wp_sid, &wp_rec) else {
            FailCk(ck)
            return
        }
        var h_init := runtime.HeapOf(mut *env.s)
        exotic.WindowProxySwapTarget(mut h_init, env.ss, wp_idx, win1) else {
            FailCk(ck)
            return
        }
        wp := word.EncodeObjectUnchecked(wp_idx)

        var tbl_get := ic.StubTable.New(ic.StubKindGet, 32, 512) else {
            FailCk(ck)
            return
        }
        defer { _ = tbl_get.Release() }
        var tbl_set := ic.StubTable.New(ic.StubKindSet, 32, 512) else {
            FailCk(ck)
            return
        }
        defer { _ = tbl_set.Release() }
        var tbl_has := ic.StubTable.New(ic.StubKindHas, 32, 512) else {
            FailCk(ck)
            return
        }
        defer { _ = tbl_has.Release() }
        head_get := atomic.Atomic[u32].New(ic.GenericStub)
        head_set := atomic.Atomic[u32].New(ic.GenericStub)
        head_has := atomic.Atomic[u32].New(ic.GenericStub)

        var prng: u64 = 0x5749_4E50_5234_4731
        for step in 0..512 {
            prng = (prng +% 0x9E37_79B9_7F4A_7C15) *% 0xBF58_476D_1CE4_E5B9
            prng = (prng ^ (prng >> 30)) *% 0xBF58_476D_1CE4_E5B9
            action := prng % 10
            key_atom := if (prng & 16) != 0 { ax } else { ay }
            key_val := if (prng & 16) != 0 { sx } else { sy }
            recv := if (prng & 32) != 0 { wp } else if (prng & 64) != 0 { win2 } else { word.BoxInt32(Trunc[i32](step)) }

            if action == 0 {
                target := if (step % 3) == 0 { win1 } else if (step % 3) == 1 { win2 } else { win3 }
                var h_s := runtime.HeapOf(mut *env.s)
                _ = exotic.WindowProxySwapTarget(mut h_s, env.ss, wp_idx, target) else {}
            } else if action == 1 {
                _ = env.realm.SetOriginKeyIn(rid2, Trunc[u32]((prng >> 8) & 3))
            } else if action == 2 {
                mode := (prng >> 10) % 3
                if mode == 0 {
                    env.realm.SetAccessCheckHook(none, 0)
                } else if mode == 1 {
                    env.realm.SetAccessCheckHook(some(AttachTestAccessCheck), 0xDEAD)
                } else {
                    env.realm.SetAccessCheckHook(some(AttachTestAccessCheck), 0xA110)
                }
            } else if action == 3 {
                _ = AttachGetNamed(a, &*env, &tbl_get, &head_get, recv, key_atom)
            } else if action == 4 {
                _ = AttachSetNamed(a, &*env, &tbl_set, &head_set, recv, key_atom)
            } else if action == 5 {
                _ = AttachHasKeyed(a, env, &tbl_has, &head_has, recv, key_val)
            } else if action == 6 {
                g_ops: [2]word.Value = [recv, key_val]
                _ = RunIcChain(env, &tbl_get, &head_get, g_ops[..])
            } else if action == 7 {
                s_ops: [3]word.Value = [recv, key_val, word.BoxInt32(Trunc[i32](step))]
                _ = RunIcChain(env, &tbl_set, &head_set, s_ops[..])
            } else if action == 8 {
                h_ops: [2]word.Value = [recv, key_val]
                _ = RunIcChain(env, &tbl_has, &head_has, h_ops[..])
            } else {
                _ = AttachGetKeyed(a, &*env, &tbl_get, &head_get, recv, word.BoxInt32(0))
                _ = AttachSetKeyed(a, &*env, &tbl_set, &head_set, recv, word.BoxInt32(0))
            }
        }
        ck.That(true)
    }).Must()
    Assert(ok)
}

SwapWpInEnv(env: mut runtime.Env, wp_idx: u32, target: word.Value): bool {
    var h := runtime.HeapOf(mut *env.s)
    exotic.WindowProxySwapTarget(mut h, env.ss, wp_idx, target) else {
        return false
    }
    return true
}

AllocWpInEnv(env: mut runtime.Env, wp_sid: u32, wp_rec: &trusted.ShapeRecord): ?u32 {
    var h := runtime.HeapOf(mut *env.s)
    idx := exotic.WindowProxyAlloc(mut h, wp_sid, wp_rec) else {
        return none
    }
    return some(idx)
}

AllocGlobalCellInEnv(env: mut runtime.Env, g_sid: u32, g_rec: &trusted.ShapeRecord): ?u32 {
    var h := runtime.HeapOf(mut *env.s)
    c := closure.NewObjectCell(mut h, g_sid, g_rec, elements.KindNone, closure.NoSlots[..]) else {
        return none
    }
    return some(c.idx)
}

test "L8-27 & L6-28 review: ExecIcStub G1 wraparound/null-idx/exotic guards and secondary-caller WindowProxy forwarding" (sys: &System) {
    ok := WithAttachEnv(sys, fn(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
        rid2 := env.realm.CreateSecondaryRealm(env.ss, none, 0x8000_0002, AttachTestSecret) else {
            FailCk(ck)
            return
        }
        sub2 := env.realm.RealmSubspaceId(rid2).Must()
        ax := env.s.InternBytes(env.atoms, "x".AsBytes()) else {
            FailCk(ck)
            return
        }
        sx := word.EncodeStringUnchecked(ax)

        proto := realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto)
        win_idx := NewPlainObjInSubspace(env, 0, proto) else {
            FailCk(ck)
            return
        }
        win := word.EncodeObjectUnchecked(win_idx)
        _ = runtime.GenericSetNamed(env, win, ax, word.BoxInt32(55), true)

        wp_sid := env.ss.GetOrCreateRootShape(none, exotic.WindowProxyShapeKey(word.Null, 0, 0)) else {
            FailCk(ck)
            return
        }
        wp_rec := env.ss.GetShape(wp_sid)
        wp_idx := AllocWpInEnv(env, wp_sid, &wp_rec) else {
            FailCk(ck)
            return
        }
        wp := word.EncodeObjectUnchecked(wp_idx)

        // WindowProxy with null/non-object [[Window]] must cleanly refuse attachment.
        var tbl_get := ic.StubTable.New(ic.StubKindGet, 16, 256) else {
            FailCk(ck)
            return
        }
        defer { _ = tbl_get.Release() }
        head_null := atomic.Atomic[u32].New(ic.GenericStub)
        ck.That(AttachGetNamed(a, &*env, &tbl_get, &head_null, wp, ax).kind == AttachOutcomeKind.Refused)
        ck.That(SwapWpInEnv(env, wp_idx, win))

        // Crafted SharedArray, SharedStruct, and Proxy objects.
        sa_sid := env.ss.GetOrCreateSharedArrayShape(word.Null) else {
            FailCk(ck)
            return
        }
        sa_rec := env.ss.GetShape(sa_sid)
        sa_idx := exotic.SharedArrayCreate(
            mut *env.s.public,
            env.s.c,
            env.s.tbl,
            env.s.pool,
            mut *env.s.bt,
            mut *env.s.chunks,
            &*env.s.agent_cx,
            sa_sid,
            &sa_rec,
            2,
        ) else {
            FailCk(ck)
            return
        }
        sa_val := word.EncodeObjectUnchecked(sa_idx)

        keys: [1]u32 = [ax]
        ss_sid := env.ss.CreateSharedStructShape(0x4C36_2899, word.Null, keys[..], shape.AttrWritable | shape.AttrEnumerable) else {
            FailCk(ck)
            return
        }
        ss_rec := env.ss.GetShape(ss_sid)
        ss_idx := exotic.SharedStructCreate(
            mut *env.s.public,
            env.s.c,
            env.s.tbl,
            env.s.pool,
            mut *env.s.bt,
            mut *env.s.chunks,
            &*env.s.agent_cx,
            ss_sid,
            &ss_rec,
        ) else {
            FailCk(ck)
            return
        }
        ss_val := word.EncodeObjectUnchecked(ss_idx)

        // WindowProxy pointing to a SharedStruct or GlobalObject or missing property must refuse attachment cleanly.
        ck.That(SwapWpInEnv(env, wp_idx, ss_val))
        ck.That(AttachGetNamed(a, &*env, &tbl_get, &head_null, wp, ax).kind == AttachOutcomeKind.Refused)

        g_sid := env.realm.GlobalShapeId()
        g_rec := env.ss.GetShape(g_sid)
        g_idx := AllocGlobalCellInEnv(env, g_sid, &g_rec) else {
            FailCk(ck)
            return
        }
        ck.That(SwapWpInEnv(env, wp_idx, word.EncodeObjectUnchecked(g_idx)))
        ck.That(AttachGetNamed(a, &*env, &tbl_get, &head_null, wp, ax).kind == AttachOutcomeKind.Refused)

        // Restore Window target and test symmetric cross-realm check from secondary realm rid2 caller.
        ck.That(SwapWpInEnv(env, wp_idx, win))
        _ = sub2
        _ = env.realm.SwitchActiveRealm(rid2).Must()
        head_sec := atomic.Atomic[u32].New(ic.GenericStub)
        ag_sec := AttachGetNamed(a, &*env, &tbl_get, &head_sec, wp, ax)
        ck.That(ag_sec.kind == AttachOutcomeKind.Attached && ag_sec.case_id == 3)
        g_ops: [2]word.Value = [wp, sx]
        ck.That((RunIcChain(env, &tbl_get, &head_sec, g_ops[..]) else { word.Undefined }) == word.BoxInt32(55))
        // Changing rid2 origin_key causes immediate miss on cached stub via denying hook.
        env.realm.SetAccessCheckHook(some(AttachTestAccessCheck), 0xDEAD)
        env.realm.SetOriginKey(99)
        ck.That(RunIcChain(env, &tbl_get, &head_sec, g_ops[..]).IsNone())
        _ = env.realm.SwitchActiveRealm(1).Must()

        // ExecStoreSlotRaw G1 wraparound, unaligned, NullRegion, zero, and WindowProxy rejection.
        ck.That(!ExecStoreSlotRaw(env, win_idx, 0xFFFF_FFFF_FFFF_FFF8, word.BoxInt32(1)))
        ck.That(!ExecStoreSlotRaw(env, win_idx, 17, word.BoxInt32(1)))
        ck.That(!ExecStoreSlotRaw(env, 0, 16, word.BoxInt32(1)))
        ck.That(!ExecStoreSlotRaw(env, 1, 16, word.BoxInt32(1)))
        ck.That(!ExecStoreSlotRaw(env, wp_idx, exotic.OffWindowProxyTarget, win))

        // Crafted ExecIcStub G1 checks: wraparound byte_off, unaligned byte_off, RefIndex==0, non-plain LoadSlot/LoadElems.
        op_guard_obj := StepOpToWireByte(sem.StepOp.GuardObject).Must()
        op_guard_str := StepOpToWireByte(sem.StepOp.GuardString).Must()
        op_guard_shape := StepOpToWireByte(sem.StepOp.GuardShape).Must()
        op_load_shape := StepOpToWireByte(sem.StepOp.LoadShape).Must()
        op_load_slot := StepOpToWireByte(sem.StepOp.LoadSlot).Must()
        op_load_elems := StepOpToWireByte(sem.StepOp.LoadElems).Must()
        op_ret := StepOpToWireByte(sem.StepOp.ReturnVal).Must()

        // 1. LoadSlot on plain object with crafted params (wraparound / unaligned) must return none cleanly.
        wire_slot_ret: [13]u8 = [
            op_guard_obj, 0, 1, WireTagOperand | 0,
            op_load_slot, 1, 2, WireTagReg | 0, WireTagParam | 0,
            op_ret, NoStubReg, 1, WireTagReg | 1,
        ]
        head_bad_off := atomic.Atomic[u32].New(ic.GenericStub)
        p_wrap: [1]u64 = [0xFFFF_FFFF_FFFF_FFF8]
        idx_wrap := tbl_get.Append(&head_bad_off, 0, 3, wire_slot_ret[..], p_wrap[..], 4).Must()
        rec_wrap := tbl_get.Record(idx_wrap)
        ops_win: [2]word.Value = [win, sx]
        ck.That(ExecIcStub(env, &tbl_get, &rec_wrap, ops_win[..]).IsNone())

        p_unalign: [1]u64 = [17]
        head_unalign := atomic.Atomic[u32].New(ic.GenericStub)
        idx_unalign := tbl_get.Append(&head_unalign, 0, 3, wire_slot_ret[..], p_unalign[..], 4).Must()
        rec_unalign := tbl_get.Record(idx_unalign)
        ck.That(ExecIcStub(env, &tbl_get, &rec_unalign, ops_win[..]).IsNone())

        // 2. LoadSlot on SharedArray (off=40) and WindowProxy (bad off=24) must return none.
        p_sa: [1]u64 = [exotic.OffSharedArrayElements]
        head_sa := atomic.Atomic[u32].New(ic.GenericStub)
        idx_sa := tbl_get.Append(&head_sa, 0, 3, wire_slot_ret[..], p_sa[..], 4).Must()
        rec_sa := tbl_get.Record(idx_sa)
        ops_sa: [2]word.Value = [sa_val, sx]
        ck.That(ExecIcStub(env, &tbl_get, &rec_sa, ops_sa[..]).IsNone())

        p_wp_bad: [1]u64 = [24]
        head_wp_bad := atomic.Atomic[u32].New(ic.GenericStub)
        idx_wp_bad := tbl_get.Append(&head_wp_bad, 0, 3, wire_slot_ret[..], p_wp_bad[..], 4).Must()
        rec_wp_bad := tbl_get.Record(idx_wp_bad)
        ck.That(ExecIcStub(env, &tbl_get, &rec_wp_bad, g_ops[..]).IsNone())

        // 3. GuardObject(forged obj idx 0) and GuardString(forged str idx 0) must return none.
        ops_obj0: [2]word.Value = [word.Value(u64(word.HiObject) << 32), sx]
        ck.That(ExecIcStub(env, &tbl_get, &rec_wrap, ops_obj0[..]).IsNone())

        wire_str: [8]u8 = [
            op_guard_str, 0, 1, WireTagOperand | 0,
            op_ret, NoStubReg, 1, WireTagOperand | 0,
        ]
        head_str := atomic.Atomic[u32].New(ic.GenericStub)
        idx_str := tbl_get.Append(&head_str, 0, 2, wire_str[..], p_wrap[0..0], 4).Must()
        rec_str := tbl_get.Record(idx_str)
        ops_str0: [2]word.Value = [word.Value(u64(word.HiString) << 32), sx]
        ck.That(ExecIcStub(env, &tbl_get, &rec_str, ops_str0[..]).IsNone())

        // 4. GuardShape / LoadShape / LoadElems on forged Int32 index 1 (NullRegion) must return none (no HV4 panic).
        op_guard_i32 := StepOpToWireByte(sem.StepOp.GuardInt32).Must()
        wire_gsh: [13]u8 = [
            op_guard_i32, 0, 1, WireTagOperand | 0,
            op_guard_shape, 1, 2, WireTagReg | 0, WireTagParam | 0,
            op_ret, NoStubReg, 1, WireTagReg | 1,
        ]
        head_gsh := atomic.Atomic[u32].New(ic.GenericStub)
        p_sid: [1]u64 = [u64(wp_sid)]
        idx_gsh := tbl_get.Append(&head_gsh, 0, 3, wire_gsh[..], p_sid[..], 4).Must()
        rec_gsh := tbl_get.Record(idx_gsh)
        ops_i1: [2]word.Value = [word.BoxInt32(1), sx]
        ck.That(ExecIcStub(env, &tbl_get, &rec_gsh, ops_i1[..]).IsNone())

        wire_lsh: [12]u8 = [
            op_guard_i32, 0, 1, WireTagOperand | 0,
            op_load_shape, 1, 1, WireTagReg | 0,
            op_ret, NoStubReg, 1, WireTagReg | 1,
        ]
        head_lsh := atomic.Atomic[u32].New(ic.GenericStub)
        idx_lsh := tbl_get.Append(&head_lsh, 0, 3, wire_lsh[..], p_sid[0..0], 4).Must()
        rec_lsh := tbl_get.Record(idx_lsh)
        ck.That(ExecIcStub(env, &tbl_get, &rec_lsh, ops_i1[..]).IsNone())

        wire_lel: [12]u8 = [
            op_guard_obj, 0, 1, WireTagOperand | 0,
            op_load_elems, 1, 1, WireTagReg | 0,
            op_ret, NoStubReg, 1, WireTagReg | 1,
        ]
        head_lel := atomic.Atomic[u32].New(ic.GenericStub)
        idx_lel := tbl_get.Append(&head_lel, 0, 3, wire_lel[..], p_sid[0..0], 4).Must()
        rec_lel := tbl_get.Record(idx_lel)
        ck.That(ExecIcStub(env, &tbl_get, &rec_lel, ops_sa[..]).IsNone())
    }).Must()
    Assert(ok)
}
