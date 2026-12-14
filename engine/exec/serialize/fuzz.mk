// Why: untrusted byte streams passed to StructuredDeserializeBytes must never trigger panics or termination sentinels.
// What: FuzzDeserialize, the fuzz target entry point running arbitrary bytes in a bounded 1 MiB fixed-heap environment.
// How: initializes a minimal ShapeSpace, Realm, and StrHeap inside FixedHeap and verifies every input completes cleanly or throws DataCloneError.

import oct_base.hash
import oct_heap.cx
import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object_bigint = oct_object.bigint
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_platform.vm
import runtime
import std.mem

const FuzzDesHeapBytes: int = 1_048_576
const FuzzDesAgentId: u32 = 1
const FuzzDesSecret: hash.Secret = hash.Secret(k0: 0x4445_5345_5249_414C, k1: 0x4655_5A5A_535A_3631)

struct FuzzDesState {
    ck: string.Checks
    ran: bool
}

/// Fuzz target entry point.
/// Deserializes `data` as untrusted bytes; malformed streams must throw `DataCloneError` (`word.Exc`), never panic.
export FuzzDeserialize(data: []u8) {
    var scratch: [FuzzDesHeapBytes]u8 = [0; FuzzDesHeapBytes]
    fh := mem.FixedHeap.New(mut scratch[0..FuzzDesHeapBytes])
    var a := Arena.NewIn(fh.Alloc()) else {
        return
    }
    defer a.Free()
    var st := FuzzDesState(ck: string.Checks.New(), ran: false)
    string.RunOnHeap(&a, data, FuzzDesSecret, FuzzDeserializeBody, mut st) else {}
    // INVARIANT G1-deserialize: no serialized stream input causes a termination sentinel or check failure.
    Assert(!st.ran || st.ck.AllHeld())
}

FuzzDeserializeBody(
    input: []u8,
    a: &Arena,
    s: mut string.StrHeap,
    henv: &string.HeapEnv,
    st: mut FuzzDesState,
): string.HeapError!void {
    var ss_store := trusted.ClusterTrustedAlloc.New(henv.pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try shape.ShapeSpace.New(henv.pool, &ss_store, 512, 32, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    var talloc := trusted.AgentTrustedAlloc.New(henv.pool, 65_536)
    defer {
        _ = talloc.Release()
    }
    s.agent_cx.agent_id = FuzzDesAgentId
    state := s.state
    var agent := try shape.AgentShapes.New(&talloc, state, FuzzDesAgentId)
    defer agent.Release()
    var cyc := try halo.OldCycle.New(a, henv.pool, FuzzDesAgentId, s.old.SweepEpoch(), 256)
    defer cyc.Release()
    var r1 := try realm.Realm.New(a, &ss, none, 1, 0, FuzzDesAgentId, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), FuzzDesSecret)
    defer r1.Release()
    names := try runtime.InternNames(mut *s, henv.atoms)
    var vs := try stack.VmStack.New(65_536, 4_096)
    defer vs.Release()
    var ct := try trusted.CodeTable.New(64, 64)
    defer ct.Release()
    if !runtime.StartAgentLimits(mut *s.agent_cx, henv.pk, &vs) {
        fail vm.Unsupported
    }
    no_natives: [0]runtime.NativeFn = []
    natives := try runtime.RegisterNatives(mut ct, &no_natives)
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
    try oct_object_bigint.RegisterTypes(mut types)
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
    if !(try FuzzInstallIntrinsics(mut env)) {
        st.ran = true
        st.ck.That(false)
        return
    }
    res := StructuredDeserializeBytes(mut env, input, false)
    st.ran = true
    st.ck.That(res != word.Term)
    if word.IsSentinel(res) {
        st.ck.That(res == word.Exc && word.IsObject(env.s.agent_cx.pending))
    }
}

FuzzInstallIntrinsics(env: mut runtime.Env): string.HeapError!bool {
    op := try FuzzNewPlain(env, realm.ProtoNull)
    if !env.realm.SetIntrinsic(realm.IntrinsicId.ObjectProto, word.EncodeObjectUnchecked(op)) {
        return false
    }
    for id in [
        realm.IntrinsicId.FunctionProto,
        realm.IntrinsicId.StringProto,
        realm.IntrinsicId.NumberProto,
        realm.IntrinsicId.BooleanProto,
        realm.IntrinsicId.BigIntProto,
        realm.IntrinsicId.SymbolProto,
        realm.IntrinsicId.DateProto,
        realm.IntrinsicId.RegExpProto,
        realm.IntrinsicId.MapProto,
        realm.IntrinsicId.SetProto,
        realm.IntrinsicId.ArrayBufferProto,
        realm.IntrinsicId.SharedArrayBufferProto,
        realm.IntrinsicId.DataViewProto,
        realm.IntrinsicId.ArrayBuffer,
        realm.IntrinsicId.ErrorProto,
        realm.IntrinsicId.EvalErrorProto,
        realm.IntrinsicId.RangeErrorProto,
        realm.IntrinsicId.ReferenceErrorProto,
        realm.IntrinsicId.SyntaxErrorProto,
        realm.IntrinsicId.TypeErrorProto,
        realm.IntrinsicId.UriErrorProto,
        realm.IntrinsicId.Int8ArrayProto,
        realm.IntrinsicId.Uint8ArrayProto,
        realm.IntrinsicId.Uint8ClampedArrayProto,
        realm.IntrinsicId.Int16ArrayProto,
        realm.IntrinsicId.Uint16ArrayProto,
        realm.IntrinsicId.Int32ArrayProto,
        realm.IntrinsicId.Uint32ArrayProto,
        realm.IntrinsicId.Float16ArrayProto,
        realm.IntrinsicId.Float32ArrayProto,
        realm.IntrinsicId.Float64ArrayProto,
        realm.IntrinsicId.BigInt64ArrayProto,
        realm.IntrinsicId.BigUint64ArrayProto,
    ] {
        o := try FuzzNewPlain(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto))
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
    return true
}

FuzzNewPlain(env: mut runtime.Env, proto: u64): string.HeapError!u32 {
    sid := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, proto, 4, 0, env.realm.Subspace(), 0))
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := try closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, &closure.NoSlots)
    return o.idx
}
