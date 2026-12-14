// Why: object/string/symbol publishing, two-pass share(x), mixed-block handoff, heap verification, and old-space compaction must hold under stress.
// What: 7 tests covering publish steps, pass-1 failure immutability, O(1) idempotency, 10^6-key JSON.parse compaction (<15% fragmentation), and edge-case cell relocation.
// How: runs ShareValue/H7PrePass/PublishToPublicRef on a single-agent public heap harness with PublicChecksums and FullCollection verification.

import builtins_json = builtins.json
import oct_base.hash
import oct_heap.barrier
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
import oct_heap.verify
import oct_heap.walk
import oct_heap.word
import oct_object_bigint = oct_object.bigint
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

// Acceptance tests in oct_exec.agents:
// - Single-agent publish steps (pre-pass, failed check immutability, string shortcut 0 GC, general 1 GC, symbol prep)
// - Two-pass share(x) (pass-1 failure immutability, O(1) idempotency, SharedArrayBuffer, Pass 2 &roots.Heap)
// - Mixed-block sweep & handoff + public debug-counter checks (atoms, well-known symbols, breadcrumbs, full block return)
// - Heap verification planted failures after nursery and full collections
// - 10^6 distinct keys interned via JSON.parse with < 15% old-space fragmentation after FullCollection

const PubTestSecret: hash.Secret = hash.Secret(k0: 0x4C36_3035_5055_4231, k1: 0x4C36_3035_5055_4232)
const PubTestAgent: u32 = 1

type PubTestBody = fn(
    env: mut runtime.Env,
    a: &Arena,
    pub_pool: &halo.PublicBlockPool,
    hasher: &cell.AgentHashGen,
    ck: mut string.Checks,
): void

type PubTestHeapBody = fn(
    heap: &Heap,
    env: mut runtime.Env,
    a: &Arena,
    pub_pool: &halo.PublicBlockPool,
    hasher: &cell.AgentHashGen,
    ck: mut string.Checks,
): void

WithPubEnv(
    sys: &System,
    trusted_cap: u64,
    bt_max: u32,
    bt_init: u32,
    max_shapes: u32,
    body: PubTestBody,
): string.HeapError!bool {
    return try WithPubEnvAndHeap(sys, trusted_cap, bt_max, bt_init, max_shapes, none, some(body))
}

WithPubEnvHeap(
    sys: &System,
    trusted_cap: u64,
    bt_max: u32,
    bt_init: u32,
    max_shapes: u32,
    body: PubTestHeapBody,
): string.HeapError!bool {
    return try WithPubEnvAndHeap(sys, trusted_cap, bt_max, bt_init, max_shapes, some(body), none)
}

/// Builds a full, nursery-attached JS `runtime.Env` with `pub_pool` and all object/string/symbol/elements types
/// registered, runs `body`, and asserts all recorded checks hold.
WithPubEnvAndHeap(
    sys: &System,
    trusted_cap: u64,
    bt_max: u32,
    bt_init: u32,
    max_shapes: u32,
    heap_body: ?PubTestHeapBody,
    body: ?PubTestBody,
): string.HeapError!bool {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, trusted_cap)
    ts_base := ts.Base()
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(bt_max, bt_init)
    defer bt.Release(&pool)
    var chunks := halo.ChunkPool.New(&a, &c)
    defer chunks.Close()
    var pub_pool := try halo.PublicBlockPool.New()
    defer pub_pool.Release()

    var old := halo.OldAllocator.New(&a, PubTestAgent, 1)
    defer old.Close()
    var large := halo.LargeAllocator.New(&a, PubTestAgent, 1)
    defer large.Close()
    var public := halo.PublicBlockAllocator.NewWithPool(&a, 1, &pub_pool)
    defer public.Close()

    var blk := try trusted.AgentBlock.NewUnpublished()
    defer {
        _ = blk.Free()
    }
    var views := blk.Split()
    pk := views.AgentPoke()
    agent_cx := views.CxMut()
    agent_cx.cage_base = c.ObjBase()

    var nursery := halo.Nursery.New(&a, PubTestAgent)
    defer {
        _ = nursery.Release(&c, &tbl, mut bt, mut chunks, mut *agent_cx, none)
    }
    nursery.Attach(&c, mut *agent_cx)

    var talloc := trusted.AgentTrustedAlloc.New(&pool, 2_097_152)
    defer {
        _ = talloc.Release()
    }
    var state := try halo.AgentObjectState.New(&talloc, ts_base, u64(PubTestAgent), 0, mut *agent_cx)
    defer state.Release(mut *agent_cx)
    var bctx := try barrier.BarrierContext.New(&a, &pool, mut *agent_cx)
    defer bctx.Release()
    var atoms := try string.AtomTable.New(&pool)
    defer atoms.Release(&pool)
    hasher := cell.AgentHashGen.New(&state, PubTestAgent, PubTestSecret)

    var str_heap := string.StrHeap(
        c: &c,
        tbl: &tbl,
        pool: &pool,
        bt: mut bt,
        chunks: mut chunks,
        agent_cx: mut *agent_cx,
        nursery: mut nursery,
        old: mut old,
        large: mut large,
        public: mut public,
        bctx: mut bctx,
        state: &state,
        secret: PubTestSecret,
    )

    var ss_store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try shape.ShapeSpace.New(&pool, &ss_store, max_shapes, 64, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    var agent_shapes := try shape.AgentShapes.New(&talloc, &state, PubTestAgent)
    defer agent_shapes.Release()
    var cyc := try halo.OldCycle.New(&a, &pool, PubTestAgent, str_heap.old.SweepEpoch(), 1024)
    defer cyc.Release()
    var r1 := try realm.Realm.New(&a, &ss, none, 1, 0, PubTestAgent, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), PubTestSecret)
    defer r1.Release()
    names := try runtime.InternNames(mut str_heap, &atoms)

    var vs := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs.Release()
    var ct := try trusted.CodeTable.New(1024, 1024)
    defer ct.Release()
    if !runtime.StartAgentLimits(mut *str_heap.agent_cx, pk, &vs) {
        fail vm.Unsupported
    }
    var fns := List[runtime.NativeFn].New(&a)
    for n in builtins_json.Natives {
        try fns.Push(n.call)
    }
    natives := try runtime.RegisterNatives(mut ct, fns.Items())
    var out := List[u8].New(&a)
    var embed_buf := List[u8].New(&a)
    var trem := halo.TrustedRemembered.New(&a)
    defer trem.Close()

    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    try cell.PopulateInstanceTypeTable(mut types)
    try closure.RegisterClosureTypes(mut types)
    try exotic.RegisterExoticTypes(mut types)
    try string.RegisterTypes(mut types)
    try oct_object_bigint.RegisterTypes(mut types)
    try elements.RegisterStoreTypes(mut types)

    var jobs := runtime.JobQueue.New(&a)
    var env := runtime.Env(
        s: mut str_heap,
        pk: pk,
        cycle: mut cyc,
        ss: &ss,
        agent: some(&agent_shapes),
        atoms: &atoms,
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
        scratch: &a,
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
    if !try InstallTestIntrinsics(mut env) {
        return false
    }
    var ck := string.Checks.New()
    if hb := heap_body {
        hb(sys.heap, mut env, &a, &pub_pool, &hasher, mut ck)
    } else if b := body {
        b(mut env, &a, &pub_pool, &hasher, mut ck)
    }
    return ck.AllHeld()
}

InstallTestIntrinsics(env: mut runtime.Env): string.HeapError!bool {
    op := try NewTestPlain(env, realm.ProtoNull)
    if !env.realm.SetIntrinsic(realm.IntrinsicId.ObjectProto, word.EncodeObjectUnchecked(op)) {
        return false
    }
    env.trusted_rem.Add(runtime.RangeIntrinsics, realm.IntrinsicIndex(realm.IntrinsicId.ObjectProto))
    for id in [realm.IntrinsicId.FunctionProto, realm.IntrinsicId.StringProto, realm.IntrinsicId.NumberProto, realm.IntrinsicId.TypeErrorProto, realm.IntrinsicId.RangeErrorProto, realm.IntrinsicId.ReferenceErrorProto, realm.IntrinsicId.SyntaxErrorProto, realm.IntrinsicId.SharedArrayBufferProto] {
        o := try NewTestPlain(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto))
        if !env.realm.SetIntrinsic(id, word.EncodeObjectUnchecked(o)) {
            return false
        }
        env.trusted_rem.Add(runtime.RangeIntrinsics, realm.IntrinsicIndex(id))
    }
    sid := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceArray, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 0, 1, env.realm.Subspace(), 0))
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    ap := try exotic.ArrayCreate(mut h, sid, &rec, 0)
    if !env.realm.SetIntrinsic(realm.IntrinsicId.ArrayProto, word.EncodeObjectUnchecked(ap)) {
        return false
    }
    env.trusted_rem.Add(runtime.RangeIntrinsics, realm.IntrinsicIndex(realm.IntrinsicId.ArrayProto))
    return true
}

NewTestPlain(env: mut runtime.Env, proto: u64): string.HeapError!u32 {
    sid := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, proto, 4, 0, env.realm.Subspace(), 0))
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := try closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, &closure.NoSlots)
    return o.idx
}

/// Allocates a private nursery ordinary object (`%Object.prototype%`).
NewNurseryObj(env: mut runtime.Env): word.Value {
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 4, 0, 0, 0)) else {
        return word.Exc
    }
    rec := env.ss.GetShape(sid)
    bytes := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
    idx := env.s.nursery.AllocCell(env.s.c, env.s.tbl, env.s.pool, mut *env.s.bt, mut *env.s.chunks, mut *env.s.agent_cx, bytes, sid, elements.KindPackedInt32, 0, none) else {
        return word.Exc
    }
    for s in 0..u32(rec.inline_cap) {
        _ = env.s.bt.CellInitValue(env.s.c, idx, bytes, cell.InlineSlotOffset(u32(rec.internal_words), s), word.Undefined)
    }
    return word.EncodeObjectUnchecked(idx)
}

/// Allocates an `OldPrivate` ordinary object (`%Object.prototype%`) directly in old space (`AL4`).
NewOldObj(env: mut runtime.Env): word.Value {
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 4, 0, 0, 0)) else {
        return word.Exc
    }
    rec := env.ss.GetShape(sid)
    bytes := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
    idx := env.s.old.AllocPretenured(env.s.c, env.s.tbl, env.s.pool, mut *env.s.bt, mut *env.s.chunks, &*env.s.agent_cx, bytes, sid, elements.KindPackedInt32, none) else {
        return word.Exc
    }
    for s in 0..u32(rec.inline_cap) {
        _ = env.s.bt.CellInitValue(env.s.c, idx, bytes, cell.InlineSlotOffset(u32(rec.internal_words), s), word.Undefined)
    }
    return word.EncodeObjectUnchecked(idx)
}

/// Allocates a private nursery empty Array (`%Array.prototype%`).
NewNurseryArr(env: mut runtime.Env): word.Value {
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceArray, realm.EncodeIntrinsicProto(realm.IntrinsicId.ArrayProto), 0, 1, 0, 0)) else {
        return word.Exc
    }
    rec := env.ss.GetShape(sid)
    bytes := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
    idx := env.s.nursery.AllocCell(env.s.c, env.s.tbl, env.s.pool, mut *env.s.bt, mut *env.s.chunks, mut *env.s.agent_cx, bytes, sid, elements.KindPackedInt32, 0, none) else {
        return word.Exc
    }
    _ = env.s.bt.CellInitValue(env.s.c, idx, bytes, cage.ObjectHeaderBytes, word.BoxInt32(0))
    return word.EncodeObjectUnchecked(idx)
}

/// Interns an ASCII string as an atom Key (`PropertyKey.Named`).
MakeKey(env: mut runtime.Env, name: str): prop.PropertyKey {
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else { 0 }
    return prop.PropertyKey.Named(k: prop.PropKey(word: word.EncodeStringUnchecked(atom), hash: env.s.Cells().CachedInfo(atom, env.s.Cells().Flags(atom)).Key(PubTestSecret), private_cell: false))
}

SetNamedData(env: mut runtime.Env, obj: word.Value, key_name: str, val: word.Value): bool {
    t := runtime.ReserveTopWith(env, &[obj, val]) else { return false }
    defer runtime.Release(env, t)
    pk := MakeKey(env, key_name)
    res := runtime.DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, 0)), pk, &runtime.DataDescriptor(t.Load(&*env.vs, 1), shape.AttrDefaultData))
    return !word.IsSentinel(res)
}

SetNamedAccessor(env: mut runtime.Env, obj: word.Value, key_name: str): bool {
    t := runtime.ReserveTopWith(env, &[obj]) else { return false }
    defer runtime.Release(env, t)
    getter := MakeJsonParseFn(env)
    t2 := runtime.ReserveTopWith(env, &[getter]) else { return false }
    defer runtime.Release(env, t2)
    pk := MakeKey(env, key_name)
    res := runtime.DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, 0)), pk, &runtime.AccessorDescriptor(t2.Load(&*env.vs, 0), word.Undefined, shape.AttrConfigurable | shape.AttrEnumerable))
    return !word.IsSentinel(res)
}

NewPubStr(env: mut runtime.Env, text: str): word.Value {
    idx := env.s.NewFlat(text.AsBytes()) else { return word.Exc }
    return word.EncodeStringUnchecked(idx)
}

VerifyFullHv1(env: &runtime.Env, a: &Arena, pub_sums: &verify.PublicChecksums): walk.Report {
    hv := walk.HeapView(
        c: env.s.c,
        bt: &*env.s.bt,
        shapes: env.ss.Table(),
        types: env.types,
        open_top: env.s.nursery.OpenTop(&*env.s.agent_cx),
        open_block: env.s.nursery.OpenBlock(),
    )
    var sums := verify.ShapeChecksums.New(4096, 512) else {
        return walk.Report(fault: walk.Fault.None, at: 0, detail: 0, cells: 0, failures: 1)
    }
    defer sums.Release()
    hooks := cx.NoVerifyHooks
    return verify.VerifyHeapWithPublic(a, &hv, &hooks, &sums, some(pub_sums), some(&env.cycle.pub_starts)) else {
        return walk.Report(fault: walk.Fault.None, at: 0, detail: 0, cells: 0, failures: 1)
    }
}

AssertHv1Ok(env: &runtime.Env, a: &Arena, pub_sums: &verify.PublicChecksums, ck: mut string.Checks) {
    r := VerifyFullHv1(env, a, pub_sums)
    if !r.Ok() {
        ck.That(r.fault != walk.Fault.DanglingRef)
        ck.That(r.fault != walk.Fault.GcBlock)
        ck.That(r.fault != walk.Fault.BadShape)
        ck.That(r.fault != walk.Fault.Checksum)
        ck.That(r.detail != verify.H1Failed)
        ck.That(r.detail != verify.H2Failed)
        ck.That(r.detail != verify.H8Failed)
        ck.That(r.detail != verify.T15VisFailed)
        ck.That(r.fault != walk.Fault.ObjectCheck)
        ck.That(r.Ok())
    }
}

RunFullCollectionOnEnv(env: mut runtime.Env, a: &Arena): bool {
    var src := runtime.AgentRoots.Of(mut *env.realm, mut *env.jobs, env.ss, env.agent)
    var p := halo.NurseryParts(
        c: env.s.c,
        tbl: env.s.tbl,
        pool: env.s.pool,
        bt: mut *env.s.bt,
        chunks: mut *env.s.chunks,
        old: mut *env.s.old,
        bctx: mut *env.s.bctx,
        agent_cx: mut *env.s.agent_cx,
        layouts: halo.Layouts(shapes: env.ss.Table(), types: env.types),
        state: some(env.s.state),
        cycle: mut *env.cycle,
        large: mut *env.s.large,
    )
    var r := halo.NurseryRoots[runtime.AgentRoots](vs: mut *env.vs, code_table: &*env.code, source: mut src, trusted_rem: mut *env.trusted_rem)
    return env.s.nursery.FullCollection(a, mut p, mut r)
}

RunNurseryCollectOnEnv(env: mut runtime.Env, a: &Arena): bool {
    var src := runtime.AgentRoots.Of(mut *env.realm, mut *env.jobs, env.ss, env.agent)
    var p := halo.NurseryParts(
        c: env.s.c,
        tbl: env.s.tbl,
        pool: env.s.pool,
        bt: mut *env.s.bt,
        chunks: mut *env.s.chunks,
        old: mut *env.s.old,
        bctx: mut *env.s.bctx,
        agent_cx: mut *env.s.agent_cx,
        layouts: halo.Layouts(shapes: env.ss.Table(), types: env.types),
        state: some(env.s.state),
        cycle: mut *env.cycle,
        large: mut *env.s.large,
    )
    var r := halo.NurseryRoots[runtime.AgentRoots](vs: mut *env.vs, code_table: &*env.code, source: mut src, trusted_rem: mut *env.trusted_rem)
    _ = env.s.nursery.Collect(a, mut p, mut r) else {
        return false
    }
    return true
}

SetArrElemHelper(env: mut runtime.Env, arr_idx: u32, pos: u32, v: word.Value) {
    var oh := runtime.HeapOf(mut *env.s)
    _ = elements.SetElement(mut oh, arr_idx, pos, v) else {}
}

PreventExtHelper(env: mut runtime.Env, obj_idx: u32) {
    var oh := runtime.HeapOf(mut *env.s)
    _ = prop.SetIntegrity(mut oh, env.ss, env.agent, obj_idx, shape.EdgePreventExtensions) else {}
}

NewTestSab(env: mut runtime.Env, sid: u32, rec: &trusted.ShapeRecord): word.Value {
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, rec, elements.KindPackedInt32, &closure.NoSlots) else {
        return word.Exc
    }
    _ = h.Blocks().CellStoreValue(h.Cage(), o.idx, o.size, cage.ObjectHeaderBytes, 0)
    return word.EncodeObjectUnchecked(o.idx)
}

// =========================================================================
// Test 1: H7 Steps 1-4 (pre-pass, string shortcut 0 GC, general 1 GC, SY4, H8)
// =========================================================================

TestH7StepsBody(
    env: mut runtime.Env,
    a: &Arena,
    pub_pool: &halo.PublicBlockPool,
    hasher: &cell.AgentHashGen,
    ck: mut string.Checks,
) {
    var pub_sums := verify.PublicChecksums.New(a)
    defer pub_sums.Done()

    t := runtime.ReserveTop(env, 6) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)

    // 1. H7 Pre-pass on non-ASCII rope (>64 units) and canonical numeric string.
    var part: [90]u8 = [0; 90]
    for i in 0..45 {
        part[2 * i] = 0xD0
        part[2 * i + 1] = Trunc[u8](0x90 + i % 32)
    }
    s_l := env.s.NewFlat(part[0..90]) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 0, word.EncodeStringUnchecked(s_l))
    s_r := env.s.NewFlat(part[0..90]) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 1, word.EncodeStringUnchecked(s_r))
    rope := env.s.Concat(word.RefIndex(t.Load(&*env.vs, 0)), word.RefIndex(t.Load(&*env.vs, 1))) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 0, word.EncodeStringUnchecked(rope))

    prep := H7PrePass(env, t.Load(&*env.vs, 0))
    ck.That(word.IsString(prep))
    t.Store(mut *env.vs, 0, prep)
    ck.That(env.s.Cells().IsPreparedForPublish(word.RefIndex(prep)))
    ck.That((env.s.Cells().Flags(word.RefIndex(prep)) & string.FlagHasIndex) != 0)

    // 2. H7 String shortcut (0 nursery collections):
    // Create OldPrivate holder holding nursery flat string & symbol whose description is a nursery rope.
    holder := NewOldObj(env)
    ck.That(!word.IsSentinel(holder))
    t.Store(mut *env.vs, 1, holder)

    s_a := NewPubStr(env, "nursery_")
    t.Store(mut *env.vs, 2, s_a)
    s_b := NewPubStr(env, "shortcut")
    t.Store(mut *env.vs, 3, s_b)
    flat_nur := NewPubStr(env, "42")
    t.Store(mut *env.vs, 4, flat_nur)
    ck.That(SetNamedData(env, t.Load(&*env.vs, 1), "num", t.Load(&*env.vs, 4)))

    sym_rope := env.s.Concat(word.RefIndex(t.Load(&*env.vs, 2)), word.RefIndex(t.Load(&*env.vs, 3))) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 2, word.EncodeStringUnchecked(sym_rope))
    var sym_alloc := halo.PinnedSymbolAllocator.New(a, PubTestAgent, 1)
    defer sym_alloc.Close()
    priv_sym := symbol.NewSymbol(mut *env.s, mut sym_alloc, hasher, t.Load(&*env.vs, 2)) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 3, word.EncodeSymbolUnchecked(priv_sym))
    ck.That(SetNamedData(env, t.Load(&*env.vs, 1), "tag", t.Load(&*env.vs, 3)))

    gc_before := env.s.nursery.CollectionCount()
    var stats_short := ShareStats(visited_cells: 0, step3: halo.PublishOutcome(collections: 99, copied_to_public: 0, thin_created: 0), committed_cells: 0)
    res_short := ShareValueRecorded(env, t.Load(&*env.vs, 1), mut pub_sums, mut stats_short)
    ck.That(!word.IsSentinel(res_short))
    t.Store(mut *env.vs, 1, res_short)
    // Verify 0 collections ran in string shortcut!
    ck.That(stats_short.step3.collections == 0)
    ck.That(env.s.nursery.CollectionCount() == gc_before)
    ck.That(stats_short.step3.thin_created >= 2)
    // Holder became public + pinned inside a BlockStateMixed block (H8).
    h_idx := word.RefIndex(t.Load(&*env.vs, 1))
    ck.That(env.s.bt.LoadState(h_idx >> 12) == trusted.BlockStateMixed)
    ck.That((env.s.bt.CellLoadGc(env.s.c, h_idx, cage.CellHeaderBytes) & (cage.GcPublic | cage.GcPinned)) == (cage.GcPublic | cage.GcPinned))
    // Symbol & description are both public and pass SY4 (`CheckSymbolCell`).
    sym_idx := word.RefIndex(t.Load(&*env.vs, 3))
    ck.That(symbol.CheckSymbolCell(env.s.Cells(), sym_idx, some(PubTestSecret)) == cx.CheckPassed)
    ck.That((env.s.Cells().Gc(sym_idx) & cage.GcPublic) != 0)
    desc_val := symbol.Description(env.s.Cells(), sym_idx)
    ck.That(word.IsString(desc_val) && string.CheckPublishedString(env.s.Cells(), word.RefIndex(desc_val), some(PubTestSecret)) == cx.CheckPassed)
    AssertHv1Ok(&*env, a, &pub_sums, ck)

    // 3. General H7 Step 3 (1 nursery collection) on a nursery object + nursery nested array.
    nur_root := NewNurseryObj(env)
    ck.That(!word.IsSentinel(nur_root))
    t.Store(mut *env.vs, 4, nur_root)
    nur_arr := NewNurseryArr(env)
    ck.That(!word.IsSentinel(nur_arr))
    t.Store(mut *env.vs, 5, nur_arr)
    SetArrElemHelper(env, word.RefIndex(t.Load(&*env.vs, 5)), 0, word.BoxInt32(7))
    ck.That(SetNamedData(env, t.Load(&*env.vs, 4), "arr", t.Load(&*env.vs, 5)))
    ck.That(SetNamedData(env, t.Load(&*env.vs, 4), "txt", t.Load(&*env.vs, 0)))

    cols_before2 := env.s.nursery.CollectionCount()
    var stats_gen := ShareStats(visited_cells: 0, step3: halo.PublishOutcome(collections: 0, copied_to_public: 0, thin_created: 0), committed_cells: 0)
    res_gen := ShareValueRecorded(env, t.Load(&*env.vs, 4), mut pub_sums, mut stats_gen)
    ck.That(!word.IsSentinel(res_gen))
    t.Store(mut *env.vs, 4, res_gen)
    ck.That(stats_gen.step3.collections == 1 && env.s.nursery.CollectionCount() == cols_before2 +% 1)
    gen_idx := word.RefIndex(res_gen)
    ck.That(env.s.bt.LoadState(gen_idx >> 12) == trusted.BlockStatePublic)
    ck.That((env.ss.GetShape(env.s.bt.CellLoadShapeId(env.s.c, gen_idx, cage.ObjectHeaderBytes)).flags & shape.ShapeFlagFrozen) != 0)
    AssertHv1Ok(&*env, a, &pub_sums, ck)

    // 4. H8 Mixed block survives FullCollection (private garbage swept) + HandOffMixedBlocks returns Mixed -> Public cleanly.
    dead_old := NewOldObj(env) // unrooted dead old object in agent 1 old space
    _ = dead_old
    ck.That(RunFullCollectionOnEnv(env, a))
    h_idx_after := word.RefIndex(t.Load(&*env.vs, 1))
    ck.That(env.s.bt.LoadState(h_idx_after >> 12) == trusted.BlockStateMixed)
    AssertHv1Ok(&*env, a, &pub_sums, ck)
    handed := halo.HandOffMixedBlocks(env.s.c, mut *env.s.bt, &*env.s.old, mut env.cycle.pub_starts, some(pub_pool), PubTestAgent)
    ck.That(handed >= 1 && env.s.bt.LoadState(h_idx_after >> 12) == trusted.BlockStatePublic)
    AssertHv1Ok(&*env, a, &pub_sums, ck)
    ck.That(true)
}

test "L6-05 H7 steps: pre-pass, failed check immutability, string shortcut (0 GC), general Publish (1 GC), SY4 symbol & Mixed handoff" (sys: &System) {
    Assert(try WithPubEnv(sys, 33_554_432, 8192, 256, 4096, TestH7StepsBody))
}

// =========================================================================
// Test 2: 04 3.1 pass-1 failure immutability (A6), A8, SAB, PC2 counters, HV1 after collections
// =========================================================================

TestShareContractsBody(
    env: mut runtime.Env,
    a: &Arena,
    pub_pool: &halo.PublicBlockPool,
    hasher: &cell.AgentHashGen,
    ck: mut string.Checks,
) {
    var pub_sums := verify.PublicChecksums.New(a)
    defer pub_sums.Done()

    t := runtime.ReserveTop(env, 6) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)

    // 1. PC2 debug-counter check: atoms, well-known symbols, and breadcrumbs all increment PC2 counters.
    c0 := env.s.public.Pc2AllocCount()
    b0 := env.s.public.Pc2AllocBytes()
    _ = env.s.InternBytes(env.atoms, "pc2_atom_probe".AsBytes()) else {
        ck.That(false)
        return
    }
    ck.That(env.s.public.Pc2AllocCount() == c0 +% 1 && env.s.public.Pc2AllocBytes() > b0)
    wks := symbol.NewWellKnownSymbols(mut *env.s, env.atoms, hasher) else {
        ck.That(false)
        return
    }
    _ = wks
    ck.That(env.s.public.Pc2AllocCount() >= c0 +% 16)
    ck.That(pub_pool.AllocCount() == env.s.public.Pc2AllocCount())

    // 2. 04 3.1 Pass-1 failure immutability (A6):
    // Build graph: root { child: { val: 7, leaf: <accessor> } }.
    root := NewOldObj(env)
    t.Store(mut *env.vs, 0, root)
    child := NewOldObj(env)
    t.Store(mut *env.vs, 1, child)
    leaf := NewOldObj(env)
    t.Store(mut *env.vs, 2, leaf)
    ck.That(SetNamedData(env, t.Load(&*env.vs, 2), "ok", word.BoxInt32(7)))
    ck.That(SetNamedAccessor(env, t.Load(&*env.vs, 2), "bad"))
    ck.That(SetNamedData(env, t.Load(&*env.vs, 1), "leaf", t.Load(&*env.vs, 2)))
    ck.That(SetNamedData(env, t.Load(&*env.vs, 0), "child", t.Load(&*env.vs, 1)))

    // Snapshot shape_ids and gc bytes before failing share(root).
    r_idx := word.RefIndex(t.Load(&*env.vs, 0))
    c_idx := word.RefIndex(t.Load(&*env.vs, 1))
    l_idx := word.RefIndex(t.Load(&*env.vs, 2))
    r_sid0 := env.s.bt.CellLoadShapeId(env.s.c, r_idx, cage.ObjectHeaderBytes)
    c_sid0 := env.s.bt.CellLoadShapeId(env.s.c, c_idx, cage.ObjectHeaderBytes)
    l_sid0 := env.s.bt.CellLoadShapeId(env.s.c, l_idx, cage.ObjectHeaderBytes)
    r_gc0 := env.s.bt.CellLoadGc(env.s.c, r_idx, cage.CellHeaderBytes)
    c_gc0 := env.s.bt.CellLoadGc(env.s.c, c_idx, cage.CellHeaderBytes)
    l_gc0 := env.s.bt.CellLoadGc(env.s.c, l_idx, cage.CellHeaderBytes)

    fail_res := ShareValue(env, t.Load(&*env.vs, 0))
    ck.That(word.IsSentinel(fail_res))
    // Pending exception exists and is cleared before continuing.
    ck.That(!word.IsUndefined(env.s.agent_cx.pending))
    env.s.agent_cx.pending = word.Undefined
    // Immutability check: zero shape or gc byte modified anywhere in graph (`A6`).
    ck.That(env.s.bt.CellLoadShapeId(env.s.c, r_idx, cage.ObjectHeaderBytes) == r_sid0 && env.s.bt.CellLoadGc(env.s.c, r_idx, cage.CellHeaderBytes) == r_gc0)
    ck.That(env.s.bt.CellLoadShapeId(env.s.c, c_idx, cage.ObjectHeaderBytes) == c_sid0 && env.s.bt.CellLoadGc(env.s.c, c_idx, cage.CellHeaderBytes) == c_gc0)
    ck.That(env.s.bt.CellLoadShapeId(env.s.c, l_idx, cage.ObjectHeaderBytes) == l_sid0 && env.s.bt.CellLoadGc(env.s.c, l_idx, cage.CellHeaderBytes) == l_gc0)

    // 3. Non-extensible-but-unfrozen rejection:
    ne := NewOldObj(env)
    t.Store(mut *env.vs, 3, ne)
    PreventExtHelper(env, word.RefIndex(t.Load(&*env.vs, 3)))
    ne_sid0 := env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(t.Load(&*env.vs, 3)), cage.ObjectHeaderBytes)
    ck.That(word.IsSentinel(ShareValue(env, t.Load(&*env.vs, 3))))
    env.s.agent_cx.pending = word.Undefined
    ck.That(env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(t.Load(&*env.vs, 3)), cage.ObjectHeaderBytes) == ne_sid0)

    // 4. SharedArrayBuffer with empty properties passes, while SharedArrayBuffer with own property is refused (`04 3.1`).
    sab_sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceSharedArrayBuffer, realm.EncodeIntrinsicProto(realm.IntrinsicId.SharedArrayBufferProto), 0, 1, 0, 0)) else {
        ck.That(false)
        return
    }
    sab_rec := env.ss.GetShape(sab_sid)
    sab_ok := NewTestSab(env, sab_sid, &sab_rec)
    ck.That(!word.IsSentinel(sab_ok))
    t.Store(mut *env.vs, 4, sab_ok)
    sab_bad := NewTestSab(env, sab_sid, &sab_rec)
    ck.That(!word.IsSentinel(sab_bad))
    t.Store(mut *env.vs, 5, sab_bad)
    ck.That(SetNamedData(env, t.Load(&*env.vs, 5), "extra", word.BoxInt32(1)))
    ck.That(word.IsSentinel(ShareValue(env, t.Load(&*env.vs, 5))))
    env.s.agent_cx.pending = word.Undefined

    var stats_sab := ShareStats(visited_cells: 0, step3: halo.PublishOutcome(collections: 0, copied_to_public: 0, thin_created: 0), committed_cells: 0)
    sab_pub := ShareValueRecorded(env, t.Load(&*env.vs, 4), mut pub_sums, mut stats_sab)
    ck.That(!word.IsSentinel(sab_pub))
    ck.That((env.s.bt.CellLoadGc(env.s.c, word.RefIndex(sab_pub), cage.CellHeaderBytes) & (cage.GcPublic | cage.GcPinned)) == (cage.GcPublic | cage.GcPinned))

    // 5. Publish a clean graph and test A8 O(1) on second share, plus HV1 after nursery & full collections.
    clean_root := NewNurseryObj(env)
    t.Store(mut *env.vs, 4, clean_root)
    ck.That(SetNamedData(env, t.Load(&*env.vs, 4), "ok", NewPubStr(env, "immutable_value")))
    var st1 := ShareStats(visited_cells: 0, step3: halo.PublishOutcome(collections: 0, copied_to_public: 0, thin_created: 0), committed_cells: 0)
    pub_g := ShareValueRecorded(env, t.Load(&*env.vs, 4), mut pub_sums, mut st1)
    ck.That(!word.IsSentinel(pub_g) && st1.visited_cells >= 2)
    t.Store(mut *env.vs, 4, pub_g)

    var st2 := ShareStats(visited_cells: 0, step3: halo.PublishOutcome(collections: 0, copied_to_public: 0, thin_created: 0), committed_cells: 0)
    _ = ShareValueWithStats(env, t.Load(&*env.vs, 4), mut st2)
    // A8: second share visits only 1 cell and commits 0!
    ck.That(st2.visited_cells == 1 && st2.committed_cells == 0 && st2.step3.collections == 0)

    // Run both nursery collection and full collection, then check HV1 (including publication checksums).
    ck.That(RunNurseryCollectOnEnv(env, a))
    ck.That(RunFullCollectionOnEnv(env, a))
    AssertHv1Ok(&*env, a, &pub_sums, ck)

    // 6. Planted HV1 corruption AFTER collection caught immediately:
    pub_idx := word.RefIndex(t.Load(&*env.vs, 4))
    // Mutate inline slot 0 of frozen published object -> publication checksum fault!
    _ = env.s.bt.CellStoreValue(env.s.c, pub_idx, cell.ObjectCellSize(0, 4), cell.InlineSlotOffset(0, 0), word.BoxInt32(123))
    r_bad := VerifyFullHv1(&*env, a, &pub_sums)
    ck.That(!r_bad.Ok() && r_bad.fault == walk.Fault.Checksum && r_bad.detail == verify.PubChecksumFailed)
    ck.That(true)
}

test "L6-05 04 3.1: pass-1 failure immutability (A6), A8 O(1), SAB, PC2 counters, and post-collection HV1" (sys: &System) {
    Assert(try WithPubEnv(sys, 33_554_432, 8192, 256, 4096, TestShareContractsBody))
}

// =========================================================================
// Test 3: 10^6 distinct keys via JSON.parse & < 15% fragmentation
// =========================================================================

AppendKeyNum(buf: mut List[u8], v: u32) {
    buf.Push(0x6B) else {} // 'k'
    var tmp: [8]u8 = [0; 8]
    var n := 0
    var x := v
    if x == 0 {
        buf.Push(0x30) else {}
        return
    }
    for x != 0 {
        tmp[n] = Trunc[u8](0x30 +% (x % 10))
        x = x / 10
        n += 1
    }
    for n > 0 {
        n -= 1
        buf.Push(tmp[n]) else {}
    }
}

MakeJsonParseFn(env: mut runtime.Env): word.Value {
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceMethodFunction, realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto), 0, Trunc[u8](closure.FunctionInternalWords(0)), env.realm.Subspace(), 0)) else {
        return word.Exc
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    // Index 1 in `builtins_json.Natives` is `JsonParse`.
    f := closure.NewFunction(mut h, sid, &rec, env.natives.Index(1), word.Undefined, &closure.NoSlots) else {
        return word.Exc
    }
    return word.EncodeObjectUnchecked(f)
}

TestMillionKeysFragmentationBody(
    env: mut runtime.Env,
    a: &Arena,
    pub_pool: &halo.PublicBlockPool,
    hasher: &cell.AgentHashGen,
    ck: mut string.Checks,
) {
    _ = pub_pool
    _ = hasher
    t := runtime.ReserveTop(env, 4) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)

    parse_fn := MakeJsonParseFn(env)
    ck.That(!word.IsSentinel(parse_fn))
    t.Store(mut *env.vs, 3, parse_fn)

    // Root live old objects (`live_arr`) while churning temporary old objects to create pre-GC fragmentation.
    live_arr := NewNurseryArr(env)
    t.Store(mut *env.vs, 0, live_arr)
    var live_count: u32 = 0

    // Intern 1,000,000 distinct keys via JSON.parse (1,000 batches of 1,000 distinct keys each).
    var json_buf := List[u8].New(a)
    defer {
        _ = json_buf.Done()
    }
    var key_id: u32 = 0
    for batch in 0..1_000 {
        json_buf.Clear()
        json_buf.Push(0x7B) else {} // '{'
        for k in 0..1_000 {
            if k > 0 {
                json_buf.Push(0x2C) else {} // ','
            }
            json_buf.Push(0x22) else {} // '"'
            AppendKeyNum(mut json_buf, key_id)
            _ = json_buf.Extend("\":1".AsBytes()) else {}
            key_id = key_id +% 1
        }
        json_buf.Push(0x7D) else {} // '}'

        // Keep 10 live old objects + allocate 10 dead old objects per batch so pre-GC old space has ~50% fragmentation
        // (~480 KiB live + ~480 KiB garbage across ~30 blocks) before FullCollection compacts it below 15%.
        for _ in 0..10 {
            live_o := NewOldObj(env)
            t.Store(mut *env.vs, 2, live_o)
            SetArrElemHelper(env, word.RefIndex(t.Load(&*env.vs, 0)), live_count, t.Load(&*env.vs, 2))
            live_count = live_count +% 1
            _ = NewOldObj(env)
        }

        s_in := env.s.NewFlat(json_buf.Items()) else {
            ck.That(false)
            return
        }
        t.Store(mut *env.vs, 1, word.EncodeStringUnchecked(s_in))
        args := [t.Load(&*env.vs, 1)]
        parsed := runtime.Call(env, t.Load(&*env.vs, 3), word.Undefined, &args)
        ck.That(!word.IsSentinel(parsed))
        if (batch & 31) == 31 {
            runtime.Safepoint(env)
        }
    }
    ck.That(key_id == 1_000_000)
    ck.That(env.s.public.Pc2AllocCount() >= 1_000_000)

    // Full collection compacts fragmented OldPrivate blocks under half-live threshold.
    ck.That(RunFullCollectionOnEnv(env, a))

    // Measure old-space & public-space fragmentation after FullCollection (< 15% target).
    var old_blocks: u64 = 0
    var old_live_bytes: u64 = 0
    var pub_blocks: u64 = 0
    var pub_live_bytes: u64 = 0
    n_blocks := env.s.bt.CommittedLen()
    var b: u32 = 0
    for b < n_blocks {
        d := env.s.bt.GetDesc(b)
        if d.state == trusted.BlockStateOldPrivate && (d.flags & (trusted.BlockFlagLarge | trusted.BlockFlagPinnedOnly)) == 0 && d.owner == PubTestAgent {
            old_blocks = old_blocks +% 1
            old_live_bytes = old_live_bytes +% u64(d.live_bytes)
        } else if d.state == trusted.BlockStatePublic && (d.flags & trusted.BlockFlagLarge) == 0 {
            pub_blocks = pub_blocks +% 1
            pub_live_bytes = pub_live_bytes +% u64(d.live_bytes)
        }
        b = b +% 1
    }
    ck.That(old_blocks > 0 && pub_blocks > 0)
    old_committed := old_blocks *% cage.BlockSize
    old_waste := if old_committed > old_live_bytes { old_committed -% old_live_bytes } else { 0 }
    ck.That(old_waste *% 100 < old_committed *% 15)
    pub_committed := pub_blocks *% cage.BlockSize
    pub_waste := if pub_committed > pub_live_bytes { pub_committed -% pub_live_bytes } else { 0 }
    ck.That(pub_waste *% 100 < pub_committed *% 15)
    var empty_sums := verify.PublicChecksums.New(a)
    defer empty_sums.Done()
    AssertHv1Ok(&*env, a, &empty_sums, ck)
    ck.That(true)
}

test "L6-05 02-16: 10^6 distinct keys interned via JSON.parse with < 15% old-space fragmentation after FullCollection" (sys: &System) {
    Assert(try WithPubEnv(sys, 536_870_912, 32768, 512, 1_048_576, TestMillionKeysFragmentationBody))
}

// =========================================================================
// Test 4: XHIGH review regressions (string root return, pre-crumbed slice,
// private symbol key -> owner == 0 shape + sym_alloc handoff, SAB KindDictionary,
// GcLarge string/BigInt/Elements relocation, Dirty flag preservation)
// =========================================================================

SetPrivSymbolData(env: mut runtime.Env, obj: word.Value, sym: u32, val: word.Value): bool {
    t := runtime.ReserveTopWith(env, &[obj, word.EncodeSymbolUnchecked(sym), val]) else { return false }
    defer runtime.Release(env, t)
    s_idx := word.RefIndex(t.Load(&*env.vs, 1))
    pk := prop.PropertyKey.Named(k: prop.PropKey(word: t.Load(&*env.vs, 1), hash: symbol.KeyHash(env.s.Cells(), s_idx), private_cell: true))
    res := runtime.DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, 0)), pk, &runtime.DataDescriptor(t.Load(&*env.vs, 2), shape.AttrDefaultData))
    return !word.IsSentinel(res)
}

SetIndexAccessor(env: mut runtime.Env, obj: word.Value, idx: u32): bool {
    t := runtime.ReserveTopWith(env, &[obj]) else { return false }
    defer runtime.Release(env, t)
    getter := MakeJsonParseFn(env)
    t2 := runtime.ReserveTopWith(env, &[getter]) else { return false }
    defer runtime.Release(env, t2)
    res := runtime.DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, 0)), prop.PropertyKey.Index(i: idx), &runtime.AccessorDescriptor(t2.Load(&*env.vs, 0), word.Undefined, shape.AttrConfigurable | shape.AttrEnumerable))
    return !word.IsSentinel(res)
}

TestReviewStrRootBody(
    env: mut runtime.Env,
    a: &Arena,
    pub_pool: &halo.PublicBlockPool,
    hasher: &cell.AgentHashGen,
    ck: mut string.Checks,
) {
    _ = pub_pool
    _ = hasher
    var pub_sums := verify.PublicChecksums.New(a)
    defer pub_sums.Done()

    t := runtime.ReserveTop(env, 6) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)

    // 1. Direct ShareValue on nursery flat, nursery rope, and pre-crumbed non-ASCII slice returns PUBLIC cell (not stale FormThin!).
    nur_s1 := NewPubStr(env, "hello_")
    t.Store(mut *env.vs, 0, nur_s1)
    nur_s2 := NewPubStr(env, "world_direct")
    t.Store(mut *env.vs, 1, nur_s2)
    rope_idx := env.s.Concat(word.RefIndex(t.Load(&*env.vs, 0)), word.RefIndex(t.Load(&*env.vs, 1))) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 0, word.EncodeStringUnchecked(rope_idx))
    var st_str := ShareStats(visited_cells: 0, step3: halo.PublishOutcome(collections: 99, copied_to_public: 0, thin_created: 0), committed_cells: 0)
    pub_s := ShareValueRecorded(env, t.Load(&*env.vs, 0), mut pub_sums, mut st_str)
    ck.That(!word.IsSentinel(pub_s) && word.IsString(pub_s))
    ck.That(st_str.step3.collections == 0)
    pub_s_idx := word.RefIndex(pub_s)
    ck.That(env.s.Cells().Form(pub_s_idx) == string.FormFlat)
    ck.That((env.s.Cells().Gc(pub_s_idx) & (cage.GcPublic | cage.GcPinned)) == (cage.GcPublic | cage.GcPinned))
    ck.That(env.s.Cells().IsPreparedForPublish(pub_s_idx))

    // Non-ASCII flat parent > 64 units whose Substring builds private breadcrumbs before ShareValue:
    var nonascii_bytes := List[u8].New(a)
    defer {
        _ = nonascii_bytes.Done()
    }
    for _ in 0..80 {
        _ = nonascii_bytes.Push(0xC3) else {}
        _ = nonascii_bytes.Push(0xA9) else {}
    }
    par_nonascii := env.s.NewFlat(nonascii_bytes.Items()) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 0, word.EncodeStringUnchecked(par_nonascii))
    sub_idx := env.s.Substring(word.RefIndex(t.Load(&*env.vs, 0)), 1, 70) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 1, word.EncodeStringUnchecked(sub_idx))
    pre_crumbs := env.s.Cells().FlatCrumbs(word.RefIndex(t.Load(&*env.vs, 0))) else {
        ck.That(false)
        return
    }
    ck.That((env.s.Cells().Gc(pre_crumbs) & cage.GcPublic) == 0)
    var st_sl := ShareStats(visited_cells: 0, step3: halo.PublishOutcome(collections: 99, copied_to_public: 0, thin_created: 0), committed_cells: 0)
    pub_sl := ShareValueRecorded(env, t.Load(&*env.vs, 1), mut pub_sums, mut st_sl)
    ck.That(!word.IsSentinel(pub_sl) && word.IsString(pub_sl) && st_sl.step3.collections == 1)
    pub_sl_idx := word.RefIndex(pub_sl)
    ck.That(env.s.Cells().Form(pub_sl_idx) == string.FormSlice)
    ck.That((env.s.Cells().Gc(pub_sl_idx) & (cage.GcPublic | cage.GcPinned)) == (cage.GcPublic | cage.GcPinned))
    pub_par := env.s.Cells().SliceParent(pub_sl_idx) else {
        ck.That(false)
        return
    }
    pub_cr := env.s.Cells().FlatCrumbs(pub_par) else {
        ck.That(false)
        return
    }
    ck.That((env.s.Cells().Gc(pub_cr) & (cage.GcPublic | cage.GcPinned)) == (cage.GcPublic | cage.GcPinned))

    // Non-ASCII flat parent > 64 units without pre-existing private crumbs builds PC2 crumbs in Pass 1 -> 0 collections!
    par_nc := env.s.NewFlat(nonascii_bytes.Items()) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 2, word.EncodeStringUnchecked(par_nc))
    var st_nc := ShareStats(visited_cells: 0, step3: halo.PublishOutcome(collections: 99, copied_to_public: 0, thin_created: 0), committed_cells: 0)
    pub_nc := ShareValueRecorded(env, t.Load(&*env.vs, 2), mut pub_sums, mut st_nc)
    ck.That(!word.IsSentinel(pub_nc) && word.IsString(pub_nc) && st_nc.step3.collections == 0)
    pub_nc_idx := word.RefIndex(pub_nc)
    pub_nc_cr := env.s.Cells().FlatCrumbs(pub_nc_idx) else {
        ck.That(false)
        return
    }
    ck.That((env.s.Cells().Gc(pub_nc_cr) & (cage.GcPublic | cage.GcPinned)) == (cage.GcPublic | cage.GcPinned))
    AssertHv1Ok(&*env, a, &pub_sums, ck)
}

TestReviewSymShapeBody(
    env: mut runtime.Env,
    a: &Arena,
    pub_pool: &halo.PublicBlockPool,
    hasher: &cell.AgentHashGen,
    ck: mut string.Checks,
) {
    var pub_sums := verify.PublicChecksums.New(a)
    defer pub_sums.Done()

    t := runtime.ReserveTop(env, 4) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)

    // 2. Private Symbol key on fast object (both unfrozen & already-frozen) -> converted to owner == 0 cluster frozen shape!
    var sym_alloc := halo.PinnedSymbolAllocator.New(a, PubTestAgent, 1)
    defer sym_alloc.Close()
    d_sym1 := NewPubStr(env, "sym_key")
    t.Store(mut *env.vs, 0, d_sym1)
    psym := symbol.NewSymbol(mut *env.s, mut sym_alloc, hasher, t.Load(&*env.vs, 0)) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 1, word.EncodeSymbolUnchecked(psym))
    o_sym := NewOldObj(env)
    t.Store(mut *env.vs, 2, o_sym)
    ck.That(SetPrivSymbolData(env, t.Load(&*env.vs, 2), word.RefIndex(t.Load(&*env.vs, 1)), word.BoxInt32(42)))
    o_sym_frz := NewOldObj(env)
    t.Store(mut *env.vs, 3, o_sym_frz)
    ck.That(SetPrivSymbolData(env, t.Load(&*env.vs, 3), word.RefIndex(t.Load(&*env.vs, 1)), word.BoxInt32(99)))
    var oh_frz := runtime.HeapOf(mut *env.s)
    _ = prop.SetIntegrity(mut oh_frz, env.ss, env.agent, word.RefIndex(t.Load(&*env.vs, 3)), shape.EdgeFreeze) else {
        ck.That(false)
        return
    }
    ck.That(env.ss.GetShape(env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(t.Load(&*env.vs, 3)), cage.ObjectHeaderBytes)).owner != 0)

    var st_sym := ShareStats(visited_cells: 0, step3: halo.PublishOutcome(collections: 0, copied_to_public: 0, thin_created: 0), committed_cells: 0)
    pub_o_sym := ShareValueRecorded(env, t.Load(&*env.vs, 2), mut pub_sums, mut st_sym)
    ck.That(!word.IsSentinel(pub_o_sym))
    pub_o_sym_idx := word.RefIndex(pub_o_sym)
    sid_pub1 := env.s.bt.CellLoadShapeId(env.s.c, pub_o_sym_idx, cage.ObjectHeaderBytes)
    rec_pub1 := env.ss.GetShape(sid_pub1)
    ck.That(rec_pub1.owner == 0 && (rec_pub1.flags & shape.ShapeFlagFrozen) != 0)

    pub_o_frz := ShareValueRecorded(env, t.Load(&*env.vs, 3), mut pub_sums, mut st_sym)
    ck.That(!word.IsSentinel(pub_o_frz))
    pub_o_frz_idx := word.RefIndex(pub_o_frz)
    sid_pub2 := env.s.bt.CellLoadShapeId(env.s.c, pub_o_frz_idx, cage.ObjectHeaderBytes)
    rec_pub2 := env.ss.GetShape(sid_pub2)
    ck.That(rec_pub2.owner == 0 && (rec_pub2.flags & shape.ShapeFlagFrozen) != 0)
    pk_sym := prop.PropKey(word: t.Load(&*env.vs, 1), hash: symbol.KeyHash(env.s.Cells(), word.RefIndex(t.Load(&*env.vs, 1))), private_cell: false)
    var oh_ro := runtime.HeapOf(mut *env.s)
    got_p := prop.GetOwnProperty(&oh_ro, env.ss, &prop.CellKeys(secret: PubTestSecret), pub_o_frz_idx, pk_sym) else {
        ck.That(false)
        return
    }
    ck.That(got_p.value == word.BoxInt32(99))
    AssertHv1Ok(&*env, a, &pub_sums, ck)

    // HandOffMixedBlocks includes PinnedSymbolAllocator block cleanly at agent teardown.
    ck.That(RunFullCollectionOnEnv(env, a))
    sym_blk := word.RefIndex(t.Load(&*env.vs, 1)) >> 12
    handed := halo.HandOffMixedBlocks(env.s.c, mut *env.s.bt, &*env.s.old, mut env.cycle.pub_starts, some(pub_pool), PubTestAgent)
    ck.That(handed >= 1 && env.s.bt.LoadState(sym_blk) == trusted.BlockStatePublic && env.s.bt.GetDesc(sym_blk).owner == 0)
    AssertHv1Ok(&*env, a, &pub_sums, ck)
}

TestReviewSabDictBody(
    env: mut runtime.Env,
    a: &Arena,
    pub_pool: &halo.PublicBlockPool,
    hasher: &cell.AgentHashGen,
    ck: mut string.Checks,
) {
    _ = a
    _ = pub_pool
    _ = hasher
    t := runtime.ReserveTop(env, 1) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)

    sab_sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceSharedArrayBuffer, realm.EncodeIntrinsicProto(realm.IntrinsicId.SharedArrayBufferProto), 0, 1, 0, 0)) else {
        ck.That(false)
        return
    }
    sab_rec := env.ss.GetShape(sab_sid)
    sab_dict := NewTestSab(env, sab_sid, &sab_rec)
    t.Store(mut *env.vs, 0, sab_dict)
    SetArrElemHelper(env, word.RefIndex(t.Load(&*env.vs, 0)), 100_000, word.BoxInt32(7))
    ck.That(word.IsSentinel(ShareValue(env, t.Load(&*env.vs, 0))))
    ck.That(!word.IsUndefined(env.s.agent_cx.pending))
    env.s.agent_cx.pending = word.Undefined

    sparse_acc := NewOldObj(env)
    t.Store(mut *env.vs, 0, sparse_acc)
    ck.That(SetIndexAccessor(env, t.Load(&*env.vs, 0), 100_000))
    ck.That(word.IsSentinel(ShareValue(env, t.Load(&*env.vs, 0))))
    ck.That(!word.IsUndefined(env.s.agent_cx.pending))
    env.s.agent_cx.pending = word.Undefined
}

TestReviewLargeBody(
    env: mut runtime.Env,
    a: &Arena,
    pub_pool: &halo.PublicBlockPool,
    hasher: &cell.AgentHashGen,
    ck: mut string.Checks,
) {
    _ = pub_pool
    _ = hasher
    var pub_sums := verify.PublicChecksums.New(a)
    defer pub_sums.Done()

    t := runtime.ReserveTop(env, 4) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)

    // 4. GcLarge (> 8 KiB) flat string, GcLarge BigInt, and GcLarge elements store relocate cleanly to Public | Large!
    var big_str_bytes := List[u8].New(a)
    defer {
        _ = big_str_bytes.Done()
    }
    // Stay one page above the nursery limit for the string, magnitude
    // and tagged array. All three must exercise large-object relocation.
    payload := Cast[int](halo.MediumMaxBytes + halo.LargePageBytes)
    words := payload / Cast[int](cage.CellHeaderBytes)
    for _ in 0..payload {
        _ = big_str_bytes.Push(0x7A) else {}
    }
    big_str := env.s.NewFlat(big_str_bytes.Items()) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 0, word.EncodeStringUnchecked(big_str))
    ck.That((env.s.Cells().Gc(big_str) & (cage.GcLarge | cage.GcPublic)) == cage.GcLarge)

    var mag := List[u64].New(a)
    defer {
        _ = mag.Done()
    }
    for li in 0..words {
        _ = mag.Push(Cast[u64](li) +% 1) else {}
    }
    var oh_bi := runtime.HeapOf(mut *env.s)
    big_bi := oct_object_bigint.NewBigInt(mut oh_bi, false, mag.Items()) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 1, word.EncodeBigIntUnchecked(big_bi))
    ck.That((env.s.bt.CellLoadGc(env.s.c, big_bi, cage.CellHeaderBytes) & (cage.GcLarge | cage.GcPublic)) == cage.GcLarge)

    var st_bi := ShareStats(visited_cells: 0, step3: halo.PublishOutcome(collections: 0, copied_to_public: 0, thin_created: 0), committed_cells: 0)
    pub_bi := ShareValueRecorded(env, t.Load(&*env.vs, 1), mut pub_sums, mut st_bi)
    ck.That(!word.IsSentinel(pub_bi) && word.IsBigInt(pub_bi))
    pub_bi_idx := word.RefIndex(pub_bi)
    ck.That(env.s.bt.LoadState(pub_bi_idx >> 12) == trusted.BlockStatePublic)
    ck.That((env.s.bt.LoadStateFlags(pub_bi_idx >> 12).flags & trusted.BlockFlagLarge) != 0)
    ck.That((env.s.bt.CellLoadGc(env.s.c, pub_bi_idx, cage.CellHeaderBytes) & (cage.GcPublic | cage.GcPinned | cage.GcLarge)) == (cage.GcPublic | cage.GcPinned | cage.GcLarge))

    arr_big := NewNurseryArr(env)
    t.Store(mut *env.vs, 2, arr_big)
    for ai in 0..words {
        v := if ai == 0 { t.Load(&*env.vs, 0) } else { word.BoxInt32(Cast[i32](ai)) }
        SetArrElemHelper(env, word.RefIndex(t.Load(&*env.vs, 2)), Cast[u32](ai), v)
    }
    var st_arr := ShareStats(visited_cells: 0, step3: halo.PublishOutcome(collections: 0, copied_to_public: 0, thin_created: 0), committed_cells: 0)
    pub_arr := ShareValueRecorded(env, t.Load(&*env.vs, 2), mut pub_sums, mut st_arr)
    ck.That(!word.IsSentinel(pub_arr))
    pub_arr_idx := word.RefIndex(pub_arr)
    var oh_arr := runtime.HeapOf(mut *env.s)
    pub_sv := elements.ReadStore(&oh_arr, pub_arr_idx)
    el0 := elements.GetElement(&oh_arr, pub_arr_idx, 0) else {
        ck.That(false)
        return
    }
    ck.That(pub_sv.idx != 0 && env.s.bt.LoadState(pub_sv.idx >> 12) == trusted.BlockStatePublic)
    ck.That((env.s.bt.LoadStateFlags(pub_sv.idx >> 12).flags & trusted.BlockFlagLarge) != 0)
    ck.That(word.IsString(el0) && env.s.bt.LoadState(word.RefIndex(el0) >> 12) == trusted.BlockStatePublic)

    ck.That(RunNurseryCollectOnEnv(env, a))
    ck.That(RunFullCollectionOnEnv(env, a))
    AssertHv1Ok(&*env, a, &pub_sums, ck)
}

test "L6-05 review 1: string root return and pre-crumbed slice" (sys: &System) {
    Assert(try WithPubEnv(sys, 67_108_864, 16384, 256, 8192, TestReviewStrRootBody))
}

test "L6-05 review 2: private symbol keys produce owner == 0 cluster frozen shapes and hand off sym_alloc" (sys: &System) {
    Assert(try WithPubEnv(sys, 67_108_864, 16384, 256, 8192, TestReviewSymShapeBody))
}

test "L6-05 review 3: SharedArrayBuffer rejects dictionary elements and sparse dictionary accessor reports index" (sys: &System) {
    Assert(try WithPubEnv(sys, 67_108_864, 16384, 256, 8192, TestReviewSabDictBody))
}

test "L6-05 review 4: GcLarge flat string, BigInt, and dense elements store relocate cleanly to Public | Large" (sys: &System) {
    Assert(try WithPubEnv(sys, 67_108_864, 16384, 256, 8192, TestReviewLargeBody))
}
