// Why: share(x) error rollback, 10^6-node sharing, isolated(f) capture/recompilation checks, and multi-agent PublicRef handoff must uphold all safety invariants.
// What: `test "share"` (FuzzShare runner) plus 4 tests covering share(x) TypeError paths/OOM rollback, O(1) idempotent re-share, isolated(f) checks/cache hits, and multi-agent inbox handoff across GC.
// How: exercises ShareValueWithStats, ShareValueWithAllocFault, IsolatedWithSource, and AgentInbox across tasks followed by nursery and full GC verification.

import oct_front.lumen
import lumen_verify = oct_front.lumen.verify
import oct_front.prism
import oct_front.spectrum.ops
import oct_heap.barrier
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
import oct_heap.verify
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
import oct_platform.vm
import runtime
import std.atomic
import std.testing

// Acceptance tests in oct_exec.agents:
// - `test "share"` FuzzShare corpus replay (`engine/exec/testdata/fuzz/share/`).
// - share(x) throws TypeError with exact property path (`x.a[3].b`) & zero shape/gc mutations;
//   Mode 2 OOM injection at every allocation checkpoint leaves all shape_id & gc bits unchanged.
// - `cx.FlagChecking` enables `VerifyPublicClosure`, plus planted non-public failure check.
// - 10^6-node graph published twice -> second `ShareValueWithStats` visits 1 cell and commits 0 cells.
// - `IsolatedWithSource` rejects mutable free vars / TDZ const / disallowed own props,
//   unwraps `CaptureKind.Cell` const bindings, replaces `prototype` with frozen shared `{}` (`%Object.prototype%`),
//   caches by identity (`cache_hit` counter), and satisfies `VerifyPublicClosure`.
// - Multi-agent inbox handoff (`Agent 1` shares graph -> `PublishToPublicRef` -> `AgentInbox` across tasks ->
//   `Agent 2` reads every cell, runs nursery & full collections, and verifies public-closure invariants).

test "share" {
    testing.Fuzz(FuzzShare)
}

ErrorMsgString(env: mut runtime.Env, err_val: word.Value, buf: mut List[u8]): bool {
    if !word.IsObject(err_val) {
        return false
    }
    e_idx := word.RefIndex(err_val)
    var h := runtime.HeapOf(mut *env.s)
    sid := h.ShapeId(e_idx)
    rec := env.ss.GetShape(sid)
    msg_val := word.Undefined
    osz := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
    var found := false
    var di: u32 = 0
    ks := prop.CellKeys(secret: h.Secret())
    for di < u32(rec.prop_count) {
        d := rec.descriptors.At(di)
        kv := ks.Word(prop.CellsOf(&h), shape.DescriptorKey(d))
        if word.IsString(kv) && prop.CellsOf(&h).Resolve(word.RefIndex(kv)).idx == env.names.message {
            loc := shape.ResolveSlot(&rec, shape.DescriptorSlot(d))
            if loc.is_inline {
                v := h.LoadValue(e_idx, osz, loc.inline_byte_offset)
                if word.IsString(v) {
                    res := prop.CellsOf(&h).Resolve(word.RefIndex(v))
                    if sp := prop.CellsOf(&h).SpanIn(res) {
                        if bs := prop.CellsOf(&h).SpanBytes(sp) {
                            _ = buf.Extend(bs) else { return false }
                            found = true
                        }
                    }
                }
            }
            break
        }
        di = di +% 1
    }
    _ = msg_val
    return found
}

BytesContains(hay: []u8, needle: str): bool {
    nb := needle.AsBytes()
    if nb.Len() == 0 {
        return true
    }
    if hay.Len() < nb.Len() {
        return false
    }
    var i := 0
    for i + nb.Len() <= hay.Len() {
        var match_ok := true
        for j in 0..nb.Len() {
            if hay[i + j] != nb[j] {
                match_ok = false
                break
            }
        }
        if match_ok {
            return true
        }
        i += 1
    }
    return false
}

// =========================================================================
// Test 1: A6 exact property path (`x.a[3].b`), Mode 2 OOM, A7 FlagChecking, IsShared
// =========================================================================

TestA6A7Body(
    env: mut runtime.Env,
    a: &Arena,
    pub_pool: &halo.PublicBlockPool,
    hasher: &cell.AgentHashGen,
    ck: mut string.Checks,
) {
    _ = pub_pool
    _ = hasher
    env.s.agent_cx.flags = env.s.agent_cx.flags | cx.FlagChecking

    t := runtime.ReserveTop(env, 5) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)

    // 1. IsShared checks: primitives true, private string/object false, shared true.
    ck.That(IsShared(&*env, word.BoxInt32(42)))
    ck.That(IsShared(&*env, word.Undefined))
    ck.That(IsShared(&*env, word.Null))
    ck.That(IsShared(&*env, word.True))
    ck.That(!IsShared(&*env, word.Exc))

    ps := NewPubStr(env, "priv_only_str")
    t.Store(mut *env.vs, 4, ps)
    ck.That(!IsShared(&*env, t.Load(&*env.vs, 4)))

    // 2. Build x.a[3].b where `b` is an accessor getter -> TypeError naming `x.a[3].b`.
    root := NewNurseryObj(env)
    arr := NewNurseryArr(env)
    leaf := NewNurseryObj(env)
    ck.That(!word.IsSentinel(root) && !word.IsSentinel(arr) && !word.IsSentinel(leaf))
    t.Store(mut *env.vs, 0, root)
    t.Store(mut *env.vs, 1, arr)
    t.Store(mut *env.vs, 2, leaf)
    SetArrElemHelper(env, word.RefIndex(t.Load(&*env.vs, 1)), 0, word.BoxInt32(10))
    SetArrElemHelper(env, word.RefIndex(t.Load(&*env.vs, 1)), 1, word.BoxInt32(11))
    SetArrElemHelper(env, word.RefIndex(t.Load(&*env.vs, 1)), 2, word.BoxInt32(12))
    SetArrElemHelper(env, word.RefIndex(t.Load(&*env.vs, 1)), 3, t.Load(&*env.vs, 2))
    ck.That(SetNamedData(env, t.Load(&*env.vs, 0), "a", t.Load(&*env.vs, 1)))
    ck.That(SetNamedAccessor(env, t.Load(&*env.vs, 2), "b"))

    sid_r0 := env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(t.Load(&*env.vs, 0)), cage.ObjectHeaderBytes)
    gc_r0 := env.s.bt.CellLoadGc(env.s.c, word.RefIndex(t.Load(&*env.vs, 0)), cage.CellHeaderBytes)
    sid_a0 := env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(t.Load(&*env.vs, 1)), cage.ObjectHeaderBytes)
    gc_a0 := env.s.bt.CellLoadGc(env.s.c, word.RefIndex(t.Load(&*env.vs, 1)), cage.CellHeaderBytes)

    res_fail := ShareValue(env, t.Load(&*env.vs, 0))
    ck.That(res_fail == word.Exc)
    var msg_buf := List[u8].New(a)
    defer {
        _ = msg_buf.Done()
    }
    ck.That(ErrorMsgString(env, env.s.agent_cx.pending, mut msg_buf))
    ck.That(BytesContains(msg_buf.Items(), "x.a[3].b"))
    env.s.agent_cx.pending = word.Undefined
    ck.That(env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(t.Load(&*env.vs, 0)), cage.ObjectHeaderBytes) == sid_r0)
    ck.That(env.s.bt.CellLoadGc(env.s.c, word.RefIndex(t.Load(&*env.vs, 0)), cage.CellHeaderBytes) == gc_r0)
    ck.That(env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(t.Load(&*env.vs, 1)), cage.ObjectHeaderBytes) == sid_a0)
    ck.That(env.s.bt.CellLoadGc(env.s.c, word.RefIndex(t.Load(&*env.vs, 1)), cage.CellHeaderBytes) == gc_a0)
    ck.That(!IsShared(&*env, t.Load(&*env.vs, 0)))

    // 3. Mode 2: Valid shareable graph (with rope + symbol + object + array) + deterministic allocation-failure injection.
    g_root := NewNurseryObj(env)
    g_child := NewNurseryObj(env)
    t.Store(mut *env.vs, 0, g_root)
    t.Store(mut *env.vs, 1, g_child)
    s1 := NewPubStr(env, "left_")
    t.Store(mut *env.vs, 2, s1)
    s2 := NewPubStr(env, "right")
    t.Store(mut *env.vs, 3, s2)
    rp := env.s.Concat(word.RefIndex(t.Load(&*env.vs, 2)), word.RefIndex(t.Load(&*env.vs, 3))) else {
        ck.That(false)
        return
    }
    ck.That(SetNamedData(env, t.Load(&*env.vs, 1), "s", word.EncodeStringUnchecked(rp)))
    ck.That(SetNamedData(env, t.Load(&*env.vs, 0), "child", t.Load(&*env.vs, 1)))

    g_sid0 := env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(t.Load(&*env.vs, 0)), cage.ObjectHeaderBytes)
    g_gc0 := env.s.bt.CellLoadGc(env.s.c, word.RefIndex(t.Load(&*env.vs, 0)), cage.CellHeaderBytes)
    c_sid0 := env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(t.Load(&*env.vs, 1)), cage.ObjectHeaderBytes)
    c_gc0 := env.s.bt.CellLoadGc(env.s.c, word.RefIndex(t.Load(&*env.vs, 1)), cage.CellHeaderBytes)

    var fault_steps := 0
    var step: i64 = 0
    for step < 32 {
        var fault := ShareAllocFault(enabled: true, countdown: step, checks: 0, triggered: 0)
        var stats := ShareStats(visited_cells: 0, step3: halo.PublishOutcome(collections: 0, copied_to_public: 0, thin_created: 0), committed_cells: 0)
        res := ShareValueWithAllocFault(env, t.Load(&*env.vs, 0), mut fault, mut stats)
        if fault.triggered > 0 {
            fault_steps += 1
            ck.That(res == word.Exc)
            env.s.agent_cx.pending = word.Undefined
            ck.That(env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(t.Load(&*env.vs, 0)), cage.ObjectHeaderBytes) == g_sid0)
            ck.That(env.s.bt.CellLoadGc(env.s.c, word.RefIndex(t.Load(&*env.vs, 0)), cage.CellHeaderBytes) == g_gc0)
            ck.That(env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(t.Load(&*env.vs, 1)), cage.ObjectHeaderBytes) == c_sid0)
            ck.That(env.s.bt.CellLoadGc(env.s.c, word.RefIndex(t.Load(&*env.vs, 1)), cage.CellHeaderBytes) == c_gc0)
            step += 1
            continue
        }
        ck.That(!word.IsSentinel(res) && IsShared(&*env, res) && VerifyPublicClosure(env, res))
        t.Store(mut *env.vs, 0, res)
        break
    }
    ck.That(fault_steps >= 3)

    // 4. Planted A7 VerifyPublicClosure failure: create a public-looking slot pointing to a private string -> must fail.
    priv_trap := NewPubStr(env, "trap_private")
    t.Store(mut *env.vs, 3, priv_trap)
    bad_pub := NewNurseryObj(env)
    t.Store(mut *env.vs, 2, bad_pub)
    // Publish `bad_pub` with integer first, then directly poke a non-public string in checking check.
    ck.That(SetNamedData(env, t.Load(&*env.vs, 2), "p", word.BoxInt32(1)))
    pub_bad := ShareValue(env, t.Load(&*env.vs, 2))
    ck.That(!word.IsSentinel(pub_bad) && VerifyPublicClosure(env, pub_bad))
    t.Store(mut *env.vs, 2, pub_bad)
    p_idx := word.RefIndex(t.Load(&*env.vs, 2))
    p_rec := env.ss.GetShape(env.s.bt.CellLoadShapeId(env.s.c, p_idx, cage.ObjectHeaderBytes))
    p_sz := cell.ObjectCellSize(u32(p_rec.internal_words), u32(p_rec.inline_cap))
    p_loc := shape.ResolveSlot(&p_rec, 0)
    // Plant private string word directly into public slot (H2 violation) -> VerifyPublicClosure detects and rejects!
    _ = env.s.bt.CellInitValue(env.s.c, p_idx, p_sz, p_loc.inline_byte_offset, t.Load(&*env.vs, 3))
    ck.That(!VerifyPublicClosure(env, t.Load(&*env.vs, 2)))
    // Restore valid integer before teardown so HV1 remains consistent.
    _ = env.s.bt.CellInitValue(env.s.c, p_idx, p_sz, p_loc.inline_byte_offset, word.BoxInt32(1))
    ck.That(VerifyPublicClosure(env, t.Load(&*env.vs, 2)))
}

test "L6-09 A6/A7: share(x) TypeError exact path, OOM fault injection, FlagChecking HV1 VerifyPublicClosure & planted failure" (sys: &System) {
    Assert(try WithPubEnv(sys, 33_554_432, 8192, 256, 4096, TestA6A7Body))
}

// =========================================================================
// Test 2: A8 10^6-node graph published twice -> second call visits 1 cell
// =========================================================================

MakeMillionGraphArr(env: mut runtime.Env, len: u32, sid_arr: u32): word.Value {
    rec := env.ss.GetShape(sid_arr)
    var h := runtime.HeapOf(mut *env.s)
    arr := exotic.ArrayCreate(mut h, sid_arr, &rec, u64(len)) else { return word.Exc }
    if len == 0 {
        return word.EncodeObjectUnchecked(arr)
    }
    ar_w := word.EncodeObjectUnchecked(arr)
    ta := runtime.ReserveTopWith(env, &[ar_w]) else { return word.Exc }
    defer runtime.Release(env, ta)
    var h2 := runtime.HeapOf(mut *env.s)
    sv := elements.NewLatticeStore(mut h2, elements.KindPackedAny, len, len, 0) else { return word.Exc }
    if !h2.StoreRef32(word.RefIndex(ta.Load(&*env.vs, 0)), cage.ObjectHeaderBytes, cage.OffElements, sv.idx) {
        return word.Exc
    }
    return ta.Load(&*env.vs, 0)
}

TestA8MillionBody(
    env: mut runtime.Env,
    a: &Arena,
    pub_pool: &halo.PublicBlockPool,
    hasher: &cell.AgentHashGen,
    ck: mut string.Checks,
) {
    _ = a
    _ = pub_pool
    _ = hasher
    t := runtime.ReserveTop(env, 3) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)

    outer_count: u32 = 1000
    inner_count: u32 = 1000

    arr_sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceArray, realm.EncodeIntrinsicProto(realm.IntrinsicId.ArrayProto), 0, 1, 0, 0)) else {
        ck.That(false)
        return
    }
    leaf_sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 0, 0, 0, 0)) else {
        ck.That(false)
        return
    }
    leaf_rec := env.ss.GetShape(leaf_sid)
    leaf_bytes := cell.ObjectCellSize(u32(leaf_rec.internal_words), u32(leaf_rec.inline_cap))

    outer := MakeMillionGraphArr(env, outer_count, arr_sid)
    ck.That(!word.IsSentinel(outer))
    t.Store(mut *env.vs, 0, outer)

    var oi: u32 = 0
    for oi < outer_count {
        sub := MakeMillionGraphArr(env, inner_count, arr_sid)
        if word.IsSentinel(sub) {
            ck.That(false)
            return
        }
        t.Store(mut *env.vs, 1, sub)
        var ii: u32 = 0
        for ii < inner_count {
            // Allocate 1,000,000 tiny 16-byte ordinary objects into OldPrivate directly so setup stays O(N) without GC thrash.
            leaf_idx := env.s.old.AllocPretenured(env.s.c, env.s.tbl, env.s.pool, mut *env.s.bt, mut *env.s.chunks, &*env.s.agent_cx, leaf_bytes, leaf_sid, elements.KindPackedInt32, none) else {
                ck.That(false)
                return
            }
            var h := runtime.HeapOf(mut *env.s)
            elements.SetElement(mut h, word.RefIndex(t.Load(&*env.vs, 1)), ii, word.EncodeObjectUnchecked(leaf_idx)) else {
                ck.That(false)
                return
            }
            ii = ii +% 1
        }
        var h_out := runtime.HeapOf(mut *env.s)
        elements.SetElement(mut h_out, word.RefIndex(t.Load(&*env.vs, 0)), oi, t.Load(&*env.vs, 1)) else {
            ck.That(false)
            return
        }
        oi = oi +% 1
    }

    // First ShareValueWithStats publishes all 1,001,001 cells (`1000 * 1000 + 1000 + 1`).
    var st1 := ShareStats(visited_cells: 0, step3: halo.PublishOutcome(collections: 0, copied_to_public: 0, thin_created: 0), committed_cells: 0)
    pub_root := ShareValueWithStats(env, t.Load(&*env.vs, 0), mut st1)
    ck.That(!word.IsSentinel(pub_root))
    ck.That(st1.visited_cells >= 1_000_000)
    ck.That(st1.committed_cells >= 1_000_000)
    t.Store(mut *env.vs, 0, pub_root)

    // Second ShareValueWithStats on already-public 10^6-node graph is O(1): visits 1 cell (`A8`).
    var st2 := ShareStats(visited_cells: 0, step3: halo.PublishOutcome(collections: 0, copied_to_public: 0, thin_created: 0), committed_cells: 0)
    pub_root2 := ShareValueWithStats(env, t.Load(&*env.vs, 0), mut st2)
    ck.That(pub_root2 == t.Load(&*env.vs, 0))
    ck.That(st2.visited_cells == 1 && st2.committed_cells == 0)
    ck.That(IsShared(&*env, pub_root2))
}

test "L6-09 A8: 10^6-node graph published twice; second ShareValueWithStats visits 1 cell" (sys: &System) {
    Assert(try WithPubEnv(sys, 268_435_456, 32768, 512, 65536, TestA8MillionBody))
}

// =========================================================================
// Test 3: A10 / A11 `isolated(f)` acceptance, rejections, const unwrap, prototype replace, cache hit
// =========================================================================

FindFirstFnBodyId(unit: &prism.ParseUnit): u32 {
    for bi in 1..unit.bodies.Len() {
        k := unit.bodies[bi].kind
        if k != prism.FunctionKind.Script && k != prism.FunctionKind.Module {
            return Trunc[u32](bi)
        }
    }
    return 0
}

struct EmptyKids {
    unused: u8
}

impl lumen_verify.ChildCaptures for EmptyKids {
    Captures(&self, fn_index: u32): ?[]lumen.CaptureDesc from self {
        _ = fn_index
        return none
    }
}

const IsoTestKids: EmptyKids = EmptyKids(unused: 0)
const IsoTestLimits: lumen_verify.Limits = lumen_verify.Limits(intrinsics: 8, runtime_fns: 8, messages: 8, module_vars: 8)

BuildDummyNonIsoClosureFnIdx(
    a: &Arena,
    ct: mut trusted.CodeTable,
    cap: &trusted.VerifyCap,
    cta: &trusted.ClusterTrustedAlloc,
): ?u32 {
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    cb.SetFlags(lumen.FlagStrict)
    cb.SetRegisters(0, 2)
    _ = cb.AddCapture(lumen.CaptureKind.Cell, lumen.CaptureSrc.ParentCell, 0) else { return none }
    _ = cb.Emit(ops.Op.LdCell, &[lumen.OpReg(1), lumen.OpCapture(0)]) else { return none }
    _ = cb.Emit(ops.Op.Return, &[lumen.OpReg(1)]) else { return none }
    rec := cb.Build() else { return none }
    idx := lumen.MakeFunction(ct, cta, a, &rec) else { return none }
    var v := lumen_verify.Verifier.New(a)
    _ = lumen_verify.VerifyAndPublish(mut v, a, cap, ct.States(), idx, &IsoTestLimits, &IsoTestKids) else { return none }
    return some(idx)
}

MakePrivateCaptureFn(env: mut runtime.Env, fn_idx: u32, cap_cell: word.Value): word.Value {
    t := runtime.ReserveTopWith(env, &[cap_cell]) else { return word.Exc }
    defer runtime.Release(env, t)
    iw := closure.FunctionInternalWords(1)
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceFunction, realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto), 2, Trunc[u8](iw), 0, 0)) else { return word.Exc }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    f_idx := closure.NewFunction(mut h, sid, &rec, fn_idx, word.Undefined, &[t.Load(&*env.vs, 0)]) else { return word.Exc }
    return word.EncodeObjectUnchecked(f_idx)
}

ReadIsoCaptureHelper(iso_env: mut runtime.Env, pub_fn: word.Value, cap0: mut word.Value, is_ord: mut bool, new_fn_idx: mut u32) {
    var oh := runtime.HeapOf(mut *iso_env.s)
    iso_idx := word.RefIndex(pub_fn)
    *cap0 = closure.LoadCapture(&oh, iso_idx, 1, 0)
    *is_ord = word.IsObject(*cap0) && iso_env.ss.GetShape(oh.ShapeId(word.RefIndex(*cap0))).instance_type == cell.InstanceOrdinary
    *new_fn_idx = closure.FunctionIndex(&oh, iso_idx)
}

VerifyIsolatedCaptureAndFlags(iso_env: mut runtime.Env, pub_fn: word.Value, ck: mut string.Checks) {
    var cap0 := word.Undefined
    var is_ord := false
    var new_fn_idx: u32 = 0
    ReadIsoCaptureHelper(mut *iso_env, pub_fn, mut cap0, mut is_ord, mut new_fn_idx)
    ck.That(is_ord && IsShared(&*iso_env, cap0))
    img := iso_env.code.States().Verified(new_fn_idx) else {
        ck.That(false)
        return
    }
    ck.That((lumen.ImageFlags(img.Bytes()) & lumen.FlagIsolated) != 0)
    cap_desc := lumen.ImageCapture(img.Bytes(), 0) else {
        ck.That(false)
        return
    }
    ck.That(cap_desc.kind == lumen.CaptureKind.Value)
}

TestIsolatedApiBody(
    env: mut runtime.Env,
    a: &Arena,
    pub_pool: &halo.PublicBlockPool,
    hasher: &cell.AgentHashGen,
    ck: mut string.Checks,
) {
    _ = pub_pool
    _ = hasher
    env.s.agent_cx.flags = env.s.agent_cx.flags | cx.FlagChecking

    t := runtime.ReserveTop(env, 4) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)

    tc := trusted.CodeTable.NewWithVerifyCap(128, 128) else {
        ck.That(false)
        return
    }
    (table, cap) := tc
    var ct := table
    defer ct.ReleaseWithVerifyCap(cap)
    no_fns: [0]runtime.NativeFn = []
    natives := runtime.RegisterNatives(mut ct, &no_fns) else {
        ck.That(false)
        return
    }
    var ss_store := trusted.ClusterTrustedAlloc.New(env.s.pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var iso_env := runtime.Env(
        s: mut *env.s,
        pk: env.pk,
        cycle: mut *env.cycle,
        ss: env.ss,
        agent: env.agent,
        atoms: env.atoms,
        realm: mut *env.realm,
        names: env.names,
        call: env.call,
        vs: mut *env.vs,
        code: mut ct,
        ray: env.ray,
        tier: env.tier,
        first_glint_budget: env.first_glint_budget,
        natives: natives,
        out: mut *env.out, embed_buf: mut *env.embed_buf,
        script: env.script,
        scratch: env.scratch,
        jobs: mut *env.jobs,
        trusted_rem: mut *env.trusted_rem,
        types: env.types,
        after_collect: env.after_collect,
        proxy: env.proxy,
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
    sc := runtime.ScriptCode(cap: &cap, store: &ss_store)
    no_imports: [0]lumen.ImportBindingMapEntry = []

    raw_fn_idx := BuildDummyNonIsoClosureFnIdx(a, mut *iso_env.code, &cap, &ss_store) else {
        ck.That(false)
        return
    }

    // Build `CaptureKind.Cell` cell initialized to `{ v: 7 }`
    cfg_obj := NewNurseryObj(mut iso_env)
    t.Store(mut *iso_env.vs, 0, cfg_obj)
    ck.That(SetNamedData(mut iso_env, t.Load(&*iso_env.vs, 0), "v", word.BoxInt32(7)))
    val_cell_idx := closure.NewCell(mut runtime.HeapOf(mut *iso_env.s), t.Load(&*iso_env.vs, 0)) else {
        ck.That(false)
        return
    }
    fn_ok := MakePrivateCaptureFn(mut iso_env, raw_fn_idx, word.EncodeObjectUnchecked(val_cell_idx))
    t.Store(mut *iso_env.vs, 1, fn_ok)

    // 1. Precompiled `Isolated(...)` without ParseUnit refuses non-FlagIsolated bytecode (`TypeError`).
    res_no_unit := Isolated(mut iso_env, t.Load(&*iso_env.vs, 1))
    ck.That(res_no_unit == word.Exc)
    iso_env.s.agent_cx.pending = word.Undefined

    // 2. Mutable `let count` free variable is rejected by `IsolatedWithSource` (`TypeError` naming `count`, A10).
    src_mut := "function outer() { let count = 1; return function inc() { return count; }; }"
    unit_mut := prism.ParseScript(a, "mut.js", src_mut, prism.ParseOptions.Default()) else {
        ck.That(false)
        return
    }
    body_mut: u32 = 2
    var st_mut := IsolatedStats(already_isolated: false, cache_hit: false, recompiled: false, capture_count: 0)
    res_mut := IsolatedWithSource(mut iso_env, t.Load(&*iso_env.vs, 1), some(&sc), some(&unit_mut), body_mut, &no_imports, mut st_mut)
    ck.That(res_mut == word.Exc)
    var err_buf := List[u8].New(a)
    defer {
        _ = err_buf.Done()
    }
    ck.That(ErrorMsgString(mut iso_env, iso_env.s.agent_cx.pending, mut err_buf))
    ck.That(BytesContains(err_buf.Items(), "count"))
    iso_env.s.agent_cx.pending = word.Undefined

    // 3. Disallowed own property on `f` (`extra`) is rejected with `TypeError` naming `extra` (`04 4`).
    fn_bad_prop := MakePrivateCaptureFn(mut iso_env, raw_fn_idx, word.EncodeObjectUnchecked(val_cell_idx))
    t.Store(mut *iso_env.vs, 2, fn_bad_prop)
    ck.That(SetNamedData(mut iso_env, t.Load(&*iso_env.vs, 2), "extra", word.BoxInt32(99)))
    src_const := "function outer() { const cfg = { v: 7 }; return function getCfg(a) { return cfg; }; }"
    unit_const := prism.ParseScript(a, "const.js", src_const, prism.ParseOptions.Default()) else {
        ck.That(false)
        return
    }
    body_const: u32 = 2
    var st_prop := IsolatedStats(already_isolated: false, cache_hit: false, recompiled: false, capture_count: 0)
    res_prop := IsolatedWithSource(mut iso_env, t.Load(&*iso_env.vs, 2), some(&sc), some(&unit_const), body_const, &no_imports, mut st_prop)
    ck.That(res_prop == word.Exc)
    err_buf.Clear()
    ck.That(ErrorMsgString(mut iso_env, iso_env.s.agent_cx.pending, mut err_buf))
    ck.That(BytesContains(err_buf.Items(), "extra"))
    iso_env.s.agent_cx.pending = word.Undefined

    // 4. TDZ `const` cell (`TdzSpecial`) is rejected with `TypeError` naming `TDZ` (`04 4`).
    tdz_cell := closure.NewCell(mut runtime.HeapOf(mut *iso_env.s), closure.TdzSpecial) else {
        ck.That(false)
        return
    }
    fn_tdz := MakePrivateCaptureFn(mut iso_env, raw_fn_idx, word.EncodeObjectUnchecked(tdz_cell))
    t.Store(mut *iso_env.vs, 2, fn_tdz)
    var st_tdz := IsolatedStats(already_isolated: false, cache_hit: false, recompiled: false, capture_count: 0)
    res_tdz := IsolatedWithSource(mut iso_env, t.Load(&*iso_env.vs, 2), some(&sc), some(&unit_const), body_const, &no_imports, mut st_tdz)
    ck.That(res_tdz == word.Exc)
    err_buf.Clear()
    ck.That(ErrorMsgString(mut iso_env, iso_env.s.agent_cx.pending, mut err_buf))
    ck.That(BytesContains(err_buf.Items(), "TDZ"))
    iso_env.s.agent_cx.pending = word.Undefined

    // 5. Valid `const cfg` capture: recompiles to `FlagIsolated`, unwraps `Cell` -> `CaptureKind.Value`,
    //    shares `{ v: 7 }`, replaces `prototype` with frozen shared `{}`, passes `VerifyPublicClosure` (`A10`),
    //    and second call hits agent cache (`A11` cache_hit == true).
    var st_ok := IsolatedStats(already_isolated: false, cache_hit: false, recompiled: false, capture_count: 0)
    pub_fn := IsolatedWithSource(mut iso_env, t.Load(&*iso_env.vs, 1), some(&sc), some(&unit_const), body_const, &no_imports, mut st_ok)
    ck.That(!word.IsSentinel(pub_fn) && word.IsObject(pub_fn))
    ck.That(st_ok.recompiled && !st_ok.cache_hit && st_ok.capture_count == 1)
    ck.That(IsShared(&iso_env, pub_fn) && VerifyPublicClosure(mut iso_env, pub_fn))
    t.Store(mut *iso_env.vs, 3, pub_fn)

    // Verify captured slot is shared `{ v: 7 }` (`CaptureKind.Value`), NOT the private `Cell`.
    VerifyIsolatedCaptureAndFlags(mut iso_env, t.Load(&*iso_env.vs, 3), ck)

    // Verify `prototype` own property was replaced with a frozen public `{}` (`%Object.prototype%`).
    proto_val := runtime.GenericGetNamed(mut iso_env, t.Load(&*iso_env.vs, 3), iso_env.names.prototype)
    ck.That(word.IsObject(proto_val) && IsShared(&iso_env, proto_val))
    p_sid := iso_env.s.bt.CellLoadShapeId(iso_env.s.c, word.RefIndex(proto_val), cage.ObjectHeaderBytes)
    p_rec := iso_env.ss.GetShape(p_sid)
    ck.That((p_rec.flags & shape.ShapeFlagFrozen) != 0 && p_rec.prop_count == 0 && p_rec.prototype == realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto))

    // Second call on original `fn_ok` hits cache (`A11`), returns identical word.
    var st_hit := IsolatedStats(already_isolated: false, cache_hit: false, recompiled: false, capture_count: 0)
    pub_fn2 := IsolatedWithSource(mut iso_env, t.Load(&*iso_env.vs, 1), some(&sc), some(&unit_const), body_const, &no_imports, mut st_hit)
    ck.That(st_hit.cache_hit && pub_fn2 == t.Load(&*iso_env.vs, 3))

    // Calling `Isolated` on the already-public isolated function hits `already_isolated` O(1) fast path.
    var st_pub := IsolatedStats(already_isolated: false, cache_hit: false, recompiled: false, capture_count: 0)
    pub_fn3 := IsolatedWithSource(mut iso_env, t.Load(&*iso_env.vs, 3), none, none, 0, &no_imports, mut st_pub)
    ck.That(st_pub.already_isolated && pub_fn3 == t.Load(&*iso_env.vs, 3))
}

test "L6-09 A10/A11: isolated(f) checks, const Cell unwrap, TDZ reject, prototype replace, cache hit, VerifyPublicClosure" (sys: &System) {
    Assert(try WithPubEnv(sys, 33_554_432, 8192, 256, 4096, TestIsolatedApiBody))
}

// =========================================================================
// Test 4: H7 multi-agent inbox handoff across concurrent Mk tasks + HV1 H2 after collections
// =========================================================================

view struct H7RelayArgs {
    heap: &Heap
    reg: &AgentRegistry
    bank: &AgentInboxBank
    id_mid: AgentId
    id2: AgentId
    expected_ref: PublicRef
    relay_ok: atomic.Atomic[u32]
}

H7RelayTask(r_args: &H7RelayArgs) {
    pop := r_args.bank.PopToReceiver(r_args.reg, r_args.id_mid)
    match pop {
        .Item(env: env_pop) {
            InboxEnvelope(rec: r, loop_fn: _, loop_arg: _) := env_pop
            refs := r.PublicRefs()
            if refs.Len() != 1 || refs[0].Index() != r_args.expected_ref.Index() {
                acct := r.accounted_bytes
                r.Release(r_args.heap)
                r_args.bank.CompleteConsumed(r_args.id_mid.slot, acct)
                return
            }
            fwd_ref := refs[0]
            acct := r.accounted_bytes
            r.Release(r_args.heap)
            r_args.bank.CompleteConsumed(r_args.id_mid.slot, acct)
            no_bytes: [0]u8 = []
            no_blks: [0]TransferredBlock = []
            fwd := InboxRecord.WithParts(r_args.heap, InboxRecordKind.Data, r_args.id_mid, &no_bytes, &[fwd_ref], &no_blks, 64) else {
                return
            }
            if r_args.bank.PushRecord(r_args.reg, r_args.id2, fwd, false) == InboxPushStatus.Ok {
                r_args.relay_ok.Store(1, atomic.Release)
            }
        }
        _ {}
    }
}

Agent2VerifyH7(
    heap: &Heap,
    a: &Arena,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    ts_base: u64,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    chunks: mut halo.ChunkPool,
    pub_pool: &halo.PublicBlockPool,
    atoms: &string.AtomTable,
    ss: &shape.ShapeSpace,
    types: &trusted.InstanceTypeTable,
    c2: trusted.SpawnClaim,
    id2: AgentId,
    reg: &AgentRegistry,
    bank: &AgentInboxBank,
    pub_sums: &verify.PublicChecksums,
    expected_ref: PublicRef,
): bool {
    var blk2 := trusted.AgentBlock.New(c2)
    defer {
        _ = blk2.Free()
    }
    var views2 := blk2.Split()
    pk2 := views2.AgentPoke()
    cx2 := views2.CxMut()
    cx2.cage_base = c.ObjBase()
    cx2.flags = cx2.flags | cx.FlagChecking

    var old2 := halo.OldAllocator.New(a, 2, 1)
    defer old2.Close()
    var large2 := halo.LargeAllocator.New(a, 2, 1)
    defer large2.Close()
    var pub2 := halo.PublicBlockAllocator.NewWithPool(a, 2, pub_pool)
    defer pub2.Close()
    var nur2 := halo.Nursery.New(a, 2)
    nur2.Attach(c, mut *cx2)

    var talloc2 := trusted.AgentTrustedAlloc.New(pool, 524_288)
    defer {
        _ = talloc2.Release()
    }
    var astate2 := halo.AgentObjectState.New(&talloc2, ts_base, 2, 0, mut *cx2) else {
        _ = nur2.Release(c, tbl, mut *bt, mut *chunks, mut *cx2, none)
        return false
    }
    defer astate2.Release(mut *cx2)
    var bctx2 := barrier.BarrierContext.New(a, pool, mut *cx2) else {
        _ = nur2.Release(c, tbl, mut *bt, mut *chunks, mut *cx2, none)
        return false
    }
    defer bctx2.Release()

    var sh2 := string.StrHeap(
        c: c,
        tbl: tbl,
        pool: pool,
        bt: mut *bt,
        chunks: mut *chunks,
        agent_cx: mut *cx2,
        nursery: mut nur2,
        old: mut old2,
        large: mut large2,
        public: mut pub2,
        bctx: mut bctx2,
        state: &astate2,
        secret: PubTestSecret,
    )
    var ag2 := shape.AgentShapes.New(&talloc2, &astate2, 2) else {
        _ = nur2.Release(c, tbl, mut *bt, mut *chunks, mut *cx2, none)
        return false
    }
    defer ag2.Release()
    var cyc2 := halo.OldCycle.New(a, pool, 2, sh2.old.SweepEpoch(), 256) else {
        _ = nur2.Release(c, tbl, mut *bt, mut *chunks, mut *cx2, none)
        return false
    }
    defer cyc2.Release()
    var r2 := realm.Realm.New(a, ss, none, 2, 0, 2, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), PubTestSecret) else {
        _ = nur2.Release(c, tbl, mut *bt, mut *chunks, mut *cx2, none)
        return false
    }
    defer r2.Release()
    names2 := runtime.InternNames(mut sh2, atoms) else {
        _ = nur2.Release(c, tbl, mut *bt, mut *chunks, mut *cx2, none)
        return false
    }
    var vs2 := stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes) else {
        _ = nur2.Release(c, tbl, mut *bt, mut *chunks, mut *cx2, none)
        return false
    }
    defer vs2.Release()
    var ct2 := trusted.CodeTable.New(64, 64) else {
        _ = nur2.Release(c, tbl, mut *bt, mut *chunks, mut *cx2, none)
        return false
    }
    defer ct2.Release()
    if !runtime.StartAgentLimits(mut *sh2.agent_cx, pk2, &vs2) {
        _ = nur2.Release(c, tbl, mut *bt, mut *chunks, mut *cx2, none)
        return false
    }
    no_fns: [0]runtime.NativeFn = []
    natives2 := runtime.RegisterNatives(mut ct2, &no_fns) else {
        _ = nur2.Release(c, tbl, mut *bt, mut *chunks, mut *cx2, none)
        return false
    }
    var out2 := List[u8].New(a)
    var embed_buf2 := List[u8].New(a)
    var trem2 := halo.TrustedRemembered.New(a)
    defer trem2.Close()
    var jobs2 := runtime.JobQueue.New(a)
    var env2 := runtime.Env(
        s: mut sh2,
        pk: pk2,
        cycle: mut cyc2,
        ss: ss,
        agent: some(&ag2),
        atoms: atoms,
        realm: mut r2,
        names: names2,
        call: runtime.Call,
        vs: mut vs2,
        code: mut ct2,
        ray: none,
        tier: none,
        first_glint_budget: none,
        natives: natives2,
        out: mut out2,
        embed_buf: mut embed_buf2,
        script: none,
        scratch: a,
        jobs: mut jobs2,
        trusted_rem: mut trem2,
        types: types,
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
    intr_ok := InstallTestIntrinsics(mut env2) else { false }
    if !intr_ok {
        _ = nur2.Release(c, tbl, mut *bt, mut *chunks, mut *cx2, none)
        return false
    }

    // Pop the InboxRecord relayed to Agent 2 and verify every cell in the published graph!
    var got_val := word.Undefined
    var acct: u64 = 0
    pop := bank.PopToReceiver(reg, id2)
    match pop {
        .Item(env: env_pop) {
            InboxEnvelope(rec: r, loop_fn: _, loop_arg: _) := env_pop
            refs := r.PublicRefs()
            if refs.Len() != 1 || refs[0].Index() != expected_ref.Index() {
                acct = r.accounted_bytes
                r.Release(heap)
                bank.CompleteConsumed(id2.slot, acct)
                _ = nur2.Release(c, tbl, mut *bt, mut *chunks, mut *cx2, none)
                return false
            }
            got_val = refs[0].ToValue()
            acct = r.accounted_bytes
            r.Release(heap)
            bank.CompleteConsumed(id2.slot, acct)
        }
        _ {
            _ = nur2.Release(c, tbl, mut *bt, mut *chunks, mut *cx2, none)
            return false
        }
    }

    var ok := false
    t := runtime.ReserveTopWith(mut env2, &[got_val]) else {
        _ = nur2.Release(c, tbl, mut *bt, mut *chunks, mut *cx2, none)
        return false
    }
    atom_txt := env2.s.InternBytes(env2.atoms, "txt".AsBytes()) else { 0 }
    v_txt := runtime.GenericGetNamed(mut env2, t.Load(&*env2.vs, 0), atom_txt)
    atom_arr := env2.s.InternBytes(env2.atoms, "arr".AsBytes()) else { 0 }
    v_arr := runtime.GenericGetNamed(mut env2, t.Load(&*env2.vs, 0), atom_arr)
    atom_bi := env2.s.InternBytes(env2.atoms, "bi".AsBytes()) else { 0 }
    v_bi := runtime.GenericGetNamed(mut env2, t.Load(&*env2.vs, 0), atom_bi)
    if word.IsString(v_txt) && word.IsObject(v_arr) && word.IsBigInt(v_bi) {
        e0 := elements.GetElement(&runtime.HeapOf(mut *env2.s), word.RefIndex(v_arr), 0) else { word.Undefined }
        limb0 := oct_object_bigint.CellsOf(&runtime.HeapOf(mut *env2.s)).Limb(word.RefIndex(v_bi), 1, 0)
        if e0 == word.BoxInt32(77) && limb0 == 987654321 {
            _ = NewNurseryObj(mut env2)
            env2.s.agent_cx.collect_due = 1
            runtime.Safepoint(mut env2)
            if RunFullCollectionOnEnv(mut env2, a) && VerifyPublicClosure(mut env2, t.Load(&*env2.vs, 0)) {
                rep := VerifyFullHv1(&env2, a, pub_sums)
                ok = rep.Ok()
            }
        }
    }
    runtime.Release(mut env2, t)
    _ = nur2.Release(c, tbl, mut *bt, mut *chunks, mut *cx2, none)
    return ok
}

Agent1PublishToInbox(
    heap: &Heap,
    a: &Arena,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    ts_base: u64,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    chunks: mut halo.ChunkPool,
    pub_pool: &halo.PublicBlockPool,
    atoms: &string.AtomTable,
    ss: &shape.ShapeSpace,
    types: &trusted.InstanceTypeTable,
    c1: trusted.SpawnClaim,
    id1: AgentId,
    id_mid: AgentId,
    reg: &AgentRegistry,
    bank: &AgentInboxBank,
    pub_sums: mut verify.PublicChecksums,
): ?PublicRef {
    var blk1 := trusted.AgentBlock.New(c1)
    defer {
        _ = blk1.Free()
    }
    var v1 := blk1.Split()
    pk1 := v1.AgentPoke()
    cx1 := v1.CxMut()
    cx1.cage_base = c.ObjBase()
    cx1.flags = cx1.flags | cx.FlagChecking
    var old1 := halo.OldAllocator.New(a, 1, 1)
    defer old1.Close()
    var large1 := halo.LargeAllocator.New(a, 1, 1)
    defer large1.Close()
    var pub1 := halo.PublicBlockAllocator.NewWithPool(a, 1, pub_pool)
    defer pub1.Close()
    var nur1 := halo.Nursery.New(a, 1)
    nur1.Attach(c, mut *cx1)
    var talloc1 := trusted.AgentTrustedAlloc.New(pool, 524_288)
    defer {
        _ = talloc1.Release()
    }
    var st1 := halo.AgentObjectState.New(&talloc1, ts_base, 1, 0, mut *cx1) else {
        _ = nur1.Release(c, tbl, mut *bt, mut *chunks, mut *cx1, none)
        return none
    }
    defer st1.Release(mut *cx1)
    var bctx1 := barrier.BarrierContext.New(a, pool, mut *cx1) else {
        _ = nur1.Release(c, tbl, mut *bt, mut *chunks, mut *cx1, none)
        return none
    }
    defer bctx1.Release()
    var sh1 := string.StrHeap(c: c, tbl: tbl, pool: pool, bt: mut *bt, chunks: mut *chunks, agent_cx: mut *cx1, nursery: mut nur1, old: mut old1, large: mut large1, public: mut pub1, bctx: mut bctx1, state: &st1, secret: PubTestSecret)
    var ag1 := shape.AgentShapes.New(&talloc1, &st1, 1) else {
        _ = nur1.Release(c, tbl, mut *bt, mut *chunks, mut *cx1, none)
        return none
    }
    defer ag1.Release()
    var cyc1 := halo.OldCycle.New(a, pool, 1, sh1.old.SweepEpoch(), 256) else {
        _ = nur1.Release(c, tbl, mut *bt, mut *chunks, mut *cx1, none)
        return none
    }
    defer cyc1.Release()
    var r1 := realm.Realm.New(a, ss, none, 1, 0, 1, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), PubTestSecret) else {
        _ = nur1.Release(c, tbl, mut *bt, mut *chunks, mut *cx1, none)
        return none
    }
    defer r1.Release()
    names1 := runtime.InternNames(mut sh1, atoms) else {
        _ = nur1.Release(c, tbl, mut *bt, mut *chunks, mut *cx1, none)
        return none
    }
    var vs1 := stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes) else {
        _ = nur1.Release(c, tbl, mut *bt, mut *chunks, mut *cx1, none)
        return none
    }
    defer vs1.Release()
    var ct1 := trusted.CodeTable.New(64, 64) else {
        _ = nur1.Release(c, tbl, mut *bt, mut *chunks, mut *cx1, none)
        return none
    }
    defer ct1.Release()
    if !runtime.StartAgentLimits(mut *sh1.agent_cx, pk1, &vs1) {
        _ = nur1.Release(c, tbl, mut *bt, mut *chunks, mut *cx1, none)
        return none
    }
    no_fns: [0]runtime.NativeFn = []
    natives1 := runtime.RegisterNatives(mut ct1, &no_fns) else {
        _ = nur1.Release(c, tbl, mut *bt, mut *chunks, mut *cx1, none)
        return none
    }
    var out1 := List[u8].New(a)
    var embed_buf1 := List[u8].New(a)
    var trem1 := halo.TrustedRemembered.New(a)
    defer trem1.Close()
    var jobs1 := runtime.JobQueue.New(a)
    var env1 := runtime.Env(s: mut sh1, pk: pk1, cycle: mut cyc1, ss: ss, agent: some(&ag1), atoms: atoms, realm: mut r1, names: names1, call: runtime.Call, vs: mut vs1, code: mut ct1, ray: none, tier: none, first_glint_budget: none, natives: natives1, out: mut out1, embed_buf: mut embed_buf1, script: none, scratch: a, jobs: mut jobs1, trusted_rem: mut trem1, types: types, after_collect: none, proxy: none, clock: none, symbol_reg: none, hash_gen: none, pinned_syms: none, random_state: runtime.RandomState.Default(), global_object: word.Undefined, root_scope: none, interrupt_hooks: trusted.NoInterruptHooks, host_event_loop: none, module_hooks: none)
    intr_ok1 := InstallTestIntrinsics(mut env1) else { false }
    if !intr_ok1 {
        _ = nur1.Release(c, tbl, mut *bt, mut *chunks, mut *cx1, none)
        return none
    }

    t1 := runtime.ReserveTop(mut env1, 5) else {
        _ = nur1.Release(c, tbl, mut *bt, mut *chunks, mut *cx1, none)
        return none
    }
    root := NewNurseryObj(mut env1)
    arr := NewNurseryArr(mut env1)
    t1.Store(mut *env1.vs, 0, root)
    t1.Store(mut *env1.vs, 1, arr)
    SetArrElemHelper(mut env1, word.RefIndex(t1.Load(&*env1.vs, 1)), 0, word.BoxInt32(77))
    s_a := NewPubStr(mut env1, "h7_")
    t1.Store(mut *env1.vs, 2, s_a)
    s_b := NewPubStr(mut env1, "handoff")
    t1.Store(mut *env1.vs, 3, s_b)
    var setup_ok := true
    rp := env1.s.Concat(word.RefIndex(t1.Load(&*env1.vs, 2)), word.RefIndex(t1.Load(&*env1.vs, 3))) else { 0 }
    if rp == 0 {
        setup_ok = false
    }
    bi := oct_object_bigint.NewBigInt(mut runtime.HeapOf(mut *env1.s), false, &[u64(987654321)]) else { 0 }
    if bi == 0 {
        setup_ok = false
    } else {
        t1.Store(mut *env1.vs, 4, word.EncodeBigIntUnchecked(bi))
    }
    if setup_ok && (!SetNamedData(mut env1, t1.Load(&*env1.vs, 0), "txt", word.EncodeStringUnchecked(rp)) || !SetNamedData(mut env1, t1.Load(&*env1.vs, 0), "arr", t1.Load(&*env1.vs, 1)) || !SetNamedData(mut env1, t1.Load(&*env1.vs, 0), "bi", t1.Load(&*env1.vs, 4))) {
        setup_ok = false
    }
    if !setup_ok {
        runtime.Release(mut env1, t1)
        _ = nur1.Release(c, tbl, mut *bt, mut *chunks, mut *cx1, none)
        return none
    }

    var stats1 := ShareStats(visited_cells: 0, step3: halo.PublishOutcome(collections: 0, copied_to_public: 0, thin_created: 0), committed_cells: 0)
    pub_w := ShareValueRecorded(mut env1, t1.Load(&*env1.vs, 0), pub_sums, mut stats1)
    if word.IsSentinel(pub_w) {
        runtime.Release(mut env1, t1)
        _ = nur1.Release(c, tbl, mut *bt, mut *chunks, mut *cx1, none)
        return none
    }
    t1.Store(mut *env1.vs, 0, pub_w)
    published_ref := PublishToPublicRef(mut env1, t1.Load(&*env1.vs, 0)) else {
        runtime.Release(mut env1, t1)
        _ = nur1.Release(c, tbl, mut *bt, mut *chunks, mut *cx1, none)
        return none
    }
    if !VerifyFullHv1(&env1, a, &*pub_sums).Ok() {
        runtime.Release(mut env1, t1)
        _ = nur1.Release(c, tbl, mut *bt, mut *chunks, mut *cx1, none)
        return none
    }
    runtime.Release(mut env1, t1)
    _ = nur1.Release(c, tbl, mut *bt, mut *chunks, mut *cx1, none)

    no_bytes: [0]u8 = []
    no_blks: [0]TransferredBlock = []
    rec_msg := InboxRecord.WithParts(heap, InboxRecordKind.Data, id1, &no_bytes, &[published_ref], &no_blks, 64) else {
        return none
    }
    if bank.PushRecord(reg, id_mid, rec_msg, false) != InboxPushStatus.Ok {
        return none
    }
    return some(published_ref)
}

test "L6-09 H7 multi-agent inbox handoff: Agent 1 shares graph -> PublicRef -> AgentInbox across tasks -> Agent 2 reads every cell + HV1 H2 after collections" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 33_554_432)
    ts_base := ts.Base()
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(8192, 256)
    defer bt.Release(&pool)
    var chunks := halo.ChunkPool.New(&a, &c)
    defer chunks.Close()
    var pub_pool := try halo.PublicBlockPool.New()
    defer pub_pool.Release()
    var atoms := try string.AtomTable.New(&pool)
    defer atoms.Release(&pool)
    var ss_store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try shape.ShapeSpace.New(&pool, &ss_store, 4096, 64, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    try cell.PopulateInstanceTypeTable(mut types)
    try closure.RegisterClosureTypes(mut types)
    try exotic.RegisterExoticTypes(mut types)
    try string.RegisterTypes(mut types)
    try oct_object_bigint.RegisterTypes(mut types)
    try elements.RegisterStoreTypes(mut types)

    var reg := try AgentRegistry.New(&a, 3, 4)
    defer reg.Close()
    var bank := try AgentInboxBank.New(sys.heap, 4)
    defer bank.Close()
    c1 := reg.SpawnSlot(true, false).Must()
    id1 := reg.IdOf(&c1)
    c_mid := reg.SpawnSlot(true, false).Must()
    id_mid := reg.IdOf(&c_mid)
    var blk_mid := trusted.AgentBlock.New(c_mid)
    defer {
        _ = blk_mid.Free()
    }
    c2 := reg.SpawnSlot(true, false).Must()
    id2 := reg.IdOf(&c2)
    bank.PrepareOccupant(id1.slot, id1.signifier, DefaultQueueLimit, 64 << 20)
    bank.PrepareOccupant(id_mid.slot, id_mid.signifier, DefaultQueueLimit, 64 << 20)
    bank.PrepareOccupant(id2.slot, id2.signifier, DefaultQueueLimit, 64 << 20)

    var pub_sums := verify.PublicChecksums.New(&a)
    defer pub_sums.Done()
    published_ref := Agent1PublishToInbox(
        sys.heap,
        &a,
        &c,
        &tbl,
        ts_base,
        &pool,
        mut bt,
        mut chunks,
        &pub_pool,
        &atoms,
        &ss,
        &types,
        c1,
        id1,
        id_mid,
        &reg,
        &bank,
        mut pub_sums,
    ).Must()

    // Relay PublicRef across a concurrent Mk task boundary via `sys.io.Scope()` -> `Agent 2` inbox!
    var relay := H7RelayArgs(
        heap: sys.heap,
        reg: &reg,
        bank: &bank,
        id_mid: id_mid,
        id2: id2,
        expected_ref: published_ref,
        relay_ok: atomic.Atomic[u32].New(0),
    )
    scope sc := sys.io.Scope() {
        sc.go H7RelayTask(&relay)
    }
    Assert(relay.relay_ok.Load(atomic.Acquire) == 1)

    Assert(Agent2VerifyH7(
        sys.heap,
        &a,
        &c,
        &tbl,
        ts_base,
        &pool,
        mut bt,
        mut chunks,
        &pub_pool,
        &atoms,
        &ss,
        &types,
        c2,
        id2,
        &reg,
        &bank,
        &pub_sums,
        published_ref,
    ))

    if s1 := reg.LookupLive(id1) {
        _ = s1.TransitionToTerminating()
        s1.CloseUsers()
        bank.DrainOnTeardown(id1.slot)
    }
    if sm := reg.LookupLive(id_mid) {
        _ = sm.TransitionToTerminating()
        sm.CloseUsers()
        bank.DrainOnTeardown(id_mid.slot)
    }
    if s2 := reg.LookupLive(id2) {
        _ = s2.TransitionToTerminating()
        s2.CloseUsers()
        bank.DrainOnTeardown(id2.slot)
    }
}
