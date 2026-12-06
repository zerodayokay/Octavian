// Why: cluster-shared declaration shapes, multi-agent private class shapes, and polymorphic transitions with feedback must hold under concurrency.
// What: tests for shared struct/array/mutex/condition shapes, 8-agent class instantiation with full HV1/S13/S12 walks, and 8-agent polymorphic transition and feedback races.
// How: launches 8 carrier threads concurrently creating shapes and mutating FeedbackBytes while verifying monotonic invariants.

import cell
import oct_base.hash
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.trusted
import oct_heap.verify
import oct_heap.walk
import oct_heap.word
import oct_platform.vm
import std.atomic
import std.build
import std.runtime

const L603Secret: hash.Secret = hash.Secret(k0: 0x2468_ACE0_1357_9BDF, k1: 0xFDB9_7531_0ECA_8642)

SharedDeclCarrier(
    d_io: Io,
    ss: &ShapeSpace,
    eval_token: u64,
    keys: &[3]u32,
    out_struct: &atomic.Atomic[u32],
    out_arr: &atomic.Atomic[u32],
    out_mtx: &atomic.Atomic[u32],
    out_cond: &atomic.Atomic[u32],
    errors: &atomic.Atomic[u32],
) {
    scope s := d_io.Scope() {
        s.go SharedDeclTask(ss, eval_token, keys, out_struct, out_arr, out_mtx, out_cond, errors)
    }
}

SharedDeclTask(
    ss: &ShapeSpace,
    eval_token: u64,
    keys: &[3]u32,
    out_struct: &atomic.Atomic[u32],
    out_arr: &atomic.Atomic[u32],
    out_mtx: &atomic.Atomic[u32],
    out_cond: &atomic.Atomic[u32],
    errors: &atomic.Atomic[u32],
) {
    sid := ss.CreateSharedStructShape(eval_token, word.Null, keys[0..3], AttrWritable | AttrEnumerable) else {
        // acq_rel; pairs with the acquire load after scope joins
        _ = errors.FetchAdd(1, atomic.AcqRel)
        return
    }
    arr := ss.GetOrCreateSharedArrayShape(word.Null) else {
        _ = errors.FetchAdd(1, atomic.AcqRel)
        return
    }
    mtx := ss.GetOrCreateMutexShape(word.Null) else {
        _ = errors.FetchAdd(1, atomic.AcqRel)
        return
    }
    cond := ss.GetOrCreateConditionShape(word.Null) else {
        _ = errors.FetchAdd(1, atomic.AcqRel)
        return
    }
    // release; pairs with acquire loads after scope joins
    out_struct.Store(sid, atomic.Release)
    out_arr.Store(arr, atomic.Release)
    out_mtx.Store(mtx, atomic.Release)
    out_cond.Store(cond, atomic.Release)
}

test "L6-03 EX10: cluster-shared immutable declaration shapes, SharedArray/Mutex/Condition, and no-transitions invariant" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 1, 4_194_304)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var ss_store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try ShapeSpace.New(&pool, &ss_store, 4096, 32, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }

    keys: [3]u32 = [101, 102, 103]
    var struct_ids: [8]atomic.Atomic[u32] = [
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
    ]
    var arr_ids: [8]atomic.Atomic[u32] = [
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
    ]
    var mtx_ids: [8]atomic.Atomic[u32] = [
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
    ]
    var cond_ids: [8]atomic.Atomic[u32] = [
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
    ]
    errors := atomic.Atomic[u32].New(0)
    scope sh := sys.io.Scope() {
        for t in 0..8 {
            sh.go SharedDeclCarrier(runtime.Dedicated(sys.io), &ss, 0xD3C1_0001, &keys, &struct_ids[t], &arr_ids[t], &mtx_ids[t], &cond_ids[t], &errors)
        }
    }
    err_bits := errors.Load(atomic.Acquire)
    Assert((err_bits & 1) == 0)
    Assert((err_bits & 2) == 0)
    Assert((err_bits & 4) == 0)
    Assert((err_bits & 8) == 0)
    Assert((err_bits & 16) == 0)
    Assert((err_bits & 32) == 0)
    Assert((err_bits & 64) == 0)
    Assert((err_bits & 128) == 0)
    Assert(err_bits == 0)
    s0 := struct_ids[0].Load(atomic.Acquire)
    a0 := arr_ids[0].Load(atomic.Acquire)
    m0 := mtx_ids[0].Load(atomic.Acquire)
    c0 := cond_ids[0].Load(atomic.Acquire)
    Assert(s0 != trusted.InvalidShapeId && a0 != trusted.InvalidShapeId && m0 != trusted.InvalidShapeId && c0 != trusted.InvalidShapeId)
    for t in 1..8 {
        Assert(struct_ids[t].Load(atomic.Acquire) == s0)
        Assert(arr_ids[t].Load(atomic.Acquire) == a0)
        Assert(mtx_ids[t].Load(atomic.Acquire) == m0)
        Assert(cond_ids[t].Load(atomic.Acquire) == c0)
    }

    // Distinct declaration evaluations (eval_token == 0 or different eval_token) yield distinct cluster shapes.
    s_other := try ss.CreateSharedStructShape(0xD3C1_0002, word.Null, keys[0..3], AttrWritable | AttrEnumerable)
    s_anon1 := try ss.CreateSharedStructShape(0, word.Null, keys[0..3], AttrWritable | AttrEnumerable)
    s_anon2 := try ss.CreateSharedStructShape(0, word.Null, keys[0..3], AttrWritable | AttrEnumerable)
    Assert(s_other != s0 && s_anon1 != s0 && s_anon2 != s_anon1)

    // Verify record invariants & S13 inductive check.
    srec := ss.GetShape(s0)
    Assert(srec.owner == 0 && srec.instance_type == InstanceSharedStruct)
    Assert((srec.flags & (ShapeFlagSealed | ShapeFlagNoTransitions | ShapeFlagExtensible)) == (ShapeFlagSealed | ShapeFlagNoTransitions))
    Assert(srec.internal_words == SharedStructFixedInternalWords && srec.inline_cap == 3 && srec.prop_count == 3)
    Assert(srec.field_feedback != NoFeedbackRun && srec.parent == trusted.InvalidShapeId)
    for i in 0..3 {
        d := ss.LookupProperty(s0, keys[i], KeyHash(keys[i])).Must()
        Assert(d.slot == Trunc[u32](i) && d.attrs == (AttrWritable | AttrEnumerable))
        loc := ResolveSlot(&srec, d.slot)
        Assert(loc.is_inline && loc.inline_byte_offset == cell.InlineSlotOffset(2, Trunc[u32](i)))
    }
    arec := ss.GetShape(a0)
    mrec := ss.GetShape(m0)
    crec := ss.GetShape(c0)
    Assert(arec.owner == 0 && arec.instance_type == InstanceSharedArray && arec.internal_words == SharedArrayFixedInternalWords && arec.inline_cap == 0 && arec.prop_count == 0)
    Assert(mrec.owner == 0 && mrec.instance_type == InstanceMutex && mrec.internal_words == MutexFixedInternalWords && mrec.inline_cap == 0 && mrec.prop_count == 0)
    Assert(crec.owner == 0 && crec.instance_type == InstanceCondition && crec.internal_words == ConditionFixedInternalWords && crec.inline_cap == 0 && crec.prop_count == 0)
    for id in [s0, a0, m0, c0] {
        Assert(VerifyShapeS13Hook(ss.VerifyCtx(), id) == cx.CheckPassed)
        Assert(ShapeChecksumHook(ss.VerifyCtx(), id) != 0)
        Assert(ss.ChildCount(id) == 0 && !ss.Table().HasTransitionTable(id))
    }

    // No-transitions invariant enforced on every transition path.
    for id in [s0, a0, m0, c0] {
        var refused_add := false
        _ = ss.AddDataProperty(id, 999, AttrDefaultData) else { refused_add = true }
        var refused_freeze := false
        _ = ss.Transition(none, id, trusted.ShapeEdge(kind: EdgeFreeze, attrs: 0, key: 0), false) else { refused_freeze = true }
        var refused_fresh := false
        _ = ss.FreshTransition(none, id, DataEdge(999), false) else { refused_fresh = true }
        var refused_dict := false
        _ = ss.DictionaryShape(none, id) else { refused_dict = true }
        var refused_proto := false
        _ = ss.PrototypeShape(none, id) else { refused_proto = true }
        Assert(refused_add && refused_freeze && refused_fresh && refused_dict && refused_proto)
        Assert(ss.ChildCount(id) == 0 && !ss.Table().HasTransitionTable(id))
    }

    // Invalid shared struct declaration shapes are refused (duplicate keys, private/accessor/configurable attrs).
    dup_keys: [3]u32 = [101, 102, 101]
    var refused_dup := false
    _ = ss.CreateSharedStructShape(0, word.Null, dup_keys[0..3], AttrWritable | AttrEnumerable) else { refused_dup = true }
    var refused_priv := false
    _ = ss.CreateSharedStructShape(0, word.Null, keys[0..3], AttrPrivate | AttrWritable) else { refused_priv = true }
    var refused_conf := false
    _ = ss.CreateSharedStructShape(0, word.Null, keys[0..3], AttrDefaultData) else { refused_conf = true }
    Assert(refused_dup && refused_priv && refused_conf)

    // Planted bad descriptor slot fails S13 check (debug/check builds; PlantDescriptorForTest is disabled in Release),
    // and FreeShape cleans up retired declaration shapes (S20).
    if build.Profile != build.ProfileKind.Release {
        Assert(ss.PlantDescriptorForTest(s0, 1, PackDescriptor(keys[1], AttrWritable | AttrEnumerable, 7)))
        Assert(VerifyShapeS13Hook(ss.VerifyCtx(), s0) == S13Failed)
    }
    Assert(ss.FreeShape(s_other) && ss.ReleaseRetiredShapes() >= 1 && !ss.GetShape(s_other).IsValid())
}

/// Per-agent pre-allocated heap cells for the 8-agent S12/HV1 test (each agent owns its own private old block).
struct AgentClassSlot {
    agent_id: u32
    proto_idx: u32
    inst_idx: [4]u32
}

const MultiAgentCount: int = 8

AgentClassCarrier(
    d_io: Io,
    ss: &ShapeSpace,
    pool: &trusted.TrustedPool,
    ts_base: u64,
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    cluster_root: u32,
    slot: &AgentClassSlot,
    out_root: &atomic.Atomic[u32],
    out_final: &atomic.Atomic[u32],
    out_overlay: &atomic.Atomic[u32],
    errors: &atomic.Atomic[u32],
) {
    scope s := d_io.Scope() {
        s.go AgentClassTask(ss, pool, ts_base, c, bt, cluster_root, slot, out_root, out_final, out_overlay, errors)
    }
}

AgentClassTask(
    ss: &ShapeSpace,
    pool: &trusted.TrustedPool,
    ts_base: u64,
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    cluster_root: u32,
    slot: &AgentClassSlot,
    out_root: &atomic.Atomic[u32],
    out_final: &atomic.Atomic[u32],
    out_overlay: &atomic.Atomic[u32],
    errors: &atomic.Atomic[u32],
) {
    var alloc := trusted.AgentTrustedAlloc.New(pool, 262_144)
    defer {
        _ = alloc.Release()
    }
    var acx := cx.NewCx()
    acx.agent_id = slot.agent_id
    var state := halo.AgentObjectState.New(&alloc, ts_base, L603Secret.k0, u64(slot.agent_id), mut acx) else {
        _ = errors.FetchAdd(1, atomic.AcqRel)
        return
    }
    defer state.Release(mut acx)
    var ag := AgentShapes.NewFromCx(&alloc, &state, &acx) else {
        _ = errors.FetchAdd(1, atomic.AcqRel)
        return
    }
    defer ag.Release()
    if !ag.MatchesCx(&acx) || ag.Id() != slot.agent_id {
        _ = errors.FetchAdd(1, atomic.AcqRel)
        return
    }

    // Pin the agent's private class prototype (S12).
    _ = bt.CellFetchOrGc(c, slot.proto_idx, cage.ObjectHeaderBytes, cage.GcPinned)
    _ = bt.IncPinned(slot.proto_idx >> 12)
    proto_val := word.EncodeObject(slot.proto_idx) else {
        _ = errors.FetchAdd(1, atomic.AcqRel)
        return
    }

    // Instantiate agent-local class shape (private prototype) and two field transitions, plus an overlay child.
    root := ss.GetOrCreateRootShape(some(&ag), MakeRootShapeKey(InstanceOrdinary, proto_val, 2, 0, 0, acx.agent_id)) else {
        _ = errors.FetchAdd(1, atomic.AcqRel)
        return
    }
    s1 := ss.Transition(some(&ag), root, DataEdge(801), false) else {
        _ = errors.FetchAdd(1, atomic.AcqRel)
        return
    }
    s2 := ss.Transition(some(&ag), s1, DataEdge(802), false) else {
        _ = errors.FetchAdd(1, atomic.AcqRel)
        return
    }
    ov := ss.Transition(some(&ag), cluster_root, trusted.ShapeEdge(kind: EdgeAddPrivate, attrs: AttrPrivateField, key: u64(0x0100 +% slot.agent_id)), true) else {
        _ = errors.FetchAdd(1, atomic.AcqRel)
        return
    }
    if ss.GetShape(root).owner != acx.agent_id || ss.GetShape(s1).owner != acx.agent_id || ss.GetShape(s2).owner != acx.agent_id || ss.GetShape(ov).owner != acx.agent_id {
        _ = errors.FetchAdd(1, atomic.AcqRel)
        return
    }
    out_root.Store(root, atomic.Release)
    out_final.Store(s2, atomic.Release)
    out_overlay.Store(ov, atomic.Release)

    // Stamp the agent's own private instances with its agent-local class shapes.
    inst_size := cell.ObjectCellSize(0, 2)
    for k in 0..4 {
        idx := slot.inst_idx[k]
        use_shape := if k == 3 { ov } else { s2 }
        if !bt.CellStoreShapeId(c, idx, inst_size, use_shape) {
            _ = errors.FetchAdd(1, atomic.AcqRel)
            return
        }
        if !bt.CellInitValue(c, idx, inst_size, cell.InlineSlotOffset(0, 0), word.BoxInt32(Cast[i32](slot.agent_id *% 10 +% Trunc[u32](k)))) {
            _ = errors.FetchAdd(1, atomic.AcqRel)
            return
        }
    }
}

test "L6-03 S11 S12 HV1: 8 concurrent agents instantiate one class/shapes and HV1 confirms exclusive owner usage" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 8_388_608)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    ts_base := ts.Base()
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 256)
    defer bt.Release(&pool)
    var chunks := halo.ChunkPool.New(&a, &c)
    defer chunks.Close()
    var ss_store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try ShapeSpace.New(&pool, &ss_store, 16384, 64, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    try cell.PopulateInstanceTypeTable(mut types)

    cluster_root := try ss.GetOrCreateRootShape(none, MakeRootShapeKey(InstanceOrdinary, word.Null, 2, 0, 0, 0))
    proto_shape := try ss.GetOrCreateRootShape(none, MakeRootShapeKey(InstanceOrdinary, word.Null, 0, 0, 0, 0))

    // Pre-allocate each of the 8 agents its own private prototype and 4 instances in its own OldAllocator blocks.
    var slots: [MultiAgentCount]AgentClassSlot = [
        AgentClassSlot(agent_id: 1, proto_idx: 0, inst_idx: [0; 4]),
        AgentClassSlot(agent_id: 2, proto_idx: 0, inst_idx: [0; 4]),
        AgentClassSlot(agent_id: 3, proto_idx: 0, inst_idx: [0; 4]),
        AgentClassSlot(agent_id: 4, proto_idx: 0, inst_idx: [0; 4]),
        AgentClassSlot(agent_id: 5, proto_idx: 0, inst_idx: [0; 4]),
        AgentClassSlot(agent_id: 6, proto_idx: 0, inst_idx: [0; 4]),
        AgentClassSlot(agent_id: 7, proto_idx: 0, inst_idx: [0; 4]),
        AgentClassSlot(agent_id: 8, proto_idx: 0, inst_idx: [0; 4]),
    ]
    inst_size := cell.ObjectCellSize(0, 2)
    for i in 0..MultiAgentCount {
        var old_i := halo.OldAllocator.New(&a, slots[i].agent_id, 1)
        defer old_i.Close()
        var acx := cx.NewCx()
        acx.agent_id = slots[i].agent_id
        p := try old_i.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &acx, 16, proto_shape, 11, none)
        Assert(bt.CellInitWord1(&c, p, 16, 0, 0))
        slots[i].proto_idx = p
        for k in 0..4 {
            inst := try old_i.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &acx, inst_size, cluster_root, 11, none)
            Assert(bt.CellInitWord1(&c, inst, inst_size, 0, 0))
            Assert(bt.CellInitValue(&c, inst, inst_size, cell.InlineSlotOffset(0, 0), word.Undefined))
            Assert(bt.CellInitValue(&c, inst, inst_size, cell.InlineSlotOffset(0, 1), word.Undefined))
            slots[i].inst_idx[k] = inst
        }
    }

    var out_roots: [MultiAgentCount]atomic.Atomic[u32] = [
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
    ]
    var out_finals: [MultiAgentCount]atomic.Atomic[u32] = [
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
    ]
    var out_overlays: [MultiAgentCount]atomic.Atomic[u32] = [
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
    ]
    errors := atomic.Atomic[u32].New(0)
    scope sh := sys.io.Scope() {
        for i in 0..MultiAgentCount {
            sh.go AgentClassCarrier(runtime.Dedicated(sys.io), &ss, &pool, ts_base, &c, &bt, cluster_root, &slots[i], &out_roots[i], &out_finals[i], &out_overlays[i], &errors)
        }
    }
    err_bits := errors.Load(atomic.Acquire)
    Assert((err_bits & 1) == 0)
    Assert((err_bits & 2) == 0)
    Assert((err_bits & 4) == 0)
    Assert((err_bits & 8) == 0)
    Assert((err_bits & 16) == 0)
    Assert((err_bits & 32) == 0)
    Assert((err_bits & 64) == 0)
    Assert((err_bits & 128) == 0)
    Assert(err_bits == 0)

    // Distinct agent-local shapes per agent, each carrying its agent_id as owner (A-07, S12).
    for i in 0..MultiAgentCount {
        f_i := out_finals[i].Load(atomic.Acquire)
        ov_i := out_overlays[i].Load(atomic.Acquire)
        r_i := out_roots[i].Load(atomic.Acquire)
        Assert(ss.GetShape(f_i).owner == slots[i].agent_id)
        Assert(ss.GetShape(ov_i).owner == slots[i].agent_id)
        for j in (i + 1)..MultiAgentCount {
            Assert(r_i != out_roots[j].Load(atomic.Acquire))
            Assert(f_i != out_finals[j].Load(atomic.Acquire))
            Assert(ov_i != out_overlays[j].Load(atomic.Acquire))
        }
    }

    // HV1 runs full walk + S13 + S12 check across the entire multi-agent heap.
    var sums := try verify.ShapeChecksums.New(16384, 64)
    defer sums.Release()
    hooks := cx.VerifyHooks(ctx: ss.VerifyCtx(), shape_checksum: some(ShapeChecksumHook), check_object: none, check_shape: some(VerifyShapeS13Hook))
    hv := walk.HeapView(c: &c, bt: &bt, shapes: ss.Table(), types: &types, open_top: 0, open_block: 0)
    rep := try verify.VerifyHeap(&a, &hv, &hooks, &sums)
    Assert(rep.Ok())

    // Teardown cleanup: freeing agent 1's shapes leaves agents 2..8 live and intact (S12, S20).
    freed_1 := ss.FreeAgentShapes(1)
    Assert(freed_1 >= 4)
    Assert(ss.Table().RefExact(out_finals[0].Load(atomic.Acquire)).IsNone() && ss.Table().RefExact(out_finals[1].Load(atomic.Acquire)).IsSome())
}

const PolySiteRounds: int = 128

PolyAgentCarrier(
    d_io: Io,
    ss: &ShapeSpace,
    pool: &trusted.TrustedPool,
    ts_base: u64,
    agent_id: u32,
    shared_site: u32,
    fb_run: u32,
    fb_lock: &atomic.Spin[u32],
    done: &atomic.Atomic[u32],
    errors: &atomic.Atomic[u32],
) {
    scope s := d_io.Scope() {
        s.go PolyAgentTask(ss, pool, ts_base, agent_id, shared_site, fb_run, fb_lock, done, errors)
    }
}

PolyAgentTask(
    ss: &ShapeSpace,
    pool: &trusted.TrustedPool,
    ts_base: u64,
    agent_id: u32,
    shared_site: u32,
    fb_run: u32,
    fb_lock: &atomic.Spin[u32],
    done: &atomic.Atomic[u32],
    errors: &atomic.Atomic[u32],
) {
    var alloc := trusted.AgentTrustedAlloc.New(pool, 262_144)
    defer {
        _ = alloc.Release()
    }
    var acx := cx.NewCx()
    acx.agent_id = agent_id
    var state := halo.AgentObjectState.New(&alloc, ts_base, L603Secret.k0, u64(agent_id), mut acx) else {
        _ = errors.FetchOr(1, atomic.AcqRel)
        _ = done.FetchAdd(1, atomic.AcqRel)
        return
    }
    defer state.Release(mut acx)
    var ag := AgentShapes.NewFromCx(&alloc, &state, &acx) else {
        _ = errors.FetchOr(2, atomic.AcqRel)
        _ = done.FetchAdd(1, atomic.AcqRel)
        return
    }
    defer ag.Release()

    // Drive shared site polymorphically (4 shared edges + agent-local overlay edges) and update FeedbackBytes
    // monotonically with LB6 checked on each Publish.
    fb := ss.Feedback()
    my_bit: u8 = u8(1) << Trunc[u8]((agent_id -% 1) & 7)
    for r in 0..PolySiteRounds {
        poly_key := 3000 +% Trunc[u32](r & 3)
        child := ss.AddDataProperty(shared_site, poly_key, AttrDefaultData) else {
            _ = errors.FetchOr(4, atomic.AcqRel)
            _ = done.FetchAdd(1, atomic.AcqRel)
            return
        }
        if ss.GetShape(child).owner != 0 {
            _ = errors.FetchOr(8, atomic.AcqRel)
        }
        // Also drive agent-local overlay transition off the same site.
        ov := ss.Transition(some(&ag), shared_site, trusted.ShapeEdge(kind: EdgeAddPrivate, attrs: AttrPrivateField, key: u64(0xE000 +% agent_id)), true) else {
            _ = errors.FetchOr(16, atomic.AcqRel)
            _ = done.FetchAdd(1, atomic.AcqRel)
            return
        }
        if ss.GetShape(ov).owner != agent_id {
            _ = errors.FetchOr(32, atomic.AcqRel)
        }
        if fb.NeedsGeneralize(fb_run, my_bit) {
            var g := fb_lock.Lock()
            cur := fb.ReadForWriter(fb_run)
            next := cur | my_bit
            if next != cur && !fb.Publish(fb_run, next) {
                _ = errors.FetchOr(64, atomic.AcqRel)
            }
            g.Unlock()
        }
    }
    // release; pairs with acquire in observer & join
    _ = done.FetchAdd(1, atomic.Release)
}

PolyReaderCarrier(
    d_io: Io,
    fb: &FeedbackBytes,
    fb_run: u32,
    done: &atomic.Atomic[u32],
    errors: &atomic.Atomic[u32],
) {
    scope s := d_io.Scope() {
        s.go PolyReaderTask(fb, fb_run, done, errors)
    }
}

PolyReaderTask(
    fb: &FeedbackBytes,
    fb_run: u32,
    done: &atomic.Atomic[u32],
    errors: &atomic.Atomic[u32],
) {
    var seen: u8 = 0
    for {
        finished := done.Load(atomic.Acquire) == Trunc[u32](MultiAgentCount)
        cur := fb.Read(fb_run)
        // LB6: observed lattice word only gains bits.
        if (seen & ~cur) != 0 {
            _ = errors.FetchOr(128, atomic.AcqRel)
        }
        seen = cur
        if finished {
            return
        }
    }
}

test "L6-03 CT7.7 LB6: 8 agents drive shared polymorphic transition and FeedbackBytes site with monotonic LB6 assertions" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 2, 8_388_608)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    ts_base := ts.Base()
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var ss_store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try ShapeSpace.New(&pool, &ss_store, 16384, 32, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }

    root := try ss.GetOrCreateRootShape(none, MakeRootShapeKey(InstanceOrdinary, word.Null, 8, 0, 0, 0))
    site := try ss.AddDataProperty(root, 2999, AttrDefaultData)
    fb_run := ss.GetShape(site).field_feedback
    Assert(fb_run != NoFeedbackRun)

    var fb_lock := atomic.Spin[u32].New(0)
    done := atomic.Atomic[u32].New(0)
    errors := atomic.Atomic[u32].New(0)

    scope sh := sys.io.Scope() {
        for i in 0..MultiAgentCount {
            sh.go PolyAgentCarrier(runtime.Dedicated(sys.io), &ss, &pool, ts_base, Trunc[u32](i + 1), site, fb_run, &fb_lock, &done, &errors)
        }
        for _ in 0..2 {
            sh.go PolyReaderCarrier(runtime.Dedicated(sys.io), ss.Feedback(), fb_run, &done, &errors)
        }
    }
    err_bits := errors.Load(atomic.Acquire)
    Assert((err_bits & 1) == 0)
    Assert((err_bits & 2) == 0)
    Assert((err_bits & 4) == 0)
    Assert((err_bits & 8) == 0)
    Assert((err_bits & 16) == 0)
    Assert((err_bits & 32) == 0)
    Assert((err_bits & 64) == 0)
    Assert((err_bits & 128) == 0)
    Assert(err_bits == 0)
    Assert(ss.Feedback().Read(fb_run) == 0xFF)
    Assert(ss.ChildCount(site) == 4)
    for k in 0..4 {
        cid := ss.LookupTransition(none, site, DataEdge(3000 +% Trunc[u32](k)), false).Must()
        Assert(VerifyShapeS13Hook(ss.VerifyCtx(), cid) == cx.CheckPassed)
    }
}
