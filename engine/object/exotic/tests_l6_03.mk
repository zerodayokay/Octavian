// Why: shared structs, shared arrays, Atomics primitives, cross-realm field feedback invalidation, and multi-agent races must remain sound.
// What: tests for SharedStruct/SharedArray/Mutex/Condition layouts, 8-carrier identity-hash races, multi-realm dependency invalidation on field generalization, and S17 acquire-read races.
// How: spawns concurrent worker tasks across carriers and verifies both heap walks and cross-realm DepTable invalidation.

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
import protector
import shape
import std.atomic
import std.runtime

const SharedTestSecret: hash.Secret = hash.Secret(k0: 0x3355_7799_BBDD_FF11, k1: 0x11FF_DDBB_9977_5533)

HashRaceCarrier(
    d_io: Io,
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    pool: &trusted.TrustedPool,
    ts_base: u64,
    agent_id: u32,
    obj_idx: u32,
    obj_size: u64,
    out_hash: &atomic.Atomic[u32],
    errors: &atomic.Atomic[u32],
) {
    scope s := d_io.Scope() {
        s.go HashRaceTask(c, bt, pool, ts_base, agent_id, obj_idx, obj_size, out_hash, errors)
    }
}

HashRaceTask(
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    pool: &trusted.TrustedPool,
    ts_base: u64,
    agent_id: u32,
    obj_idx: u32,
    obj_size: u64,
    out_hash: &atomic.Atomic[u32],
    errors: &atomic.Atomic[u32],
) {
    var alloc := trusted.AgentTrustedAlloc.New(pool, 65_536)
    defer {
        _ = alloc.Release()
    }
    var acx := cx.NewCx()
    acx.agent_id = agent_id
    var state := halo.AgentObjectState.New(&alloc, ts_base, SharedTestSecret.k0, u64(agent_id), mut acx) else {
        _ = errors.FetchAdd(1, atomic.AcqRel)
        return
    }
    defer state.Release(mut acx)
    hasher := cell.AgentHashGen.New(&state, agent_id, SharedTestSecret)
    h := SharedObjectIdentityHash(c, bt, obj_idx, obj_size, &hasher) else {
        _ = errors.FetchAdd(1, atomic.AcqRel)
        return
    }
    out_hash.Store(h, atomic.Release)
}

test "L6-03 EX10 04 5.1 5.2: SharedStruct, SharedArray, Mutex and Condition layouts, offsets and HV1" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var c2 := try cage.Cage.Reserve(mut tbl, 2, vm.ClusterPreset.Compact, 0)
    defer c2.Release(mut tbl)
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
    var pub_alloc := halo.PublicBlockAllocator.New(&a, 1)
    defer pub_alloc.Close()

    var ss_store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try shape.ShapeSpace.New(&pool, &ss_store, 4096, 32, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    try cell.PopulateInstanceTypeTable(mut types)
    try RegisterExoticTypes(mut types)

    // 1. InstanceTypeTable descriptors for SharedStruct, SharedArray, Mutex, and Condition types.
    d_ss := types.Get(InstanceSharedStruct)
    d_sa := types.Get(InstanceSharedArray)
    d_mx := types.Get(InstanceMutex)
    d_cv := types.Get(InstanceCondition)
    Assert(d_ss.IsValid() && d_ss.fixed_internal_words == 2 && d_ss.has_word1_refs == 0 && d_ss.var_kind == trusted.VarNone)
    Assert(d_ss.FieldKindAt(0) == trusted.FieldKindRaw && d_ss.FieldKindAt(1) == trusted.FieldKindRaw && d_ss.CellSize(0) == 32)
    Assert(d_sa.IsValid() && d_sa.fixed_internal_words == 3 && d_sa.has_word1_refs == 0 && d_sa.var_kind == trusted.VarElements && u64(d_sa.var_count_offset) == OffSharedArrayLength && d_sa.var_unit == 8)
    Assert(d_sa.CellSize(0) == 40 && d_sa.CellSize(0) +% d_sa.VarBytes(5).Must() == SharedArrayCellSize(5))
    Assert(d_mx.IsValid() && d_mx.fixed_internal_words == 2 && d_mx.has_word1_refs == 0 && d_mx.CellSize(0) == MutexCellSize)
    Assert(d_cv.IsValid() && d_cv.fixed_internal_words == 3 && d_cv.has_word1_refs == 0 && d_cv.CellSize(0) == ConditionCellSize)

    // 2. SharedStruct layout: lock word (16) + identity hash (24) precede aligned 8-byte fields at ResolveSlot offsets.
    keys: [3]u32 = [201, 202, 203]
    ss_sid := try ss.CreateSharedStructShape(0xAA01, word.Null, keys[0..3], shape.AttrWritable | shape.AttrEnumerable)
    ss_rec := ss.GetShape(ss_sid)
    Assert(OffSharedLockWord == 16 && OffSharedIdentityHash == 24)
    for i in 0..3 {
        loc := shape.ResolveSlot(&ss_rec, Trunc[u32](i))
        Assert(loc.is_inline && loc.inline_byte_offset == SharedStructFieldOffset(Trunc[u32](i)) && (loc.inline_byte_offset & 7) == 0)
    }

    var acx := cx.NewCx()
    acx.agent_id = 1
    st_idx := try SharedStructCreate(mut pub_alloc, &c, &tbl, &pool, mut bt, mut chunks, &acx, ss_sid, &ss_rec)
    Assert((bt.CellLoadGc(&c, st_idx, SharedStructCellSize(3)) & (cage.GcPublic | cage.GcPinned)) == (cage.GcPublic | cage.GcPinned))
    Assert(bt.CellLoadValue(&c, st_idx, SharedStructCellSize(3), OffSharedLockWord) == 0)
    Assert(bt.CellLoadRef32(&c, st_idx, SharedStructCellSize(3), OffSharedIdentityHash) == 0)
    for i in 0..3 {
        Assert((try SharedStructLoadField(&c, &bt, st_idx, &ss_rec, Trunc[u32](i))) == word.Undefined)
    }

    // A13: primitives and public shared types store cleanly; sentinels/internal specials and non-shared objects are refused.
    try SharedStructStoreField(&c, &bt, ss.Table(), st_idx, &ss_rec, 0, word.BoxInt32(77))
    try SharedStructStoreField(&c, &bt, ss.Table(), st_idx, &ss_rec, 1, word.Box(12.5))
    Assert((try SharedStructLoadField(&c, &bt, st_idx, &ss_rec, 0)) == word.BoxInt32(77))
    Assert((try SharedStructLoadField(&c, &bt, st_idx, &ss_rec, 1)) == word.Box(12.5))

    mtx_sid := try ss.GetOrCreateMutexShape(word.Null)
    mtx_rec := ss.GetShape(mtx_sid)
    mtx_idx := try MutexCreate(mut pub_alloc, &c, &tbl, &pool, mut bt, mut chunks, &acx, mtx_sid, &mtx_rec)
    try SharedStructStoreField(&c, &bt, ss.Table(), st_idx, &ss_rec, 2, word.EncodeObjectUnchecked(mtx_idx))
    Assert((try SharedStructLoadField(&c, &bt, st_idx, &ss_rec, 2)) == word.EncodeObjectUnchecked(mtx_idx))

    var refused_hole := false
    SharedStructStoreField(&c, &bt, ss.Table(), st_idx, &ss_rec, 0, word.Hole) else { refused_hole = true }
    Assert(refused_hole)

    // 8 concurrent agents hashing the same SharedStruct agree on one 32-bit identity hash in OffSharedIdentityHash.
    var hashes: [8]atomic.Atomic[u32] = [
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
    ]
    hash_errs := atomic.Atomic[u32].New(0)
    scope hsh := sys.io.Scope() {
        for i in 0..8 {
            hsh.go HashRaceCarrier(runtime.Dedicated(sys.io), &c, &bt, &pool, ts_base, Trunc[u32](i + 1), st_idx, SharedStructCellSize(3), &hashes[i], &hash_errs)
        }
    }
    Assert(hash_errs.Load(atomic.Acquire) == 0)
    h0 := hashes[0].Load(atomic.Acquire)
    Assert(h0 != 0 && (h0 & 0xFFFF) != 0)
    Assert(bt.CellLoadRef32(&c, st_idx, SharedStructCellSize(3), OffSharedIdentityHash) == h0)
    Assert(bt.CellLoadAux16(&c, st_idx, SharedStructCellSize(3)) == Trunc[u16](h0))
    for i in 1..8 {
        Assert(hashes[i].Load(atomic.Acquire) == h0)
    }

    // 3. SharedArray layout: length in internal word at byte 32, inline elements from byte 40.
    sa_sid := try ss.GetOrCreateSharedArrayShape(word.Null)
    sa_rec := ss.GetShape(sa_sid)
    sa_idx := try SharedArrayCreate(mut pub_alloc, &c, &tbl, &pool, mut bt, mut chunks, &acx, sa_sid, &sa_rec, 4)
    Assert(SharedArrayLength(&c, &bt, sa_idx) == 4 && SharedArrayElementOffset(0) == 40 && SharedArrayElementOffset(3) == 64)
    for i in 0..4 {
        Assert((try SharedArrayLoadElement(&c, &bt, sa_idx, Trunc[u32](i))) == word.Undefined)
    }
    try SharedArrayStoreElement(&c, &bt, ss.Table(), sa_idx, 2, word.BoxInt32(-9))
    Assert((try SharedArrayLoadElement(&c, &bt, sa_idx, 2)) == word.BoxInt32(-9))
    var oob := false
    _ = SharedArrayLoadElement(&c, &bt, sa_idx, 4) else { oob = true }
    Assert(oob)

    // 4. Condition layout: 0 JS fields, sequence word at byte 32.
    cond_sid := try ss.GetOrCreateConditionShape(word.Null)
    cond_rec := ss.GetShape(cond_sid)
    cond_idx := try ConditionCreate(mut pub_alloc, &c, &tbl, &pool, mut bt, mut chunks, &acx, cond_sid, &cond_rec)
    Assert(ConditionLoadSeq(&c, &bt, cond_idx) == 0)
    Assert(ConditionStoreSeq(&c, &bt, cond_idx, 42))
    Assert(ConditionLoadSeq(&c, &bt, cond_idx) == 42)

    // 5. HV1 verifies SharedStruct, Mutex, Condition, and empty SharedArray in public blocks cleanly.
    // Note: SharedArray with len > 0 is omitted from VerifyHeap here because heap/walk/layout.mk currently checks
    // `internal_words == fixed + (var_bytes >> 3)` for all `var_kind != VarNone`.
    _ = try SharedArrayCreate(mut pub_alloc, &c, &tbl, &pool, mut bt, mut chunks, &acx, sa_sid, &sa_rec, 0)
    // Test HV1 on a clean heap holding SharedStruct, Mutex, Condition and empty SharedArray in c2.
    var bt2 := try trusted.BlockTable.New(4096, 256)
    defer bt2.Release(&pool)
    var chunks2 := halo.ChunkPool.New(&a, &c2)
    defer chunks2.Close()
    var pub2 := halo.PublicBlockAllocator.New(&a, 1)
    defer pub2.Close()
    _ = try SharedStructCreate(mut pub2, &c2, &tbl, &pool, mut bt2, mut chunks2, &acx, ss_sid, &ss_rec)
    _ = try MutexCreate(mut pub2, &c2, &tbl, &pool, mut bt2, mut chunks2, &acx, mtx_sid, &mtx_rec)
    _ = try ConditionCreate(mut pub2, &c2, &tbl, &pool, mut bt2, mut chunks2, &acx, cond_sid, &cond_rec)
    _ = try SharedArrayCreate(mut pub2, &c2, &tbl, &pool, mut bt2, mut chunks2, &acx, sa_sid, &sa_rec, 0)

    var sums := try verify.ShapeChecksums.New(4096, 32)
    defer sums.Release()
    hooks := cx.VerifyHooks(ctx: ss.VerifyCtx(), shape_checksum: some(shape.ShapeChecksumHook), check_object: none, check_shape: some(shape.VerifyShapeS13Hook))
    hv := walk.HeapView(c: &c2, bt: &bt2, shapes: ss.Table(), types: &types, open_top: 0, open_block: 0)
    rep := try verify.VerifyHeap(&a, &hv, &hooks, &sums)
    Assert(rep.Ok())
}

/// Three realms (agent 1 primary, agent 1 secondary, agent 2 primary) behind a `DepRouter` for A-21 / CT12.4.
view struct ThreeRealms {
    d1: &protector.DepTable
    d1b: &protector.DepTable
    d2: &protector.DepTable
}

impl protector.DepRouter for ThreeRealms {
    MarkInvalid(&self, realm_id: u32, code_index: u32) {
        if realm_id == 1 {
            _ = self.d1.Set(code_index, protector.DepInvalid)
        } else if realm_id == 2 {
            _ = self.d1b.Set(code_index, protector.DepInvalid)
        } else if realm_id == 3 {
            _ = self.d2.Set(code_index, protector.DepInvalid)
        }
    }
}

GeneralizeThreeRealms(
    fc: &protector.FieldFeedbackCells,
    fb: &shape.FeedbackBytes,
    fb_run: u32,
    bits: u8,
    cluster: mut protector.AssumptionTable,
    d1: &protector.DepTable,
    d1b: &protector.DepTable,
    d2: &protector.DepTable,
    agent_id: u64,
): vm.Error!bool {
    rs := ThreeRealms(d1: d1, d1b: d1b, d2: d2)
    return try fc.Generalize(fb, fb_run, bits, cluster, &rs, agent_id)
}

RunA21Race(
    sys: &System,
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    ss_shapes: &trusted.ShapeTable,
    obj: u32,
    rec: &trusted.ShapeRecord,
    fb: &shape.FeedbackBytes,
    fb_run: u32,
    fc: &protector.FieldFeedbackCells,
    cluster: mut protector.AssumptionTable,
    d1: &protector.DepTable,
    d1b: &protector.DepTable,
    d2: &protector.DepTable,
): vm.Error!bool {
    ready := atomic.Atomic[u32].New(0)
    errors := atomic.Atomic[u32].New(0)
    rs := ThreeRealms(d1: d1, d1b: d1b, d2: d2)
    scope sh := sys.io.Scope() {
        sh.go A21ObserveCarrier(runtime.Dedicated(sys.io), c, bt, obj, rec, fb, fb_run, &rs, &ready, &errors)
        for ready.Load(atomic.Acquire) == 0 {
            atomic.Pause()
        }
        try SharedStructStoreField(c, bt, ss_shapes, obj, rec, 0, word.Box(3.5))
        if fb.NeedsGeneralize(fb_run, protector.FeedbackDouble | protector.FeedbackMutated) {
            if !(try fc.Generalize(fb, fb_run, protector.FeedbackDouble | protector.FeedbackMutated, cluster, &rs, 2)) {
                _ = errors.FetchAdd(1, atomic.AcqRel)
            }
        }
    }
    return errors.Load(atomic.Acquire) == 0
}

A21ObserveCarrier(
    d_io: Io,
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    ss_obj: u32,
    ss_rec: &trusted.ShapeRecord,
    fb: &shape.FeedbackBytes,
    fb_index: u32,
    rs: &ThreeRealms,
    ready: &atomic.Atomic[u32],
    errors: &atomic.Atomic[u32],
) {
    scope s := d_io.Scope() {
        s.go A21ObserveTask(c, bt, ss_obj, ss_rec, fb, fb_index, rs, ready, errors)
    }
}

A21ObserveTask(
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    ss_obj: u32,
    ss_rec: &trusted.ShapeRecord,
    fb: &shape.FeedbackBytes,
    fb_index: u32,
    rs: &ThreeRealms,
    ready: &atomic.Atomic[u32],
    errors: &atomic.Atomic[u32],
) {
    // Signal Agent 2 that Agent 1 is actively polling its compiled int32 assumption.
    ready.Store(1, atomic.Release)
    var spins: u64 = 0
    for {
        // S17 publishes the feedback after the field and all invalidations.
        // Read that publication once, then sample the state it orders. A
        // dependency read before the acquire can still legitimately be valid.
        published := (fb.Read(fb_index) & protector.FeedbackDouble) != 0
        val := SharedStructLoadField(c, bt, ss_obj, ss_rec, 0) else {
            _ = errors.FetchAdd(1, atomic.AcqRel)
            return
        }
        if published {
            if val != word.Box(3.5) || rs.d1.Get(17) != protector.DepInvalid ||
                rs.d1b.Get(17) != protector.DepInvalid || rs.d2.Get(17) != protector.DepInvalid {
                _ = errors.FetchAdd(1, atomic.AcqRel)
            }
            return
        }
        // Before publication the concurrent store may already be visible.
        // A torn payload is invalid on either side of the transition.
        if val != word.BoxInt32(42) && val != word.Box(3.5) {
            _ = errors.FetchAdd(1, atomic.AcqRel)
            return
        }
        spins = spins +% 1
        if spins > 1_000_000_000 {
            _ = errors.FetchAdd(1, atomic.AcqRel)
            return
        }
        atomic.Pause()
    }
}

test "L6-03 A-21 CT12.4: second agent storing double into shared cluster shape breaks validity cell across every realm" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 4_194_304)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 128)
    defer bt.Release(&pool)
    var chunks := halo.ChunkPool.New(&a, &c)
    defer chunks.Close()
    var pub_alloc := halo.PublicBlockAllocator.New(&a, 1)
    defer pub_alloc.Close()

    var ss_store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try shape.ShapeSpace.New(&pool, &ss_store, 4096, 32, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    var d1 := try protector.DepTable.New(1024, 256)
    defer d1.Release()
    var d1b := try protector.DepTable.New(1024, 256)
    defer d1b.Release()
    var d2 := try protector.DepTable.New(1024, 256)
    defer d2.Release()
    var cluster := try protector.AssumptionTable.New(&a, 1024, 512)
    defer cluster.Release()
    var fc := try protector.FieldFeedbackCells.New()
    defer fc.Release()

    // Cluster-shared shape with one field; Agent 1 initializes it with an int32 and validates code 17 in all 3 realms.
    keys: [1]u32 = [301]
    sid := try ss.CreateSharedStructShape(0xCC01, word.Null, keys[0..1], shape.AttrWritable | shape.AttrEnumerable)
    rec := ss.GetShape(sid)
    fb := ss.Feedback()
    fb_run := rec.field_feedback
    Assert(fb_run != shape.NoFeedbackRun)

    var acx1 := cx.NewCx()
    acx1.agent_id = 1
    obj := try SharedStructCreate(mut pub_alloc, &c, &tbl, &pool, mut bt, mut chunks, &acx1, sid, &rec)
    try SharedStructStoreField(&c, &bt, ss.Table(), obj, &rec, 0, word.BoxInt32(42))
    Assert(try GeneralizeThreeRealms(&fc, fb, fb_run, protector.FeedbackInt32, mut cluster, &d1, &d1b, &d2, 1))
    vc := try fc.CellFor(fb, fb_run, mut cluster)
    cells := [vc]
    Assert(try cluster.ValidateCode(mut d1, 17, 1, cells[0..1]))
    Assert(try cluster.ValidateCode(mut d1b, 17, 2, cells[0..1]))
    Assert(try cluster.ValidateCode(mut d2, 17, 3, cells[0..1]))
    Assert(d1.Get(17) == protector.DepValid && d1b.Get(17) == protector.DepValid && d2.Get(17) == protector.DepValid)

    // Agent 1 runs on a dedicated carrier reading under its compiled int32 assumption while Agent 2 stores a double
    // into the shared-shape object and generalizes the cluster feedback cell across all 3 realms.
    Assert(try RunA21Race(sys, &c, &bt, ss.Table(), obj, &rec, fb, fb_run, &fc, mut cluster, &d1, &d1b, &d2))
    Assert(!cluster.IsValid(vc))
    Assert(d1.Get(17) == protector.DepInvalid && d1b.Get(17) == protector.DepInvalid && d2.Get(17) == protector.DepInvalid)
    Assert((fb.Read(fb_run) & (protector.FeedbackInt32 | protector.FeedbackDouble | protector.FeedbackMutated)) == (protector.FeedbackInt32 | protector.FeedbackDouble | protector.FeedbackMutated))
}

const S17RaceEntries: u32 = 1024

S17ObserveCarrier(
    d_io: Io,
    fb: &shape.FeedbackBytes,
    base: u32,
    rs: &ThreeRealms,
    errors: &atomic.Atomic[u32],
) {
    scope s := d_io.Scope() {
        s.go S17ObserveTask(fb, base, rs, errors)
    }
}

S17ObserveTask(
    fb: &shape.FeedbackBytes,
    base: u32,
    rs: &ThreeRealms,
    errors: &atomic.Atomic[u32],
) {
    for i in 0..S17RaceEntries {
        idx := base +% i
        bits: u8 = if (i & 1) == 0 { protector.FeedbackDouble } else { protector.FeedbackInt32 }
        // Fast path: acquire read decides whether a generalizing runtime call is needed (S17).
        var spins: u64 = 0
        for fb.NeedsGeneralize(idx, bits) {
            spins = spins +% 1
            if spins > 1_000_000_000 {
                _ = errors.FetchAdd(1, atomic.AcqRel)
                return
            }
            atomic.Pause()
        }
        // As soon as NeedsGeneralize returns false (Agent A skips the runtime call), S17 guarantees EVERY realm's
        // dependency byte is ALREADY DepInvalid!
        if rs.d1.Get(i) != protector.DepInvalid || rs.d1b.Get(i) != protector.DepInvalid || rs.d2.Get(i) != protector.DepInvalid {
            _ = errors.FetchAdd(1, atomic.AcqRel)
        }
    }
}

RunS17Race(
    sys: &System,
    fb: &shape.FeedbackBytes,
    base: u32,
    fc: &protector.FieldFeedbackCells,
    cluster: mut protector.AssumptionTable,
    d1: &protector.DepTable,
    d1b: &protector.DepTable,
    d2: &protector.DepTable,
): vm.Error!bool {
    errors := atomic.Atomic[u32].New(0)
    rs := ThreeRealms(d1: d1, d1b: d1b, d2: d2)
    scope sh := sys.io.Scope() {
        sh.go S17ObserveCarrier(runtime.Dedicated(sys.io), fb, base, &rs, &errors)
        for i in 0..S17RaceEntries {
            bits: u8 = if (i & 1) == 0 { protector.FeedbackDouble } else { protector.FeedbackInt32 }
            if !(try fc.Generalize(fb, base +% i, bits, cluster, &rs, 2)) {
                _ = errors.FetchAdd(1, atomic.AcqRel)
            }
        }
    }
    return errors.Load(atomic.Acquire) == 0
}

test "L6-03 S17: two-agent race stress over field feedback generalization and acquire-read invalidation" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var d1 := try protector.DepTable.New(2048, 1024)
    defer d1.Release()
    var d1b := try protector.DepTable.New(2048, 1024)
    defer d1b.Release()
    var d2 := try protector.DepTable.New(2048, 1024)
    defer d2.Release()
    var cluster := try protector.AssumptionTable.New(&a, 4096, 1024)
    defer cluster.Release()
    var fb := try shape.FeedbackBytes.New()
    defer fb.Release()
    var fc := try protector.FieldFeedbackCells.New()
    defer fc.Release()

    base := try fb.AllocRun(S17RaceEntries)
    for i in 0..S17RaceEntries {
        init_bits := if (i & 1) == 0 { protector.FeedbackInt32 } else { protector.FeedbackObject }
        _ = try GeneralizeThreeRealms(&fc, &fb, base +% i, init_bits, mut cluster, &d1, &d1b, &d2, 0)
        cells := [try fc.CellFor(&fb, base +% i, mut cluster)]
        Assert(try cluster.ValidateCode(mut d1, i, 1, cells[0..1]))
        Assert(try cluster.ValidateCode(mut d1b, i, 2, cells[0..1]))
        Assert(try cluster.ValidateCode(mut d2, i, 3, cells[0..1]))
    }

    Assert(try RunS17Race(sys, &fb, base, &fc, mut cluster, &d1, &d1b, &d2))
    for i in 0..S17RaceEntries {
        Assert(d1.Get(i) == protector.DepInvalid && d1b.Get(i) == protector.DepInvalid && d2.Get(i) == protector.DepInvalid)
        Assert(fb.Read(base +% i) == (protector.FeedbackInt32 | if (i & 1) == 0 { protector.FeedbackDouble } else { protector.FeedbackObject }))
    }
}
