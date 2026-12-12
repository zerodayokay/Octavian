// Why: verifies `VerifyHeap` across allocation size classes, line offsets, overflow/pinned/public/large blocks, shape checksums, and open nursery blocks.
// What: tests for `VerifyHeap`, `ShapeChecksums`, `TestShapeChecksum`, `FailShapeAtCtx`, and nursery cell-start resolution.
// How: allocates diverse cell layouts into a test heap, checks clean verification, and plants immutable-shape and `check_shape` faults.

import barrier
import cage
import cx
import halo
import oct_platform.vm
import std.build
import trusted
import walk
import word

// Test layouts: an 8-byte internal cell, objects of 0 to 255 inline slots, and an internal cell
// of k value words counted at byte 8 for sizes past an object's inline slot limit.
const TObj: u16 = 1
const TCell8: u16 = 200
const TVar: u16 = 201
const MaxObjectBytes: u64 = 16 + (255 * 8)

/// One shape per inline capacity, so any size up to `MaxObjectBytes` names a real object shape.
struct Kit {
    by_cap: [256]u32
}

NewKit(shapes: &trusted.ShapeTable, types: mut trusted.InstanceTypeTable): vm.Error!Kit {
    internal := trusted.InstFlagInternalLayout | trusted.InstFlagNoWord1
    try types.Register(TypeDesc(TObj, 0, 0, 1, 0))
    try types.Register(TypeDesc(TCell8, 0, internal, 0, 0))
    var var_desc := TypeDesc(TVar, 1, internal, 0, trusted.FieldKindRaw)
    var_desc.var_count_offset = 8
    var_desc.var_unit = 8
    var_desc.var_kind = trusted.VarCaptures
    try types.Register(var_desc)
    var kit := Kit(by_cap: [0; 256])
    for cap in 0..256 {
        var rec := trusted.InvalidShapeRecord
        rec.instance_type = TObj
        rec.inline_cap = Trunc[u8](cap)
        rec.prototype = word.Null
        kit.by_cap[cap] = try shapes.AllocShape(rec)
    }
    return kit
}

TypeDesc(t: u16, fixed: u8, flags: u8, word1: u8, kind0: u8): trusted.InstanceTypeDesc {
    return trusted.InstanceTypeDesc(
        instance_type: t,
        fixed_internal_words: fixed,
        flags: flags,
        var_count_offset: 0,
        has_word1_refs: word1,
        var_unit: 0,
        var_kind: trusted.VarNone,
        field_kinds: [kind0, 0, 0, 0, 0, 0, 0, 0],
    )
}

/// The shape id a cell of `bytes` takes.
Kit.ShapeFor(&self, bytes: u64): u32 {
    if bytes == 8 {
        return u32(TCell8)
    }
    if bytes <= MaxObjectBytes {
        return self.by_cap[Cast[int]((bytes -% 16) >> 3)]
    }
    return u32(TVar)
}

/// Completes a cell the allocator placed: a variable cell's word count, which sizes it (O1).
Finish(c: &cage.Cage, bt: &trusted.BlockTable, idx: u32, bytes: u64): bool {
    return bytes <= MaxObjectBytes || bt.CellStoreRef32(c, idx, bytes, 8, Trunc[u32]((bytes -% 16) >> 3))
}

Verify(
    a: &Arena,
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    shapes: &trusted.ShapeTable,
    types: &trusted.InstanceTypeTable,
    open_top: u32,
    hooks: &cx.VerifyHooks,
    sums: &ShapeChecksums,
): OutOfMemory!walk.Report {
    v := walk.HeapView(c: c, bt: bt, shapes: shapes, types: types, open_top: open_top, open_block: open_top >> 12)
    return try VerifyHeap(a, &v, hooks, sums)
}

test "L1-11's allocation test re-run under HV1-lite: every size class at every line offset, overflow, pinned, public, large" (sys: &System) {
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
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(8192, 128)
    defer bt.Release(&pool)
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    kit := try NewKit(&shapes, mut types)
    var sums := try ShapeChecksums.New(4096, 16)
    defer sums.Release()
    var chunks := halo.ChunkPool.New(&a, &c)
    defer chunks.Close()
    var old := halo.OldAllocator.New(&a, 1, 7)
    defer old.Close()
    var agent_cx := cx.NewCx()
    hooks := cx.NoVerifyHooks

    // Every small size class (8 to 256 bytes) at each of a line's 32 granule offsets (AL2, IM1).
    var size: u64 = 8
    var cells: u32 = 0
    for size <= halo.SmallMaxBytes {
        for off in 0..Cast[int](halo.GranulesPerLine) {
            idx := try old.AllocAtLineOffset(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, Trunc[u32](off), size, kit.ShapeFor(size), 0, none)
            Assert((idx & (halo.GranulesPerLine -% 1)) == Trunc[u32](off))
            cells = cells +% 1
        }
        size = size +% 8
    }
    // A line-sized cell on each of a fresh block's 128 lines.
    var fresh := halo.OldAllocator.New(&a, 1, 7)
    defer fresh.Close()
    for _ in 0..Cast[int](halo.LinesPerBlock) {
        _ = try fresh.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, halo.LineBytes, kit.ShapeFor(halo.LineBytes), 0, none)
    }
    first := (try Verify(&a, &c, &bt, &shapes, &types, 0, &hooks, &sums))
    Assert(first.Ok() && first.cells >= cells +% Trunc[u32](halo.LinesPerBlock))

    // A recycled block whose free lines are 2, 5 and 6 (AL4): a small cell, a medium cell routed to an overflow
    // block, the line's tail, and the next hole; then an 8 KiB cell allocated black while marking (OS7).
    var rec_old := halo.OldAllocator.New(&a, 1, 9)
    defer rec_old.Close()
    rblk := try chunks.AcquireBlock(&c, &tbl, &pool, mut bt, trusted.BlockStateOldPrivate, 1, 0, none)
    for ln in 0..Cast[int](halo.LinesPerBlock) {
        if ln != 2 && ln != 5 && ln != 6 {
            _ = bt.SetLineMark(rblk, Cast[u32](ln), 9)
        }
    }
    Assert(rec_old.AddRecycledBlock(&bt, rblk))
    sizes: [5]u64 = [128, 512, 128, 64, 8192]
    for bytes in sizes {
        if bytes == 8192 {
            agent_cx.barrier_state = barrier.BarrierStatePrivateMark
        }
        idx := try rec_old.AllocPretenured(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, bytes, kit.ShapeFor(bytes), 0, none)
        Assert(Finish(&c, &bt, idx, bytes))
    }
    agent_cx.barrier_state = barrier.BarrierStateIdle
    ov_blk := rec_old.OverflowBlockIndex() else {
        Assert(false)
        return
    }
    Assert((bt.GetDesc(ov_blk).flags & trusted.BlockFlagOverflow) != 0)
    // Hand-written fillers in the recycled block's line 6 (AL2).
    f8 := (rblk *% halo.GranulesPerBlock) +% (6 *% halo.GranulesPerLine)
    Assert(halo.WriteFillerCell(&c, mut bt, f8, 8, false))
    Assert(halo.WriteFillerCell(&c, mut bt, f8 +% 1, 64, false))
    // A nursery block with one filler and its bump cursor after it (IM4).
    nblk := try chunks.AcquireBlock(&c, &tbl, &pool, mut bt, trusted.BlockStateNursery, 1, 0, none)
    nf := nblk *% halo.GranulesPerBlock
    Assert(halo.WriteFillerCell(&c, mut bt, nf, 32, false))
    Assert((try Verify(&a, &c, &bt, &shapes, &types, nf +% 4, &hooks, &sums)).Ok())
    // Without the cursor the nursery's unparsed tail is reported: nursery blocks are walked by sizes alone.
    Assert((try Verify(&a, &c, &bt, &shapes, &types, 0, &hooks, &sums)).fault == walk.Fault.BadShape)

    // Pinned-symbol blocks, a cluster-owned public block, and AL6's large cells: private, public and multi-chunk.
    var pinned := halo.PinnedSymbolAllocator.New(&a, 1, 3)
    defer pinned.Close()
    for bytes in [32, 64] {
        _ = try pinned.AllocPinned(&c, &tbl, &pool, mut bt, mut chunks, mut rec_old.pinned_credit, &agent_cx, Cast[u64](bytes), kit.ShapeFor(Cast[u64](bytes)), 0, none)
    }
    var pub := halo.PublicBlockAllocator.New(&a, 3)
    defer pub.Close()
    _ = try pub.AllocPublic(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 64, kit.ShapeFor(64), 0, true, none)
    var large := halo.LargeAllocator.New(&a, 1, 3)
    defer large.Close()
    large_sizes: [4]u64 = [12_288, 65_536, 16_384, 5_242_880]
    var large_idx: [4]u32 = [0; 4]
    for i in 0..4 {
        bytes := large_sizes[i]
        large_idx[i] = try large.AllocLarge(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, bytes, kit.ShapeFor(bytes), 0, i == 2, none)
        Assert(Finish(&c, &bt, large_idx[i], bytes))
        // Large cell's committed run, in pages, is recorded in its first block's descriptor.
        Assert(bt.GetDesc(large_idx[i] >> 12).LargeRunPages(large_idx[i]) == Trunc[u32]((bytes +% 4095) >> 12))
    }
    // The 12 KiB and 64 KiB cells share their first block, at pages 0 and 3.
    Assert((large_idx[0] >> 12) == (large_idx[1] >> 12) && large_idx[1] == large_idx[0] +% (3 *% trusted.GranulesPerPage))
    full := (try Verify(&a, &c, &bt, &shapes, &types, nf +% 4, &hooks, &sums))
    Assert(full.Ok())

    // Freeing the large cells, with coalescing and decommit, leaves a heap HV1-lite still accepts.
    for i in 0..4 {
        Assert(large.FreeLarge(&c, &tbl, mut bt, large_idx[i], none))
        Assert(bt.GetDesc(large_idx[i] >> 12).LargeRunPages(large_idx[i]) == 0)
    }
    after := (try Verify(&a, &c, &bt, &shapes, &types, nf +% 4, &hooks, &sums))
    Assert(after.Ok() && after.cells == full.cells -% 4)
}

/// A test stand-in for `oct_object.shape`'s checksum: a mix of every immutable field of the record.
TestShapeChecksum(ctx: uint, shape_id: u32): u64 {
    r := trusted.VerifyReadShape(ctx, shape_id)
    var h := trusted.Mix64(u64(r.instance_type) | (u64(r.flags) << 16) | (u64(r.inline_cap) << 32) | (u64(r.internal_words) << 40) | (u64(r.prop_count) << 48))
    h = trusted.Mix64(h ^ u64(r.owner) ^ (u64(r.parent) << 32))
    h = trusted.Mix64(h ^ r.prototype)
    h = trusted.Mix64(h ^ r.transition_key)
    h = trusted.Mix64(h ^ u64(r.transition_kind) ^ (u64(r.transition_attrs) << 8) ^ (u64(r.realm_subspace) << 16) ^ (u64(r.field_feedback) << 32))
    return trusted.Mix64(h ^ r.descriptors.Token())
}

/// A test S13 hook that fails the shape whose id is the context word's low 32 bits.
FailShapeAtCtx(ctx: uint, shape_id: u32): u32 {
    if Trunc[u32](u64(ctx) >> 32) == shape_id {
        return cx.InvariantCode(0x53, 13)
    }
    return cx.CheckPassed
}

test "S1 under HV1-lite: a planted immutable field fails, transitions and own keys do not; S13 through check_shape" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 2_097_152)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = store.Release()
    }
    shapes_store := trusted.ShapeStore.New(&store)
    var bt := try trusted.BlockTable.New(1024, 128)
    defer bt.Release(&pool)
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    var sums := try ShapeChecksums.New(4096, 16)
    defer sums.Release()

    // Publish a root and a child with one descriptor and record each checksum.
    descs := try trusted.DescArray.NewCopy(&shapes_store, 4, trusted.NoDescArray, 0)
    Assert(descs.TryAppend(0, 0x77))
    var rec := trusted.InvalidShapeRecord
    rec.instance_type = TObj
    rec.inline_cap = 4
    rec.prototype = word.Null
    root := try shapes.AllocShape(rec)
    rec.parent = root
    rec.prop_count = 1
    rec.descriptors = descs
    child := try shapes.AllocShape(rec)
    ctx := shapes.VerifyCtx()
    for id in [root, child] {
        try sums.Record(id, TestShapeChecksum(ctx, id))
    }
    Assert(sums.Get(child).Must() == TestShapeChecksum(ctx, child) && sums.Get(child +% 1).IsNone())

    hooks := cx.VerifyHooks(ctx: ctx, shape_checksum: some(TestShapeChecksum), check_object: none, check_shape: none)
    Assert((try Verify(&a, &c, &bt, &shapes, &types, 0, &hooks, &sums)).Ok())

    // Writes after publication to the transitions and the own-key table are outside the checksum.
    try shapes.AddTransition(&shapes_store, root, trusted.ShapeEdge(kind: 1, attrs: 0, key: 0x77), child)
    hashes: [1]u32 = [Trunc[u32](trusted.Mix64(0x77))]
    keys := try trusted.OwnKeyTable.Build(&shapes_store, descs, 1, hashes[0..1])
    Assert(shapes.RefExact(child).Must().PublishOwnKeys(keys))
    Assert((try Verify(&a, &c, &bt, &shapes, &types, 0, &hooks, &sums)).Ok())

    // A write to an immutable field of the published child fails HV1-lite at that shape in dev/check builds;
    // in Release builds PlantFlagsForTest intentionally refuses mutation.
    if build.Profile == build.ProfileKind.Release {
        Assert(!shapes.PlantFlagsForTest(child, 0x00FF))
    } else {
        Assert(shapes.PlantFlagsForTest(child, 0x00FF))
        r := (try Verify(&a, &c, &bt, &shapes, &types, 0, &hooks, &sums))
        Assert(r.fault == walk.Fault.Checksum && r.at == child && r.failures == 1)
        // Republishing records the new checksum, after which the shape compares equal again.
        try sums.Record(child, TestShapeChecksum(ctx, child))
        Assert((try Verify(&a, &c, &bt, &shapes, &types, 0, &hooks, &sums)).Ok())
    }

    // Shape check runs through `check_shape` on every live shape and its failure code is reported; a freed shape is
    // no longer checked.
    bad_s13 := cx.VerifyHooks(ctx: uint(u64(root) << 32), shape_checksum: none, check_object: none, check_shape: some(FailShapeAtCtx))
    r13 := (try Verify(&a, &c, &bt, &shapes, &types, 0, &bad_s13, &sums))
    Assert(r13.fault == walk.Fault.ShapeCheck && r13.at == root && r13.detail == cx.InvariantCode(0x53, 13) && r13.failures == 1)
    Assert(shapes.FreeShape(root))
    Assert((try Verify(&a, &c, &bt, &shapes, &types, 0, &bad_s13, &sums)).Ok())
}

/// What `FillNursery` placed: an object in the first block, the first block's tail filler, an object in the open
/// block; `ok` is whether every check of the fill held.
struct NurseryCells {
    first: u32
    tail: u32
    last: u32
    ok: bool
}

/// Allocates through the agent's nursery (Q-G): a 32-byte object, three maximum-sized medium cells, then a fourth that takes a fresh
/// block and leaves a tail filler, then an object in the open block; the two objects name each other across blocks.
FillNursery(
    n: mut halo.Nursery,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    chunks: mut halo.ChunkPool,
    agent_cx: mut cx.Cx,
    kit: &Kit,
): halo.AllocError!NurseryCells {
    var ok := true
    first := try n.AllocCell(c, tbl, pool, mut *bt, mut *chunks, mut *agent_cx, 32, kit.ShapeFor(32), 0, 0, none)
    ok = bt.CellInitWord1(c, first, 32, 0, 0) && ok
    for _ in 0..4 {
        big := try n.AllocCell(c, tbl, pool, mut *bt, mut *chunks, mut *agent_cx, halo.MediumMaxBytes, kit.ShapeFor(halo.MediumMaxBytes), 0, 0, none)
        ok = Finish(c, &*bt, big, halo.MediumMaxBytes) && ok
    }
    ok = n.BlockCount() == 2 && ok
    tail := first +% 4 +% Trunc[u32](3 *% (halo.MediumMaxBytes / cage.CellHeaderBytes))
    last := try n.AllocCell(c, tbl, pool, mut *bt, mut *chunks, mut *agent_cx, 32, kit.ShapeFor(32), 0, 0, none)
    ok = bt.CellInitWord1(c, last, 32, 0, 0) && ok
    to_last := word.EncodeObject(last) else {
        return NurseryCells(first: first, tail: tail, last: last, ok: false)
    }
    to_first := word.EncodeObject(first) else {
        return NurseryCells(first: first, tail: tail, last: last, ok: false)
    }
    ok = bt.CellStoreValue(c, first, 32, 16, to_last) && ok
    ok = bt.CellStoreValue(c, last, 32, 16, to_first) && ok
    return NurseryCells(first: first, tail: tail, last: last, ok: ok)
}

/// Fills the nursery, then walks it: clean, then with a seeded reference to a non-start in each block. Returns
/// whether every check held, which the test asserts.
WalkNursery(
    a: &Arena,
    n: mut halo.Nursery,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    chunks: mut halo.ChunkPool,
    agent_cx: mut cx.Cx,
    kit: &Kit,
    shapes: &trusted.ShapeTable,
    types: &trusted.InstanceTypeTable,
    sums: &ShapeChecksums,
): halo.AllocError!bool {
    hooks := cx.NoVerifyHooks
    cells := try FillNursery(mut *n, c, tbl, pool, mut *bt, mut *chunks, mut *agent_cx, kit)
    var ok := cells.ok
    // Every nursery cell is walked, the filler included, and each object's reference into the other block resolves.
    v := walk.HeapView(c: c, bt: &*bt, shapes: shapes, types: types, open_top: n.OpenTop(&*agent_cx), open_block: n.OpenBlock())
    clean := try VerifyHeap(a, &v, &hooks, sums)
    ok = clean.Ok() && clean.cells == 7 && ok
    // A reference to the closed block's tail filler, or to a medium cell's interior, names no cell (DanglingRef).
    for bad in [cells.tail, cells.first +% 8] {
        ok = bt.CellStoreValue(c, cells.last, 32, 24, word.EncodeObjectUnchecked(bad)) && ok
        r := try VerifyHeap(a, &v, &hooks, sums)
        ok = r.fault == walk.Fault.DanglingRef && r.at == cells.last && r.failures == 1 && ok
    }
    ok = bt.CellStoreValue(c, cells.last, 32, 24, word.Undefined) && ok
    return (try VerifyHeap(a, &v, &hooks, sums)).Ok() && ok
}

test "Q-G: HV1-lite walks the agent's nursery blocks, and references to nursery cells resolve" (sys: &System) {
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
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    kit := try NewKit(&shapes, mut types)
    var sums := try ShapeChecksums.New(4096, 16)
    defer sums.Release()
    var chunks := halo.ChunkPool.New(&a, &c)
    defer chunks.Close()
    var agent_cx := cx.NewCx()
    var n := halo.Nursery.New(&a, 1)

    walked := WalkNursery(&a, mut n, &c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, &kit, &shapes, &types, &sums) else {
        Assert(false)
        _ = n.Release(&c, &tbl, mut bt, mut chunks, mut agent_cx, none)
        return
    }
    Assert(walked)
    Assert(n.Release(&c, &tbl, mut bt, mut chunks, mut agent_cx, none))
}
