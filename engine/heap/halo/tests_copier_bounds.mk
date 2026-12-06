// Why: the copier's cell sizing and survivor bumping must clamp against corrupted counts or page-run limits without panicking or reading out of bounds.
// What: unit tests verifying CellPlan clamping across variable layout kinds, survivor block capacity bounds, and large-run boundary enforcement.
// How: registers synthetic variable and inline-slot layouts, seeds random and edge-case length words near block/run ends, and asserts bounded sizing and placement.

import cage
import cx
import oct_platform.vm
import trusted
import word

// Cell sizing bounds and copier limits: a cell's plan ends inside what holds it whatever
// its count word or shape id claims, the survivor bump never passes its block, and an old index of a large block that
// starts no run gets no room.

/// The first of the variable layouts these tests register, one per variable kind.
const TBoundsFirst: u16 = 240
/// An object layout with word 1, whose shapes give 0 to 255 inline slots.
const TBoundsObj: u16 = 239

/// The variable layouts: kind, unit and flags, each with one raw fixed word and its count at byte 8.
const BoundsKinds: [8]u8 = [trusted.VarCaptures, trusted.VarSlots, trusted.VarElements, trusted.VarRef32, trusted.VarRaw, trusted.VarRaw, trusted.VarRaw, trusted.VarSizeBytes]
const BoundsUnits: [8]u8 = [8, 8, 8, 4, 1, 2, 8, 1]
const BoundsFlags: [8]u8 = [0, 0, 0, 0, 0, trusted.InstFlagVarPresence, trusted.InstFlagVarMinWord, 0]

/// A variable layout of kind `kind`: an 8-byte header, one raw word holding the count, then the units.
BoundsVarDesc(t: u16, kind: u8, unit: u8, flags: u8): trusted.InstanceTypeDesc {
    return trusted.InstanceTypeDesc(
        instance_type: t,
        fixed_internal_words: 1,
        flags: trusted.InstFlagInternalLayout | trusted.InstFlagNoWord1 | flags,
        var_count_offset: 8,
        has_word1_refs: 0,
        var_unit: unit,
        var_kind: kind,
        field_kinds: [trusted.FieldKindRaw, 0, 0, 0, 0, 0, 0, 0],
    )
}

/// Registers the variable layouts and the object layout, and one object shape per inline capacity.
RegisterBoundsTypes(shapes: &trusted.ShapeTable, types: mut trusted.InstanceTypeTable): vm.Error![256]u32 {
    for i in 0..8 {
        try types.Register(BoundsVarDesc(TBoundsFirst +% Trunc[u16](i), BoundsKinds[i], BoundsUnits[i], BoundsFlags[i]))
    }
    try types.Register(trusted.InstanceTypeDesc(instance_type: TBoundsObj, fixed_internal_words: 0, flags: 0, var_count_offset: 0, has_word1_refs: 1, var_unit: 0, var_kind: trusted.VarNone, field_kinds: [0, 0, 0, 0, 0, 0, 0, 0]))
    var by_cap: [256]u32 = [0; 256]
    for cap in 0..256 {
        var rec := trusted.InvalidShapeRecord
        rec.instance_type = TBoundsObj
        rec.inline_cap = Trunc[u8](cap)
        rec.prototype = word.Null
        by_cap[cap] = try shapes.AllocShape(rec)
    }
    return by_cap
}

/// xorshift64: the property test's deterministic random words.
NextRandom(s: mut u64): u64 {
    var x := *s
    x = x ^ (x << 13)
    x = x ^ (x >> 7)
    x = x ^ (x << 17)
    *s = x
    return x
}

/// A count word for a variable cell at `room` bytes from its limit: any 32-bit word, a small one, or one unit past
/// either side of the count that ends the cell exactly at its limit.
RandomCount(s: mut u64, room: u64, unit: u64): u32 {
    r := NextRandom(mut *s)
    mode := r & 3
    if mode == 0 {
        return Trunc[u32](r >> 32)
    }
    if mode == 1 {
        return Trunc[u32]((r >> 32) % 6000)
    }
    // The 16-byte fixed part, then `unit`-byte units (a size-bytes layout counts the whole cell instead).
    exact := if unit == 0 { room } else { (room -% 16) / unit }
    step := if unit == 0 { u64(8) } else { u64(1) }
    pick := (r >> 32) % 3
    return Trunc[u32](exact +% (pick *% step) -% step)
}

test "H3c HV4: a plan ends by its limit for every variable kind and every inline-slot count, over random count words and offsets" (sys: &System) {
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
    var bt := try trusted.BlockTable.New(4096, 128)
    defer bt.Release(&pool)
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    by_cap := try RegisterBoundsTypes(&shapes, mut types)
    var chunks := ChunkPool.New(&a, &c)
    defer chunks.Close()
    layouts := Layouts(shapes: &shapes, types: &types)
    blk := try chunks.AcquireBlock(&c, &tbl, &pool, mut bt, trusted.BlockStateNursery, 1, 0, none)
    base := blk *% GranulesPerBlock
    limit := base +% GranulesPerBlock

    // The boundary pair first, so a lost bound fails on an assert before any read past the block: an elements cell
    // whose count ends it exactly at the block's end is sized; one unit more is refused.
    at := limit -% 4
    Assert(bt.CellInitWord0(&c, at, 16, u32(TBoundsFirst + 2), 0, 0, 0) && bt.CellStoreRef32(&c, at, 16, 8, 2))
    hdr := bt.ReadCell(&c, at, cage.CellHeaderBytes) else {
        Assert(false)
        return
    }
    fit := layouts.Plan(&hdr, at, limit) else {
        Assert(false)
        return
    }
    Assert(fit.bytes == 32)
    Assert(bt.CellStoreRef32(&c, at, 16, 8, 3))
    Assert(layouts.Plan(&hdr, at, limit).IsNone())
    // A forged shape id whose inline slots run past the block (no count word involved): 16 + 8 bytes in 16 of room.
    obj_at := limit -% 2
    Assert(bt.CellInitWord0(&c, obj_at, 8, by_cap[1], 0, 0, 0))
    obj := bt.ReadCell(&c, obj_at, cage.CellHeaderBytes) else {
        Assert(false)
        return
    }
    Assert(layouts.Plan(&obj, obj_at, limit).IsNone())
    Assert(bt.CellInitWord0(&c, obj_at, 8, by_cap[0], 0, 0, 0))
    Assert(layouts.Plan(&obj, obj_at, limit).IsSome())

    // The property: at a random granule of the block, a variable cell of each kind with a random count word, or an
    // object of a random shape, is sized exactly when its true size fits before the block's end, and then to that size.
    var seed: u64 = 0x9E37_79B9_7F4A_7C15
    var sized := 0
    var refused := 0
    for _ in 0..20_000 {
        r := NextRandom(mut seed)
        idx := base +% Trunc[u32]((r >> 8) % u64(GranulesPerBlock -% 1))
        room := u64(limit -% idx) << 3
        k := Cast[int]((r >> 4) % 9)
        var want: u64 = 0
        if k == 8 {
            cap := Cast[int]((r >> 40) & 255)
            Assert(bt.CellInitWord0(&c, idx, 8, by_cap[cap], 0, 0, 0))
            want = 16 +% (Cast[u64](cap) << 3)
        } else {
            t := types.Get(TBoundsFirst +% Trunc[u16](k))
            unit: u64 = if BoundsKinds[k] == trusted.VarSizeBytes { 0 } else { u64(BoundsUnits[k]) }
            count := RandomCount(mut seed, room, unit)
            Assert(bt.CellInitWord0(&c, idx, 16, u32(TBoundsFirst) +% Cast[u32](k), 0, 0, 0) && bt.CellStoreRef32(&c, idx, 16, 8, count))
            if vb := t.VarBytes(count) {
                want = t.CellSize(0) +% vb
            }
        }
        cell := bt.ReadCell(&c, idx, cage.CellHeaderBytes) else {
            Assert(false)
            return
        }
        plan := layouts.Plan(&cell, idx, limit)
        ok := want != 0 && want <= room
        Assert(plan.IsSome() == ok)
        if p := plan {
            Assert(p.bytes == want && p.bytes <= room)
            sized += 1
        } else {
            refused += 1
        }
    }
    // Both outcomes were exercised many times.
    Assert(sized > 2000 && refused > 2000)
}

test "H3c NU3 HV4: the survivor bump refuses more than a block; the scanner refuses an old cell whose count lies" (sys: &System) {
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
    var bt := try trusted.BlockTable.NewDefault()
    defer bt.Release(&pool)
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    _ = try RegisterBoundsTypes(&shapes, mut types)
    var chunks := ChunkPool.New(&a, &c)
    defer chunks.Close()
    var old := OldAllocator.New(&a, 1, 1)
    defer old.Close()
    agent_cx := cx.NewCx()
    layouts := Layouts(shapes: &shapes, types: &types)
    var to_blocks := List[u32].New(&a)
    var gray := List[u32].New(&a)
    var pinned := List[u32].New(&a)
    var young := List[YoungSlot].New(&a)
    var from := List[u64].New(&a)
    var cp_weak := CopierWeak.New(&a)
    defer cp_weak.Done()
    lists := CopyLists(to_blocks: mut to_blocks, gray: mut gray, pinned: mut pinned, young: mut young, weak: mut cp_weak)
    // A copier with no from-space, driven step by step.
    // No evacuation set is open, so the copier records no slot (OS9; H6's `EvacSlots`).
    var slots := EvacSlots(list: List[u64].New(&a), cap: 0, on: false)
    var empty_listed := Map[u32, bool].New(&a)
    var dummy_pub := PublicBlockAllocator.New(&a, 0)
    defer dummy_pub.Close()
    var dummy_moved := List[MovedPair].New(&a)
    defer {
        _ = dummy_moved.Done()
    }
    var no_pub := PublishCopyTarget(active: false, listed: &empty_listed, pub_alloc: mut dummy_pub, moved: mut dummy_moved)
    var cp := Copier(
        c: &c,
        tbl: &tbl,
        pool: &pool,
        bt: mut bt,
        chunks: mut chunks,
        old: mut old,
        agent_cx: &agent_cx,
        layouts: layouts,
        slots: mut slots,
        owner: 1,
        from: from.Items(),
        promote_all: false,
        lists: lists,
        to_top: 0,
        to_end: 0,
        scan_block: 0,
        scan_granules: 0,
        gray_at: 0,
        broken: false,
        pending: word.Undefined,
        pub_target: mut no_pub,
        stats: CollectStats(copied: 0, promoted: 0, pinned: 0, thin_shortcuts: 0, survived_bytes: 0, from_blocks: 0, to_blocks: 0, unsized: 0, traced: 0),
    )

    // The fresh-block path: a cell one granule larger than a block is refused, as corrupt, before a block is taken;
    // the cursor stays closed.
    Assert(cp.BumpSurvivor((u64(GranulesPerBlock) +% 1) << 3) == 0)
    Assert(cp.broken && cp.stats.unsized == 1 && cp.lists.to_blocks.Len() == 0 && cp.to_top == 0)
    // A cell of exactly a block fills a fresh block; the next cell takes another.
    whole := cp.BumpSurvivor(u64(GranulesPerBlock) << 3)
    Assert(whole != 0 && (whole & (GranulesPerBlock -% 1)) == 0 && cp.to_top == cp.to_end && cp.to_end == whole +% GranulesPerBlock)
    next := cp.BumpSurvivor(32)
    Assert(next != 0 && (next >> 12) != (whole >> 12) && cp.lists.to_blocks.Len() == 2 && cp.stats.unsized == 1)

    // The scanner over an old elements cell of 6 units: sized and its 6 fields visited with the true count; with a
    // count one unit past its block's end, refused as corrupt with no field read.
    idx := cp.old.AllocOld(&c, &tbl, &pool, mut *cp.bt, mut *cp.chunks, &agent_cx, 64, u32(TBoundsFirst + 2), 0, none) else {
        Assert(false)
        return
    }
    Assert(cp.bt.CellStoreRef32(&c, idx, 64, 8, 6))
    var off: u64 = 16
    for off < 64 {
        Assert(cp.bt.CellStoreValue(&c, idx, 64, off, word.Undefined))
        off = off +% 8
    }
    lim := OldLimit(&*cp.bt, idx)
    Assert(cp.ScanCell(idx, lim, true) == 8 && cp.stats.traced == 6)
    Assert(cp.bt.CellStoreRef32(&c, idx, 64, 8, (lim -% idx) -% 1))
    Assert(cp.ScanCell(idx, lim, true) == 0 && cp.stats.traced == 6 && cp.stats.unsized == 2)

    // Closing a partial last-block survivor range writes its tail even though the end index is zero.
    last := trusted.DefaultMaxBlocks -% 1
    try cp.bt.EnsureChunkMeta(&pool, cage.TotalUsableChunks -% 1)
    try c.CommitObjectRange(&tbl, cage.UsableCageSize -% cage.BlockSize, cage.BlockSize)
    Assert(cp.bt.TryTransitionState(last, trusted.BlockStateNursery, 1, 0))
    tail: u32 = 0xFFFF_FFFD
    cp.to_top = tail
    cp.to_end = 0
    cp.CloseSurvivorBlock()
    Assert(cp.bt.CellLoadShapeId(&c, tail, 24) == trusted.InvalidShapeId)
    Assert(cp.bt.CellLoadAux8(&c, tail, 24) == InternalLayoutFillerVar)
    Assert(cp.bt.CellLoadRef32(&c, tail, 24, cage.OffElements) == 3)
    _ = to_blocks.Done()
    _ = gray.Done()
    _ = pinned.Done()
    _ = young.Done()
    _ = from.Done()
}

test "H3c AL6 HV4: a large cell is bounded by its run; an index of its run that is not its start is never read" (sys: &System) {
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
    var bt := try trusted.BlockTable.New(4096, 128)
    defer bt.Release(&pool)
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    _ = try RegisterBoundsTypes(&shapes, mut types)
    var chunks := ChunkPool.New(&a, &c)
    defer chunks.Close()
    var lg := LargeAllocator.New(&a, 1, 1)
    defer lg.Close()
    agent_cx := cx.NewCx()
    layouts := Layouts(shapes: &shapes, types: &types)

    // A 3-page large elements cell: its limit is its run's end, its true count sizes it to the run, one unit more
    // is refused.
    bytes: u64 = 3 *% 4096
    idx := lg.AllocLarge(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, bytes, u32(TBoundsFirst + 2), 0, false, none) else {
        Assert(false)
        return
    }
    lim := OldLimit(&bt, idx)
    Assert(lim == idx +% 3 *% GranulesPerPage)
    units := Trunc[u32]((bytes -% 16) >> 3)
    Assert(bt.CellStoreRef32(&c, idx, bytes, 8, units))
    hdr := bt.ReadCell(&c, idx, cage.CellHeaderBytes) else {
        Assert(false)
        return
    }
    whole := layouts.Plan(&hdr, idx, lim) else {
        Assert(false)
        return
    }
    Assert(whole.bytes == bytes)
    Assert(bt.CellStoreRef32(&c, idx, bytes, 8, units +% 1))
    Assert(layouts.Plan(&hdr, idx, lim).IsNone())

    // The run's other page starts: a forged reference to one has no start bit, so HV4's check refuses its header and
    // no plan is made with the block's end `OldLimit` would give it (only the run's start carries a start bit).
    var page: u32 = 1
    for page < 3 {
        mid := idx +% page *% GranulesPerPage
        Assert(!bt.HasStartBit(mid) && bt.LoadLargeRun(mid) == 0 && bt.ReadCell(&c, mid, cage.CellHeaderBytes).IsNone())
        page = page +% 1
    }
}
