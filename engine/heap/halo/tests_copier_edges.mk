// Why: forged cells at the last granule of a block or truncated thin strings must never cause the copier or layout planner to read past block boundaries.
// What: unit tests checking last-granule 8-byte cells, filler-cell bounds, truncated thin strings, and invalid forwarding words.
// How: places boundary cells immediately before an unreadable guard or end-of-block offset and verifies safe none/false rejection.

import cage
import cx
import oct_platform.vm
import trusted
import word

// Block-boundary safety for the copier's own reads: a cell at a block's last granule, a filler's count,
// the thin short-cut's 32-byte reader at the block's end, and a forwarding word that names an index no cell holds.
// forwarding word that names an index no cell holds. Each forged cell sits where a read past its block would fault or
// find a nonzero word, so a lost bound fails the test.

/// An 8-byte internal layout: word 0 alone.
const TEdgeCell8: u16 = 238

/// The thin string's layout as `Forward` reads it: three fixed words after word 0, the target's `ref32` at byte 20.
ThinDesc(): trusted.InstanceTypeDesc {
    return trusted.InstanceTypeDesc(
        instance_type: Trunc[u16](ThinStringLayout),
        fixed_internal_words: 3,
        flags: trusted.InstFlagInternalLayout | trusted.InstFlagNoWord1,
        var_count_offset: 0,
        has_word1_refs: 0,
        var_unit: 0,
        var_kind: trusted.VarNone,
        field_kinds: [trusted.FieldKindRaw, trusted.FieldKindRef32Hi, trusted.FieldKindRaw, 0, 0, 0, 0, 0],
    )
}

/// The plan of the cell at `idx` bounded by `limit`, none when HV4 refuses its header or `Plan` refuses the cell.
PlanAt(c: &cage.Cage, bt: &trusted.BlockTable, layouts: Layouts, idx: u32, limit: u32): ?CellPlan {
    hdr := bt.ReadCell(c, idx, cage.CellHeaderBytes) else {
        return none
    }
    return layouts.Plan(&hdr, idx, limit)
}

test "H3c HV4: at its block's last granule only an 8-byte cell is sized; a filler's count ends by its block" (sys: &System) {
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
    try types.Register(trusted.InstanceTypeDesc(instance_type: TEdgeCell8, fixed_internal_words: 0, flags: trusted.InstFlagInternalLayout | trusted.InstFlagNoWord1, var_count_offset: 0, has_word1_refs: 0, var_unit: 0, var_kind: trusted.VarNone, field_kinds: [0, 0, 0, 0, 0, 0, 0, 0]))
    var chunks := ChunkPool.New(&a, &c)
    defer chunks.Close()
    layouts := Layouts(shapes: &shapes, types: &types)
    // One block and the next never committed: a plan that read its count word or word 1 there would fault.
    blk := try chunks.AcquireBlock(&c, &tbl, &pool, mut bt, trusted.BlockStateNursery, 1, 0, none)
    limit := (blk +% 1) *% GranulesPerBlock
    last := limit -% 1

    // Every variable kind: its 16-byte fixed part does not fit, so its count word (in the next block) is not read.
    for k in 0..8 {
        Assert(bt.CellInitWord0(&c, last, 8, u32(TBoundsFirst) +% Cast[u32](k), 0, 0, 0))
        Assert(PlanAt(&c, &bt, layouts, last, limit).IsNone())
    }
    // An object of any inline count (16 bytes or more), and a variable filler, whose granule count is word 1.
    for cap in [0, 1, 255] {
        Assert(bt.CellInitWord0(&c, last, 8, by_cap[cap], 0, 0, 0))
        Assert(PlanAt(&c, &bt, layouts, last, limit).IsNone())
    }
    Assert(bt.CellInitWord0(&c, last, 8, trusted.InvalidShapeId, InternalLayoutFillerVar, 0, 0))
    Assert(PlanAt(&c, &bt, layouts, last, limit).IsNone())
    // An 8-byte filler and an 8-byte internal cell fit, and are sized to their one word.
    Assert(bt.CellInitWord0(&c, last, 8, trusted.InvalidShapeId, InternalLayoutFiller8, 0, 0))
    f8 := PlanAt(&c, &bt, layouts, last, limit) else {
        Assert(false)
        return
    }
    Assert(f8.filler && f8.bytes == 8)
    Assert(bt.CellInitWord0(&c, last, 8, u32(TEdgeCell8), 0, 0, 0))
    c8 := PlanAt(&c, &bt, layouts, last, limit) else {
        Assert(false)
        return
    }
    Assert(!c8.filler && c8.bytes == 8)

    // A variable filler 6 granules from the block's end: a count of 6 (the room) or 2 is sized; 7 and 1 are refused.
    at := limit -% 6
    Assert(WriteFillerCell(&c, mut bt, at, 48, false))
    room := PlanAt(&c, &bt, layouts, at, limit) else {
        Assert(false)
        return
    }
    Assert(room.filler && room.bytes == 48)
    Assert(bt.CellStoreRef32(&c, at, 48, cage.OffElements, 2))
    two := PlanAt(&c, &bt, layouts, at, limit) else {
        Assert(false)
        return
    }
    Assert(two.bytes == 16)
    Assert(bt.CellStoreRef32(&c, at, 48, cage.OffElements, 7))
    Assert(PlanAt(&c, &bt, layouts, at, limit).IsNone())
    Assert(bt.CellStoreRef32(&c, at, 48, cage.OffElements, 1))
    Assert(PlanAt(&c, &bt, layouts, at, limit).IsNone())
}

test "H3c HV4 T11 O6: the thin short-cut reads only a thin string that fits its block; a forwarding word is never read at" (sys: &System) {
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
    try types.Register(ThinDesc())
    var chunks := ChunkPool.New(&a, &c)
    defer chunks.Close()
    var old := OldAllocator.New(&a, 1, 1)
    defer old.Close()
    agent_cx := cx.NewCx()
    layouts := Layouts(shapes: &shapes, types: &types)
    // From-space is block `blk`; the next block is committed (outside from-space), so a read past `blk` lands in
    // memory whose words are nonzero, and a lost bound shows as an assert, not a fault.
    blk := try chunks.AcquireBlock(&c, &tbl, &pool, mut bt, trusted.BlockStateNursery, 1, 0, none)
    nb := try chunks.AcquireBlock(&c, &tbl, &pool, mut bt, trusted.BlockStateNursery, 1, 0, none)
    Assert(nb == blk +% 1)
    base := blk *% GranulesPerBlock
    blk_end := base +% GranulesPerBlock
    target := nb *% GranulesPerBlock
    // The next block's first two words: bytes 4 to 7 of each, where a thin read from granule 4094 or 4095 would find
    // its target, are nonzero.
    Assert(bt.CellInitWord0(&c, target, 16, by_cap[0], 0x11, 0, 0) && bt.CellStoreRef32(&c, target, 16, 12, 0x2222))
    var from := List[u64].New(&a)
    from.Resize((Cast[int](bt.CommittedLen()) + 63) >> 6, 0) else {
        Assert(false)
        return
    }
    bits := from.ItemsMut()
    bits[Cast[int](blk >> 6)] = u64(1) << u64(blk & 63)
    var to_blocks := List[u32].New(&a)
    var gray := List[u32].New(&a)
    var pinned := List[u32].New(&a)
    var young := List[YoungSlot].New(&a)
    var cp_weak := CopierWeak.New(&a)
    defer cp_weak.Done()
    lists := CopyLists(to_blocks: mut to_blocks, gray: mut gray, pinned: mut pinned, young: mut young, weak: mut cp_weak)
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

    // A thin string whose 32 bytes end exactly at the block's end is short-cut to its target.
    t0 := blk_end -% ThinCellGranules
    Assert(cp.bt.CellInitWord0(&c, t0, 32, ThinStringLayout, 0, 0, 0) && cp.bt.CellStoreRef32(&c, t0, 32, ThinTargetOff, target))
    Assert(cp.Forward(t0) == target && cp.stats.thin_shortcuts == 1 && cp.stats.unsized == 0)
    // A thin id on a cell in the last three granules names no thin string (one is 32 bytes): it is not read as one,
    // and the evacuation's plan refuses it. At 4093 its target field would lie in the block, at 4094 and 4095 in the
    // next block's nonzero words.
    t1 := blk_end -% 3
    Assert(cp.bt.CellInitWord0(&c, t1, 24, ThinStringLayout, 0, 0, 0) && cp.bt.CellStoreRef32(&c, t1, 24, ThinTargetOff, target))
    Assert(cp.Forward(t1) == t1 && cp.stats.unsized == 1)
    t2 := blk_end -% 2
    Assert(cp.bt.CellInitWord0(&c, t2, 16, ThinStringLayout, 0, 0, 0))
    Assert(cp.Forward(t2) == t2 && cp.stats.unsized == 2)
    t3 := blk_end -% 1
    Assert(cp.bt.CellInitWord0(&c, t3, 8, ThinStringLayout, 0, 0, 0))
    Assert(cp.Forward(t3) == t3 && cp.stats.unsized == 3)
    Assert(cp.stats.thin_shortcuts == 1 && cp.stats.copied == 0 && cp.lists.to_blocks.Len() == 0)

    // Forged forwarding words (O6): one names a block never committed, one names 0, so a read at either faults.
    // `Forward` returns each as is, and the old cell whose elements named the two cells is rewritten to them; no young
    // slot is recorded, nothing is copied, nothing is counted.
    far := (blk +% 64) *% GranulesPerBlock
    f1 := base
    f2 := base +% 4
    Assert(cp.bt.CellInitWord0(&c, f1, 32, far, 0, cage.GcForwarded, 0) && cp.bt.CellInitWord0(&c, f2, 32, 0, 0, cage.GcForwarded, 0))
    Assert(cp.Forward(f1) == far && cp.Forward(f2) == 0)
    o := cp.old.AllocOld(&c, &tbl, &pool, mut *cp.bt, mut *cp.chunks, &agent_cx, 32, u32(TBoundsFirst + 2), 0, none) else {
        Assert(false)
        return
    }
    Assert(cp.bt.CellStoreRef32(&c, o, 32, 8, 2))
    Assert(cp.bt.CellStoreValue(&c, o, 32, 16, word.EncodeObjectUnchecked(f1)) && cp.bt.CellStoreValue(&c, o, 32, 24, word.EncodeObjectUnchecked(f2)))
    Assert(cp.ScanCell(o, OldLimit(&*cp.bt, o), true) == 4)
    Assert(word.RefIndex(cp.bt.CellLoadValue(&c, o, 32, 16)) == far && word.RefIndex(cp.bt.CellLoadValue(&c, o, 32, 24)) == 0)
    Assert(cp.lists.young.Len() == 0 && cp.stats.unsized == 3 && cp.stats.copied == 0 && cp.lists.to_blocks.Len() == 0)
    _ = to_blocks.Done()
    _ = gray.Done()
    _ = pinned.Done()
    _ = young.Done()
    _ = from.Done()
}
