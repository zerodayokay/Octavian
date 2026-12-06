// Why: the old-space marker must bound corrupted variable-length cells to their containing block without panicking or reading neighboring memory.
// What: unit test verifying Marker.Trace sizes valid cells and counts an overrunning variable cell as unsized.
// How: allocates a normal capture cell and an overrunning capture cell in an old-private block and checks traced vs unsized counts.

import cage
import cx
import oct_platform.vm
import trusted
import word

// Marker bounds checks against a cell whose length lies: the reader it traces through never runs past
// the cell's block.

/// A variable internal layout: one raw word holding the count of the 8-byte capture words that follow.
const TVarCaptures: u16 = 201

/// Traces old cell `idx` once with a fresh marker over `work`: the cells it traced and those it could not size.
TraceOnce(a: &Arena, c: &cage.Cage, bt: &trusted.BlockTable, layouts: Layouts, work: mut trusted.MarkWorklist, idx: u32): (traced: u64, unsized: u32) {
    // No evacuation set is open, so the marker records no slot (OS9; H6's `EvacSlots`).
    var slots := EvacSlots(list: List[u64].New(a), cap: 0, on: false)
    var weak := WeakLists.New(a)
    defer weak.Done()
    var m := Marker(c: c, bt: bt, layouts: layouts, work: mut *work, slots: mut slots, weak: mut weak, epoch: 1, pub_gc: none, pub_cycle: 0, skip_private: false, refused: 0, unsized: 0, traced: 0)
    m.Trace(idx, true)
    return (traced: m.traced, unsized: m.unsized)
}

test "L2-05 HV4: the marker sizes a cell within its block; a cell whose count runs past it is unsized and not read" (sys: &System) {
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
    try types.Register(trusted.InstanceTypeDesc(
        instance_type: TVarCaptures,
        fixed_internal_words: 1,
        flags: trusted.InstFlagInternalLayout | trusted.InstFlagNoWord1,
        var_count_offset: 8,
        has_word1_refs: 0,
        var_unit: 8,
        var_kind: trusted.VarCaptures,
        field_kinds: [trusted.FieldKindRaw, 0, 0, 0, 0, 0, 0, 0],
    ))
    var chunks := ChunkPool.New(&a, &c)
    defer chunks.Close()
    var old := OldAllocator.New(&a, 1, 1)
    defer old.Close()
    var work := try trusted.MarkWorklist.New(&pool, 4)
    defer work.Release()
    agent_cx := cx.NewCx()
    layouts := Layouts(shapes: &shapes, types: &types)

    // A 64-byte old cell of 6 capture words, each `undefined`.
    idx := old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 64, u32(TVarCaptures), 0, none) else {
        Assert(false)
        return
    }
    Assert(bt.CellStoreRef32(&c, idx, 64, 8, 6))
    var off: u64 = 16
    for off < 64 {
        Assert(bt.CellStoreValue(&c, idx, 64, off, word.Undefined))
        off = off +% 8
    }
    hdr := bt.ReadCell(&c, idx, cage.CellHeaderBytes) else {
        Assert(false)
        return
    }
    limit := OldLimit(&bt, idx)
    room := limit -% idx
    Assert(room > 8)
    sized := OldPlan(layouts, &bt, &hdr, idx) else {
        Assert(false)
        return
    }
    Assert(sized.bytes == 64)

    // A count that ends the cell exactly at its block's end still sizes it.
    Assert(bt.CellStoreRef32(&c, idx, 64, 8, room -% 2))
    at_end := OldPlan(layouts, &bt, &hdr, idx) else {
        Assert(false)
        return
    }
    Assert(at_end.bytes == u64(room) << 3)

    // One unit more: `Plan` refuses it (it bounds the whole cell by the limit, H3c), so does `OldPlan`, and the marker
    // counts it unsized, tracing nothing and pushing nothing.
    Assert(bt.CellStoreRef32(&c, idx, 64, 8, room -% 1))
    Assert(layouts.Plan(&hdr, idx, limit).IsNone() && OldPlan(layouts, &bt, &hdr, idx).IsNone())
    bad := TraceOnce(&a, &c, &bt, layouts, mut work, idx)
    Assert(bad.unsized == 1 && bad.traced == 0 && work.Len() == 0)

    // The true count again: traced.
    Assert(bt.CellStoreRef32(&c, idx, 64, 8, 6))
    good := TraceOnce(&a, &c, &bt, layouts, mut work, idx)
    Assert(good.unsized == 0 && good.traced == 1)
}
