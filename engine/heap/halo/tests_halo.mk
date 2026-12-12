// Why: core nursery block chaining, native cursor wrapping, BumpAlloc error handling, evacuation journal capping, and AllocLocal rooting must work end to end.
// What: unit tests covering capped evacuation journals, native cursor wrap-around, descriptor block chaining, BumpAlloc failure modes, and AllocLocal root-spill rollback.
// How: constructs standalone Cage, BlockTable, ChunkPool, and Nursery fixtures and exercises normal and failure paths without panicking.

import barrier
import cage
import cx
import oct_platform.vm
import roots
import std.mem
import trusted

test "OS9: a capped evacuation journal leaves candidates for sweep and the source untouched" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(sys.arena, mut tbl, 1, 8_388_608)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 128)
    defer bt.Release(&pool)
    var chunks := ChunkPool.New(sys.arena, &c)
    defer chunks.Close()
    b := try chunks.AcquireBlock(&c, &tbl, &pool, mut bt, trusted.BlockStateOldPrivate, 1, 0, none)
    buf := try sys.arena.Slice[u8](65_536)
    journal_limit := buf.Len() / 8
    fixed := mem.Fixed.New(buf)
    var capped := try Arena.NewIn(fixed.Alloc())
    defer capped.Free()
    var cycle := try OldCycle.New(&capped, &pool, 1, 1, 8)
    defer cycle.Release()
    cycle.SelectCandidates(&bt, 0)
    Assert(cycle.EvacStats().candidates == 1 && cycle.EvacStats().dropped == 1)
    Assert(cycle.CandidateCount() == 0 && (bt.LoadStateFlags(b).flags & trusted.BlockFlagEvacCandidate) == 0)

    var old := OldAllocator.New(sys.arena, 1, 1)
    defer old.Close()
    var large := LargeAllocator.New(sys.arena, 1, 1)
    defer large.Close()
    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    var bctx := try barrier.BarrierContext.New(sys.arena, &pool, mut agent_cx)
    defer bctx.Release()
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    caps := try RegisterBoundsTypes(&shapes, mut types)
    idx := try old.PlaceOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, cage.ObjectHeaderBytes, caps[0], 0, none)
    for cycle.ev.moves.Len() < journal_limit {
        cycle.ev.moves.Push(0) else {
            break
        }
    }
    journal_len := cycle.ev.moves.Len()
    Assert(journal_len > 0 && journal_len < journal_limit)
    next := idx +% Trunc[u32](cage.ObjectHeaderBytes >> 3)
    Assert(!bt.HasStartBit(next))
    layouts := Layouts(shapes: &shapes, types: &types)
    var parts := NurseryParts(c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old, bctx: mut bctx, agent_cx: mut agent_cx, layouts: layouts, state: none, cycle: mut cycle, large: mut large)
    Assert(!MoveCell(mut parts, idx))
    Assert(!parts.bt.HasStartBit(next) && parts.cycle.ev.moves.Len() == journal_len)
    Assert(parts.bt.CellLoadShapeId(&c, idx, cage.ObjectHeaderBytes) == caps[0])
    Assert((parts.bt.CellLoadGc(&c, idx, cage.ObjectHeaderBytes) & cage.GcForwarded) == 0)
}

test "AL1 and HV4 use the last nursery block's native cursor through a wrapped top" (sys: &System) {
    var n := Nursery.New(sys.arena, 1)
    defer n.Forget()
    n.open = trusted.DefaultMaxBlocks -% 1
    start := n.open *% trusted.GranulesPerBlock
    last: u32 = 0xFFFF_FFFF
    var agent_cx := cx.NewCx()
    agent_cx.cage_base = 0x1000
    agent_cx.alloc_limit = Trunc[uint](agent_cx.cage_base +% cage.UsableCageSize)
    agent_cx.alloc_top = agent_cx.alloc_limit -% 8
    open := n.OpenBounds(&agent_cx)
    Assert(open.start_index == start && open.top_index == last && open.limit_index == 0)
    Assert(cage.CheckHv4(open, last, cage.OffShapeId, 4, 8) == cage.Hv4Status.BadIndex)
    Assert((try BumpAlloc(mut agent_cx, 8)) == last && n.OpenTop(&agent_cx) == 0)
    Assert(cage.CheckHv4(n.OpenBounds(&agent_cx), last, cage.OffShapeId, 4, 8) == cage.Hv4Status.Ok)
    Assert(BumpChecked(mut agent_cx, 8).IsNone())
    // An out-of-range address that would narrow to the same last-block index cannot certify a cell.
    agent_cx.alloc_top = agent_cx.alloc_limit +% Trunc[uint](cage.UsableCageSize -% 8)
    Assert(n.OpenTop(&agent_cx) == start)
    Assert(cage.CheckHv4(n.OpenBounds(&agent_cx), start, cage.OffShapeId, 4, 8) == cage.Hv4Status.BadIndex)
}

/// Fills one nursery block, chains a second, and pushes a medium cell into a third; `ok` is whether every step's
/// check held (Q-G, AL2), which the test asserts.
ChainThreeBlocks(
    n: mut Nursery,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    chunks: mut ChunkPool,
    agent_cx: mut cx.Cx,
): AllocError!(b0: u32, b1: u32, ok: bool) {
    var ok := true
    // 1024 cells of 32 bytes fill the first block exactly; it is a nursery block of the agent with no start bit.
    var first: u32 = 0
    for i in 0..1024 {
        idx := try n.AllocCell(c, tbl, pool, mut *bt, mut *chunks, mut *agent_cx, 32, 100, 0x05, 0, none)
        if i == 0 {
            first = idx
        } else {
            ok = idx == first +% (Cast[u32](i) *% 4) && ok
        }
    }
    b0 := first >> 12
    ok = (first & (trusted.GranulesPerBlock -% 1)) == 0 && n.BlockCount() == 1 && n.OpenBlock() == b0 && ok
    d0 := bt.GetDesc(b0)
    ok = d0.state == trusted.BlockStateNursery && d0.owner == 3 && !bt.HasStartBit(first) && ok
    ok = n.OpenTop(&*agent_cx) == first +% trusted.GranulesPerBlock && agent_cx.alloc_top == agent_cx.alloc_limit && ok

    // The next cell chains a second block; a medium cell that does not fit in the second's rest takes a third, and
    // the second's tail gets a filler over exactly its unused granules (AL2, IM4).
    c1 := try n.AllocCell(c, tbl, pool, mut *bt, mut *chunks, mut *agent_cx, 16, 101, 0, 0, none)
    b1 := c1 >> 12
    ok = b1 != b0 && n.BlockCount() == 2 && n.OpenBlock() == b1 && (c1 & (trusted.GranulesPerBlock -% 1)) == 0 && ok
    for _ in 0..3 {
        _ = try n.AllocCell(c, tbl, pool, mut *bt, mut *chunks, mut *agent_cx, MediumMaxBytes, 102, 0, 0, none)
    }
    tail := n.OpenTop(&*agent_cx)
    ok = tail == c1 +% 2 +% Trunc[u32](3 *% (MediumMaxBytes / cage.CellHeaderBytes)) && n.OpenBlock() == b1 && ok
    c2 := try n.AllocCell(c, tbl, pool, mut *bt, mut *chunks, mut *agent_cx, MediumMaxBytes, 103, 0, 0, none)
    ok = n.BlockCount() == 3 && (c2 >> 12) == n.OpenBlock() && (c2 >> 12) != b1 && ok
    ok = bt.CellLoadShapeId(c, tail, 8) == trusted.InvalidShapeId && c.ReadObjectByte((u64(tail) << 3) +% cage.OffAux8) == InternalLayoutFillerVar && ok
    ok = bt.CellLoadRef32(c, tail, 16, cage.OffElements) == (b1 +% 1) *% trusted.GranulesPerBlock -% tail && ok

    // HV4's bounds for a cell come from its own block: a closed block to its end, the open block to its cursor, and
    // none for a cell of no block of this nursery.
    ok = c.LoadShapeId(n.Bounds(&*bt, &*agent_cx, first), first, 32) == 100 && ok
    ok = c.LoadShapeId(n.Bounds(&*bt, &*agent_cx, c1), c1, 16) == 101 && ok
    ok = c.LoadShapeId(n.Bounds(&*bt, &*agent_cx, c2), c2, MediumMaxBytes) == 103 && ok
    open_b := n.Bounds(&*bt, &*agent_cx, c2)
    ok = open_b.top_index == n.OpenTop(&*agent_cx) && open_b.limit_index == c2 +% trusted.GranulesPerBlock && ok
    other := (n.OpenBlock() +% 50) *% trusted.GranulesPerBlock
    ok = cage.CheckHv4(n.Bounds(&*bt, &*agent_cx, other), other, 0, 4, 8) == cage.Hv4Status.BadIndex && ok
    // A block past the committed descriptors reads, under `Get`'s mask (SX8), the descriptor of the nursery's first
    // block: HV4 refuses it all the same, and the nursery gives it no bounds.
    alias := (b0 +% bt.CommittedLen()) *% trusted.GranulesPerBlock
    ok = bt.GetDesc(alias >> 12).state == trusted.BlockStateNursery && ok
    ok = bt.CheckCellAccess(alias, 0, 8, 32) == cage.Hv4Status.BadIndex && bt.ReadCell(c, alias, 32).IsNone() && ok
    ok = cage.CheckHv4(n.Bounds(&*bt, &*agent_cx, alias), alias, 0, 4, 8) == cage.Hv4Status.BadIndex && ok

    return (b0: b0, b1: b1, ok: ok)
}

test "halo nursery on descriptor blocks: bumps, chains a fresh block when one fills, fills the old tail (Q-G, AL1-AL3)" (sys: &System) {
    Assert(Layer() >= 8)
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
    var chunks := ChunkPool.New(&a, &c)
    defer chunks.Close()
    var agent_cx := cx.NewCx()
    var n := Nursery.New(&a, 3)

    // No block before the first allocation; invalid and large sizes are refused without taking one (AL2, AL6).
    Assert(n.BlockCount() == 0 && n.OpenBlock() == 0 && n.OpenTop(&agent_cx) == 0)
    var odd_size := false
    match n.AllocCell(&c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, 12, 1, 0, 0, none) {
        ok(_) {}
        err(e) {
            match e {
                InvalidSize { odd_size = true }
                _ {}
            }
        }
    }
    Assert(odd_size)
    var large_size := false
    match n.AllocCell(&c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, MediumMaxBytes +% 8, 1, 0, 0, none) {
        ok(_) {}
        err(e) {
            match e {
                InvalidSize { large_size = true }
                _ {}
            }
        }
    }
    Assert(large_size)
    Assert(n.BlockCount() == 0)
    // A nursery with no owner may hold no nursery block (IM2): its first allocation is OutOfMemory and takes none.
    var unowned := Nursery.New(&a, 0)
    var unowned_cx := cx.NewCx()
    var refused := false
    match unowned.AllocCell(&c, &tbl, &pool, mut bt, mut chunks, mut unowned_cx, 16, 1, 0, 0, none) {
        ok(_) {}
        err(e) {
            match e {
                OutOfMemory { refused = true }
                _ {}
            }
        }
    }
    Assert(refused && unowned.BlockCount() == 0 && chunks.FreeBlockCount() == 0)
    Assert(unowned.Release(&c, &tbl, mut bt, mut chunks, mut unowned_cx, none))

    chain := ChainThreeBlocks(mut n, &c, &tbl, &pool, mut bt, mut chunks, mut agent_cx) else {
        Assert(false)
        _ = n.Release(&c, &tbl, mut bt, mut chunks, mut agent_cx, none)
        return
    }
    Assert(chain.ok)
    b0 := chain.b0
    b1 := chain.b1

    // Releasing returns every block to the pool as free and clears the cursor.
    Assert(n.Release(&c, &tbl, mut bt, mut chunks, mut agent_cx, none))
    Assert(bt.GetDesc(b0).state == trusted.BlockStateFree && bt.GetDesc(b1).state == trusted.BlockStateFree)
    Assert(agent_cx.alloc_top == 0 && agent_cx.alloc_limit == 0 && chunks.FreeBlockCount() == 3)
}

test "halo BumpAlloc fails cleanly: bad sizes, no open block, a full block (AL1, AL3, ML3)" {
    var empty_cx := cx.NewCx()
    var zero_size := false
    match BumpAlloc(mut empty_cx, 0) {
        ok(_) {}
        err(e) {
            match e {
                InvalidSize { zero_size = true }
                _ {}
            }
        }
    }
    Assert(zero_size)
    var odd_size := false
    match BumpAlloc(mut empty_cx, 12) {
        ok(_) {}
        err(e) {
            match e {
                InvalidSize { odd_size = true }
                _ {}
            }
        }
    }
    Assert(odd_size)
    // No open block: cage_base and the cursors are 0, so the bump is OutOfMemory, never index 0 or a panic.
    var no_block := false
    match BumpAlloc(mut empty_cx, 16) {
        ok(_) {}
        err(e) {
            match e {
                OutOfMemory { no_block = true }
                _ {}
            }
        }
    }
    Assert(no_block)
    var full_cx := cx.NewCx()
    full_cx.cage_base = 0x1_0000_0000
    full_cx.alloc_top = Trunc[uint](full_cx.cage_base +% cage.NullRegionSize +% 32)
    full_cx.alloc_limit = full_cx.alloc_top
    var full := false
    match BumpAlloc(mut full_cx, 8) {
        ok(_) {}
        err(e) {
            match e {
                OutOfMemory { full = true }
                _ {}
            }
        }
    }
    Assert(full)
    Assert(full_cx.alloc_top == full_cx.alloc_limit)
}

test "halo AllocLocal roots nursery cells in Roots and rejects full Roots without leaking bump space" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 2, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 4_194_304)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 128)
    defer bt.Release(&pool)
    var chunks := ChunkPool.New(&a, &c)
    defer chunks.Close()
    var agent_cx_blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = agent_cx_blk.Free()
    }
    var agent_cx := agent_cx_blk.Split()
    var n := Nursery.New(&a, 1)
    var h := roots.Heap.Of(mut agent_cx)
    full := RootUntilFull(mut n, &c, &tbl, &pool, mut bt, mut chunks, mut h) else {
        Assert(false)
        _ = n.Release(&c, &tbl, mut bt, mut chunks, h.CxMut(), none)
        return
    }
    Assert(full)
    Assert(n.Release(&c, &tbl, mut bt, mut chunks, h.CxMut(), none))
}

/// Roots two nursery cells, then fills `Roots`; the allocation after that fails `OutOfMemory` without moving
/// `alloc_top`. Returns whether every check held, which the test asserts.
RootUntilFull(
    n: mut Nursery,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    chunks: mut ChunkPool,
    h: mut roots.Heap,
): AllocError!bool {
    var ok := true
    sc := roots.Roots.New()
    loc1 := try AllocLocal[roots.ObjTag](mut *n, c, tbl, pool, mut *bt, mut *chunks, mut *h, &sc, 32, 42, 0x03, 0)
    loc2 := try AllocLocal[roots.ObjTag](mut *n, c, tbl, pool, mut *bt, mut *chunks, mut *h, &sc, 32, 43, 0x04, 0)
    r1 := sc.Deref(&*h, loc1)
    r2 := sc.Deref(&*h, loc2)
    ok = r1.Index() != 0 && r2.Index() == r1.Index() +% 4 && ok
    ok = bt.CellLoadShapeId(c, r1.Index(), 32) == 42 && bt.CellLoadShapeId(c, r2.Index(), 32) == 43 && ok
    var filled: u32 = 2
    for filled < roots.MaxRootSlots {
        _ = try AllocLocal[roots.ObjTag](mut *n, c, tbl, pool, mut *bt, mut *chunks, mut *h, &sc, 16, 100 +% filled, 0, 0)
        filled = filled +% 1
    }
    top_before := h.Cx().alloc_top
    var root_oom := false
    match AllocLocal[roots.ObjTag](mut *n, c, tbl, pool, mut *bt, mut *chunks, mut *h, &sc, 16, 999, 0, 0) {
        ok(_) {}
        err(e) {
            match e {
                OutOfMemory { root_oom = true }
                _ {}
            }
        }
    }
    return root_oom && h.Cx().alloc_top == top_before && ok
}
