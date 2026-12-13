// Why: verifies the barrier slow paths, fallback modes, card map behavior, and SATB drain state transitions in isolation.
// What: unit tests for `BarrierSlow`, `MayCollect`, `StressBarrierSlow`, `StressTinyReserve`, `CardArrays`, `ScanRemembered`, and `SatbDrain`.
// How: sets up a fake heap with six committed blocks in distinct states (old private, nursery, public, evacuation candidate, carded store, and secondary remembered).

import cage
import cx
import oct_base.sync
import oct_platform.vm
import trusted
import word

const OldBlock: u32 = 128
const NurBlock: u32 = 129
const PubBlock: u32 = 130
const EvacBlock: u32 = 131
const BigBlock: u32 = 132
const Old2Block: u32 = 133
const CellSize: u64 = 64
const BigSize: u64 = 8192

Cell(block: u32, granule: u32): u32 {
    return block *% trusted.GranulesPerBlock +% granule
}

Ref(idx: u32): word.Value {
    return word.EncodeObjectUnchecked(idx)
}

// Gives the six blocks their states; MakeCell makes cell `idx` of `size` bytes, its gc byte `gc`, with a start bit.
SetUpBlocks(bt: mut trusted.BlockTable): bool {
    return bt.TryTransitionState(OldBlock, trusted.BlockStateOldPrivate, 1, 0) &&
        bt.TryTransitionState(NurBlock, trusted.BlockStateNursery, 1, 0) &&
        bt.TryTransitionState(PubBlock, trusted.BlockStatePublic, 0, 0) &&
        bt.TryTransitionState(EvacBlock, trusted.BlockStateOldPrivate, 1, trusted.BlockFlagEvacCandidate) &&
        bt.TryTransitionState(BigBlock, trusted.BlockStateOldPrivate, 1, 0) &&
        bt.TryTransitionState(Old2Block, trusted.BlockStateOldPrivate, 1, 0)
}

MakeCell(c: &cage.Cage, bt: mut trusted.BlockTable, idx: u32, size: u64, gc: u8): bool {
    return bt.SetStartBit(idx) && bt.CellInitWord0(c, idx, size, 10, 0, gc, 0)
}

// RT1's visitor for the tests: what the scanner handed over.
view struct Seen {
    cells: List[u32]
    ranges: List[u64]
}

impl RootVisitor for Seen {
    VisitCell(mut self, cell: u32) {
        self.cells.Push(cell) else {}
    }

    VisitLines(mut self, store: u32, from: u64, to: u64) {
        _ = store
        self.ranges.Push(from) else {}
        self.ranges.Push(to) else {}
    }
}

test "BR2 per duty, CT6.2's slow-path count and CT6.3's no-collect window, over a fake heap" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var c := cage.Cage.Reserve(mut res_tbl, 1, vm.ClusterPreset.Compact, 0).Must()
    defer c.Release(mut res_tbl)
    var ts := trusted.TrustedSpace.New(&a, mut res_tbl, 1, 2_097_152).Must()
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    var bt := trusted.BlockTable.New(1024, 128).Must()
    bt.EnsureChunkMeta(&pool, 1).Must()
    c.CommitObjectRange(&res_tbl, cage.NullRegionSize, cage.BlockSize *% 6).Must()
    Assert(SetUpBlocks(mut bt))
    old_a := Cell(OldBlock, 0)
    old_b := Cell(OldBlock, 16)
    nur := Cell(NurBlock, 0)
    pub := Cell(PubBlock, 0)
    evac := Cell(EvacBlock, 0)
    Assert(MakeCell(&c, mut bt, old_a, CellSize, 0))
    Assert(MakeCell(&c, mut bt, old_b, CellSize, cage.GcBarrier))
    Assert(MakeCell(&c, mut bt, pub, CellSize, cage.GcPublic | cage.GcBarrier))
    var agent_cx := cx.NewCx()
    {
        var bctx := BarrierContext.New(&a, &pool, mut agent_cx).Must()
        defer bctx.Release()

        // CT6.2: a steady state outside marking, into a cell whose barrier bit is clear, never enters the slow path.
        for i in 0..10_000 {
            v := if (i & 1) == 0 { Ref(old_b) } else { word.BoxInt32(7) }
            Assert(WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, old_a, CellSize, 16, v))
        }
        Assert(bctx.SlowCallCount() == 0)

        // CT6.2 while marking: every overwritten reference is logged inline, and the shim is called once per full buffer
        // (1024 entries, BR1), not once per store: 2048 logged overwrites, two calls, both flushes (duty (a)).
        agent_cx.barrier_state = BarrierStatePrivateMark
        for i in 0..4096 {
            v := if (i & 1) == 0 { Ref(old_b) } else { word.BoxInt32(7) }
            Assert(WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, old_a, CellSize, 16, v))
        }
        Assert(bctx.SatbTotalLogged() == 2048 && bctx.SlowCallCount() == 2 && bctx.SatbFlushCount() == 2)
        agent_cx.barrier_state = BarrierStateIdle

        // Duty (b): a reference into an evacuation candidate stored into a flagged cell records (o, f).
        Assert(WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, old_b, CellSize, 24, Ref(evac)))
        Assert(bctx.EvacLen() == 1 && bctx.GetEvacSlot(0).obj_idx == old_b && bctx.GetEvacSlot(0).field_off == 24)

        // Duty (c): a nursery reference into the old flagged cell remembers it once, sets remembered, clears barrier;
        // the next store into it stays on the fast path.
        slow := bctx.SlowCallCount()
        Assert(WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, old_b, CellSize, 16, Ref(nur)))
        gc := bt.CellLoadGc(&c, old_b, CellSize)
        Assert(bctx.RememberedLen() == 1 && bctx.GetRemembered(0) == old_b)
        Assert((gc & cage.GcRemembered) != 0 && (gc & cage.GcBarrier) == 0)
        Assert(WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, old_b, CellSize, 32, Ref(nur)))
        Assert(bctx.SlowCallCount() == slow +% 1 && bctx.RememberedLen() == 1)

        // Duty (d): with the backstop on, a public cell given a nursery reference sets the integrity bit.
        bctx.SetBackstop(true)
        Assert(WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, pub, CellSize, 16, Ref(nur)))
        Assert((agent_cx.flags & cx.FlagIntegrity) != 0 && bctx.VisibilityViolations() == 1)
        // Integrity-flagged agents are never collected again.
        Assert(!MayCollect(&agent_cx))
        agent_cx.flags = agent_cx.flags & (0xFFFF_FFFF ^ cx.FlagIntegrity)

        // CT6.3: the slow path restores the no-collect flag as it found it, whether set or clear on entry.
        Assert(MayCollect(&agent_cx))
        agent_cx.flags = agent_cx.flags | cx.FlagNoCollect
        BarrierSlow(&c, mut bt, mut bctx, mut agent_cx, old_a, CellSize, nur, 16)
        Assert(!MayCollect(&agent_cx))
        agent_cx.flags = agent_cx.flags & (0xFFFF_FFFF ^ cx.FlagNoCollect)
        BarrierSlow(&c, mut bt, mut bctx, mut agent_cx, old_a, CellSize, nur, 16)
        Assert(MayCollect(&agent_cx))
    }
    bt.Release(&pool)
    pool.Close()
    _ = ts.Teardown(mut res_tbl)
}

test "barrier-slow keeps a remembered cell's barrier bit, so every store takes the slow path" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var c := cage.Cage.Reserve(mut res_tbl, 1, vm.ClusterPreset.Compact, 0).Must()
    defer c.Release(mut res_tbl)
    var ts := trusted.TrustedSpace.New(&a, mut res_tbl, 1, 2_097_152).Must()
    {
        var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
        defer pool.Close()
        var bt := trusted.BlockTable.New(1024, 128).Must()
        bt.EnsureChunkMeta(&pool, 1).Must()
        c.CommitObjectRange(&res_tbl, cage.NullRegionSize, cage.BlockSize *% 6).Must()
        Assert(SetUpBlocks(mut bt))
        old := Cell(OldBlock, 0)
        nur := Cell(NurBlock, 0)
        var agent_cx := cx.NewCx()
        agent_cx.stress = StressBarrierSlow
        Assert(BarrierBitsAtAlloc(agent_cx.stress) == cage.GcBarrier && BarrierBitsAtAlloc(0) == 0)
        Assert(MakeCell(&c, mut bt, old, CellSize, BarrierBitsAtAlloc(agent_cx.stress)))
        var bctx := BarrierContext.New(&a, &pool, mut agent_cx).Must()
        for i in 0..10 {
            _ = i
            Assert(WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, old, CellSize, 16, Ref(nur)))
        }
        gc := bt.CellLoadGc(&c, old, CellSize)
        Assert(bctx.SlowCallCount() == 10 && bctx.RememberedLen() == 1)
        Assert((gc & cage.GcBarrier) != 0 && (gc & cage.GcRemembered) != 0)

        bctx.Release()
        bt.Release(&pool)
    }
    _ = ts.Teardown(mut res_tbl)
}

test "BR3's fallbacks under tiny-reserve, and RT1's scanner over the list and the dirty blocks" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var c := cage.Cage.Reserve(mut res_tbl, 1, vm.ClusterPreset.Compact, 0).Must()
    defer c.Release(mut res_tbl)
    var ts := trusted.TrustedSpace.New(&a, mut res_tbl, 1, 2_097_152).Must()
    {
        var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
        defer pool.Close()
        var bt := trusted.BlockTable.New(1024, 128).Must()
        bt.EnsureChunkMeta(&pool, 1).Must()
        c.CommitObjectRange(&res_tbl, cage.NullRegionSize, cage.BlockSize *% 6).Must()
        Assert(SetUpBlocks(mut bt))
        old_a := Cell(OldBlock, 0)
        old_b := Cell(Old2Block, 0)
        old_c := Cell(Old2Block, 16)
        dead := Cell(Old2Block, 32)
        nur := Cell(NurBlock, 0)
        evac_a := Cell(EvacBlock, 0)
        Assert(MakeCell(&c, mut bt, old_a, CellSize, cage.GcBarrier))
        Assert(MakeCell(&c, mut bt, old_b, CellSize, cage.GcBarrier))
        Assert(MakeCell(&c, mut bt, old_c, CellSize, cage.GcBarrier))
        // A cell with a start bit but no remembered bit: the dirty-block scan must skip it (BR3).
        Assert(MakeCell(&c, mut bt, dead, CellSize, 0))
        var agent_cx := cx.NewCx()
        agent_cx.stress = StressTinyReserve
        var bctx := BarrierContext.New(&a, &pool, mut agent_cx).Must()

        // The remembered set holds one entry: the second remembered cell takes the dirty-block fallback.
        Assert(WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, old_a, CellSize, 16, Ref(nur)))
        Assert(!bctx.HasOverflow())
        Assert(WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, old_b, CellSize, 16, Ref(nur)))
        Assert(bctx.HasOverflow() && bctx.RememberedLen() == 1)
        Assert((bt.LoadStateFlags(Old2Block).flags & trusted.BlockFlagDirty) != 0)
        Assert((bt.CellLoadGc(&c, old_b, CellSize) & cage.GcRemembered) != 0)

        // The evacuation set holds one entry: the second slot drops its block from the candidates (OS9).
        Assert(WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, old_c, CellSize, 16, Ref(evac_a)))
        Assert(WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, old_c, CellSize, 24, Ref(evac_a)))
        Assert(bctx.EvacLen() == 1 && (bt.LoadStateFlags(EvacBlock).flags & trusted.BlockFlagEvacCandidate) == 0)

        // One SATB buffer: the flush that fills it has no fresh buffer, so each old entry is marked and its block flagged
        // for rescan, the nursery ones dropped (BR3).
        agent_cx.barrier_state = BarrierStatePrivateMark
        for i in 0..2048 {
            v := if (i & 1) == 0 { Ref(old_c) } else { word.BoxInt32(1) }
            Assert(WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, old_a, CellSize, 40, v))
        }
        agent_cx.barrier_state = BarrierStateIdle
        Assert(bctx.SatbFlushCount() == 1 && bctx.SatbRescanFallbackCount() > 0)
        Assert(bt.HasMarkBit(old_c) && (bt.LoadStateFlags(Old2Block).flags & trusted.BlockFlagRescan) != 0)

        // RT1: the listed cell, then the dirty block's cells with a start bit and `remembered`: old_b, not old_c (never
        // given a nursery reference) nor the dead cell. The dirty and overflow flags are cleared.
        var seen := Seen(cells: List[u32].New(&a), ranges: List[u64].New(&a))
        visited := bctx.ScanRemembered(&c, &bt, mut seen)
        Assert(visited == 2 && seen.cells.Len() == 2)
        Assert(seen.cells.Items()[0] == old_a && seen.cells.Items()[1] == old_b)
        Assert(!bctx.HasOverflow() && (bt.LoadStateFlags(Old2Block).flags & trusted.BlockFlagDirty) == 0)
        // Without an overflow the scan is the list alone.
        seen.cells.Clear()
        Assert(bctx.ScanRemembered(&c, &bt, mut seen) == 1)
        bctx.ClearRemembered()
        Assert(bctx.ScanRemembered(&c, &bt, mut seen) == 0)

        bctx.Release()
        bt.Release(&pool)
    }
    _ = ts.Teardown(mut res_tbl)
}

test "BR6: a carded store is dirtied per line, keeps its barrier, is scanned by its dirty lines only, and rekeys" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var c := cage.Cage.Reserve(mut res_tbl, 1, vm.ClusterPreset.Compact, 0).Must()
    defer c.Release(mut res_tbl)
    var ts := trusted.TrustedSpace.New(&a, mut res_tbl, 1, 2_097_152).Must()
    {
        var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
        defer pool.Close()
        var bt := trusted.BlockTable.New(1024, 128).Must()
        bt.EnsureChunkMeta(&pool, 1).Must()
        c.CommitObjectRange(&res_tbl, cage.NullRegionSize, cage.BlockSize *% 6).Must()
        Assert(SetUpBlocks(mut bt))
        big := Cell(BigBlock, 0)
        nur := Cell(NurBlock, 0)
        Assert(MakeCell(&c, mut bt, big, BigSize, cage.GcBarrier))
        var agent_cx := cx.NewCx()
        var bctx := BarrierContext.New(&a, &pool, mut agent_cx).Must()

        // Two stores into line 19 and one into line 31: one remembered entry, barrier kept, three slow calls.
        Assert(WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, big, BigSize, 5000, Ref(nur)))
        Assert(WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, big, BigSize, 5008, Ref(nur)))
        Assert(WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, big, BigSize, 8000, Ref(nur)))
        gc := bt.CellLoadGc(&c, big, BigSize)
        Assert(bctx.HasCards(big) && bctx.RememberedLen() == 1 && bctx.SlowCallCount() == 3)
        Assert((gc & cage.GcBarrier) != 0 && (gc & cage.GcRemembered) != 0)

        var seen := Seen(cells: List[u32].New(&a), ranges: List[u64].New(&a))
        Assert(bctx.ScanRemembered(&c, &bt, mut seen) == 1)
        r := seen.ranges.Items()
        Assert(seen.cells.Len() == 0 && r.Len() == 4)
        Assert(r[0] == 19 *% CardLineBytes && r[1] == 20 *% CardLineBytes)
        Assert(r[2] == 31 *% CardLineBytes && r[3] == 32 *% CardLineBytes)
        // The scan took the dirty lines: a second scan visits the store with no line.
        seen.ranges.Clear()
        Assert(bctx.ScanRemembered(&c, &bt, mut seen) == 1 && seen.ranges.Len() == 0)

        // One packed copy crosses two boundaries. The first and last
        // slots of the range occupy only part of the surrounding lines.
        off := CardLineBytes - RefSlotBytes
        count := u64(2) + CardLineBytes / RefSlotBytes
        Assert(bt.FillRaw32Slots(&c, big, BigSize, off, Trunc[u32](count), nur))
        Assert(FinishRange(&c, mut bt, mut bctx, mut agent_cx, big, BigSize, off, count, true))
        Assert(bctx.RememberedLen() == 1)
        Assert(bctx.ScanRemembered(&c, &bt, mut seen) == 1 && seen.ranges.Len() == 2)
        Assert(seen.ranges.Items()[0] == 0 && seen.ranges.Items()[1] == 3 * CardLineBytes)
        seen.ranges.Clear()
        // The same unaligned run as a repeated fill needs the first
        // and last partial lines too.
        Assert(FinishFill(&c, mut bt, mut bctx, mut agent_cx, big, BigSize, off, count, true))
        Assert(bctx.ScanRemembered(&c, &bt, mut seen) == 1 && seen.ranges.Len() == 2)
        Assert(seen.ranges.Items()[0] == 0 && seen.ranges.Items()[1] == 3 * CardLineBytes)
        seen.ranges.Clear()
        Assert(!FinishFill(&c, mut bt, mut bctx, mut agent_cx, big, BigSize, off, count, false))
        Assert(!FinishRange(&c, mut bt, mut bctx, mut agent_cx, big, BigSize, off, count, false))
        Assert(!FinishRange(&c, mut bt, mut bctx, mut agent_cx, big, BigSize, BigSize, 1, true))
        Assert(bctx.ScanRemembered(&c, &bt, mut seen) == 1 && seen.ranges.Len() == 0)

        // The rewrite hook moves the cards to the store's new index.
        moved := Cell(BigBlock, 2048)
        Assert(bctx.RekeyCards(big, moved) && bctx.HasCards(moved) && !bctx.HasCards(big))

        bctx.Release()
        bt.Release(&pool)
    }
    _ = ts.Teardown(mut res_tbl)
}

test "BR6: the card map's fallbacks, a full map and full card bytes, refuse and lose nothing" {
    var cards := CardArrays.New(2, 4096).Must()
    defer cards.Release()
    // A 1 MiB store has 4096 lines: it takes every card byte.
    Assert(CardLines(1 << 20) == 4096)
    Assert(cards.Dirty(Cell(OldBlock, 0), 1 << 20, 0))
    Assert(!cards.Dirty(Cell(OldBlock, 8), 8192, 0))
    cards.Reset()
    Assert(cards.Live() == 0 && !cards.Has(Cell(OldBlock, 0)))
    Assert(cards.Dirty(Cell(OldBlock, 0), 8192, 100) && cards.Dirty(Cell(OldBlock, 8), 8192, 100))
    // Two slots: a third store is refused, and its caller remembers it whole.
    Assert(!cards.Dirty(Cell(OldBlock, 16), 8192, 100))
    // An offset past the store is refused.
    Assert(!cards.Dirty(Cell(OldBlock, 0), 8192, 8192))
}

test "BR3's drain classifies, marks once, pushes, and falls back to rescan when the worklist is full" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var bt := trusted.BlockTable.New(1024, 128).Must()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := trusted.TrustedSpace.New(&a, mut res_tbl, 1, 2_097_152).Must()
    {
        var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
        defer pool.Close()
        bt.EnsureChunkMeta(&pool, 1).Must()
        Assert(SetUpBlocks(mut bt))
        old_a := Cell(OldBlock, 0)
        old_b := Cell(OldBlock, 16)
        old_c := Cell(Old2Block, 0)
        pub := Cell(PubBlock, 0)
        nur := Cell(NurBlock, 0)
        entries: [7]u32 = [0, nur, old_a, pub, old_a, old_b, old_c]
        heap := TableHeap.Of(&bt)
        var s := sync.EngineSync.New()
        var private := BoundedWorklist.New(&a, 2)
        var public := BoundedWorklist.New(&a, 2)

        // No public cycle: the public entry is dropped; old_a is pushed once; old_c finds the worklist full.
        d := DrainSatb(mut s, &heap, &entries, false, mut private, mut public)
        Assert(d.Pushed() == 2 && d.Rescanned() == 1 && d.Dropped() == 4)
        Assert(private.Items()[0] == old_a && private.Items()[1] == old_b && public.Items().Len() == 0)
        Assert(bt.HasMarkBit(old_c) && (bt.LoadStateFlags(Old2Block).flags & trusted.BlockFlagRescan) != 0)
        Assert(!bt.HasMarkBit(nur) && !bt.HasMarkBit(pub))

        // During a public cycle the public entry goes to the public worklist; marked cells are not pushed again.
        private.Clear()
        d2 := DrainSatb(mut s, &heap, &entries, true, mut private, mut public)
        Assert(d2.Pushed() == 1 && public.Items().Len() == 1 && public.Items()[0] == pub && private.Items().Len() == 0)

        bt.Release(&pool)
    }
    _ = ts.Teardown(mut res_tbl)
}
