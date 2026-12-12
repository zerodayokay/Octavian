// Why: nursery collections must visit every old-space reference into the nursery without scanning all of old space.
// What: `RootVisitor`, `BarrierContext.ScanRemembered`, `BarrierContext.ClearRemembered`, `BarrierContext.RekeyCards`, `BarrierContext.DropReclaimedCards`, `BarrierContext.ResetCards`, `BarrierContext.HasCards`, and `BarrierContext.DrainSatb`.
// How: visits listed remembered cells (scanning only dirty card lines for carded stores) and sweeps dirty blocks when the remembered set overflowed, then clears dirty flags until the collection rebuilds survivors.

import cage
import cx
import oct_base.sync
import std.math
import trusted

/// What the remembered-set scanner hands a nursery collection: the roots it must scan.
export interface RootVisitor {
    /// A remembered cell, to scan whole.
    VisitCell(mut self, cell: u32)
    /// Bytes [from, to) of a carded store, to scan (BR6).
    VisitLines(mut self, store: u32, from: u64, to: u64)
}

/// Remembered-set scanner run by every nursery collection: visits each listed
/// cell (a carded store by its dirty lines only), then, when the set overflowed since the last scan, every cell of a
/// dirty block that has a start bit (IM4) and `remembered`, clearing the dirty flags and the overflow flag. A cell with
/// a start bit only is not visited: a dead cell whose lines are not yet freed keeps its start bit (BR3). The list stays
/// for the collection to clear (`ClearRemembered`) once NU4 has re-remembered what still refers to the nursery.
/// Returns the cells visited.
export BarrierContext.ScanRemembered[V: RootVisitor](
    mut self,
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    visit: mut V,
): u32 {
    var visited: u32 = 0
    n := self.rem_set.Len()
    var i: u32 = 0
    for i < n {
        self.VisitRemembered(self.rem_set.Get(i), mut *visit)
        visited = visited +% 1
        i = i +% 1
    }
    if !self.overflow_flag {
        return visited
    }
    blocks := bt.CommittedLen()
    var b: u32 = 0
    for b < blocks {
        b = bt.NextPlacedBlock(b, blocks)
        if b >= blocks {
            break
        }
        if (bt.LoadStateFlags(b).flags & trusted.BlockFlagDirty) != 0 {
            visited = visited +% self.ScanDirtyBlock(c, bt, b, mut *visit)
            _ = bt.FetchAndFlags(b, 0xFF ^ trusted.BlockFlagDirty)
        }
        b = b +% 1
    }
    self.overflow_flag = false
    return visited
}

// One remembered cell: by its dirty lines when it has cards, else whole.
BarrierContext.VisitRemembered[V: RootVisitor](mut self, cell: u32, visit: mut V) {
    if !self.cards.TakeDirty(cell, mut *visit).IsSome() {
        visit.VisitCell(cell)
    }
}

// The remembered cells of dirty block `b`, found by their start bits, one bitmap word at a time.
BarrierContext.ScanDirtyBlock[V: RootVisitor](mut self, c: &cage.Cage, bt: &trusted.BlockTable, b: u32, visit: mut V): u32 {
    var visited: u32 = 0
    var w: u32 = 0
    for w < trusted.BitmapWordsPerBlock {
        var starts := bt.StartBitsWord(b, w)
        for starts != 0 {
            bit := Trunc[u32](Cast[u64](math.TrailingZeros64(starts)))
            starts = starts & (starts -% 1)
            cell := (b *% trusted.GranulesPerBlock) +% (w *% 64) +% bit
            // The header alone is read, so the header's size is the access's bound.
            if (bt.CellLoadGc(c, cell, cage.CellHeaderBytes) & cage.GcRemembered) != 0 {
                self.VisitRemembered(cell, mut *visit)
                visited = visited +% 1
            }
        }
        w = w +% 1
    }
    return visited
}

/// Empties the remembered list after a nursery collection has scanned it and NU4 has re-remembered the cells that
/// still refer to the nursery.
export BarrierContext.ClearRemembered(mut self) {
    self.rem_set.Clear()
}

/// The rewrite hook of the card map (RT1, OS10): a carded store moved from `from` to `to`.
export BarrierContext.RekeyCards(mut self, from: u32, to: u32): bool {
    return self.cards.Rekey(from, to)
}

/// Drops reclaimed card keys after a sweep or evacuation, before the allocator can reuse their indexes (BR6).
export BarrierContext.DropReclaimedCards(mut self, bt: &trusted.BlockTable) {
    self.cards.DropReclaimed(bt)
}

/// Returns the card bytes after a full collection that promoted all nursery survivors (BR6, OS11).
export BarrierContext.ResetCards(mut self) {
    self.cards.Reset()
}

/// True when `store` has cards (BR6).
export BarrierContext.HasCards(&self, store: u32): bool {
    return self.cards.Has(store)
}

/// BR3's drain in the engine: takes every logged SATB entry into `scratch` (cleared first), then classifies, marks
/// and pushes them over the block table with Mk's atomics, the same steps oct_heap.verify's scheduler interleaves.
export BarrierContext.DrainSatb[W: MarkWorklist](
    mut self,
    agent_cx: mut cx.Cx,
    bt: &trusted.BlockTable,
    scratch: mut List[u32],
    private: mut W,
    public: mut W,
): OutOfMemory!SatbDrain {
    scratch.Clear()
    _ = try self.satb.DrainInto(mut *agent_cx, mut *scratch)
    var s := sync.EngineSync.New()
    heap := TableHeap.Of(bt)
    return DrainSatb(mut s, &heap, scratch.Items(), self.public_cycle, mut *private, mut *public)
}
