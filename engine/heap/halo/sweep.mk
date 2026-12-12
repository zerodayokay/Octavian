// Why: after old-space marking completes, unmarked Immix lines, dead start bits, and unmarked large allocations must be reclaimed lazily and decommitted after idle cycles.
// What: BlockSweep, LineSweep, SweepLineMap, FinishSweep, OldCycle.UnsweptBlocks, IsUnsweptDead, OldCycle.IdleCommittedBlocks, SweepBlocksPerSlowPath, and IdleCyclesBeforeDecommit.
// How: sweeps blocks in batches at slow paths using the 128-byte line mark array plus conservative one-line spill preservation, clears dead cell start bits even inside live lines, recycles holey blocks, and decommits blocks idle for two cycles.

import cage
import oct_base.sync
import oct_platform.vm
import std.math
import trusted

// Line-based Immix sweeping: after the final pause the agent's old-private blocks are swept by their
// line marks on demand at allocation slow paths. A block is read as its 128 line-mark bytes, never cell
// as its 128 line-mark bytes, never cell by cell: lines marked in the cycle's epoch are live, and so is the line
// after each run of marked lines, where a small cell may spill (IM5's conservative rule), which the sweep stamps with
// the epoch so the allocator's hole finder, which reads marks alone, leaves it alone; the other lines are holes, and
// their start bits are cleared (IM4). A block with no live line goes back to the free pool, one with a hole becomes
// recyclable (handed once to the old allocator), the rest are full (IM6). Freed blocks stay committed for two cycles
// and are then decommitted (OS12). Large cells left unmarked are freed by their mark bit and their pages go back to
// the page-run allocator (OS8, AL6).
//
// OCT: dead cell start bits inside live lines are also cleared (one mark-bit test per start bit) so heap
// walks, dirty-block scans, and remembered-set gathering never read a dead cell whose referents may be
// freed. Mixed blocks and pinned-only blocks are swept by their dedicated collectors; large-cell
// finalizers are invoked by the runtime.

/// Blocks one allocation slow path sweeps while sweeping (IM6's on-demand sweep; a target).
export const SweepBlocksPerSlowPath: int = 8

/// The cycles a freed block stays committed in the free pool before it is decommitted (OS12, IM6; a target).
export const IdleCyclesBeforeDecommit: u32 = 2

/// Collects the blocks still awaiting reclaim after the final pause. IM6 keeps newly placed cells out of these
/// blocks. During marking an unmarked start can still be live, so the set is empty until marking has finished.
export OldCycle.UnsweptBlocks(&self, a: &Arena): OutOfMemory!Map[u32, bool] from a {
    var blocks := Map[u32, bool].New(a)
    phase := self.Phase()
    if phase == PhaseEvacuating || phase == PhaseSweeping {
        for b in self.pending.Items() {
            try blocks.Set(b, true)
        }
        for b in self.ev.cands.Items() {
            try blocks.Set(b, true)
        }
    }
    return blocks
}

/// True for an unmarked start in a block whose next sweep or evacuation can retire it.
export IsUnsweptDead(bt: &trusted.BlockTable, blocks: ?&Map[u32, bool], idx: u32): bool {
    if pending := blocks {
        b := idx >> 12
        return pending.Has(&b) && !bt.HasMarkBit(idx)
    }
    return false
}

/// A block the sweeper freed and the marking count when it did (OS12).
struct IdleBlock {
    block: u32
    freed_at: u32
}

/// What a block's sweep makes of it (IM6).
export enum BlockSweep {
    /// No live line: back to the free pool.
    Free
    /// At least one hole of at least one line: recyclable.
    Recyclable
    /// Every line live.
    Full
}

/// One block's line accounting (IM5, IM6): the live lines, the lines live only as the line after a marked run
/// (stamped by the sweep), and the holes, as 128-bit masks of two words (bit `i % 64` of word `i / 64` is line `i`).
export struct LineSweep {
    export live: u32
    export spill: [2]u64
    export holes: [2]u64
}

/// IM6's rule over a block's line marks: a line is live when its mark is `epoch`, or when it follows a run of such
/// lines (IM5), else it is a hole. Lines past the block's 128 are ignored. Pure, so the `sweeper` fuzz target checks
/// it against a model built from the mark bitmap.
export SweepLineMap(marks: []u8, epoch: u8): LineSweep {
    var out := LineSweep(live: 0, spill: [0, 0], holes: [0, 0])
    n := math.Min(marks.Len(), Cast[int](LinesPerBlock))
    var after_run := false
    for i in 0..n {
        bit := u64(1) << Cast[u64](i & 63)
        w := i >> 6
        if marks[i] == epoch {
            out.live = out.live +% 1
            after_run = true
        } else if after_run {
            out.spill[w] = out.spill[w] | bit
            out.live = out.live +% 1
            after_run = false
        } else {
            out.holes[w] = out.holes[w] | bit
        }
    }
    return out
}

/// The holes' count (IM3's free lines).
export LineSweep.FreeLines(&self): u32 {
    return Trunc[u32](Cast[u64](math.OnesCount64(self.holes[0]) + math.OnesCount64(self.holes[1])))
}

/// IM6's classification.
export LineSweep.Class(&self): BlockSweep {
    if self.live == 0 {
        return BlockSweep.Free
    }
    return if self.FreeLines() != 0 { BlockSweep.Recyclable } else { BlockSweep.Full }
}

/// Queues every old-private block of the agent for sweeping, after the final pause (IM6): large blocks are swept by
/// their cells (OS8), pinned-only blocks and mixed blocks not yet (above). A queue that cannot grow leaves a block
/// unswept for this cycle, which costs its holes, never a live cell: an unswept block is never handed to the
/// allocator.
OldCycle.QueueSweep(mut self, bt: &trusted.BlockTable) {
    self.pending.Clear()
    self.sweep_live = 0
    blocks := bt.CommittedLen()
    var b: u32 = 0
    for b < blocks {
        b = bt.NextOwnBlock(b, blocks)
        if b >= blocks {
            break
        }
        sf := bt.LoadStateFlags(b)
        // An evacuation candidate is freed by its slice, or queued when a slice drops it (evac.mk).
        skip := trusted.BlockFlagLarge | trusted.BlockFlagPinnedOnly | trusted.BlockFlagEvacCandidate
        if (sf.state == trusted.BlockStateOldPrivate || sf.state == trusted.BlockStateMixed) && (sf.flags & skip) == 0 && bt.GetDesc(b).owner == self.owner {
            self.pending.Push(b) else {
                return
            }
        }
        b = b +% 1
    }
}

/// Sweeps up to `n` queued blocks (IM6, on demand); the cycle ends when none is left.
SweepSome(p: mut NurseryParts, n: int) {
    var left := n
    for left > 0 {
        b := p.cycle.pending.Pop() else {
            break
        }
        SweepBlock(mut *p, b)
        left -= 1
    }
    p.bctx.DropReclaimedCards(&*p.bt)
    if p.cycle.pending.Len() == 0 {
        EndSweep(mut *p)
    }
}

/// Sweeps every queued block and ends the cycle (the start pause's first step when a sweep is still running, IM6).
export FinishSweep(p: mut NurseryParts) {
    if p.cycle.phases.Current() != PhaseSweeping {
        return
    }
    for p.cycle.pending.Len() > 0 {
        b := p.cycle.pending.Pop() else {
            break
        }
        SweepBlock(mut *p, b)
    }
    p.bctx.DropReclaimedCards(&*p.bt)
    EndSweep(mut *p)
}

/// The sweep's end: OS1's live bytes recorded, the free pool's blocks idle for two cycles decommitted (OS12), the
/// cycle idle.
EndSweep(p: mut NurseryParts) {
    p.cycle.c_live_after = p.cycle.sweep_live
    p.cycle.DecommitIdle(p.c, p.tbl, &*p.bt)
    p.chunks.SetLargeBytes(p.large.LivePageBytes())
    var s := sync.EngineSync.New()
    p.cycle.phases.Set(mut s, PhaseIdle)
}

/// IM6 for block `b`: its line marks read once, the spill lines stamped, the holes' start bits cleared and the dead
/// cells' start bits in live lines (OCTAVIAN above), then the block freed, recyclable or full.
SweepBlock(p: mut NurseryParts, b: u32) {
    epoch := p.cycle.c_epoch
    sf := p.bt.LoadStateFlags(b)
    var marks: [128]u8 = [0; 128]
    for i in 0..Cast[int](LinesPerBlock) {
        marks[i] = p.bt.GetLineMark(b, Cast[u32](i))
        if sf.state == trusted.BlockStateMixed && p.cycle.pub_starts.HasLine(b, Cast[u32](i)) {
            marks[i] = epoch
            _ = p.bt.SetLineMark(b, Cast[u32](i), epoch)
        }
    }
    ls := SweepLineMap(&marks, epoch)
    cls := ls.Class()
    if cls == BlockSweep.Free && sf.state != trusted.BlockStateMixed {
        if p.chunks.ReleaseBlock(p.c, p.tbl, mut *p.bt, b, false, none) {
            p.old.ForgetBlock(b)
            if p.cycle.walk_ids.IsAttached() {
                p.cycle.walk_ids.RemoveBlock(b)
            }
            p.cycle.c_stats.freed_blocks = p.cycle.c_stats.freed_blocks +% 1
            // A full idle list only skips this block's decommit (OS12 is a footprint target, never a safety rule).
            p.cycle.idle.Push(IdleBlock(block: b, freed_at: p.cycle.c_markings)) else {}
        }
        return
    }
    p.cycle.sweep_live = p.cycle.sweep_live +% u64(p.bt.GetDesc(b).live_bytes)
    // Prune dead starts and HW2 walk IDs before bulk-clearing hole line start bits.
    ClearDeadStarts(&*p.bt, &p.cycle.pub_starts, mut p.cycle.walk_ids, b)
    for i in 0..Cast[int](LinesPerBlock) {
        bit := u64(1) << Cast[u64](i & 63)
        w := i >> 6
        if (ls.spill[w] & bit) != 0 {
            _ = p.bt.SetLineMark(b, Cast[u32](i), epoch)
        } else if (ls.holes[w] & bit) != 0 {
            _ = p.bt.ClearLineStartBits(b, Cast[u32](i))
        }
    }
    _ = p.bt.SetFreeLines(b, Trunc[u16](ls.FreeLines()))
    _ = p.bt.SetSweepEpoch(b, epoch)
    if cls == BlockSweep.Recyclable || (cls == BlockSweep.Free && sf.state == trusted.BlockStateMixed) {
        // A recycled overflow block becomes an ordinary block: its holes take cells of any size (AL4 keeps the flag
        // only for the block the allocator fills with medium cells). An emptied mixed block is also recycled to its owner (H8).
        _ = p.bt.FetchAndFlags(b, 0xFF ^ trusted.BlockFlagOverflow)
        if p.old.AddRecycledBlock(&*p.bt, b) {
            p.cycle.c_stats.recycled_blocks = p.cycle.c_stats.recycled_blocks +% 1
        }
    }
}

/// Clears the start bit of every unmarked private cell left in block `b`'s live lines, preserving public-start bits
/// in `BlockStateMixed` blocks and pruning dead entries from `walk_ids`.
ClearDeadStarts(bt: &trusted.BlockTable, pub_starts: &PublicStarts, walk_ids: mut WalkIdTable, b: u32) {
    attached := walk_ids.IsAttached()
    base := b *% trusted.GranulesPerBlock
    var w: u32 = 0
    for w < trusted.BitmapWordsPerBlock {
        var starts := bt.StartBitsWord(b, w)
        for starts != 0 {
            idx := base +% (w << 6) +% Trunc[u32](math.TrailingZeros64(starts))
            starts = starts & (starts -% 1)
            if !bt.HasMarkBit(idx) && !pub_starts.Has(idx) {
                _ = bt.ClearStartBit(idx)
                if attached {
                    walk_ids.Remove(idx)
                }
            }
        }
        w = w +% 1
    }
}

/// OS12: every block freed at least `IdleCyclesBeforeDecommit` markings ago and still free is decommitted (its next
/// acquisition commits it again); a block taken from the pool meanwhile leaves the list.
OldCycle.DecommitIdle(mut self, c: &cage.Cage, tbl: &vm.ReservationTable, bt: &trusted.BlockTable) {
    items := self.idle.ItemsMut()
    var kept := 0
    var decommitted: u32 = 0
    for j in 0..items.Len() {
        e := items[j]
        if self.c_markings -% e.freed_at < IdleCyclesBeforeDecommit {
            items[kept] = e
            kept += 1
            continue
        }
        if bt.LoadState(e.block) == trusted.BlockStateFree {
            c.DecommitObjectRange(tbl, u64(e.block) *% cage.BlockSize, cage.BlockSize) else {
                // A failed decommit keeps the block committed; it is no less free.
                continue
            }
            decommitted = decommitted +% 1
        }
    }
    self.idle.Truncate(kept)
    self.c_stats.decommitted_blocks = self.c_stats.decommitted_blocks +% decommitted
}

/// The free pool's blocks that the sweeper freed and that are still committed (OS12's committed size).
export OldCycle.IdleCommittedBlocks(&self): int {
    return self.idle.Len()
}

/// The idle list's blocks (OS12) that are still free and committed, each counted once: a block freed, taken from the
/// pool and freed again inside the decommit window is listed twice.
export OldCycle.IdleFreeBlocks(&self, a: &Arena, bt: &trusted.BlockTable): OutOfMemory!u32 {
    var seen := Map[u32, bool].New(a)
    var n: u32 = 0
    for e in self.idle.Items() {
        if bt.LoadState(e.block) != trusted.BlockStateFree || seen.Has(&e.block) {
            continue
        }
        try seen.Set(e.block, true)
        n = n +% 1
    }
    return n
}

/// decommits now, without OS12's age, every idle-list block that is still free, each once, and empties
/// the list; a block whose decommit failed stays listed (still committed, no less free). Returns the blocks
/// decommitted. Each one is committed again when the pool hands it out (`ChunkPool.AcquireBlock` commits every block it hands out).
export OldCycle.DecommitIdleNow(mut self, a: &Arena, c: &cage.Cage, tbl: &vm.ReservationTable, bt: &trusted.BlockTable): OutOfMemory!u32 {
    var seen := Map[u32, bool].New(a)
    items := self.idle.ItemsMut()
    var kept := 0
    var decommitted: u32 = 0
    for j in 0..items.Len() {
        e := items[j]
        if bt.LoadState(e.block) != trusted.BlockStateFree || seen.Has(&e.block) {
            continue
        }
        try seen.Set(e.block, true)
        c.DecommitObjectRange(tbl, u64(e.block) *% cage.BlockSize, cage.BlockSize) else {
            items[kept] = e
            kept += 1
            continue
        }
        decommitted = decommitted +% 1
    }
    self.idle.Truncate(kept)
    self.c_stats.decommitted_blocks = self.c_stats.decommitted_blocks +% decommitted
    return decommitted
}

/// Drops `b`, freed by the sweeper, from the allocator's block list.
OldAllocator.ForgetBlock(mut self, b: u32) {
    items := self.all_blocks.ItemsMut()
    n := items.Len()
    for j in 0..n {
        if items[j] == b {
            items[j] = items[n - 1]
            self.all_blocks.Truncate(n - 1)
            return
        }
    }
}

/// OS8: frees every private large cell of this allocator that the last marking left unmarked, its pages back to the
/// page-run allocator (AL6). Run by the final pause, before any large cell is placed unmarked. Returns the cells freed.
struct LargeSweepStep {
    stop: bool
    freed: bool
    cage_idx: u32
}

/// OS8: frees every private large cell of this allocator that the last marking left unmarked, its pages back to the
/// page-run allocator (AL6). Run by the final pause, before any large cell is placed unmarked. Returns the cells freed.
LargeAllocator.SweepUnmarked(mut self, c: &cage.Cage, tbl: &vm.ReservationTable, bt: mut trusted.BlockTable): u32 {
    var freed: u32 = 0
    var j := 0
    for {
        step := self.SweepUnmarkedStep(c, tbl, mut *bt, mut j)
        if step.stop {
            break
        }
        if step.freed {
            freed = freed +% 1
        }
    }
    return freed
}

/// `SweepUnmarked` that also prunes freed large cells from `walk_ids` when a walk session is attached.
LargeAllocator.SweepUnmarkedWithIds(mut self, c: &cage.Cage, tbl: &vm.ReservationTable, bt: mut trusted.BlockTable, walk_ids: mut WalkIdTable): u32 {
    if !walk_ids.IsAttached() {
        return self.SweepUnmarked(c, tbl, mut *bt)
    }
    var freed: u32 = 0
    var j := 0
    for {
        step := self.SweepUnmarkedStep(c, tbl, mut *bt, mut j)
        if step.stop {
            break
        }
        if step.freed {
            walk_ids.Remove(step.cage_idx)
            freed = freed +% 1
        }
    }
    return freed
}

LargeAllocator.SweepUnmarkedStep(mut self, c: &cage.Cage, tbl: &vm.ReservationTable, bt: mut trusted.BlockTable, j: mut int): LargeSweepStep {
    for *j < self.active.Len() {
        rec := self.active.Items()[*j]
        if rec.is_public || bt.HasMarkBit(rec.cage_idx) {
            *j += 1
            continue
        }
        // The live list's order is not used: the last record takes the freed one's place.
        last := self.active.Pop() else {
            return LargeSweepStep(stop: true, freed: false, cage_idx: 0)
        }
        if *j < self.active.Len() {
            self.active.ItemsMut()[*j] = last
        }
        if self.FreeRecord(c, tbl, mut *bt, rec, none) {
            return LargeSweepStep(stop: false, freed: true, cage_idx: rec.cage_idx)
        }
        return LargeSweepStep(stop: false, freed: false, cage_idx: 0)
    }
    return LargeSweepStep(stop: true, freed: false, cage_idx: 0)
}
