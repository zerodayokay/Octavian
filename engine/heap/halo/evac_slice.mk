// Why: evacuating old-space blocks incrementally requires bounded pauses that empty the nursery, copy marked cells black, rewrite references, and free source blocks safely.
// What: internal slice execution helpers (TakeBatch, DropBlock, CopyBatch, CopyBlock, MoveCell, UndoMoves, FreeBatch).
// How: each slice first runs a promote-all nursery collection so the nursery and remembered set are empty, copies marked cells from budgeted candidates with rollback on old-space exhaustion, rewrites all references, migrates carded-store keys, and returns freed blocks.

import barrier
import cage
import cx
import std.math
import trusted

// Evacuation slices: pauses of the owning agent taken at an allocation slow path or frame-loop safepoint
// while the cycle evacuates. In order:
// evacuates. In order:
//
// 1. A nursery collection that promotes every survivor (NU6's start-pause form), so the nursery and the remembered
//    set are empty while cells move. It drains the SATB buffers first (BR3).
// 2. The slice's blocks: candidates taken while their live bytes fit the budget (at least one); a block that lost its
//    flag since (a full slot list, BR3) is dropped to the sweep queue.
// 3. Each block's marked cells copied to old space by the old allocator, black (OS7: mark bit and line marks of this
//    cycle's epoch), and forwarded (O6). A block holding a pinned cell is dropped (OS9); a block whose copy fails
//    (old space full) is put back as it was, its copies left as floating garbage, and dropped.
// 4. References rewritten (rewrite.mk): the copies' own fields, every root (RT1's full scope, the VM stack in place,
//    CT3.5), the source's rewrite hook (RT1), and the holders: by slot records in a budgeted cycle, by a walk of the
//    agent's old cells for `evacuate-all` and OS11. A moved carded store's card key follows it (BR6).
// 5. The blocks freed to the chunk pool, committed, and listed for OS12's decommit.
//
// OCT: each slice empties the nursery and remembered set via step 1 instead of scanning them as roots,
// because the barrier exports no rewrite of remembered-set entries. The price is promoting nursery survivors
// early, at most once per slice.

/// A slice with no budget: OS11 and `evacuate-all` evacuate every candidate in one pause.
const NoBudget: u64 = 0xFFFF_FFFF_FFFF_FFFF

/// OS10: one evacuation slice of at most `budget` live bytes (at least one block). Returns true when the cycle's
/// evacuation is over (no candidate left, sweeping started), false while candidates remain or when the slice could
/// not run (a no-collect window, CT6.3, or a nursery the collection could not empty), which the next slow path or
/// safepoint retries.
Nursery.EvacuateSlice[S: RootSource](mut self, a: &Arena, p: mut NurseryParts, r: mut NurseryRoots[S], budget: u64): bool {
    if p.cycle.phases.Current() != PhaseEvacuating {
        return true
    }
    p.chunks.BeginGcReserve()
    defer p.chunks.EndGcReserve()
    // 1. The nursery and the remembered set emptied.
    _ = self.CollectWith(a, mut *p, mut *r, true) else {
        return false
    }
    if self.BlockCount() != 0 || p.bctx.RememberedLen() != 0 || (p.agent_cx.flags & cx.FlagIntegrity) != 0 {
        return false
    }
    p.cycle.ev.ev_stats.slices = p.cycle.ev.ev_stats.slices +% 1
    moved_before := p.cycle.ev.ev_stats.moved_bytes
    // 2. and 3. The blocks taken and their cells copied.
    TakeBatch(mut *p, budget)
    CopyBatch(mut *p)
    if p.cycle.ev.batch.Len() != 0 {
        // 4. Every reference to a moved cell rewritten.
        if !MarkFrom(mut *p) {
            // An arena that cannot hold the bitmap's few words: nothing was rewritten, so the moves are put back and
            // the blocks dropped to the sweep.
            UndoMoves(mut *p, 0, moved_before)
            DropBatch(mut *p)
        } else if RewriteAll(mut *p, mut *r) && !Flagged(&*p.agent_cx) {
            // 5. The evacuated blocks freed.
            FreeBatch(mut *p)
        } else {
            // A root walk that did not finish may have left old indexes: the blocks stay allocated, as the nursery
            // collector keeps from-space then, and the integrity flag ends the agent at its next safepoint (G1).
            p.cycle.ev.batch.Clear()
        }
        if st := p.state {
            // The string cursor cache names strings by index.
            st.ClearCursorCache()
        }
    }
    // The cells moved are live in blocks the sweep does not visit: OS1 counts them here.
    p.cycle.sweep_live = p.cycle.sweep_live +% (p.cycle.ev.ev_stats.moved_bytes -% moved_before)
    if p.cycle.ev.cands.Len() == 0 {
        EndEvacuation(mut *p)
        return true
    }
    return false
}

/// Every candidate evacuated in unbudgeted slices (OS11, `evacuate-all`, a whole cycle's driver). A slice that cannot
/// run twice in a row ends the evacuation, its candidates swept instead, so the cycle always ends.
Nursery.FinishEvacuation[S: RootSource](mut self, a: &Arena, p: mut NurseryParts, r: mut NurseryRoots[S]) {
    var stalls := 0
    for p.cycle.phases.Current() == PhaseEvacuating {
        before := p.cycle.ev.ev_stats.slices
        if self.EvacuateSlice(a, mut *p, mut *r, NoBudget) {
            return
        }
        if p.cycle.ev.ev_stats.slices == before {
            stalls += 1
            if stalls >= 2 {
                EndEvacuation(mut *p)
                return
            }
        }
    }
}

/// Step 2: the slice's blocks, taken from the end of the candidate list while their live bytes fit `budget`.
TakeBatch(p: mut NurseryParts, budget: u64) {
    p.cycle.ev.batch.Clear()
    var taken: u64 = 0
    for p.cycle.ev.cands.Len() > 0 {
        b := p.cycle.ev.cands.Items()[p.cycle.ev.cands.Len() - 1]
        if (p.bt.LoadStateFlags(b).flags & trusted.BlockFlagEvacCandidate) == 0 {
            _ = p.cycle.ev.cands.Pop()
            DropBlock(mut *p, b)
            continue
        }
        desc := p.bt.GetDesc(b)
        if desc.pinned_count != 0 {
            _ = p.cycle.ev.cands.Pop()
            p.cycle.CountPrototypePinned()
            DropBlock(mut *p, b)
            continue
        }
        live := u64(desc.live_bytes)
        if p.cycle.ev.batch.Len() != 0 && live > budget -% taken {
            return
        }
        _ = p.cycle.ev.cands.Pop()
        p.cycle.ev.batch.Push(b) else {
            DropBlock(mut *p, b)
            return
        }
        taken = taken +% live
    }
}

/// A candidate given up: its flag cleared and the block queued for this cycle's sweep.
DropBlock(p: mut NurseryParts, b: u32) {
    _ = p.bt.FetchAndFlags(b, 0xFF ^ trusted.BlockFlagEvacCandidate)
    p.cycle.pending.Push(b) else {}
    p.cycle.ev.ev_stats.dropped = p.cycle.ev.ev_stats.dropped +% 1
}

/// Step 3 over the batch: each block copied whole or dropped; the batch keeps the copied ones.
CopyBatch(p: mut NurseryParts) {
    p.cycle.ev.moves.Clear()
    var kept := 0
    n := p.cycle.ev.batch.Len()
    for j in 0..n {
        b := p.cycle.ev.batch.Items()[j]
        if CopyBlock(mut *p, b) {
            p.cycle.ev.batch.ItemsMut()[kept] = b
            kept += 1
        } else {
            DropBlock(mut *p, b)
        }
    }
    p.cycle.ev.batch.Truncate(kept)
}

/// The marked cells of block `b` (start and mark bits, one start-bitmap word at a time) into `cells`; false when the
/// list cannot grow.
GatherMarked(bt: &trusted.BlockTable, b: u32, cells: mut List[u32]): bool {
    cells.Clear()
    base := b *% trusted.GranulesPerBlock
    var w: u32 = 0
    for w < trusted.BitmapWordsPerBlock {
        var starts := bt.StartBitsWord(b, w)
        for starts != 0 {
            idx := base +% (w << 6) +% Trunc[u32](math.TrailingZeros64(starts))
            starts = starts & (starts -% 1)
            if bt.HasMarkBit(idx) {
                cells.Push(idx) else {
                    return false
                }
            }
        }
        w = w +% 1
    }
    return true
}

/// Copies every marked cell of block `b` (step 3); false, with the block as it was, when one is pinned (OS9), cannot
/// be sized, or old space has no room.
CopyBlock(p: mut NurseryParts, b: u32): bool {
    if !GatherMarked(&*p.bt, b, mut p.cycle.scratch) {
        return false
    }
    for idx in p.cycle.scratch.Items() {
        if (p.bt.CellLoadGc(p.c, idx, cage.CellHeaderBytes) & cage.GcPinned) != 0 {
            return false
        }
    }
    first := p.cycle.ev.moves.Len()
    bytes_before := p.cycle.ev.ev_stats.moved_bytes
    n := p.cycle.scratch.Len()
    for j in 0..n {
        idx := p.cycle.scratch.Items()[j]
        if !MoveCell(mut *p, idx) {
            UndoMoves(mut *p, first, bytes_before)
            return false
        }
    }
    return true
}

/// Moves one marked cell (step 3): placed by the old allocator (AL4), word 0 and the body copied with the gc byte
/// (a remembered cell stays remembered, OS10), marked black (OS7), forwarded (O6), its card key moved (BR6).
MoveCell(p: mut NurseryParts, idx: u32): bool {
    hdr := p.bt.ReadCell(p.c, idx, cage.CellHeaderBytes) else {
        return false
    }
    plan := p.layouts.Plan(&hdr, idx, OldLimit(&*p.bt, idx)) else {
        return false
    }
    if plan.filler {
        return false
    }
    bytes := plan.bytes
    gc := hdr.U8(cage.OffGc) & (0xFF ^ cage.GcForwarded)
    // Reserve a move record before the allocator publishes the destination's start bit.
    move_at := p.cycle.ev.moves.Len()
    p.cycle.ev.moves.Push(0) else {
        return false
    }
    to := p.old.PlaceOld(p.c, p.tbl, p.pool, mut *p.bt, mut *p.chunks, &*p.agent_cx, bytes, trusted.InvalidShapeId, 0, none) else {
        _ = p.cycle.ev.moves.Pop()
        return false
    }
    if !CopyCellBytes(p.c, &*p.bt, idx, to, &hdr, bytes, gc) {
        _ = p.bt.ClearStartBit(to)
        _ = p.cycle.ev.moves.Pop()
        return false
    }
    p.cycle.ev.moves.ItemsMut()[move_at] = (u64(idx) << 32) | u64(to)
    _ = p.bt.MarkGranuleAtomic(to)
    if bytes <= MediumMaxBytes {
        _ = p.bt.MarkCellLines(to, bytes, p.cycle.c_epoch)
    }
    // O6: the new index into the shape-id field, then `forwarded`.
    _ = p.bt.CellStoreShapeId(p.c, idx, bytes, to)
    _ = p.bt.CellFetchOrGc(p.c, idx, bytes, cage.GcForwarded)
    if bytes > barrier.CardedStoreMin && p.bctx.HasCards(idx) {
        _ = p.bctx.RekeyCards(idx, to)
    }
    p.cycle.ev.ev_stats.moved = p.cycle.ev.ev_stats.moved +% 1
    p.cycle.ev.ev_stats.moved_bytes = p.cycle.ev.ev_stats.moved_bytes +% bytes
    return true
}

/// Puts back the moves from `first` on: each old cell takes its shape id back from its copy and loses `forwarded`, a
/// card key goes back, the moved bytes count goes back to `bytes_before`; the copies stay as floating garbage, marked,
/// until the next cycle.
UndoMoves(p: mut NurseryParts, first: int, bytes_before: u64) {
    p.cycle.ev.ev_stats.moved_bytes = bytes_before
    for p.cycle.ev.moves.Len() > first {
        m := p.cycle.ev.moves.Pop() else {
            return
        }
        from := Trunc[u32](m >> 32)
        to := Trunc[u32](m)
        shape := p.bt.CellLoadShapeId(p.c, to, cage.CellHeaderBytes)
        _ = p.bt.CellStoreShapeId(p.c, from, cage.CellHeaderBytes, shape)
        _ = p.bt.CellFetchAndGc(p.c, from, cage.CellHeaderBytes, 0xFF ^ cage.GcForwarded)
        if p.bctx.HasCards(to) {
            _ = p.bctx.RekeyCards(to, from)
        }
        p.cycle.ev.ev_stats.moved = p.cycle.ev.ev_stats.moved -% 1
    }
}

/// Copies cell `from` (`bytes`, header `r`) into `to`: word 0 at its field widths (O2) with gc byte `gc` and the
/// cell's 16-bit aux (e.g. `hash16`), then the body in one span copy.
CopyCellBytes(c: &cage.Cage, bt: &trusted.BlockTable, from: u32, to: u32, r: &trusted.CellReader, bytes: u64, gc: u8): bool {
    aux16 := bt.CellLoadAux16(c, from, cage.CellHeaderBytes)
    if !bt.CellInitWord0(c, to, bytes, r.U32(cage.OffShapeId), r.U8(cage.OffAux8), gc, aux16) {
        return false
    }
    if bytes == cage.CellHeaderBytes {
        return true
    }
    body := bt.CellBytes(c, from, bytes, cage.CellHeaderBytes, bytes -% cage.CellHeaderBytes) else {
        return false
    }
    return bt.CellWriteBytes(c, to, bytes, cage.CellHeaderBytes, body)
}

/// The batch as a bitmap by block number, which every rewrite tests with one load; false when the arena cannot hold it.
MarkFrom(p: mut NurseryParts): bool {
    words := (Cast[int](p.bt.CommittedLen()) + 63) >> 6
    p.cycle.ev.from.Clear()
    p.cycle.ev.from.Resize(words, 0) else {
        return false
    }
    bits := p.cycle.ev.from.ItemsMut()
    for b in p.cycle.ev.batch.Items() {
        bits[Cast[int](b >> 6)] = bits[Cast[int](b >> 6)] | (u64(1) << u64(b & 63))
    }
    return true
}

/// Every block of the batch given up to the sweep.
DropBatch(p: mut NurseryParts) {
    n := p.cycle.ev.batch.Len()
    for j in 0..n {
        b := p.cycle.ev.batch.Items()[j]
        DropBlock(mut *p, b)
    }
    p.cycle.ev.batch.Clear()
}

/// True when cage index `idx` lies in a block of the bitmap `bits`.
InBits(bits: []u64, idx: u32): bool {
    b := idx >> 12
    w := Cast[int](b >> 6)
    return w < bits.Len() && (bits[w] & (u64(1) << u64(b & 63))) != 0
}

/// Step 5: every evacuated block back to the chunk pool, committed, its candidate flag cleared, listed for OS12.
FreeBatch(p: mut NurseryParts) {
    n := p.cycle.ev.batch.Len()
    for j in 0..n {
        b := p.cycle.ev.batch.Items()[j]
        _ = p.bt.FetchAndFlags(b, 0xFF ^ trusted.BlockFlagEvacCandidate)
        if p.chunks.ReleaseBlock(p.c, p.tbl, mut *p.bt, b, false, none) {
            p.old.ForgetBlock(b)
            p.cycle.ev.ev_stats.evacuated = p.cycle.ev.ev_stats.evacuated +% 1
            p.cycle.c_stats.freed_blocks = p.cycle.c_stats.freed_blocks +% 1
            p.cycle.idle.Push(IdleBlock(block: b, freed_at: p.cycle.c_markings)) else {}
        }
    }
    p.bctx.DropReclaimedCards(&*p.bt)
    p.cycle.ev.batch.Clear()
}
