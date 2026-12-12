// Why: publishing private graphs into shared cluster space requires safe copying/promoting of nursery and old cells without breaking mixed-block ownership.
// What: PublicBlockStarts, PublicStarts, MovedPair, PublishCopyTarget, PublishEntry, PublishRefSlot, PublishOutcome, ClearMixedPublicCell, HandOffMixedBlocks, HandOffMixedBlocksWithGC, PublishStep3, and CommitPublishBits variants.
// How: tracks per-block GcPublic start bitmaps for BlockStateMixed blocks, copies nursery cells into a PublicBlockAllocator (replacing strings with thin strings where possible), promotes old cells in place via two-pass bit commit, and hands off mixed blocks on teardown.

import barrier
import cage
import oct_base.sync
import roots
import std.atomic
import std.math
import trusted
import word

// Shared publishing into public blocks, mixed-block tracking, and two-pass public-bit commitment.

/// Thin string layout id & field offsets (matching `copier.mk`).
const PubThinLayout: u32 = 135
const PubThinTargetOff: u64 = 20
const PubThinSizeOff: u64 = 24
const PubThinHiOff: u64 = 28
const PubThinFixedBytes: u64 = 32

/// Slice parent offset (`oct_object.string.OffRef`).
const PubSliceParentOff: u64 = 20

/// Per-block public-start bitmap and line-liveness summary for `BlockStateMixed` blocks.
/// Maintained in lock-free-read Arena tables on the owning agent's `OldCycle` and inspected by private sweeps (`IM5`)
/// and HV1 mixed-start verification (`H8`).
export struct PublicBlockStarts {
    export block_idx: u32
    export starts: [64]u64
    export lines: [2]u64
}

/// Set of public-start bitmaps across all `BlockStateMixed` blocks created by an agent.
export linear view struct PublicStarts {
    entries: List[PublicBlockStarts]
}

/// Creates an empty `PublicStarts` tracker backed by `a`.
export PublicStarts.New(a: &Arena): PublicStarts from a {
    return PublicStarts(
        entries: List[PublicBlockStarts].New(a),
    )
}

/// Releases arena-backed metadata owned by `PublicStarts`.
export PublicStarts.Done(self) {
    PublicStarts(entries) := self
    _ = entries.Done()
}

PublicStarts.FindSlot(&self, blk: u32): ?int {
    items := self.entries.Items()
    var i := 0
    for i < items.Len() {
        if items[i].block_idx == blk {
            return some(i)
        }
        i += 1
    }
    return none
}

PublicStarts.EnsureSlot(mut self, blk: u32): ?int {
    if slot := self.FindSlot(blk) {
        return some(slot)
    }
    slot := self.entries.Items().Len()
    self.entries.Push(PublicBlockStarts(block_idx: blk, starts: [0; 64], lines: [0; 2])) else {
        return none
    }
    return some(slot)
}

/// Pre-reserves an entry for block `blk` so Pass 2 (`CommitPublishBits`) updates bits without allocating.
export PublicStarts.EnsureBlock(mut self, blk: u32): bool {
    if slot := self.EnsureSlot(blk) {
        _ = slot
        return true
    }
    return false
}

/// Records cell `cell_idx` of `size_bytes` bytes as public inside a `BlockStateMixed` block (`H8`).
export PublicStarts.SetCell(mut self, cell_idx: u32, size_bytes: u64): bool {
    blk := cell_idx >> 12
    slot := self.EnsureSlot(blk) else {
        return false
    }
    gran := cell_idx & 4095
    w := Cast[int](gran >> 6)
    bit := u64(1) << u64(gran & 63)
    items := self.entries.ItemsMut()
    items[slot].starts[w] = items[slot].starts[w] | bit

    gran_len := if size_bytes < 8 { u32(1) } else { Trunc[u32]((size_bytes +% 7) >> 3) }
    first_line := gran >> 5
    last_gran := gran +% (gran_len -% 1)
    end_line := last_gran >> 5
    capped_end := if end_line >= LinesPerBlock { LinesPerBlock -% 1 } else { end_line }
    var l := first_line
    for l <= capped_end {
        lw := Cast[int](l >> 6)
        lb := u64(1) << u64(l & 63)
        items[slot].lines[lw] = items[slot].lines[lw] | lb
        l = l +% 1
    }
    return true
}

/// Clears a public cell from a mixed block (during a public collection/sweep) and recomputes the block's live
/// public line bitmap from remaining public-start cells.
export PublicStarts.ClearCell(mut self, c: &cage.Cage, bt: &trusted.BlockTable, layouts: Layouts, cell_idx: u32): bool {
    blk := cell_idx >> 12
    slot := self.FindSlot(blk) else {
        return false
    }
    gran := cell_idx & 4095
    w := Cast[int](gran >> 6)
    bit := u64(1) << u64(gran & 63)
    items := self.entries.ItemsMut()
    items[slot].starts[w] = items[slot].starts[w] & ~bit

    // Recompute line coverage for `blk` from all remaining public start bits.
    items[slot].lines = [0; 2]
    base := blk *% trusted.GranulesPerBlock
    limit := base +% trusted.GranulesPerBlock
    var wi := 0
    for wi < 64 {
        var mask := items[slot].starts[wi]
        for mask != 0 {
            tz := Trunc[u32](math.TrailingZeros64(mask))
            mask = mask & (mask -% 1)
            c_gran := (Trunc[u32](wi) << 6) +% tz
            c_idx := base +% c_gran
            var c_gran_len: u32 = 1
            if hdr := bt.ReadCell(c, c_idx, cage.CellHeaderBytes) {
                if plan := layouts.Plan(&hdr, c_idx, limit) {
                    c_gran_len = Trunc[u32](plan.bytes >> 3)
                    if c_gran_len == 0 {
                        c_gran_len = 1
                    }
                }
            }
            first_line := c_gran >> 5
            end_gran := c_gran +% (c_gran_len -% 1)
            end_line := end_gran >> 5
            capped_end := if end_line >= LinesPerBlock { LinesPerBlock -% 1 } else { end_line }
            var l := first_line
            for l <= capped_end {
                lw := Cast[int](l >> 6)
                lb := u64(1) << u64(l & 63)
                items[slot].lines[lw] = items[slot].lines[lw] | lb
                l = l +% 1
            }
        }
        wi += 1
    }
    return true
}

/// Removes public-start tracking for block `blk` (after `Mixed -> Public` teardown handoff).
export PublicStarts.ClearBlock(mut self, blk: u32) {
    slot := self.FindSlot(blk) else {
        return
    }
    items := self.entries.ItemsMut()
    items[slot].starts = [0; 64]
    items[slot].lines = [0; 2]
}

/// True when `cell_idx` has its public-start bit set in a mixed block.
export PublicStarts.Has(&self, cell_idx: u32): bool {
    blk := cell_idx >> 12
    slot := self.FindSlot(blk) else {
        return false
    }
    gran := cell_idx & 4095
    w := Cast[int](gran >> 6)
    bit := u64(1) << u64(gran & 63)
    return (self.entries.Items()[slot].starts[w] & bit) != 0
}

/// True when line `line` (`0..127`) of mixed block `blk` holds part of any live public cell.
export PublicStarts.HasLine(&self, blk: u32, line: u32): bool {
    if line >= LinesPerBlock {
        return false
    }
    slot := self.FindSlot(blk) else {
        return false
    }
    lw := Cast[int](line >> 6)
    lb := u64(1) << u64(line & 63)
    return (self.entries.Items()[slot].lines[lw] & lb) != 0
}

/// Returns word `w` (`0..63`) of the public-start bitmap for block `blk`.
export PublicStarts.StartWord(&self, blk: u32, w: u32): u64 {
    if w >= 64 {
        return 0
    }
    slot := self.FindSlot(blk) else {
        return 0
    }
    return self.entries.Items()[slot].starts[Cast[int](w)]
}

/// True when mixed block `blk` has zero remaining public-start bits.
export PublicStarts.IsBlockEmpty(&self, blk: u32): bool {
    slot := self.FindSlot(blk) else {
        return true
    }
    e := &self.entries.Items()[slot]
    for i in 0..64 {
        if e.starts[i] != 0 {
            return false
        }
    }
    return true
}

/// Clears a dead public cell in a `BlockStateMixed` block during a public sweep (`H8`): clears its start bit, clears
/// its public-start bit, recomputes mixed line coverage, and decrements `pinned_count` if the cell was pinned.
export ClearMixedPublicCell(
    c: &cage.Cage,
    bt: mut trusted.BlockTable,
    pub_starts: mut PublicStarts,
    layouts: Layouts,
    cell_idx: u32,
): bool {
    blk := cell_idx >> 12
    if bt.LoadState(blk) != trusted.BlockStateMixed {
        return false
    }
    gc := bt.CellLoadGc(c, cell_idx, cage.CellHeaderBytes)
    if (gc & cage.GcPinned) != 0 {
        _ = bt.DecPinned(blk)
    }
    _ = bt.ClearStartBit(cell_idx)
    return pub_starts.ClearCell(c, &*bt, layouts, cell_idx)
}

/// H6 / H8: hands off every `BlockStateMixed` block owned by departing agent `owner` to cluster ownership
/// (`BlockStateMixed -> BlockStatePublic`, `owner = 0`). Dead private start bits (and stale `GcPinned` counts)
/// are cleared so only live public cells (`pub_starts`) remain walkable, role flags incompatible with
/// `BlockStatePublic` are cleared, and each handed block is registered closed in `pub_pool` when given.
export HandOffMixedBlocks(
    c: &cage.Cage,
    bt: mut trusted.BlockTable,
    old: &OldAllocator,
    pub_starts: mut PublicStarts,
    pub_pool: ?&PublicBlockPool,
    owner: u32,
): u32 {
    _ = old
    var handed: u32 = 0
    committed := bt.CommittedLen()
    var blk: u32 = 0
    for blk < committed {
        blk = bt.NextPlacedBlock(blk, committed)
        if blk >= committed {
            break
        }
        sf := bt.LoadStateFlags(blk)
        if sf.state != trusted.BlockStateMixed || bt.GetDesc(blk).owner != owner {
            blk = blk +% 1
            continue
        }
        base := blk *% trusted.GranulesPerBlock
        var w: u32 = 0
        for w < trusted.BitmapWordsPerBlock {
            var starts := bt.StartBitsWord(blk, w)
            for starts != 0 {
                idx := base +% (w << 6) +% Trunc[u32](math.TrailingZeros64(starts))
                starts = starts & (starts -% 1)
                if !pub_starts.Has(idx) {
                    if (bt.CellLoadGc(c, idx, cage.CellHeaderBytes) & cage.GcPinned) != 0 {
                        _ = bt.CellFetchAndGc(c, idx, cage.CellHeaderBytes, 0xFF ^ cage.GcPinned)
                        _ = bt.DecPinned(blk)
                    }
                    _ = bt.ClearStartBit(idx)
                }
            }
            w = w +% 1
        }
        _ = bt.ClearMarkBitmap(blk)
        _ = bt.StoreLiveBytes(blk, 0)
        // Clear old-private role/dirty/rescan flags (`Overflow`/`PinnedOnly`) illegal on `BlockStatePublic` (HV1),
        // keeping `BlockFlagLarge` only if present.
        pub_flags := sf.flags & trusted.BlockFlagLarge
        _ = bt.FetchAndFlags(blk, pub_flags)
        _ = AssertHv4BlockTransition(mut *bt, blk, trusted.BlockStatePublic, 0, pub_flags, none)
        pub_starts.ClearBlock(blk)
        if p := pub_pool {
            _ = p.RegisterClosedBlock(blk)
        }
        handed = handed +% 1
        blk = blk +% 1
    }
    return handed
}

/// Active-cluster agent teardown: hands off `BlockStateMixed` blocks
/// to `BlockStatePublic` while coordinating with any in-flight `PublicGC` cycle so marks in `pgc.mixed` are
/// transferred to `bt` (or unmarked public cells are swept immediately during `PubPhaseSweeping`) without
/// racing concurrent `MarkPublicRef`.
export HandOffMixedBlocksWithGC(
    c: &cage.Cage,
    bt: mut trusted.BlockTable,
    old: &OldAllocator,
    pub_starts: mut PublicStarts,
    pub_pool: ?&PublicBlockPool,
    pub_gc: ?&PublicGC,
    layouts: Layouts,
    owner: u32,
): u32 {
    _ = old
    var ph: u32 = PubPhaseIdle
    var cycle: u32 = 0
    var sweep_ep: u8 = 0
    if pgc := pub_gc {
        var s := sync.EngineSync.New()
        ph = pgc.proto.Phase(mut s)
        cycle = pgc.proto.Cycle(mut s)
        sweep_ep = pgc.proto.SweepEpoch()
    }
    var handed: u32 = 0
    committed := bt.CommittedLen()
    var blk: u32 = 0
    for blk < committed {
        blk = bt.NextPlacedBlock(blk, committed)
        if blk >= committed {
            break
        }
        sf := bt.LoadStateFlags(blk)
        if sf.state != trusted.BlockStateMixed || bt.GetDesc(blk).owner != owner {
            blk = blk +% 1
            continue
        }
        base := blk *% trusted.GranulesPerBlock
        var w: u32 = 0
        for w < trusted.BitmapWordsPerBlock {
            var starts := bt.StartBitsWord(blk, w)
            for starts != 0 {
                idx := base +% (w << 6) +% Trunc[u32](math.TrailingZeros64(starts))
                starts = starts & (starts -% 1)
                if !pub_starts.Has(idx) {
                    if (bt.CellLoadGc(c, idx, cage.CellHeaderBytes) & cage.GcPinned) != 0 {
                        _ = bt.CellFetchAndGc(c, idx, cage.CellHeaderBytes, 0xFF ^ cage.GcPinned)
                        _ = bt.DecPinned(blk)
                    }
                    _ = bt.ClearStartBit(idx)
                }
            }
            w = w +% 1
        }
        _ = bt.ClearMarkBitmap(blk)
        _ = bt.StoreLiveBytes(blk, 0)
        // Clear old-private role/dirty/rescan flags (`Overflow`/`PinnedOnly`) illegal on `BlockStatePublic` (HV1),
        // keeping `BlockFlagLarge` only if present.
        pub_flags := sf.flags & trusted.BlockFlagLarge
        _ = bt.FetchAndFlags(blk, pub_flags)
        _ = AssertHv4BlockTransition(mut *bt, blk, trusted.BlockStatePublic, 0, pub_flags, none)
        if pgc := pub_gc {
            if cycle != 0 && ph != PubPhaseIdle {
                var pw: u32 = 0
                for pw < trusted.BitmapWordsPerBlock {
                    var pbits := pub_starts.StartWord(blk, pw)
                    for pbits != 0 {
                        idx := base +% (pw << 6) +% Trunc[u32](math.TrailingZeros64(pbits))
                        pbits = pbits & (pbits -% 1)
                        if pgc.mixed.IsMarked(idx, cycle) {
                            m := bt.MarkGranuleAtomic(idx)
                            if hdr := bt.ReadCell(c, idx, cage.CellHeaderBytes) {
                                if plan := OldPlan(layouts, &*bt, &hdr, idx) {
                                    if plan.bytes <= MediumMaxBytes {
                                        _ = bt.MarkCellLines(idx, plan.bytes, sweep_ep)
                                    }
                                    if m.ok && m.newly_marked {
                                        _ = bt.AddLiveBytes(blk, Trunc[u32](math.Min(plan.bytes, u64(0xFFFF_FFFF))))
                                    }
                                }
                            }
                        } else if ph == PubPhaseSweeping {
                            if (bt.CellLoadGc(c, idx, cage.CellHeaderBytes) & cage.GcPinned) != 0 {
                                _ = bt.DecPinned(blk)
                            }
                            _ = bt.CellFetchAndGc(c, idx, cage.CellHeaderBytes, 0xFF ^ (cage.GcPublic | cage.GcPinned))
                            _ = bt.ClearStartBit(idx)
                        }
                    }
                    pw = pw +% 1
                }
                _ = bt.SetSweepEpoch(blk, sweep_ep)
                pgc.mixed.ClearBlock(blk)
            }
        }
        pub_starts.ClearBlock(blk)
        if p := pub_pool {
            _ = p.RegisterClosedBlock(blk)
        }
        handed = handed +% 1
        blk = blk +% 1
    }
    return handed
}

/// Pair recording a nursery cell relocated into a PC2 public block during Step 3 (`CollectWithPublish`).
export struct MovedPair {
    export from: u32
    export to: u32
}

/// Optional target supplied to `Nursery.CollectWithPublish` so Step 3 evacuates listed nursery cells straight into
/// the agent's PC2 public allocation buffer (`PublicBlockAllocator`) with `GcPublic | GcPinned`.
export view struct PublishCopyTarget {
    export active: bool
    export listed: &Map[u32, bool]
    export pub_alloc: mut PublicBlockAllocator
    export moved: mut List[MovedPair]
}

/// An entry in H7's publish list (Step 2 output, consumed by Step 3 and Step 4).
export struct PublishEntry {
    export idx: u32
    export size_bytes: u64
    export is_string: bool
    export is_slice: bool
    export slice_parent: u32
}

/// A graph reference slot recorded during Step 2 so Step 3's string shortcut and large relocation rewrite
/// moved references through the write barrier (`BR1`).
export struct PublishRefSlot {
    export holder: u32
    export holder_bytes: u64
    export offset: u64
    export is_ref32: bool
    export is_bigint: bool
    export target: u32
}

/// Metrics returned by `PublishStep3`.
export struct PublishOutcome {
    export collections: u32
    export copied_to_public: u32
    export thin_created: u32
}

/// Helper: writes `FormThin` over a nursery string cell whose bytes were copied into `copy`.
MakeNurseryThin(
    c: &cage.Cage,
    bt: mut trusted.BlockTable,
    from: u32,
    size_bytes: u64,
    copy: u32,
) {
    _ = bt.CellStoreRef32(c, from, PubThinFixedBytes, PubThinTargetOff, copy)
    _ = bt.CellStoreRef32(c, from, PubThinFixedBytes, PubThinSizeOff, Trunc[u32](size_bytes))
    _ = bt.CellStoreRef32(c, from, PubThinFixedBytes, PubThinHiOff, 0)
    _ = c.WriteObjectByte((u64(from) << 3) +% cage.OffAux8, 0)
    _ = bt.CellStoreShapeId(c, from, PubThinFixedBytes, PubThinLayout)
}

/// Copies private cell `from` (`size_bytes`) to a newly allocated public pinned cell.
CopyCellToPublicBuffer(
    p: mut NurseryParts,
    pub_alloc: mut PublicBlockAllocator,
    from: u32,
    size_bytes: u64,
): AllocError!u32 {
    hdr := p.bt.ReadCell(p.c, from, cage.CellHeaderBytes) else {
        fail OutOfMemory
    }
    shape_id := hdr.U32(cage.OffShapeId)
    aux8 := hdr.U8(cage.OffAux8)
    old_gc := hdr.U8(cage.OffGc)
    to := try pub_alloc.AllocPublic(p.c, p.tbl, p.pool, mut *p.bt, mut *p.chunks, &*p.agent_cx, size_bytes, shape_id, aux8, true, none)
    extra: u8 = if pub_alloc.Backstop() || (p.agent_cx.stress & barrier.StressBarrierSlow) != 0 { cage.GcBarrier } else { 0 }
    kept := old_gc & (0xFF ^ (cage.GcForwarded | cage.GcRemembered | cage.GcAged | cage.GcBarrier))
    new_gc := kept | cage.GcPublic | cage.GcPinned | extra
    if !CopyCellBytes(p.c, &*p.bt, from, to, &hdr, size_bytes, new_gc) {
        fail OutOfMemory
    }
    return to
}

RewritePublishRefSlot(
    p: mut NurseryParts,
    rs: PublishRefSlot,
    holder: u32,
    new_target: u32,
) {
    if rs.is_ref32 {
        _ = barrier.WriteBarrierRef32(p.c, mut *p.bt, mut *p.bctx, mut *p.agent_cx, holder, rs.holder_bytes, rs.offset, new_target)
    } else if rs.is_bigint {
        _ = barrier.WriteBarrierValue(p.c, mut *p.bt, mut *p.bctx, mut *p.agent_cx, holder, rs.holder_bytes, rs.offset, word.EncodeBigIntUnchecked(new_target))
    } else {
        _ = barrier.WriteBarrierValue(p.c, mut *p.bt, mut *p.bctx, mut *p.agent_cx, holder, rs.holder_bytes, rs.offset, word.EncodeStringUnchecked(new_target))
    }
}

/// Moves every listed cell that lives in the nursery into the agent's `PublicBlockAllocator`,
/// and relocates any private `GcLarge` cells into `BlockStatePublic | BlockFlagLarge` so no `BlockStateMixed` block
/// ever holds a large run.
/// - When zero entries live in the nursery, does 0 collections.
/// - **String shortcut:** when every listed nursery cell is a string, copies those strings into PC2 public blocks, turns
///   private originals into `FormThin` forwarding to their copies, rewrites recorded graph `ref_slots` through `BR1`,
///   updates slice parents and `entries`, and runs **0** nursery collections.
/// - Otherwise, runs one `Nursery.CollectWithPublish` evacuation collection placing listed nursery cells directly into
///   PC2 public blocks, forwarding all live references (stack, roots, remembered cells, published objects), and updates
///   `entries` to the new public addresses.
export PublishStep3[S: RootSource](
    a: &Arena,
    nursery: mut Nursery,
    p: mut NurseryParts,
    r: mut NurseryRoots[S],
    pub_alloc: mut PublicBlockAllocator,
    entries: mut List[PublishEntry],
    ref_slots: []PublishRefSlot,
): CannotCollect!PublishOutcome {
    items := entries.ItemsMut()
    var nursery_count: u32 = 0
    var all_nursery_strings := true
    for i in 0..items.Len() {
        e := items[i]
        if p.bt.LoadState(e.idx >> 12) == trusted.BlockStateNursery {
            nursery_count = nursery_count +% 1
            if !e.is_string {
                all_nursery_strings = false
            }
        }
    }
    var moves := Map[u32, u32].New(a)
    var collections: u32 = 0
    var copied: u32 = 0
    var thin_created: u32 = 0

    if nursery_count > 0 {
        if all_nursery_strings {
            // Pass A: copy non-slice flat strings in nursery first so slice copies can update parents immediately.
            for i in 0..items.Len() {
                e := items[i]
                if e.is_slice || p.bt.LoadState(e.idx >> 12) != trusted.BlockStateNursery {
                    continue
                }
                copy := CopyCellToPublicBuffer(mut *p, mut *pub_alloc, e.idx, e.size_bytes) else {
                    fail CannotCollect
                }
                moves.Set(e.idx, copy) else {
                    fail CannotCollect
                }
                MakeNurseryThin(p.c, mut *p.bt, e.idx, e.size_bytes, copy)
                items[i].idx = copy
            }
            // Pass B: copy nursery slices and rewrite their `OffRef` parent if their parent also moved.
            for i in 0..items.Len() {
                e := items[i]
                if !e.is_slice || p.bt.LoadState(e.idx >> 12) != trusted.BlockStateNursery {
                    continue
                }
                copy := CopyCellToPublicBuffer(mut *p, mut *pub_alloc, e.idx, e.size_bytes) else {
                    fail CannotCollect
                }
                if new_par := moves.Get(&e.slice_parent) {
                    np := *new_par
                    _ = p.bt.CellStoreRef32(p.c, copy, e.size_bytes, PubSliceParentOff, np)
                    items[i].slice_parent = np
                }
                moves.Set(e.idx, copy) else {
                    fail CannotCollect
                }
                MakeNurseryThin(p.c, mut *p.bt, e.idx, e.size_bytes, copy)
                items[i].idx = copy
            }
            // Rewrite recorded graph fields referencing moved nursery strings through BR1 write barriers.
            for rs in ref_slots {
                nt_ref := moves.Get(&rs.target) else {
                    continue
                }
                var holder := rs.holder
                if mh := moves.Get(&holder) {
                    holder = *mh
                }
                RewritePublishRefSlot(mut *p, rs, holder, *nt_ref)
            }
            if st := p.state {
                st.ClearCursorCache()
            }
            copied = nursery_count
            thin_created = nursery_count
        } else {
            // General path: run one nursery collection forwarding listed nursery cells into `pub_alloc`.
            var listed := Map[u32, bool].New(a)
            for i in 0..items.Len() {
                e := items[i]
                if p.bt.LoadState(e.idx >> 12) == trusted.BlockStateNursery {
                    listed.Set(e.idx, true) else {
                        fail CannotCollect
                    }
                }
            }
            var moved := List[MovedPair].New(a)
            defer {
                _ = moved.Done()
            }
            var pt := PublishCopyTarget(active: true, listed: &listed, pub_alloc: mut *pub_alloc, moved: mut moved)
            _ = try nursery.CollectWithPublish(a, mut *p, mut *r, false, none, mut pt)
            for m in moved.Items() {
                moves.Set(m.from, m.to) else {
                    fail CannotCollect
                }
            }
            for i in 0..items.Len() {
                if to := moves.Get(&items[i].idx) {
                    items[i].idx = *to
                }
                if items[i].is_slice {
                    if np := moves.Get(&items[i].slice_parent) {
                        items[i].slice_parent = *np
                    }
                }
                if p.bt.LoadState(items[i].idx >> 12) == trusted.BlockStateNursery {
                    fail CannotCollect
                }
            }
            collections = 1
            copied = Trunc[u32](moved.Items().Len())
        }
    }

    // Relocate any remaining private `GcLarge` cells into `BlockStatePublic | BlockFlagLarge` (never `BlockStateMixed`).
    var large_moves := Map[u32, u32].New(a)
    for i in 0..items.Len() {
        e := items[i]
        gc := p.bt.CellLoadGc(p.c, e.idx, e.size_bytes)
        if (gc & (cage.GcLarge | cage.GcPublic)) != cage.GcLarge {
            continue
        }
        copy := CopyCellToPublicBuffer(mut *p, mut *pub_alloc, e.idx, e.size_bytes) else {
            fail CannotCollect
        }
        large_moves.Set(e.idx, copy) else {
            fail CannotCollect
        }
        moves.Set(e.idx, copy) else {
            fail CannotCollect
        }
        items[i].idx = copy
        copied = copied +% 1
    }
    if large_moves.Len() > 0 {
        for i in 0..items.Len() {
            if items[i].is_slice {
                if np := large_moves.Get(&items[i].slice_parent) {
                    _ = barrier.WriteBarrierRef32(p.c, mut *p.bt, mut *p.bctx, mut *p.agent_cx, items[i].idx, items[i].size_bytes, PubSliceParentOff, *np)
                    items[i].slice_parent = *np
                }
            }
        }
        for rs in ref_slots {
            nt_ref := large_moves.Get(&rs.target) else {
                continue
            }
            var holder := rs.holder
            if mh := moves.Get(&holder) {
                holder = *mh
            }
            RewritePublishRefSlot(mut *p, rs, holder, *nt_ref)
        }
    }

    return PublishOutcome(collections: collections, copied_to_public: copied, thin_created: thin_created)
}

/// Commits `GcPublic | GcPinned` bits on every entry in `entries`,
/// transitions any `BlockStateOldPrivate` block containing one to `BlockStateMixed`, records public-start bits in
/// `pub_starts` (which must have pre-reserved any `OldPrivate` blocks or allocates in `Arena`), and emits a release
/// fence before the caller publishes the root into a channel or shared slot.
/// Takes `&roots.Heap` so Mk's type system forbids allocation or collection during the final publication commit.
export CommitPublishBits(
    hp: &roots.Heap,
    c: &cage.Cage,
    bt: mut trusted.BlockTable,
    pub_starts: mut PublicStarts,
    entries: []PublishEntry,
): u32 {
    return CommitPublishBitsWithBackstop(hp, c, mut *bt, mut *pub_starts, entries, false)
}

/// Pass 2 of `H7` step 4 with explicit cluster visibility `backstop` (`H9`, `BR2 (d)`), and optional `pub_gc` (`PC2`
/// / `PC7` published byte tracking and mixed-block black allocation).
export CommitPublishBitsWithBackstop(
    hp: &roots.Heap,
    c: &cage.Cage,
    bt: mut trusted.BlockTable,
    pub_starts: mut PublicStarts,
    entries: []PublishEntry,
    backstop: bool,
): u32 {
    return CommitPublishBitsInCycle(hp, c, mut *bt, mut *pub_starts, entries, backstop, none, 0)
}

/// Pass 2 of `H7` step 4 with explicit `backstop` and optional active `PublicGC` (`PC2`/`PC7`).
export CommitPublishBitsInCycle(
    hp: &roots.Heap,
    c: &cage.Cage,
    bt: mut trusted.BlockTable,
    pub_starts: mut PublicStarts,
    entries: []PublishEntry,
    backstop: bool,
    pub_gc: ?&PublicGC,
    pub_cycle: u32,
): u32 {
    pub_marking := (hp.Cx().barrier_state & barrier.BarrierStatePublicMark) != 0 || pub_cycle != 0
    keep_barrier := backstop || (hp.Cx().stress & barrier.StressBarrierSlow) != 0
    extra: u8 = if keep_barrier { cage.GcBarrier } else { 0 }
    var committed: u32 = 0
    var pub_bytes: u64 = 0
    for e in entries {
        blk := e.idx >> 12
        st := bt.LoadState(blk)
        if st == trusted.BlockStateOldPrivate || st == trusted.BlockStateMixed {
            if st == trusted.BlockStateOldPrivate {
                sf := bt.LoadStateFlags(blk)
                keep_flags := sf.flags & (0xFF ^ trusted.BlockFlagEvacCandidate)
                _ = AssertHv4BlockTransition(mut *bt, blk, trusted.BlockStateMixed, bt.GetDesc(blk).owner, keep_flags, none)
            }
            _ = pub_starts.SetCell(e.idx, e.size_bytes)
            prev_gc := bt.CellLoadGc(c, e.idx, e.size_bytes)
            var clear_mask: u8 = 0
            if (prev_gc & cage.GcRemembered) != 0 {
                clear_mask = clear_mask | cage.GcRemembered
            }
            if !keep_barrier && (prev_gc & cage.GcBarrier) != 0 {
                clear_mask = clear_mask | cage.GcBarrier
            }
            if clear_mask != 0 {
                _ = bt.CellFetchAndGc(c, e.idx, e.size_bytes, 0xFF ^ clear_mask)
            }
            if (prev_gc & cage.GcPinned) == 0 {
                _ = bt.IncPinned(blk)
            }
            _ = bt.CellFetchOrGc(c, e.idx, e.size_bytes, cage.GcPublic | cage.GcPinned | extra)
            if pub_marking {
                if pgc := pub_gc {
                    if pub_cycle != 0 {
                        _ = pgc.mixed.Mark(e.idx, pub_cycle)
                    }
                }
            }
            pub_bytes = pub_bytes +% e.size_bytes
            committed = committed +% 1
        } else {
            prev_gc := bt.CellLoadGc(c, e.idx, e.size_bytes)
            var clear_mask: u8 = 0
            if (prev_gc & cage.GcRemembered) != 0 {
                clear_mask = clear_mask | cage.GcRemembered
            }
            if !keep_barrier && (prev_gc & cage.GcBarrier) != 0 {
                clear_mask = clear_mask | cage.GcBarrier
            }
            if clear_mask != 0 {
                _ = bt.CellFetchAndGc(c, e.idx, e.size_bytes, 0xFF ^ clear_mask)
            }
            if st == trusted.BlockStatePublic && (prev_gc & cage.GcPinned) == 0 {
                _ = bt.IncPinned(blk)
            }
            if (prev_gc & (cage.GcPublic | cage.GcPinned)) != (cage.GcPublic | cage.GcPinned) || extra != 0 {
                _ = bt.CellFetchOrGc(c, e.idx, e.size_bytes, cage.GcPublic | cage.GcPinned | extra)
            }
            if pub_marking {
                _ = bt.MarkGranuleAtomic(e.idx)
            }
            pub_bytes = pub_bytes +% e.size_bytes
            committed = committed +% 1
        }
    }
    if pgc := pub_gc {
        pgc.RecordPublished(pub_bytes)
    }
    // release; pairs with acquire loads in channel/shared-slot receivers so published contents are visible (H7).
    atomic.Fence(atomic.Release)
    return committed
}
