// Why: nursery scavenge needs a non-recursive Cheney copier that forwards young cells, promotes aged ones to old space, short-cuts thin strings, and tracks old-to-young references.
// What: YoungSlot, CollectStats, CopyLists, OldLimit, and internal forwarding and copying helpers for nursery collection.
// How: forwards cells in place via header word 0 without a side table, sets the aged bit on nursery survivors, promotes aged cells via OldAllocator, records young slots in old holders for remembered-set rebuild, and tracks candidate evacuation references.

import barrier
import cage
import cx
import oct_platform.vm
import trusted
import word

// Cheney nursery copier over to-space blocks with an explicit scan pointer and no recursion.
// scan pointer, no recursion. A from-space cell is forwarded in place (O6: the new index in its shape-id field, then
// `forwarded`), so a second reference finds the copy with one header read, no map. Survivors without `aged` are copied
// into survivor blocks (still nursery) with `aged`; aged ones are promoted into old space by the old allocator (AL4);
// a pinned cell stays and its block is promoted in place afterwards. A thin string is short-cut to its target (T11).
// Old cells the collection scans (remembered, promoted, pinned) record each slot that still names a nursery cell, so
// NU4 re-remembers exactly those, and, while the cycle has evacuation candidates, each slot that refers into one (OS9,
// NU4: a store into a remembered cell never reached the barrier's duty (b)).

/// The thin string's layout id, `oct_object.cell.InstanceInternalStringThin`, and its target's `ref32` offset,
/// `oct_object.string.OffRef`: `oct_heap` sits below `oct_object`, so the layout constants are mirrored here.
// OCT: a test in `oct_object` checks that these constants stay synchronized with `oct_object.cell` and `oct_object.string`.
const ThinStringLayout: u32 = 135
const ThinTargetOff: u64 = 20
/// A thin string's least size, in granules and bytes: what the short-cut's reader claims (three fixed words).
const ThinCellGranules: u32 = 4
const ThinCellBytes: u64 = u64(ThinCellGranules) << 3

/// The most thin hops one reference takes (T11: a thin string's target is flat, never thin); a corrupt chain stops.
const MaxThinHops: int = 4

/// A slot of an old cell that names a nursery cell after the collection (NU4): its cell, the cell's size, the slot's
/// byte offset with `barrier.BarrierFlagRef32` for a `ref32` field, and the nursery cell it names.
export struct YoungSlot {
    export cell: u32
    export bytes: u64
    export off_flags: u64
    export target: u32
}

/// What a collection did (NU3): cells copied to survivor blocks, promoted to old space, kept pinned, the bytes that
/// survived, the from-space blocks, and references that named no sizable cell (none in a sound heap).
export struct CollectStats {
    export copied: u32
    export promoted: u32
    export pinned: u32
    export thin_shortcuts: u32
    export survived_bytes: u64
    export from_blocks: u32
    export to_blocks: u32
    export unsized: u32
    /// Traced fields the scan visited: what NU3's cost and BR6's carded scan are measured by.
    export traced: u64
}

/// The scratch lists a collection fills, owned by its caller's frame.
export view struct CopyLists {
    export to_blocks: mut List[u32]
    export gray: mut List[u32]
    export pinned: mut List[u32]
    export young: mut List[YoungSlot]
    weak: mut CopierWeak
}

/// The copier's state for one collection.
view struct Copier {
    c: &cage.Cage
    tbl: &vm.ReservationTable
    pool: &trusted.TrustedPool
    bt: mut trusted.BlockTable
    chunks: mut ChunkPool
    old: mut OldAllocator
    agent_cx: &cx.Cx
    layouts: Layouts
    /// The cycle's slot records for its evacuation candidates (OS9).
    slots: mut EvacSlots
    owner: u32
    /// One bit per block number: the condemned nursery blocks (from-space).
    from: []u64
    /// Promote every survivor, skipping aging (`evacuate-all`, HV2).
    promote_all: bool
    lists: CopyLists
    /// To-space's bump cursor and its block's end (cage indexes), 0 when no to-space block is open.
    to_top: u32
    to_end: u32
    /// Cheney's scan pointer: the to-space block's position in `to_blocks` and the next cell to scan.
    scan_block: int
    scan_granules: u32
    /// The next gray old cell to scan.
    gray_at: int
    /// A scratch push failed or a reference named no sizable cell: the collection keeps from-space and ends the agent.
    broken: bool
    /// `cx.pending` forwarded, written back after the copy (the copier reads `cx`).
    pending: word.Value
    pub_target: mut PublishCopyTarget
    stats: CollectStats
}

/// True when cage index `idx` is in a condemned block.
Copier.InFrom(&self, idx: u32): bool {
    b := idx >> 12
    w := Cast[int](b >> 6)
    return w < self.from.Len() && (self.from[w] & (u64(1) << u64(b & 63))) != 0
}

/// True when `idx` is in a nursery block that is not condemned: a survivor block of this collection.
Copier.InToSpace(&self, idx: u32): bool {
    return IndexInNursery(&*self.bt, idx) && !self.InFrom(idx)
}

/// Seeds the pinned cells of condemned nursery blocks. The open block is closed,
/// so every such block parses to its end. The count marks only blocks with prototype pins; ordinary blocks are
/// never walked here. Validate the block and every cell span before reading it.
Copier.SeedPrototypePins(mut self, blocks: []u32): bool {
    for b in blocks {
        start := b *% trusted.GranulesPerBlock
        if b >= self.bt.CommittedLen() || !self.InFrom(start) {
            self.Corrupt()
            return false
        }
        desc := self.bt.GetDesc(b)
        if desc.state != trusted.BlockStateNursery || desc.owner != self.owner {
            self.Corrupt()
            return false
        }
        if desc.pinned_count == 0 {
            continue
        }
        end := start +% trusted.GranulesPerBlock
        var idx := start
        var found: u16 = 0
        for idx != end {
            r := self.bt.ReadCell(self.c, idx, cage.CellHeaderBytes) else {
                self.Corrupt()
                return false
            }
            plan := self.layouts.Plan(&r, idx, end) else {
                self.Corrupt()
                return false
            }
            if plan.bytes == 0 || plan.bytes > u64(end -% idx) << 3 {
                self.Corrupt()
                return false
            }
            gc := r.U8(cage.OffGc)
            if (gc & cage.GcPinned) != 0 {
                if plan.filler || (gc & cage.GcForwarded) != 0 {
                    self.Corrupt()
                    return false
                }
                if r.U32(cage.OffShapeId) >= trusted.FirstDynamicShapeId {
                    found = found +% 1
                }
                self.KeepPinned(idx, plan.bytes)
                if self.broken {
                    return false
                }
            }
            idx = idx +% Trunc[u32](plan.bytes >> 3)
        }
        if found < desc.pinned_count {
            self.Corrupt()
            return false
        }
    }
    return true
}

/// The cell's index after the collection (O6): the copy's for a moved cell (copying it now if no reference reached it
/// before), the thin string's target for a thin string (T11), `idx` for a cell outside from-space or kept in place.
Copier.Forward(mut self, idx: u32): u32 {
    var cur := idx
    var hops := 0
    for {
        if !self.InFrom(cur) {
            return cur
        }
        r := self.bt.ReadCell(self.c, cur, cage.CellHeaderBytes) else {
            self.Corrupt()
            return cur
        }
        gc := r.U8(cage.OffGc)
        if (gc & cage.GcForwarded) != 0 {
            return r.U32(cage.OffShapeId)
        }
        // A thin string's 32 bytes are read only when they fit in its from-space block (HV4): a forged thin id on a
        // cell in the block's last granules would read past it. A cell that fails is sized, and refused, by `Evacuate`.
        if r.U32(cage.OffShapeId) == ThinStringLayout && hops < MaxThinHops && ThinFitsBlock(cur) {
            if thin := r.Resize(ThinCellBytes) {
                target := thin.U32(ThinTargetOff)
                if target != 0 {
                    self.stats.thin_shortcuts = self.stats.thin_shortcuts +% 1
                    cur = target
                    hops += 1
                    continue
                }
            }
        }
        return self.Evacuate(cur, &r, gc)
    }
}

/// True when a thin string's `ThinCellBytes` at cage index `idx` end inside its block (HV4: a from-space block is
/// wholly committed, so the short-cut's reader stays in committed memory).
ThinFitsBlock(idx: u32): bool {
    return (idx & (trusted.GranulesPerBlock -% 1)) <= trusted.GranulesPerBlock -% ThinCellGranules
}

/// Moves from-space cell `idx` (header `r`, gc byte `gc`) and forwards it (NU3, O6); returns where it now lives.
Copier.Evacuate(mut self, idx: u32, r: &trusted.CellReader, gc: u8): u32 {
    limit := (idx | (trusted.GranulesPerBlock -% 1)) +% 1
    plan := self.layouts.Plan(r, idx, limit) else {
        // A header that cannot be sized names no cell a sound heap holds (G1).
        self.Corrupt()
        return idx
    }
    if plan.filler {
        // A reference to a filler names no cell (AL2).
        self.Corrupt()
        return idx
    }
    if (gc & cage.GcPinned) != 0 {
        self.KeepPinned(idx, plan.bytes)
        return idx
    }
    bytes := plan.bytes
    var promoted := false
    var to: u32 = 0
    if self.pub_target.active && self.pub_target.listed.Has(&idx) {
        to = self.AllocPublishedCopy(bytes)
        if to != 0 && self.CopyCellToPublic(idx, to, r, bytes, gc) {
            _ = self.bt.CellStoreShapeId(self.c, idx, bytes, to)
            _ = self.bt.CellFetchOrGc(self.c, idx, bytes, cage.GcForwarded)
            if self.lists.weak.eph_active {
                self.lists.weak.eph.OnKeyLive(idx)
            }
            self.stats.survived_bytes = self.stats.survived_bytes +% bytes
            self.stats.promoted = self.stats.promoted +% 1
            self.pub_target.moved.Push(MovedPair(from: idx, to: to)) else {
                self.broken = true
            }
            self.Gray(to)
            return to
        }
        self.broken = true
        self.KeepPinned(idx, bytes)
        return idx
    }
    if (gc & cage.GcAged) != 0 || self.promote_all {
        to = self.AllocPromoted(bytes)
        promoted = to != 0
    }
    if to == 0 {
        to = self.BumpSurvivor(bytes)
    }
    if to == 0 && !promoted {
        // ML5: no survivor block is left, so the survivor is promoted although young.
        to = self.AllocPromoted(bytes)
        promoted = to != 0
    }
    if to == 0 {
        // ML5's last resort: old space is full too, so the cell stays and its block is promoted in place.
        self.KeepPinned(idx, plan.bytes)
        return idx
    }
    if !self.CopyCell(idx, to, r, bytes, gc, promoted) {
        self.KeepPinned(idx, plan.bytes)
        return idx
    }
    // O6: the new index into the shape-id field, then `forwarded` (a fetch-or after the index store).
    _ = self.bt.CellStoreShapeId(self.c, idx, bytes, to)
    _ = self.bt.CellFetchOrGc(self.c, idx, bytes, cage.GcForwarded)
    if self.lists.weak.eph_active {
        self.lists.weak.eph.OnKeyLive(idx)
    }
    self.stats.survived_bytes = self.stats.survived_bytes +% bytes
    if promoted {
        self.stats.promoted = self.stats.promoted +% 1
        self.Gray(to)
    } else {
        self.stats.copied = self.stats.copied +% 1
    }
    return to
}

/// Copies cell `from` (`bytes`, header `r`, gc byte `gc`) into `to`: word 0 at its field widths (O2) with the gc byte
/// for its new space, then the body in one span copy. A survivor gets `aged`; a promoted cell `barrier` (NU3, O3);
/// `remembered` and `forwarded` never travel.
Copier.CopyCell(mut self, from: u32, to: u32, r: &trusted.CellReader, bytes: u64, gc: u8, promoted: bool): bool {
    kept := gc & (0xFF ^ (cage.GcForwarded | cage.GcRemembered | cage.GcAged))
    new_gc := if promoted { kept | cage.GcBarrier } else { kept | cage.GcAged }
    return CopyCellBytes(self.c, &*self.bt, from, to, r, bytes, new_gc)
}

/// Allocates a PC2 public pinned copy slot for a nursery cell listed in H7 Step 3.
Copier.AllocPublishedCopy(mut self, bytes: u64): u32 {
    idx := self.pub_target.pub_alloc.AllocPublic(self.c, self.tbl, self.pool, mut *self.bt, mut *self.chunks, self.agent_cx, bytes, trusted.InvalidShapeId, 0, true, none) else {
        return 0
    }
    return idx
}

/// Copies a nursery cell into a PC2 public pinned slot (`H7` Step 3), setting `GcPublic | GcPinned` (plus
/// `GcBarrier` when H9 visibility backstop or `barrier-slow` is active) and clearing generational flags.
Copier.CopyCellToPublic(mut self, from: u32, to: u32, r: &trusted.CellReader, bytes: u64, gc: u8): bool {
    extra: u8 = if self.pub_target.pub_alloc.Backstop() || (self.agent_cx.stress & barrier.StressBarrierSlow) != 0 { cage.GcBarrier } else { 0 }
    kept := gc & (0xFF ^ (cage.GcForwarded | cage.GcRemembered | cage.GcAged | cage.GcBarrier))
    new_gc := kept | cage.GcPublic | cage.GcPinned | extra
    return CopyCellBytes(self.c, &*self.bt, from, to, r, bytes, new_gc)
}

/// A promotion target in old space (AL4), 0 when old space has none.
Copier.AllocPromoted(mut self, bytes: u64): u32 {
    idx := self.old.AllocOld(self.c, self.tbl, self.pool, mut *self.bt, mut *self.chunks, self.agent_cx, bytes, trusted.InvalidShapeId, 0, none) else {
        return 0
    }
    self.old.o_promotion_bytes = self.old.o_promotion_bytes +% bytes
    return idx
}

/// A survivor's place in to-space: a bump of the open survivor block, or a fresh one (the old block's tail gets a
/// filler so it parses to its end, IM4); 0 when no block is free or no block holds `bytes`. `bytes` is a plan's size,
/// a multiple of 8 and at least 8 (`TypedPlan`'s bound refuses 0): a request below 8 would take no granule.
Copier.BumpSurvivor(mut self, bytes: u64): u32 {
    g := Trunc[u32](bytes >> 3)
    if self.to_top != 0 && g <= self.to_end -% self.to_top {
        at := self.to_top
        self.to_top = self.to_top +% g
        return at
    }
    if g > trusted.GranulesPerBlock {
        // HV4: no survivor block holds the cell, and the bump below would put the cursor past `to_end`. A nursery
        // cell's plan is bounded by its block, so only a corrupt request reaches here; refused before a block is
        // taken, so no empty block joins to-space.
        self.Corrupt()
        return 0
    }
    blk := self.chunks.AcquireBlock(self.c, self.tbl, self.pool, mut *self.bt, trusted.BlockStateNursery, self.owner, 0, none) else {
        return 0
    }
    self.lists.to_blocks.Push(blk) else {
        _ = self.chunks.ReleaseBlock(self.c, self.tbl, mut *self.bt, blk, false, none)
        self.broken = true
        return 0
    }
    self.CloseSurvivorBlock()
    start := blk *% trusted.GranulesPerBlock
    self.to_top = start +% g
    self.to_end = start +% trusted.GranulesPerBlock
    self.stats.to_blocks = self.stats.to_blocks +% 1
    return start
}

/// Writes a filler over the open survivor block's unused tail (AL2, IM4).
Copier.CloseSurvivorBlock(mut self) {
    if self.to_top != self.to_end {
        _ = WriteFillerCell(self.c, mut *self.bt, self.to_top, u64(self.to_end -% self.to_top) << 3, false)
    }
}

/// Keeps pinned from-space cell `idx` in place (NU3): listed once, by its mark bit (the nursery's mark bitmap is
/// otherwise unused, NU6), scanned as a gray old cell, and its block promoted in place after the copy.
Copier.KeepPinned(mut self, idx: u32, bytes: u64) {
    m := self.bt.MarkGranuleAtomic(idx)
    if !m.ok {
        self.Corrupt()
        return
    }
    if !m.newly_marked {
        return
    }
    if self.lists.weak.eph_active {
        self.lists.weak.eph.OnKeyLive(idx)
    }
    self.lists.pinned.Push(idx) else {
        self.broken = true
        return
    }
    self.stats.pinned = self.stats.pinned +% 1
    self.stats.survived_bytes = self.stats.survived_bytes +% bytes
    self.Gray(idx)
}

/// A reference that names no sizable cell: the heap is corrupt, so the collection keeps from-space allocated and the
/// agent's integrity flag ends it at the next safepoint (G1: no panic), and the cell is counted.
Copier.Corrupt(mut self) {
    self.stats.unsized = self.stats.unsized +% 1
    self.broken = true
}

/// Queues old cell `idx` for scanning.
Copier.Gray(mut self, idx: u32) {
    self.lists.gray.Push(idx) else {
        self.broken = true
    }
}

/// Cheney's loop: scans to-space by its scan pointer and the gray old cells by their queue, until both are empty.
Copier.Drain(mut self) {
    for {
        scanned_to := self.ScanToSpace()
        scanned_gray := self.ScanGray()
        if !scanned_to && !scanned_gray {
            return
        }
    }
}

/// Scans every to-space cell the cursor has passed; true when it scanned any.
Copier.ScanToSpace(mut self): bool {
    var any := false
    for self.scan_block < self.lists.to_blocks.Len() {
        blk := self.lists.to_blocks.Items()[self.scan_block]
        start := blk *% trusted.GranulesPerBlock
        last := self.scan_block + 1 == self.lists.to_blocks.Len()
        // The block-relative cursor distinguishes its first granule from a wrapped exclusive end.
        used := if last { self.to_top -% start } else { trusted.GranulesPerBlock }
        if self.scan_granules < used {
            g := self.ScanCell(start +% self.scan_granules, start +% used, false)
            // A cell that cannot be sized ends the block's scan: nothing after it parses.
            self.scan_granules = if g == 0 { used } else { self.scan_granules +% g }
            any = true
            continue
        }
        if last {
            break
        }
        self.scan_block += 1
        self.scan_granules = 0
    }
    return any
}

/// Scans the queued gray old cells; true when it scanned any.
Copier.ScanGray(mut self): bool {
    var any := false
    for self.gray_at < self.lists.gray.Len() {
        idx := self.lists.gray.Items()[self.gray_at]
        self.gray_at += 1
        is_old := self.bt.LoadState(idx >> 12) != trusted.BlockStatePublic
        _ = self.ScanCell(idx, OldLimit(&*self.bt, idx), is_old)
        any = true
    }
    return any
}

/// The exclusive end, as a cage index, that bounds cell `idx` before its size is known: its large run's end for a
/// large cell (AL6), else its block's end. Every caller has passed HV4's start-bit check for `idx` (`ReadCell`, or a
/// start-bit walk) before it reads past the header, and in a large block only a run's start has a start bit (the bit
/// and the run are set together and cleared together, `large.mk`'s `PlaceLargeCell` and `ClearLargeStart`), so a large
/// block's index never falls to the block's end here, which would reach past its run's committed pages.
export OldLimit(bt: &trusted.BlockTable, idx: u32): u32 {
    run := bt.LoadLargeRun(idx)
    if run != 0 {
        return idx +% (run *% trusted.GranulesPerPage)
    }
    return (idx | (trusted.GranulesPerBlock -% 1)) +% 1
}

/// Forwards every traced field of cell `idx` (bounded by `limit`); an old cell (`old` true) records each slot that
/// still names a nursery cell (NU4). Returns the cell's size in granules, 0 when it cannot be sized.
Copier.ScanCell(mut self, idx: u32, limit: u32, old: bool): u32 {
    return self.ScanRange(idx, limit, 0, 0xFFFF_FFFF_FFFF_FFFF, old)
}

/// `ScanCell` over the fields in bytes `[from, to)` of the cell (a carded store's dirty lines, BR6).
Copier.ScanRange(mut self, idx: u32, limit: u32, from: u64, to: u64, old: bool): u32 {
    r := self.bt.ReadCell(self.c, idx, cage.CellHeaderBytes) else {
        self.Corrupt()
        return 0
    }
    plan := self.layouts.Plan(&r, idx, limit) else {
        self.Corrupt()
        return 0
    }
    if plan.instance_type == WeakRefType {
        self.lists.weak.RecordWeakRef(idx)
        if from < OffWeakRefTarget {
            hi := if to < OffWeakRefTarget { to } else { OffWeakRefTarget }
            if from < hi {
                var fs := FieldForwarder(cp: mut *self, idx: idx, bytes: plan.bytes, old: old)
                plan.Fields(from, hi, mut fs)
            }
        }
        skip_end := OffWeakRefTarget +% 8
        if to > skip_end {
            lo := if from > skip_end { from } else { skip_end }
            if lo < to {
                var fs := FieldForwarder(cp: mut *self, idx: idx, bytes: plan.bytes, old: old)
                plan.Fields(lo, to, mut fs)
            }
        }
        return Trunc[u32](plan.bytes >> 3)
    }
    if plan.instance_type == WeakMapType || plan.instance_type == WeakSetType || plan.instance_type == FinalizationRegistryType {
        if from <= cage.OffElements && to > cage.OffElements {
            tbl := self.bt.CellLoadRef32(self.c, idx, plan.bytes, cage.OffElements)
            if tbl != 0 {
                ntbl := self.ForwardWeakTable(tbl)
                if ntbl != tbl {
                    _ = self.bt.CellStoreRef32(self.c, idx, plan.bytes, cage.OffElements, ntbl)
                }
                _ = self.bt.CellStoreRef32(self.c, ntbl, StoreHeaderBytes, OffTableOwner, idx)
                if old && self.InToSpace(ntbl) {
                    self.lists.young.Push(YoungSlot(cell: idx, bytes: plan.bytes, off_flags: cage.OffElements | barrier.BarrierFlagRef32, target: ntbl)) else {
                        self.broken = true
                    }
                }
                if old {
                    self.slots.NoteIfCandidate(&*self.bt, idx, cage.OffElements, ntbl)
                }
            }
        }
        if to > cage.OffOverflow {
            lo := if from > cage.OffOverflow { from } else { cage.OffOverflow }
            if lo < to {
                var fs := FieldForwarder(cp: mut *self, idx: idx, bytes: plan.bytes, old: old)
                plan.Fields(lo, to, mut fs)
            }
        }
        return Trunc[u32](plan.bytes >> 3)
    }
    if u32(plan.instance_type) == AnyStoreLayout && r.U8(cage.OffAux8) != WeakTableKindNone {
        self.lists.weak.RecordWeakTable(idx)
        if r.U8(cage.OffAux8) == WeakTableKindFr {
            _ = self.ScanFrHeldValues(idx, limit, from, to, old)
        }
        return Trunc[u32](plan.bytes >> 3)
    }
    var fs := FieldForwarder(cp: mut *self, idx: idx, bytes: plan.bytes, old: old)
    if old && plan.slots == 0 && u64(plan.var_count) >= SlotsPerCard &&
        (plan.var_kind == trusted.VarElements || plan.var_kind == trusted.VarRef32) {
        fs.ScanStore(&r, &plan, from, to)
    } else {
        plan.Fields(from, to, mut fs)
    }
    return Trunc[u32](plan.bytes >> 3)
}

/// The field visitor of one cell's scan.
view struct FieldForwarder {
    cp: mut Copier
    idx: u32
    bytes: u64
    old: bool
}

impl FieldVisitor for FieldForwarder {
    ValueField(mut self, off: u64) {
        self.cp.stats.traced = self.cp.stats.traced +% 1
        w := self.cp.bt.CellLoadValue(self.cp.c, self.idx, self.bytes, off)
        if !word.IsReference(w) {
            return
        }
        t := word.RefIndex(w)
        nt := self.cp.Forward(t)
        if nt != t {
            _ = self.cp.bt.CellStoreValue(self.cp.c, self.idx, self.bytes, off, WithIndex(w, nt))
        }
        self.NoteYoung(off, nt)
        self.NoteCandidate(off, nt)
    }

    Ref32Field(mut self, off: u64) {
        self.cp.stats.traced = self.cp.stats.traced +% 1
        t := self.cp.bt.CellLoadRef32(self.cp.c, self.idx, self.bytes, off)
        if t == 0 {
            return
        }
        nt := self.cp.Forward(t)
        if nt != t {
            _ = self.cp.bt.CellStoreRef32(self.cp.c, self.idx, self.bytes, off, nt)
        }
        self.NoteYoung(off | barrier.BarrierFlagRef32, nt)
        self.NoteCandidate(off, nt)
    }
}

/// Records a slot of an old cell that refers into an evacuation candidate (OS9, NU4).
FieldForwarder.NoteCandidate(mut self, off: u64, target: u32) {
    if self.old {
        self.cp.slots.NoteIfCandidate(&*self.cp.bt, self.idx, off, target)
    }
}

/// Records a slot of an old cell that names a survivor (NU4).
FieldForwarder.NoteYoung(mut self, off_flags: u64, target: u32) {
    if !self.old || !self.cp.InToSpace(target) {
        return
    }
    self.cp.lists.young.Push(YoungSlot(cell: self.idx, bytes: self.bytes, off_flags: off_flags, target: target)) else {
        self.cp.broken = true
    }
}

impl RootWords for Copier {
    Word(mut self, kind: RootKind, w: word.Value): word.Value {
        _ = kind
        if !word.IsReference(w) {
            return w
        }
        t := word.RefIndex(w)
        nt := self.Forward(t)
        return if nt == t { w } else { WithIndex(w, nt) }
    }
}
