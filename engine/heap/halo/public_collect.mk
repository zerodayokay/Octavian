// Why: shared public cells and cluster-wide shapes across agents need concurrent marking, cross-collector weak/mixed coordination, and block/large sweeping.
// What: PublicGC, IsPublicCellAlive, SweepMixedPublicCells, SweepMixedPublicCellsWithIds, and LargeAllocator.SweepUnmarkedPublic.
// How: coordinates multi-agent public cycles using PublicProtocol, traces public and mixed-block cells into PublicMixedMap and ShapeMarkState, sweeps mixed public starts and public blocks back to PublicBlockPool for recycling, and reclaims orphaned public large cells.

import cage
import oct_base.sync
import oct_platform.vm
import std.atomic
import std.math
import trusted
import word

// Public collector coordinator & tracing/sweeping engine:
//
// Owns `PublicGC`, per-agent slot scaling beyond 64 slots (`BlockSlab`), marking/tracing of
// `BlockStatePublic` and `BlockStateMixed` (`GcPublic`) cells, shape tree marking,
// H8 mixed-block public-start sweeping, public block sweeping & real recycled-block reuse via
// `PublicBlockPool.PushRecycledBlock`, and dynamic `OrphanLargeTable` reclamation.

const LayoutFlatString: u32 = 132
const LayoutRopeString: u32 = 133
const LayoutSliceString: u32 = 134
const LayoutIndexString: u32 = 139
const LayoutInternalSymbol: u32 = 136

const StringFlagAtom: u8 = 1 << 3
const SymbolFlagRegistered: u8 = 1 << 0
const SymbolFlagWellKnown: u8 = 1 << 1

const EdgeAddDataKind: u8 = 1
const EdgeAddAccessorKind: u8 = 2
const EdgeAddPrivateKind: u8 = 3
const EdgeChangeAttrsKind: u8 = 4
const EdgeChangeProtoKind: u8 = 8

const StringOffBreadcrumb: u64 = 24
const StringOffSliceParent: u64 = 24
const SymbolOffDesc: u64 = 16
const SymbolCellSize: u64 = 24

struct PublicCoordState {
    pub_live_after: u64
    alloc_at_end: u64
    published_bytes: u64
    pre_cycle_shapes: u32
    orphan_large_len: u32
    stats: PublicStats
    shape_hooks: ?ShapeSweepHooks
}

/// Cluster-wide public garbage collector coordinator.
/// `Send + Share` when held by the cluster supervisor.
export linear view struct PublicGC {
    export proto: PublicProtocol
    export work: trusted.PublicWorklist
    export mixed: PublicMixedMap
    export shapes: ShapeMarkState
    export pub_pool: &PublicBlockPool
    extra_slots: trusted.BlockSlab[PublicSlotBlock]
    orphan_large: OrphanLargeTable
    begin_gate: atomic.Atomic[u32]
    /// Monotonic counter incremented whenever `SweepPublicSpace` or `SweepClusterShapes` frees `>= 1` cluster shape.
    shape_sweep_epoch: atomic.Atomic[u64]
    // lock PublicGC coordinator state lock
    coord: atomic.Spin[PublicCoordState]
}

/// Creates a `PublicGC` attached to cluster `pub_pool` with `PublicWorklist` capacity `work_cap`.
export PublicGC.New(pub_pool: &PublicBlockPool, work_cap: u32): vm.Error!PublicGC from pub_pool {
    cap := if work_cap == 0 { trusted.DefaultMarkWorklistEntries } else { work_cap }
    var work := try trusted.PublicWorklist.New(cap)
    var mixed := PublicMixedMap.New() else err {
        work.Release()
        fail err
    }
    var shapes := ShapeMarkState.New() else err {
        mixed.Release()
        work.Release()
        fail err
    }
    var extra := trusted.BlockSlab[PublicSlotBlock].New(PublicExtraMaxBlocks, MakePublicSlotBlock()) else err {
        shapes.Release()
        mixed.Release()
        work.Release()
        fail err
    }
    var orphans := OrphanLargeTable.New() else err {
        extra.Release()
        shapes.Release()
        mixed.Release()
        work.Release()
        fail err
    }
    return PublicGC(
        proto: PublicProtocol.New(),
        work: work,
        mixed: mixed,
        shapes: shapes,
        pub_pool: pub_pool,
        extra_slots: extra,
        orphan_large: orphans,
        begin_gate: atomic.Atomic[u32].New(0),
        shape_sweep_epoch: atomic.Atomic[u64].New(0),
        coord: atomic.Spin[PublicCoordState].New(PublicCoordState(
            pub_live_after: 0,
            alloc_at_end: 0,
            published_bytes: 0,
            pre_cycle_shapes: 0,
            orphan_large_len: 0,
            stats: EmptyPublicStats,
            shape_hooks: none,
        )),
    )
}

/// Hands off surviving `is_public` large allocations from an exiting `PublicBlockAllocator` so `SweepPublicSpace`
/// reclaims them once unmarked. Dynamically grows `orphan_large` without any 2048-record drop cap.
export PublicGC.HandOffPublicLarge(&self, pub_alloc: mut PublicBlockAllocator) {
    var g := self.coord.Lock()
    var n := g.Ref().orphan_large_len
    for {
        rec := pub_alloc.PopPublicLargeRecord() else {
            break
        }
        w0 := u64(rec.cage_idx) | (u64(rec.chunk_idx) << 32)
        w1 := u64(rec.start_page & 0xFFFF) | (u64(rec.page_count) << 16) | (u64(rec.num_chunks & 0xFFFF) << 48)
        if !self.orphan_large.Push(mut n, w0, w1) {
            break
        }
    }
    g.Mut().orphan_large_len = n
    g.Unlock()
}

/// Returns current number of orphaned public large allocations awaiting public sweep.
export PublicGC.OrphanLargeCount(&self): u32 {
    var g := self.coord.Lock()
    n := g.Ref().orphan_large_len
    g.Unlock()
    return n
}

/// Installs `octavian`-layer callbacks for unlinking and retiring dead cluster shapes.
export PublicGC.SetShapeHooks(&self, hooks: ShapeSweepHooks) {
    var g := self.coord.Lock()
    g.Mut().shape_hooks = some(hooks)
    g.Unlock()
}

/// Records published bytes for PC7 allocation/publish trigger accounting.
export PublicGC.RecordPublished(&self, bytes: u64) {
    if bytes == 0 {
        return
    }
    var g := self.coord.Lock()
    g.Mut().published_bytes = g.Ref().published_bytes +% bytes
    g.Unlock()
}

/// Returns cumulative public GC statistics.
export PublicGC.Stats(&self): PublicStats {
    var g := self.coord.Lock()
    st := g.Ref().stats
    g.Unlock()
    return st
}

/// Returns the monotonic epoch incremented whenever a quiescent public GC sweep frees `>= 1` cluster shape.
export PublicGC.ShapeSweepEpoch(&self): u64 {
    // acquire; pairs with the AcqRel FetchAdd in SweepClusterShapes
    return self.shape_sweep_epoch.Load(atomic.Acquire)
}

/// PC7: Returns true when allocated + published public bytes since the last cycle exceed half `pub_live_after` and
/// `PublicTriggerMinBytes`, or when `StressPublishAll` is active.
export PublicGC.Due(&self, stress: u32): bool {
    if (stress & StressPublishAll) != 0 {
        return true
    }
    var g := self.coord.Lock()
    total := self.pub_pool.AllocBytes() +% g.Ref().published_bytes
    since := total -% g.Ref().alloc_at_end
    half := g.Ref().pub_live_after >> 1
    g.Unlock()
    return since > half && since > PublicTriggerMinBytes
}

/// True if a `BlockStatePublic` or `BlockStateMixed` (`GcPublic`) cell at `idx` was marked during `cycle`.
export IsPublicCellAlive(self_gc: &PublicGC, c: &cage.Cage, bt: &trusted.BlockTable, idx: u32, cycle: u32): bool {
    _ = c
    if idx < Trunc[u32](cage.NullRegionSize >> 3) {
        return false
    }
    st := bt.LoadState(idx >> 12)
    if st == trusted.BlockStatePublic {
        return bt.HasMarkBit(idx)
    }
    if st == trusted.BlockStateMixed {
        return self_gc.mixed.IsMarked(idx, cycle)
    }
    return st == trusted.BlockStateImage
}

/// Marks a public cell `idx` (in `BlockStatePublic` or `GcPublic` in `BlockStateMixed`) and pushes it onto
/// `PublicWorklist` when newly marked, falling back to `BlockFlagRescan` if the worklist is full (`BR3`, `PC3`).
export PublicGC.MarkPublicRef(&self, c: &cage.Cage, bt: &trusted.BlockTable, idx: u32, cycle: u32): bool {
    if idx < Trunc[u32](cage.NullRegionSize >> 3) || cycle == 0 {
        return false
    }
    var s := sync.EngineSync.New()
    st := bt.LoadState(idx >> 12)
    if st == trusted.BlockStatePublic {
        m := bt.MarkGranuleAtomic(idx)
        if !m.ok {
            return false
        }
        if !m.newly_marked {
            return true
        }
        self.proto.NotePubMark(mut s)
        if !self.work.Push(idx) {
            _ = bt.FetchOrFlags(idx >> 12, trusted.BlockFlagRescan)
        }
        self.proto.NoteWork(mut s)
        return true
    }
    if st == trusted.BlockStateMixed && (bt.CellLoadGc(c, idx, cage.CellHeaderBytes) & cage.GcPublic) != 0 {
        m := self.mixed.Mark(idx, cycle)
        if !m.ok {
            return false
        }
        // Re-check block state in case HandOffMixedBlocksWithGC transitioned Mixed -> Public concurrently.
        if bt.LoadState(idx >> 12) == trusted.BlockStatePublic {
            bm := bt.MarkGranuleAtomic(idx)
            if !bm.ok || !bm.newly_marked {
                return true
            }
            self.proto.NotePubMark(mut s)
            if !self.work.Push(idx) {
                _ = bt.FetchOrFlags(idx >> 12, trusted.BlockFlagRescan)
            }
            self.proto.NoteWork(mut s)
            return true
        }
        if !m.newly_marked {
            return true
        }
        self.proto.NotePubMark(mut s)
        if !self.work.Push(idx) {
            _ = bt.FetchOrFlags(idx >> 12, trusted.BlockFlagRescan)
        }
        self.proto.NoteWork(mut s)
        return true
    }
    return false
}

/// Marks shape `shape_id` and its ancestor chain for `cycle`, pushing any public prototype/key references.
export PublicGC.MarkShapeTree(&self, c: &cage.Cage, bt: &trusted.BlockTable, shapes: &trusted.ShapeTable, shape_id: u32, cycle: u32) {
    var cur := shape_id
    for cur >= trusted.FirstDynamicShapeId {
        if !self.shapes.Mark(cur, cycle) {
            return
        }
        rec := shapes.Get(cur)
        if !rec.IsValid() {
            return
        }
        if rec.prototype != 0 {
            pw := word.Value(rec.prototype)
            if word.IsReference(pw) {
                p_idx := word.RefIndex(pw)
                if p_idx != 0 {
                    _ = self.MarkPublicRef(c, bt, p_idx, cycle)
                }
            }
        }
        if rec.transition_key != 0 {
            if rec.transition_kind >= EdgeAddDataKind && rec.transition_kind <= EdgeChangeAttrsKind {
                _ = self.MarkPublicRef(c, bt, Trunc[u32](rec.transition_key), cycle)
            } else if rec.transition_kind == EdgeChangeProtoKind {
                tkw := word.Value(rec.transition_key)
                if word.IsReference(tkw) {
                    _ = self.MarkPublicRef(c, bt, word.RefIndex(tkw), cycle)
                }
            }
        }
        cur = rec.parent
    }
}

/// PC1 reset for `BlockStatePublic` blocks BEFORE raising marking epoch / `flag_word`:
/// clears worklist, mark bitmaps, live counts, and rescan flags.
PublicGC.PreparePublicBlockStates(&self, bt: &trusted.BlockTable) {
    self.work.Clear()
    self.work.SetOpen(true)
    blocks := bt.CommittedLen()
    var b: u32 = 0
    for b < blocks {
        b = bt.NextPlacedBlock(b, blocks)
        if b >= blocks {
            break
        }
        sf := bt.LoadStateFlags(b)
        if sf.state == trusted.BlockStatePublic {
            _ = bt.ClearMarkBitmap(b)
            _ = bt.StoreLiveBytes(b, 0)
            if (sf.flags & trusted.BlockFlagRescan) != 0 {
                _ = bt.FetchAndFlags(b, 0xFF ^ trusted.BlockFlagRescan)
            }
        }
        b = b +% 1
    }
}

/// Seeds pinned atom strings (`T14`) and registered/well-known symbols (`SY2`) as public roots
/// after `StartCycle` raises `flag_word` and `marking_epoch` so their tables stay intact until sweep unlinkers exist.
PublicGC.SeedPinnedAtomsAndSymbols(&self, c: &cage.Cage, bt: &trusted.BlockTable, layouts: Layouts, cycle: u32) {
    _ = layouts
    blocks := bt.CommittedLen()
    var b: u32 = 0
    for b < blocks {
        b = bt.NextPlacedBlock(b, blocks)
        if b >= blocks {
            break
        }
        sf := bt.LoadStateFlags(b)
        if sf.state == trusted.BlockStatePublic && (sf.flags & trusted.BlockFlagLarge) == 0 {
            base := b *% trusted.GranulesPerBlock
            var w: u32 = 0
            for w < trusted.BitmapWordsPerBlock {
                var starts := bt.StartBitsWord(b, w)
                for starts != 0 {
                    idx := base +% (w << 6) +% Trunc[u32](math.TrailingZeros64(starts))
                    starts = starts & (starts -% 1)
                    hdr := bt.ReadCell(c, idx, cage.CellHeaderBytes) else {
                        continue
                    }
                    sid := hdr.U32(cage.OffShapeId)
                    aux8 := hdr.U8(cage.OffAux8)
                    is_atom := (sid == LayoutFlatString || sid == LayoutRopeString || sid == LayoutSliceString || sid == LayoutIndexString) && (aux8 & StringFlagAtom) != 0
                    is_reg_sym := sid == LayoutInternalSymbol && (aux8 & (SymbolFlagRegistered | SymbolFlagWellKnown)) != 0
                    if is_atom || is_reg_sym {
                        _ = self.MarkPublicRef(c, bt, idx, cycle)
                    }
                }
                w = w +% 1
            }
        }
        b = b +% 1
    }
}

/// Begins a cluster public collection cycle (`PC1`): serialized via `begin_gate` CAS so concurrent callers
/// cannot race `PreparePublicBlockStates` or `StartCycle`. Returns the new cycle number (`0` if already running).
export PublicGC.BeginPublicCycle(&self, c: &cage.Cage, bt: &trusted.BlockTable, layouts: Layouts): u32 {
    // acq_rel on success, acquire on failure; pairs with the release store in BeginPublicCycle
    gate := self.begin_gate.CompareExchange(0, 1, atomic.AcqRel, atomic.Acquire)
    if !gate.ok {
        return 0
    }
    var s := sync.EngineSync.New()
    if self.proto.Phase(mut s) != PubPhaseIdle {
        // release; pairs with acq_rel CAS above
        self.begin_gate.Store(0, atomic.Release)
        return 0
    }
    // Dekker drain (`B-1`): wait for any agent still inside `SweepUnmarkedPublic` from the prior cycle
    // before `PreparePublicBlockStates` wipes public block mark bitmaps.
    for self.proto.BusyLargeSweepers(mut s) != 0 {
        atomic.Pause()
    }
    prev_c := self.proto.Cycle(mut s)
    wrapped := prev_c >= 0xFFFF
    next_ep := Trunc[u8](if self.proto.SweepEpoch() >= 255 || self.proto.SweepEpoch() == 0 { 1 } else { self.proto.SweepEpoch() +% 1 })
    if wrapped {
        self.shapes.Clear()
        self.mixed.Clear()
        self.ResetExtraSlotsWrap(mut s)
    } else {
        self.shapes.SetActiveCycle(0)
        self.mixed.SetActiveCycle(0)
    }
    // Drain recycled blocks and close popping BEFORE clearing bitmaps or starting marking so no agent can
    // pop a recycled block with stale line marks concurrently with marking/sweeping.
    self.pub_pool.DisableAndDrainRecycled()
    self.PreparePublicBlockStates(bt)
    // Snapshot ShapeTable CommittedLen before PC1 so shapes created mid-cycle aren't reclaimed until the next cycle.
    {
        var gs := self.coord.Lock()
        defer gs.Unlock()
        gs.Mut().pre_cycle_shapes = layouts.shapes.CommittedLen()
    }
    // Raise marking epoch AFTER clearing pre-existing block bitmaps so concurrent AllocPublic cells keep black marks.
    self.pub_pool.SetMarkingEpoch(next_ep)
    next_c := self.proto.StartCycle(mut s)
    if next_c != 0 {
        self.pub_pool.SetMarkingEpoch(self.proto.SweepEpoch())
        self.shapes.SetActiveCycle(next_c)
        self.mixed.SetActiveCycle(next_c)
        self.SeedPinnedAtomsAndSymbols(c, bt, layouts, next_c)
    } else {
        self.shapes.SetActiveCycle(0)
        self.mixed.SetActiveCycle(0)
        self.pub_pool.SetMarkingEpoch(0)
        self.pub_pool.EnableRecycled()
    }
    // release; pairs with acq_rel CAS at top of BeginPublicCycle
    self.begin_gate.Store(0, atomic.Release)
    return next_c
}

view struct PublicTraceVisitor {
    pub_gc: &PublicGC
    c: &cage.Cage
    bt: &trusted.BlockTable
    cell: &trusted.CellReader
    cycle: u32
}

impl FieldVisitor for PublicTraceVisitor {
    ValueField(mut self, off: u64) {
        w := self.cell.Value(off)
        if word.IsReference(w) {
            r := word.RefIndex(w)
            if r != 0 {
                _ = self.pub_gc.MarkPublicRef(self.c, self.bt, r, self.cycle)
            }
        }
    }

    Ref32Field(mut self, off: u64) {
        r := self.cell.U32(off)
        if r != 0 {
            _ = self.pub_gc.MarkPublicRef(self.c, self.bt, r, self.cycle)
        }
    }
}

PublicGC.TraceOnePublic(&self, c: &cage.Cage, bt: &trusted.BlockTable, layouts: Layouts, idx: u32, cycle: u32, count_live: bool): u64 {
    st := bt.LoadState(idx >> 12)
    if st != trusted.BlockStatePublic && st != trusted.BlockStateMixed {
        return 0
    }
    hdr := bt.ReadCell(c, idx, cage.CellHeaderBytes) else {
        return 0
    }
    if st == trusted.BlockStateMixed && (hdr.U8(cage.OffGc) & cage.GcPublic) == 0 {
        return 0
    }
    plan := OldPlan(layouts, bt, &hdr, idx) else {
        return 0
    }
    if plan.filler {
        return 0
    }
    cell := hdr.Resize(plan.bytes) else {
        return 0
    }
    if st == trusted.BlockStatePublic {
        if plan.bytes <= MediumMaxBytes {
            _ = bt.MarkCellLines(idx, plan.bytes, self.proto.SweepEpoch())
        }
        if count_live {
            _ = bt.AddLiveBytes(idx >> 12, Trunc[u32](math.Min(plan.bytes, u64(0xFFFF_FFFF))))
        }
    }
    sid := hdr.U32(cage.OffShapeId)
    if sid >= trusted.FirstDynamicShapeId {
        self.MarkShapeTree(c, bt, layouts.shapes, sid, cycle)
    }
    if sid == LayoutFlatString && plan.bytes >= 32 {
        crumbs := bt.CellLoadRef32(c, idx, plan.bytes, StringOffBreadcrumb)
        if crumbs != 0 {
            _ = self.MarkPublicRef(c, bt, crumbs, cycle)
        }
    }
    if sid == LayoutSliceString && plan.bytes >= 32 {
        parent_str := bt.CellLoadRef32(c, idx, plan.bytes, StringOffSliceParent)
        if parent_str != 0 {
            _ = self.MarkPublicRef(c, bt, parent_str, cycle)
        }
    }
    if sid == LayoutInternalSymbol && plan.bytes >= SymbolCellSize {
        desc := bt.CellLoadValue(c, idx, SymbolCellSize, SymbolOffDesc)
        if word.IsReference(desc) {
            _ = self.MarkPublicRef(c, bt, word.RefIndex(desc), cycle)
        }
    }
    var fv := PublicTraceVisitor(pub_gc: self, c: c, bt: bt, cell: &cell, cycle: cycle)
    plan.Fields(0, Unbounded, mut fv)
    return 1
}

/// Drains up to `budget` items from `PublicWorklist`, tracing each public cell (`PC3`).
export PublicGC.DrainWorklistStep(&self, c: &cage.Cage, bt: &trusted.BlockTable, layouts: Layouts, budget: u64): u64 {
    var s := sync.EngineSync.New()
    if !self.proto.HelperEnter(mut s) {
        return 0
    }
    defer self.proto.HelperExit(mut s)
    cycle := self.proto.Cycle(mut s)
    if cycle == 0 {
        return 0
    }
    var traced: u64 = 0
    var left := budget
    for left != 0 {
        idx := self.work.Pop()
        if idx == 0 {
            break
        }
        traced = traced +% self.TraceOnePublic(c, bt, layouts, idx, cycle, true)
        left = left -% 1
    }
    if traced != 0 {
        var g := self.coord.Lock()
        g.Mut().stats.traced = g.Ref().stats.traced +% traced
        g.Unlock()
    }
    return traced
}

/// BR3 / PC3 rescan of any `BlockStatePublic` or `BlockStateMixed` block holding `BlockFlagRescan`.
export PublicGC.RescanPublicBlocks(&self, c: &cage.Cage, bt: &trusted.BlockTable, layouts: Layouts): u32 {
    var s := sync.EngineSync.New()
    cycle := self.proto.Cycle(mut s)
    if cycle == 0 {
        return 0
    }
    var rescanned: u32 = 0
    for {
        var found := false
        blocks := bt.CommittedLen()
        var b: u32 = 0
        for b < blocks {
            b = bt.NextPlacedBlock(b, blocks)
            if b >= blocks {
                break
            }
            sf := bt.LoadStateFlags(b)
            if (sf.flags & trusted.BlockFlagRescan) != 0 && (sf.state == trusted.BlockStatePublic || sf.state == trusted.BlockStateMixed) {
                _ = bt.FetchAndFlags(b, 0xFF ^ trusted.BlockFlagRescan)
                base := b *% trusted.GranulesPerBlock
                var w: u32 = 0
                for w < trusted.BitmapWordsPerBlock {
                    var starts := bt.StartBitsWord(b, w)
                    for starts != 0 {
                        idx := base +% (w << 6) +% Trunc[u32](math.TrailingZeros64(starts))
                        starts = starts & (starts -% 1)
                        alive := if sf.state == trusted.BlockStatePublic {
                            bt.HasMarkBit(idx)
                        } else {
                            self.mixed.IsMarked(idx, cycle)
                        }
                        if alive {
                            _ = self.TraceOnePublic(c, bt, layouts, idx, cycle, false)
                        }
                    }
                    w = w +% 1
                }
                rescanned = rescanned +% 1
                found = true
            }
            b = b +% 1
        }
        _ = self.DrainWorklistStep(c, bt, layouts, Unbounded)
        if !found && self.work.Len() == 0 {
            break
        }
    }
    if rescanned != 0 {
        var g := self.coord.Lock()
        g.Mut().stats.rescanned = g.Ref().stats.rescanned +% rescanned
        g.Unlock()
    }
    return rescanned
}

/// Returns true if any `BlockStatePublic` or `BlockStateMixed` block has `BlockFlagRescan`.
export PublicGC.HasPublicRescan(&self, bt: &trusted.BlockTable): bool {
    _ = self
    blocks := bt.CommittedLen()
    var b: u32 = 0
    for b < blocks {
        b = bt.NextPlacedBlock(b, blocks)
        if b >= blocks {
            break
        }
        sf := bt.LoadStateFlags(b)
        if (sf.flags & trusted.BlockFlagRescan) != 0 && (sf.state == trusted.BlockStatePublic || sf.state == trusted.BlockStateMixed) {
            return true
        }
        b = b +% 1
    }
    return false
}

struct MixedSweepIter {
    b: u32
    w: u32
    pbits: u64
    base: u32
    blocks: u32
    cleared: u32
}

NextClearedMixedPublicCell(
    c: &cage.Cage,
    bt: mut trusted.BlockTable,
    layouts: Layouts,
    pub_starts: mut PublicStarts,
    pub_gc: &PublicGC,
    owner: u32,
    cycle: u32,
    it: mut MixedSweepIter,
): ?u32 {
    for it.b < it.blocks || it.pbits != 0 {
        for it.pbits != 0 {
            idx := it.base +% (it.w << 6) +% Trunc[u32](math.TrailingZeros64(it.pbits))
            it.pbits = it.pbits & (it.pbits -% 1)
            if !pub_gc.mixed.IsMarked(idx, cycle) {
                prev_gc := bt.CellLoadGc(c, idx, cage.CellHeaderBytes)
                if (prev_gc & cage.GcPinned) != 0 {
                    _ = bt.DecPinned(it.b)
                }
                _ = bt.CellFetchAndGc(c, idx, cage.CellHeaderBytes, 0xFF ^ (cage.GcPublic | cage.GcPinned))
                _ = pub_starts.ClearCell(c, &*bt, layouts, idx)
                _ = bt.ClearStartBit(idx)
                it.cleared = it.cleared +% 1
                return some(idx)
            }
        }
        if it.w + 1 < trusted.BitmapWordsPerBlock {
            it.w = it.w +% 1
            it.pbits = pub_starts.StartWord(it.b, it.w)
            continue
        }
        it.b = it.b +% 1
        it.w = 0
        for it.b < it.blocks {
            it.b = bt.NextPlacedBlock(it.b, it.blocks)
            if it.b >= it.blocks {
                break
            }
            sf := bt.LoadStateFlags(it.b)
            if sf.state == trusted.BlockStateMixed && bt.GetDesc(it.b).owner == owner {
                it.base = it.b *% trusted.GranulesPerBlock
                it.pbits = pub_starts.StartWord(it.b, 0)
                break
            }
            it.b = it.b +% 1
        }
    }
    return none
}

StartMixedSweepIter(bt: &trusted.BlockTable, pub_starts: &PublicStarts, owner: u32): MixedSweepIter {
    blocks := bt.CommittedLen()
    var b: u32 = 0
    for b < blocks {
        b = bt.NextPlacedBlock(b, blocks)
        if b >= blocks {
            break
        }
        sf := bt.LoadStateFlags(b)
        if sf.state == trusted.BlockStateMixed && bt.GetDesc(b).owner == owner {
            return MixedSweepIter(
                b: b,
                w: 0,
                pbits: pub_starts.StartWord(b, 0),
                base: b *% trusted.GranulesPerBlock,
                blocks: blocks,
                cleared: 0,
            )
        }
        b = b +% 1
    }
    return MixedSweepIter(b: blocks, w: 0, pbits: 0, base: 0, blocks: blocks, cleared: 0)
}

/// Clears dead `GcPublic` start bits in `pub_starts` for `owner`'s `BlockStateMixed` blocks.
export SweepMixedPublicCells(
    c: &cage.Cage,
    bt: mut trusted.BlockTable,
    layouts: Layouts,
    pub_starts: mut PublicStarts,
    pub_gc: &PublicGC,
    owner: u32,
): u32 {
    var s := sync.EngineSync.New()
    cycle := pub_gc.proto.Cycle(mut s)
    if cycle == 0 {
        return 0
    }
    var it := StartMixedSweepIter(&*bt, &*pub_starts, owner)
    for NextClearedMixedPublicCell(c, mut *bt, layouts, mut *pub_starts, pub_gc, owner, cycle, mut it).IsSome() {}
    if it.cleared != 0 {
        var g := pub_gc.coord.Lock()
        g.Mut().stats.mixed_cleared = g.Ref().stats.mixed_cleared +% it.cleared
        g.Unlock()
    }
    return it.cleared
}

/// `SweepMixedPublicCells` that also prunes swept `GcPublic` cells from `walk_ids` when a walk session is attached.
export SweepMixedPublicCellsWithIds(
    c: &cage.Cage,
    bt: mut trusted.BlockTable,
    layouts: Layouts,
    pub_starts: mut PublicStarts,
    pub_gc: &PublicGC,
    owner: u32,
    walk_ids: mut WalkIdTable,
): u32 {
    if !walk_ids.IsAttached() {
        return SweepMixedPublicCells(c, mut *bt, layouts, mut *pub_starts, pub_gc, owner)
    }
    var s := sync.EngineSync.New()
    cycle := pub_gc.proto.Cycle(mut s)
    if cycle == 0 {
        return 0
    }
    var it := StartMixedSweepIter(&*bt, &*pub_starts, owner)
    for {
        idx := NextClearedMixedPublicCell(c, mut *bt, layouts, mut *pub_starts, pub_gc, owner, cycle, mut it) else {
            break
        }
        walk_ids.Remove(idx)
    }
    if it.cleared != 0 {
        var g := pub_gc.coord.Lock()
        g.Mut().stats.mixed_cleared = g.Ref().stats.mixed_cleared +% it.cleared
        g.Unlock()
    }
    return it.cleared
}

/// Sweeps orphaned public large allocations inherited from exited agents (PC6 / OS8).
PublicGC.SweepOrphanLarge(&self, c: &cage.Cage, tbl: &vm.ReservationTable, bt: mut trusted.BlockTable): u32 {
    var gor := self.coord.Lock()
    orph_snap := gor.Ref().orphan_large_len
    gor.Unlock()
    if orph_snap == 0 {
        return 0
    }
    var freed: u32 = 0
    var i: u32 = 0
    for i < orph_snap {
        w0 := self.orphan_large.GetW0(i)
        w1 := self.orphan_large.GetW1(i)
        cage_idx := Trunc[u32](w0)
        if !bt.HasMarkBit(cage_idx) && bt.HasStartBit(cage_idx) {
            chunk_idx := Trunc[u32](w0 >> 32)
            start_page := Trunc[u32](w1 & 0xFFFF)
            page_count := Trunc[u32]((w1 >> 16) & 0xFFFF_FFFF)
            num_chunks := Trunc[u32]((w1 >> 48) & 0xFFFF)
            _ = bt.ClearStartBit(cage_idx)
            _ = bt.StoreLargeRun(cage_idx, 0)
            byte_off := if num_chunks > 1 { u64(chunk_idx) *% cage.ChunkSize } else { (u64(chunk_idx) *% cage.ChunkSize) +% (u64(start_page) *% LargePageBytes) }
            byte_len := u64(page_count) *% LargePageBytes
            var decom_ok := true
            c.DecommitObjectRange(tbl, byte_off, byte_len) else {
                decom_ok = false
            }
            if decom_ok {
                if num_chunks > 1 {
                    var ci: u32 = 0
                    for ci < num_chunks {
                        for bi in 0..Cast[int](cage.BlocksPerChunk) {
                            block_idx := ((chunk_idx +% ci) *% cage.BlocksPerChunk) +% Cast[u32](bi)
                            _ = AssertHv4BlockTransition(mut *bt, block_idx, trusted.BlockStateFree, 0, 0, none)
                        }
                        ci = ci +% 1
                    }
                    freed = freed +% num_chunks *% cage.BlocksPerChunk
                } else {
                    first_whole := (start_page +% 7) >> 3
                    end_whole := (start_page +% page_count) >> 3
                    base_blk := chunk_idx *% cage.BlocksPerChunk
                    var bi := first_whole
                    for bi < end_whole {
                        block_idx := base_blk +% bi
                        bsf := bt.LoadStateFlags(block_idx)
                        if bsf.state == trusted.BlockStatePublic && (bsf.flags & trusted.BlockFlagLarge) != 0 {
                            _ = AssertHv4BlockTransition(mut *bt, block_idx, trusted.BlockStateFree, 0, 0, none)
                            freed = freed +% 1
                        }
                        bi = bi +% 1
                    }
                }
            }
        }
        i = i +% 1
    }
    {
        var goc := self.coord.Lock()
        defer goc.Unlock()
        cur_n := goc.Ref().orphan_large_len
        var write_i: u32 = 0
        var scan_i: u32 = 0
        for scan_i < orph_snap && scan_i < cur_n {
            w0 := self.orphan_large.GetW0(scan_i)
            w1 := self.orphan_large.GetW1(scan_i)
            cidx := Trunc[u32](w0)
            if bt.HasStartBit(cidx) {
                if write_i != scan_i {
                    self.orphan_large.SetPair(write_i, w0, w1)
                }
                write_i = write_i +% 1
            }
            scan_i = scan_i +% 1
        }
        for scan_i < cur_n {
            w0 := self.orphan_large.GetW0(scan_i)
            w1 := self.orphan_large.GetW1(scan_i)
            if write_i != scan_i {
                self.orphan_large.SetPair(write_i, w0, w1)
            }
            write_i = write_i +% 1
            scan_i = scan_i +% 1
        }
        goc.Mut().orphan_large_len = write_i
    }
    return freed
}

/// PC6: Sweeps `BlockStatePublic` blocks (Immix line marks, dead pinned counts, freeing empty blocks and pushing
/// recyclable holey blocks back into `pub_pool` for reuse) and cluster shapes, updating public GC accounting.
export PublicGC.SweepPublicSpace(
    &self,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    bt: mut trusted.BlockTable,
    chunks: mut ChunkPool,
    layouts: Layouts,
): (live_bytes: u64, freed_blocks: u32, recycled_blocks: u32, shapes_freed: u32) {
    var s := sync.EngineSync.New()
    cycle := self.proto.Cycle(mut s)
    epoch := self.proto.SweepEpoch()
    var live_bytes: u64 = 0
    var freed: u32 = 0
    var recycled: u32 = 0

    // Ensure recycled popping is closed throughout SweepPublicSpace even if called directly in unit tests.
    self.pub_pool.DisableAndDrainRecycled()

    blocks := bt.CommittedLen()
    var b: u32 = 0
    for b < blocks {
        b = bt.NextPlacedBlock(b, blocks)
        if b >= blocks {
            break
        }
        sf := bt.LoadStateFlags(b)
        if sf.state != trusted.BlockStatePublic || (sf.flags & trusted.BlockFlagLarge) != 0 || self.pub_pool.IsOpenBlock(b) {
            b = b +% 1
            continue
        }
        var marks: [128]u8 = [0; 128]
        for i in 0..Cast[int](LinesPerBlock) {
            marks[i] = bt.GetLineMark(b, Cast[u32](i))
        }
        base := b *% trusted.GranulesPerBlock
        var keep_block := false
        var w: u32 = 0
        for w < trusted.BitmapWordsPerBlock {
            var starts := bt.StartBitsWord(b, w)
            for starts != 0 {
                idx := base +% (w << 6) +% Trunc[u32](math.TrailingZeros64(starts))
                starts = starts & (starts -% 1)
                hdr := bt.ReadCell(c, idx, cage.CellHeaderBytes) else {
                    if !bt.HasMarkBit(idx) {
                        _ = bt.ClearStartBit(idx)
                    } else {
                        fl := ((idx -% base) *% 8) >> 8
                        if fl < LinesPerBlock {
                            marks[Cast[int](fl)] = epoch
                        }
                    }
                    continue
                }
                sid := hdr.U32(cage.OffShapeId)
                aux8 := hdr.U8(cage.OffAux8)
                is_atom := (sid == LayoutFlatString || sid == LayoutRopeString || sid == LayoutSliceString || sid == LayoutIndexString) && (aux8 & StringFlagAtom) != 0
                is_reg_sym := sid == LayoutInternalSymbol && (aux8 & (SymbolFlagRegistered | SymbolFlagWellKnown)) != 0
                if is_atom || is_reg_sym {
                    keep_block = true
                }
                if !bt.HasMarkBit(idx) && !is_atom && !is_reg_sym {
                    if (hdr.U8(cage.OffGc) & cage.GcPinned) != 0 {
                        _ = bt.DecPinned(b)
                    }
                    _ = bt.ClearStartBit(idx)
                } else {
                    // Stamp `epoch` onto every line spanned by a surviving cell (marked, atom, or
                    // registered/well-known symbol) BEFORE `SweepLineMap` classifies holes so no live
                    // cell line is ever cleared by `ClearLineStartBits` or overwritten by recycling.
                    cell_bytes := if plan := OldPlan(layouts, &*bt, &hdr, idx) {
                        if plan.bytes == 0 { cage.CellHeaderBytes } else { plan.bytes }
                    } else {
                        cage.CellHeaderBytes
                    }
                    start_off := (idx -% base) *% 8
                    first_line := start_off >> 8
                    span_bytes := Trunc[u32](math.Min(cell_bytes, u64(cage.BlockSize)))
                    last_off := start_off +% span_bytes -% 1
                    last_line := if last_off >= Trunc[u32](cage.BlockSize) { LinesPerBlock -% 1 } else { last_off >> 8 }
                    var li := first_line
                    for li <= last_line && li < LinesPerBlock {
                        marks[Cast[int](li)] = epoch
                        li = li +% 1
                    }
                    if sid >= trusted.FirstDynamicShapeId && !self.shapes.IsMarked(sid, cycle) {
                        self.MarkShapeTree(c, &*bt, layouts.shapes, sid, cycle)
                    }
                }
            }
            w = w +% 1
        }
        ls := SweepLineMap(&marks, epoch)
        cls := ls.Class()
        if !keep_block && cls == BlockSweep.Free && bt.GetDesc(b).pinned_count == 0 {
            if chunks.ReleaseBlock(c, tbl, mut *bt, b, false, none) {
                freed = freed +% 1
            }
            b = b +% 1
            continue
        }
        live_bytes = live_bytes +% u64(bt.GetDesc(b).live_bytes)
        for i in 0..Cast[int](LinesPerBlock) {
            bit := u64(1) << Cast[u64](i & 63)
            lw := i >> 6
            if marks[i] == epoch || (ls.spill[lw] & bit) != 0 {
                _ = bt.SetLineMark(b, Cast[u32](i), epoch)
            } else if (ls.holes[lw] & bit) != 0 {
                _ = bt.SetLineMark(b, Cast[u32](i), 0)
                _ = bt.ClearLineStartBits(b, Cast[u32](i))
            }
        }
        _ = bt.SetFreeLines(b, Trunc[u16](ls.FreeLines()))
        _ = bt.SetSweepEpoch(b, epoch)
        if cls == BlockSweep.Recyclable {
            recycled = recycled +% 1
            _ = self.pub_pool.PushRecycledBlock(b)
        }
        b = b +% 1
    }

    freed = freed +% self.SweepOrphanLarge(c, tbl, mut *bt)
    self.pub_pool.SetMarkingEpoch(0)
    self.pub_pool.EnableRecycled()

    // reclaim unmarked cluster shapes children-first only on quiescent cycles.
    var hooks_opt: ?ShapeSweepHooks = none
    var pre_shapes: u32 = 0
    if !self.proto.HadMidCycleJoin(mut s, cycle) && !self.proto.HadMutatorActivity(mut s, cycle) {
        var g0 := self.coord.Lock()
        hooks_opt = g0.Ref().shape_hooks
        pre_shapes = g0.Ref().pre_cycle_shapes
        g0.Unlock()
    }

    var shapes_freed: u32 = 0
    var shapes_released: u32 = 0
    if hooks := hooks_opt {
        for {
            var pass_freed: u32 = 0
            cur_len := layouts.shapes.CommittedLen()
            max_id := if pre_shapes > 0 && pre_shapes < cur_len { pre_shapes } else { cur_len }
            var id := max_id
            for id > trusted.FirstDynamicShapeId {
                id = id -% 1
                rec := layouts.shapes.Get(id)
                if rec.IsValid() && rec.owner == 0 && !self.shapes.IsMarked(id, cycle) {
                    if layouts.shapes.ChildCount(id) == 0 {
                        if hooks.free_fn(hooks.ctx, id) {
                            pass_freed = pass_freed +% 1
                        }
                    }
                }
            }
            shapes_freed = shapes_freed +% pass_freed
            if pass_freed == 0 {
                break
            }
        }
        shapes_released = hooks.release_fn(hooks.ctx)
    }

    {
        var g1 := self.coord.Lock()
        defer g1.Unlock()
        g1.Mut().pub_live_after = live_bytes
        g1.Mut().alloc_at_end = self.pub_pool.AllocBytes() +% g1.Ref().published_bytes
        g1.Mut().stats.cycles = g1.Ref().stats.cycles +% 1
        g1.Mut().stats.pub_live_after = live_bytes
        g1.Mut().stats.freed_blocks = g1.Ref().stats.freed_blocks +% freed
        g1.Mut().stats.recycled_blocks = g1.Ref().stats.recycled_blocks +% recycled
        g1.Mut().stats.shapes_freed = g1.Ref().stats.shapes_freed +% shapes_freed
        g1.Mut().stats.shapes_released = g1.Ref().stats.shapes_released +% shapes_released
    }
    if shapes_freed != 0 {
        // acq_rel; pairs with the acquire load in PublicGC.ShapeSweepEpoch
        _ = self.shape_sweep_epoch.FetchAdd(1, atomic.AcqRel)
    }

    return (live_bytes: live_bytes, freed_blocks: freed, recycled_blocks: recycled, shapes_freed: shapes_freed)
}

///  Sweeps unmarked cluster shapes (`owner == 0`, `id >= FirstDynamicShapeId`) children-first through `r`
/// (`ShapeSpace.FreeShape` + `ShapeSpace.ReleaseRetiredShapes`), returning freed count.
export PublicGC.SweepClusterShapes[R: ClusterShapeReclaimer](&self, shapes: &trusted.ShapeTable, r: mut R): u32 {
    var s := sync.EngineSync.New()
    cycle := self.proto.Cycle(mut s)
    if cycle == 0 {
        return 0
    }
    var pre_shapes: u32 = 0
    {
        var g0 := self.coord.Lock()
        defer g0.Unlock()
        pre_shapes = g0.Ref().pre_cycle_shapes
    }
    var shapes_freed: u32 = 0
    for {
        var pass_freed: u32 = 0
        cur_len := shapes.CommittedLen()
        max_id := if pre_shapes > 0 && pre_shapes < cur_len { pre_shapes } else { cur_len }
        var id := max_id
        for id > trusted.FirstDynamicShapeId {
            id = id -% 1
            rec := shapes.Get(id)
            if rec.IsValid() && rec.owner == 0 && !self.shapes.IsMarked(id, cycle) {
                if shapes.ChildCount(id) == 0 {
                    if r.FreeClusterShape(id) {
                        pass_freed = pass_freed +% 1
                    }
                }
            }
        }
        shapes_freed = shapes_freed +% pass_freed
        if pass_freed == 0 {
            break
        }
    }
    released := r.ReleaseRetiredClusterShapes()
    if shapes_freed != 0 || released != 0 {
        var g := self.coord.Lock()
        g.Mut().stats.shapes_freed = g.Ref().stats.shapes_freed +% shapes_freed
        g.Mut().stats.shapes_released = g.Ref().stats.shapes_released +% released
        g.Unlock()
    }
    if shapes_freed != 0 {
        // acq_rel; pairs with the acquire load in PublicGC.ShapeSweepEpoch
        _ = self.shape_sweep_epoch.FetchAdd(1, atomic.AcqRel)
    }
    return shapes_freed
}

/// PC6 / OS8: Frees unmarked public large allocations owned by this `LargeAllocator`.
export LargeAllocator.SweepUnmarkedPublic(mut self, c: &cage.Cage, tbl: &vm.ReservationTable, bt: mut trusted.BlockTable): u32 {
    var freed: u32 = 0
    var j := 0
    for j < self.active.Len() {
        rec := self.active.Items()[j]
        if !rec.is_public || bt.HasMarkBit(rec.cage_idx) {
            j += 1
            continue
        }
        last := self.active.Pop() else {
            break
        }
        if j < self.active.Len() {
            self.active.ItemsMut()[j] = last
        }
        if self.FreeRecord(c, tbl, mut *bt, rec, none) {
            freed = freed +% 1
        }
    }
    return freed
}

/// Returns the public-collector protocol slot assigned to this `OldCycle`.
export OldCycle.PublicSlot(&self): u32 {
    return self.pub_slot
}

/// Releases all trusted memory owned by `PublicGC`.
export PublicGC.Release(self) {
    PublicGC(proto, work, mixed, shapes, pub_pool, extra_slots, orphan_large, begin_gate, shape_sweep_epoch, coord) := self
    _ = proto
    _ = pub_pool
    _ = begin_gate
    _ = shape_sweep_epoch
    _ = coord
    work.Release()
    mixed.Release()
    shapes.Release()
    extra_slots.Release()
    orphan_large.Release()
}
