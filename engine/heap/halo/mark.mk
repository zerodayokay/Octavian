// Why: old-space marking must traverse live object graphs within a bounded assist budget without per-cell heap allocation.
// What: internal old-space Marker state and tracing helpers (OldPlan, IsAgentOld) used by OldCycle.
// How: classifies referents by block state, sets mark bits with an atomic fetch-or before pushing to the bounded MarkWorklist, marks overlapped Immix lines with the cycle epoch, updates live-byte counts, and records candidate evacuation slots.

import barrier
import cage
import std.math
import trusted
import word

// The old-space marker: a tight worklist drain that classifies referents by block state, sets mark bits via
// classified by its block's state byte (one load, the SATB drain's rule: old-private and mixed cells are this agent's
// marking targets; nursery cells are never traced, NU6; public cells only in a public cycle, image and free never),
// marked by one fetch-or on its mark-bitmap word (IM3), and pushed only when that fetch-or set the bit, so a cell is
// traced at most once. A popped cell is validated once (HV4's check through `ReadCell`), sized by its layout within
// its block or large run (`OldPlan`), its lines marked with the cycle's epoch (IM5: its first line for a cell of at
// most 256 bytes, every line it overlaps otherwise), its bytes added to its block's live count (IM7), and its traced
// fields read by relaxed loads through the one reader. Nothing is allocated per cell.
//
// OCT: reads the shape id relaxed through `CellReader` (sound while marking is single-agent; concurrent
// helpers require an acquire accessor). Shapes, ephemerons, external stores, and code entries are traced
// alongside their respective tables. A traced slot into an evacuation candidate is recorded from the same
// descriptor load that classifies its referent.

/// The most cells one marking call traces when its caller gives no budget: every cell (the final pause).
const Unbounded: u64 = 0xFFFF_FFFF_FFFF_FFFF

/// The cells over which a cell's lines are marked one by one (IM5): above it every overlapped line is marked.
const SmallCellBytes: u64 = 256

/// One marking pass over the agent's old space (OS2 step 2): the tables it reads, the worklist it drains, the epoch
/// its line marks carry, and what it found.
view struct Marker {
    c: &cage.Cage
    bt: &trusted.BlockTable
    layouts: Layouts
    work: mut trusted.MarkWorklist
    /// The cycle's slot records for its evacuation candidates (OS9).
    slots: mut EvacSlots
    /// Weak structures & ephemeron state tracked during this marking cycle (WK1-WK3).
    weak: mut WeakLists
    epoch: u8
    /// Optional cluster public collector & active cycle when running PC1 report (`0` when inactive).
    pub_gc: ?&PublicGC
    pub_cycle: u32
    /// When true (PC1 root greying), private cells are skipped and only public refs are pushed.
    skip_private: bool
    /// Cells marked whose push the full worklist refused: their blocks carry `rescan` (BR3's fallback).
    refused: u32
    /// References that named no sizable cell (none in a sound heap; G1: counted, never a panic).
    unsized: u32
    /// Cells traced.
    traced: u64
}

/// Marks the cell `idx` names if it is one of this agent's old cells and pushes it when this call set its bit (NU6,
/// IM3); a refused push flags its block for the final pause's rescan (BR3).
Marker.MarkRef(mut self, idx: u32) {
    self.MarkClassified(self.bt.LoadState(idx >> 12), idx)
}

/// `MarkRef` for slot `off` of traced cell `holder`: the referent's descriptor read once, the slot recorded when its
/// block is an evacuation candidate (OS9).
Marker.MarkField(mut self, holder: u32, off: u64, idx: u32) {
    sf := self.bt.LoadStateFlags(idx >> 12)
    if (sf.flags & trusted.BlockFlagEvacCandidate) != 0 {
        self.slots.Note(self.bt, holder, off, idx)
    }
    self.MarkClassified(sf.state, idx)
}

/// Marks and pushes `idx` when its block's state `state` makes it this agent's old cell (NU6, IM3),
/// or forwards public cells (`BlockStatePublic` or `BlockStateMixed && GcPublic`) to `pub_gc.work` during a public
/// cycle (`PC1`).
Marker.MarkClassified(mut self, state: u8, idx: u32) {
    if state == trusted.BlockStatePublic || (state == trusted.BlockStateMixed && (self.bt.CellLoadGc(self.c, idx, cage.CellHeaderBytes) & cage.GcPublic) != 0) {
        if pgc := self.pub_gc {
            if self.pub_cycle != 0 {
                _ = pgc.MarkPublicRef(self.c, self.bt, idx, self.pub_cycle)
            }
        }
        return
    }
    if self.skip_private || barrier.ClassifySatb(state, false) != barrier.SatbClass.Private {
        return
    }
    m := self.bt.MarkGranuleAtomic(idx)
    if !m.newly_marked {
        return
    }
    if self.weak.eph_active {
        self.weak.eph.OnKeyLive(idx)
    }
    if !self.work.Push(idx) {
        _ = self.bt.FetchOrFlags(idx >> 12, trusted.BlockFlagRescan)
        self.refused = self.refused +% 1
    }
}

/// Marks a weak backing table cell (`LayoutAnyStore`) without pushing it onto `self.work`, so its weak slots
/// are never traced strongly (WK1). Records `(holder, OffElements)` in `EvacSlots` when `tbl` is in a candidate.
Marker.MarkTableCellOnly(mut self, holder: u32, tbl: u32) {
    sf := self.bt.LoadStateFlags(tbl >> 12)
    if (sf.flags & trusted.BlockFlagEvacCandidate) != 0 && barrier.ClassifySatb(self.bt.LoadState(holder >> 12), false) == barrier.SatbClass.Private {
        self.slots.Note(self.bt, holder, cage.OffElements, tbl)
    }
    if barrier.ClassifySatb(sf.state, false) != barrier.SatbClass.Private {
        return
    }
    if sf.state == trusted.BlockStateMixed && (self.bt.CellLoadGc(self.c, tbl, cage.CellHeaderBytes) & cage.GcPublic) != 0 {
        return
    }
    self.weak.RecordTrackedTable(tbl)
    m := self.bt.MarkGranuleAtomic(tbl)
    if !m.newly_marked {
        return
    }
    if self.weak.eph_active {
        self.weak.eph.OnKeyLive(tbl)
    }
    hdr := self.bt.ReadCell(self.c, tbl, cage.CellHeaderBytes) else {
        self.unsized = self.unsized +% 1
        return
    }
    plan := OldPlan(self.layouts, self.bt, &hdr, tbl) else {
        self.unsized = self.unsized +% 1
        return
    }
    if plan.bytes <= MediumMaxBytes {
        _ = self.bt.MarkCellLines(tbl, plan.bytes, self.epoch)
    }
    _ = self.bt.AddLiveBytes(tbl >> 12, Trunc[u32](math.Min(plan.bytes, u64(0xFFFF_FFFF))))
}

/// Strongly marks all `heldValue` slots of active entries in FinalizationRegistry table `tbl` (WK6).
Marker.MarkFrHeldValues(mut self, tbl: u32) {
    td := ReadFrTableDesc(self.c, self.bt, tbl, OldLimit(self.bt, tbl)) else {
        return
    }
    used := FrUsedCount(self.c, self.bt, &td)
    tbl_old := barrier.ClassifySatb(self.bt.LoadState(tbl >> 12), false) == barrier.SatbClass.Private
    var i: u32 = 0
    for i < used {
        st := FrStateAt(self.c, self.bt, &td, i)
        if st != FrStateFree {
            off := WeakSlotOff(FrEntrySlot(i) +% 1)
            w := self.bt.CellLoadValue(self.c, tbl, td.size, off)
            if word.IsReference(w) {
                if tbl_old {
                    self.MarkField(tbl, off, word.RefIndex(w))
                } else {
                    self.MarkRef(word.RefIndex(w))
                }
            }
        }
        i = i +% 1
    }
}

/// Traces the marked cell `idx` (OS2 step 2): its lines and, when `count_live`, its bytes in its block's live count
/// (IM5, IM7), then every traced field's referent through `MarkRef`. A rescan traces a cell a second time with
/// `count_live` false, so live bytes are counted once.
Marker.Trace(mut self, idx: u32, count_live: bool) {
    hdr := self.bt.ReadCell(self.c, idx, cage.CellHeaderBytes) else {
        self.unsized = (u32(self.bt.LoadState(idx >> 12)) << 28) | 1
        return
    }
    plan := OldPlan(self.layouts, self.bt, &hdr, idx) else {
        self.unsized = self.unsized +% 1
        return
    }
    if plan.filler {
        // A filler holds no field and no reference names one (AL2): a marked filler is a corrupt reference.
        self.unsized = (u32(self.bt.LoadState(idx >> 12)) << 28) | 4
        return
    }
    if self.bt.LoadState(idx >> 12) == trusted.BlockStateMixed && (hdr.U8(cage.OffGc) & cage.GcPublic) != 0 {
        if pgc := self.pub_gc {
            if self.pub_cycle != 0 {
                _ = pgc.MarkPublicRef(self.c, self.bt, idx, self.pub_cycle)
            }
        }
        return
    }
    if pgc := self.pub_gc {
        if self.pub_cycle != 0 {
            sid := hdr.U32(cage.OffShapeId)
            if sid >= trusted.FirstDynamicShapeId {
                pgc.MarkShapeTree(self.c, self.bt, self.layouts.shapes, sid, self.pub_cycle)
            }
        }
    }
    self.traced = self.traced +% 1
    if plan.bytes <= MediumMaxBytes {
        // A large cell's lines are not swept (OS8 frees it by its mark bit), so only small and medium cells mark them.
        _ = self.bt.MarkCellLines(idx, plan.bytes, self.epoch)
    }
    if count_live {
        _ = self.bt.AddLiveBytes(idx >> 12, Trunc[u32](math.Min(plan.bytes, u64(0xFFFF_FFFF))))
    }
    if plan.IsPointerFree() {
        return
    }
    cell := hdr.Resize(plan.bytes) else {
        self.unsized = (u32(self.bt.LoadState(idx >> 12)) << 28) | 3
        return
    }
    var mt := MarkerCellTracer(m: mut *self, cell: &cell, idx: idx)
    TraceCellWith(&plan, &hdr, &cell, idx, mut mt)
}

view struct MarkerCellTracer {
    m: mut Marker
    cell: &trusted.CellReader
    idx: u32
}

impl CellTracer for MarkerCellTracer {
    StrongRange(mut self, plan: &CellPlan, from: u64, to: u64) {
        var fm := FieldMarker(m: mut *self.m, cell: self.cell, idx: self.idx)
        plan.Fields(from, to, mut fm)
    }

    WeakRefCell(mut self, idx: u32) {
        self.m.weak.RecordWeakObject(WeakRefType, idx)
    }

    WeakCollectionCell(mut self, inst: u16, idx: u32, tbl: u32, is_fr: bool) {
        self.m.weak.RecordWeakObject(inst, idx)
        if tbl != 0 {
            self.m.MarkTableCellOnly(idx, tbl)
            if is_fr {
                self.m.MarkFrHeldValues(tbl)
            }
        }
    }

    WeakTableCell(mut self, idx: u32, kind: u8) {
        self.m.weak.RecordTrackedTable(idx)
        if kind == WeakTableKindFr {
            self.m.MarkFrHeldValues(idx)
        }
    }
}

/// The plan of old cell `idx`, whose header `hdr` read, bounded by `OldLimit` (its block, or its large run): none when
/// the cell cannot be sized or would end past that bound (`Plan`'s bound, HV4), so a lying count field or a forged
/// shape's inline slots never run the marker's reader past the cell's block (G1).
OldPlan(layouts: Layouts, bt: &trusted.BlockTable, hdr: &trusted.CellReader, idx: u32): ?CellPlan {
    return layouts.Plan(hdr, idx, OldLimit(bt, idx))
}

/// Pops and traces up to `budget` cells; true when the worklist is then empty.
Marker.Drain(mut self, budget: u64): bool {
    var left := budget
    for left != 0 {
        idx := self.work.Pop()
        if idx == 0 {
            return true
        }
        self.Trace(idx, true)
        left = left -% 1
    }
    return self.work.Len() == 0
}

/// BR3's rescan (OS2 step 3): in every block of this agent with `rescan`, the flag is cleared and each cell with a
/// start bit and a mark bit is traced again, its referents marked and drained; repeated until no block has the flag,
/// since a rescan's own refused pushes flag blocks again. Each round marks only cells whose bit it set, so the loop
/// ends. Returns the blocks rescanned.
Marker.Rescan(mut self, owner: u32): u32 {
    var rescanned: u32 = 0
    for {
        var found := false
        blocks := self.bt.CommittedLen()
        var b: u32 = 0
        for b < blocks {
            b = self.bt.NextOwnBlock(b, blocks)
            if b >= blocks {
                break
            }
            sf := self.bt.LoadStateFlags(b)
            if (sf.flags & trusted.BlockFlagRescan) != 0 && IsAgentOld(self.bt, b, sf.state, owner) {
                _ = self.bt.FetchAndFlags(b, 0xFF ^ trusted.BlockFlagRescan)
                self.RescanBlock(b)
                _ = self.Drain(Unbounded)
                rescanned = rescanned +% 1
                found = true
            }
            b = b +% 1
        }
        if !found {
            return rescanned
        }
    }
}

/// Traces every marked cell of block `b`, found by its start and mark bits one bitmap word at a time.
Marker.RescanBlock(mut self, b: u32) {
    base := b *% trusted.GranulesPerBlock
    var w: u32 = 0
    for w < trusted.BitmapWordsPerBlock {
        var starts := self.bt.StartBitsWord(b, w)
        for starts != 0 {
            idx := base +% (w << 6) +% Trunc[u32](math.TrailingZeros64(starts))
            starts = starts & (starts -% 1)
            if self.bt.HasMarkBit(idx) {
                self.Trace(idx, false)
            }
        }
        w = w +% 1
    }
}

/// True for an old-private or mixed block of agent `owner`: a block the agent's marking clears and its sweeper reads.
IsAgentOld(bt: &trusted.BlockTable, b: u32, state: u8, owner: u32): bool {
    if state != trusted.BlockStateOldPrivate && state != trusted.BlockStateMixed {
        return false
    }
    return bt.GetDesc(b).owner == owner
}

/// One traced cell's fields, read through its validated reader (OS5: relaxed loads).
view struct FieldMarker {
    m: mut Marker
    cell: &trusted.CellReader
    idx: u32
}

impl FieldVisitor for FieldMarker {
    ValueField(mut self, off: u64) {
        w := self.cell.Value(off)
        if word.IsReference(w) {
            self.m.MarkField(self.idx, off, word.RefIndex(w))
        }
    }

    Ref32Field(mut self, off: u64) {
        t := self.cell.U32(off)
        if t != 0 {
            self.m.MarkField(self.idx, off, t)
        }
    }
}

// The start pause's root scan (OS2 step 1): every root word's old-space referent is marked and pushed; the words
// are returned unchanged, so no root is written.
impl RootWords for Marker {
    Word(mut self, kind: RootKind, w: word.Value): word.Value {
        _ = kind
        if word.IsReference(w) {
            self.MarkRef(word.RefIndex(w))
        }
        return w
    }
}

/// The SATB drain's worklist (BR3): the marker's trusted-space worklist, or, for the public side outside a public
/// cycle (PC3 is L6's), one that refuses, so a stray public entry takes the rescan fallback instead of being lost.
view struct Sink {
    work: mut trusted.MarkWorklist
    open: bool
}

impl barrier.MarkWorklist for Sink {
    Push(mut self, idx: u32): bool {
        return self.open && self.work.Push(idx)
    }
}
