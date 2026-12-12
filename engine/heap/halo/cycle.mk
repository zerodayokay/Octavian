import barrier
import cage
import cx
import oct_base.sync
import oct_platform.vm
import std.atomic
import trusted

// An agent's old-space cycle (02-heap.md OS1, OS2, OS7, OS13, NU6, IM3, IM5, IM6; BR3; ). The phases
// are `CyclePhases` (phases.mk); this file holds the cycle's state and the agent's steps of it:
//
// 1. The start pause (`Nursery.StartMarking`): a nursery collection that promotes every survivor (NU6), the next mark
// epoch, the agent's mark bitmaps, live counts and rescan flags cleared, the roots' old referents marked and
// pushed, then the phase and `cx.barrier_state` set to marking (CT6.5). From here old cells are placed black (OS7,
// the allocators' branch on `barrier_state`) and the barrier logs overwritten references (BR1).
// 2. Marking (`MarkStep`): the attached agent assists at frame-loop safepoints (OS13 rule 1) and
// drains its SATB buffers there and at the start of every pause that moves cells (BR3).
// 3. The final pause (`FinishMarking`), when an assist empties the worklist: the SATB buffers and the worklist
// drained, the `rescan` blocks traced again, all synchronously (OS13 rule 2, retry count 0), then marking off and
// the agent's blocks queued for sweeping (sweep.mk).
//
// Until a block is swept for the epoch, no allocator finds holes in it by its line marks (IM6): the start pause and
// the final pause retire the old allocator's open holes and the start pause empties its recycled list, so cells
// placed meanwhile go to fresh blocks, and the sweeper hands back each block it swept once per cycle.
//
// 4. Evacuation (evac.mk, evac_slice.mk, L2-07): the candidates OS9 picked at the start pause, kept by the final pause,
// moved in slices until none is left; then sweeping (sweep.mk).
//
// OCT: WK2's fixed point and WK3's clearing (L2-09) are not run yet; the public cycle's
// report (PC1) is L6-01's. OS1's trigger uses the old allocator's count and swept-block live bytes;
// L2-10's limits row owns the large-object budget.

/// HV2's `marking-always`: old-space marking is kept running, a new cycle starting at the first slow path after the
/// last one's sweep, so the barrier's SATB branch is on (bit 14 of oct_checking.stress's table).
export const StressMarkingAlways: u32 = 1 << 14

/// OS13 rule 1's assist cap (a target): cells per attached safepoint or per standalone slow path.
export const AssistCells: u64 = 512

/// : fast-drain assist cap for large-triggered old-space cycles so small promoted nursery live sets
/// finish marking in 1-2 safepoints instead of dragging across dozens of black large allocations.
export const LargeAssistCells: u64 = 16_384

// Targets for attached agents. At the minimum cell size, a trace cell costs half a cell's old placement bytes
// against OS1's half-live growth margin. The floor advances marking even when allocation stops.
const AssistBytesPerCell: u64 = cage.CellHeaderBytes / 2
const AssistFloorCells: u64 = 32
const LargeAssistFloorCells: u64 = 4096
const FastAssistDebtBytes: u64 = 256 * 1024
const LargeSweepInlineMaxBlocks: int = 64

/// OS1's floor: a cycle starts only once the old bytes allocated since the last one exceed both half the old live
/// bytes after it and this floor, so a nearly empty old space does not cycle at every slow path (a target).
// OCT: 02 OS1 names no floor; coordinator delta in status/L3-H5-marking-sweep.md.
export const OldTriggerMinBytes: u64 = 1 << 20

/// Large-object trigger floor (8 MiB): an old-space cycle starts once private large bytes allocated since the last
/// final pause exceed both half the surviving private large bytes and this floor (AL6, OS8).
export const LargeTriggerMinBytes: u64 = 8 * 1024 * 1024

/// OS13 rule 2: the final pause's returns to marking before it waits for the helpers (4, a target).
export const MaxFinalRetries: u32 = 4

/// What the cycles have done (provisional counters for tests and the heap statistics of HW).
export struct MarkStats {
    /// Cells traced, rescans included.
    export traced: u64
    /// Pushes refused by a full worklist, by the marker or a drain: BR3's rescan fallback taken.
    export refused: u32
    /// References that named no sizable cell (none in a sound heap).
    export unsized: u32
    /// Blocks traced again for their `rescan` flag (BR3).
    export rescanned: u32
    /// SATB entries a drain pushed on the worklist.
    export satb_pushed: u32
    /// Blocks returned to the free pool (by the sweeper or an evacuation slice), handed to the allocator as recyclable,
    /// and decommitted (IM6, OS10, OS12).
    export freed_blocks: u32
    export recycled_blocks: u32
    export decommitted_blocks: u32
    /// Large cells freed (OS8).
    export freed_large: u32
}

const NoStats: MarkStats = MarkStats(traced: 0, refused: 0, unsized: 0, rescanned: 0, satb_pushed: 0, freed_blocks: 0, recycled_blocks: 0, decommitted_blocks: 0, freed_large: 0)

/// An agent's old-space cycle state (OS2): the phase words, the epoch of the latest marking, the marker's worklist in
/// trusted space, the drain's scratch, the blocks left to sweep, the free pool's idle blocks (OS12), and OS1's
/// two numbers.
export linear view struct OldCycle {
    owner: u32
    phases: CyclePhases
    c_epoch: u8
    work: trusted.MarkWorklist
    /// The public side of the drain until PC3's cluster worklist (L6): it refuses, so nothing is lost.
    public_work: trusted.MarkWorklist
    scratch: List[u32]
    pending: List[u32]
    idle: List[IdleBlock]
    /// Markings finished: the cycle number OS12 ages free blocks by.
    c_markings: u32
    /// OS1: the old live bytes after the last marking, and the allocator's count when it ended.
    c_live_after: u64
    alloc_at_end: u64
    /// Private large-object bytes live after the last final-pause sweep, and cumulative allocated count then.
    large_live_after: u64
    large_alloc_at_end: u64
    /// : true while the active old-space cycle was triggered by private large-object allocation growth.
    large_triggered: bool
    /// OS13: cumulative private placement bytes through the credit already applied in this marking.
    assist_alloc: u64
    /// The live bytes of the blocks swept so far in this cycle.
    sweep_live: u64
    /// BR3: the SATB pool's rescan-fallback count at the start pause, and whether a drain or the marker flagged a block.
    fallbacks_at_start: u64
    may_rescan: bool
    c_stats: MarkStats
    /// OS9 to OS11's evacuation state and OS9's budget (`EvacBudgetBytes` unless a test sets another).
    ev: Evacuation
    evac_budget: u64
    /// OS13 rule 2: the final pause's returns to marking in this cycle.
    final_retries: u32
    /// OS11's request word, set by the host's request (06 section 2) and taken at the agent's safepoint .
    requests: atomic.Atomic[u32]
    /// Optional external request word (cluster-owned, 06 section 2) attached for an entry's lifetime.
    external_requests: ?&atomic.Atomic[u32]
    /// WK1-WK3 & WK6 weak references, ephemerons, and pending FinalizationRegistry cleanups.
    weak: WeakLists
    /// H8: public-start bitmap for this agent's `BlockStateMixed` blocks.
    export pub_starts: PublicStarts
    /// Optional cluster public collector attached by `octavian` (`PC1`-`PC7`, `WK7`).
    export pub_gc: ?&PublicGC
    pub_slot: u32
    pub_noticed_cycle: u32
    pub_report_needed: bool
    pub_report_cycle: u32
    pub_mixed_swept_cycle: u32
    pub_weak_cleared_cycle: u32
    /// HW2: Per-agent stable node ID table while a heap-walk session is attached.
    walk_ids: WalkIdTable
}

/// The cycle state of agent `owner` (its nonzero slot id), idle at mark epoch `epoch` (the old allocator's), with a
/// worklist of `capacity` entries (`trusted.DefaultMarkWorklistEntries` unless a test asks for less).
export OldCycle.New(a: &Arena, pool: &trusted.TrustedPool, owner: u32, epoch: u8, capacity: u32): vm.Error!OldCycle from a, pool {
    work := try trusted.MarkWorklist.New(pool, capacity)
    public_work := trusted.MarkWorklist.New(pool, 1) else err {
        work.Release()
        fail err
    }
    return OldCycle(
        owner: owner,
        phases: CyclePhases.New(),
        c_epoch: epoch,
        work: work,
        public_work: public_work,
        scratch: List[u32].New(a),
        pending: List[u32].New(a),
        idle: List[IdleBlock].New(a),
        c_markings: 0,
        c_live_after: 0,
        alloc_at_end: 0,
        large_live_after: 0,
        large_alloc_at_end: 0,
        large_triggered: false,
        assist_alloc: 0,
        sweep_live: 0,
        fallbacks_at_start: 0,
        may_rescan: false,
        c_stats: NoStats,
        ev: NewEvacuation(a),
        evac_budget: EvacBudgetBytes,
        final_retries: 0,
        requests: atomic.Atomic[u32].New(0),
        external_requests: none,
        weak: WeakLists.New(a),
        pub_starts: PublicStarts.New(a),
        pub_gc: none,
        pub_slot: owner,
        pub_noticed_cycle: 0,
        pub_report_needed: false,
        pub_report_cycle: 0,
        pub_mixed_swept_cycle: 0,
        pub_weak_cleared_cycle: 0,
        walk_ids: WalkIdTable.New(a),
    )
}

/// Attaches a profiler/snapshot session to this agent's `WalkIdTable` (HW2).
export OldCycle.AttachWalkIds(mut self) {
    self.walk_ids.Attach()
}

/// Detaches the profiler/snapshot session and clears all tracked node-ID mappings (HW2).
export OldCycle.DetachWalkIds(mut self) {
    self.walk_ids.Detach()
}

/// True when a HW2 walk-ID session is currently attached to this cycle.
export OldCycle.WalkIdsAttached(&self): bool {
    return self.walk_ids.IsAttached()
}

/// Returns a read-only borrow of this cycle's `WalkIdTable` (HW2).
export OldCycle.WalkIds(&self): &WalkIdTable from self {
    return &self.walk_ids
}

/// Returns a mutable borrow of this cycle's `WalkIdTable` (HW2).
export OldCycle.WalkIdsMut(mut self): mut WalkIdTable from self {
    return mut self.walk_ids
}

/// Attaches cluster `pgc` and protocol slot `slot` to this agent's `OldCycle` (`PC1`-`PC7`, `WK7`).
export OldCycle.AttachPublicGC(mut self, pgc: &PublicGC into self, slot: u32) {
    self.pub_gc = some(pgc)
    self.pub_slot = slot
}

/// Returns the attached cluster `PublicGC`, if any.
export OldCycle.PublicGC(&self): ?&PublicGC from self {
    return self.pub_gc
}

/// Returns the active public cycle number if an attached `PublicGC` is currently marking, else `0`.
export OldCycle.ActivePublicCycle(&self): u32 {
    if pgc := self.pub_gc {
        var s := sync.EngineSync.New()
        return pgc.proto.ActiveCycle(mut s)
    }
    return 0
}

/// Sentinel returned by `OldCycle.PublicShapeEpoch` during `PubPhaseSweeping` (S20 active shape sweep) or when
/// concurrent `(cycle, phase)` loads do not settle; per-agent shape caches must clear and refuse reuse.
export const PublicShapeEpochUncacheable: u32 = 0xFFFF_FFFF

/// Monotonic public-GC shape epoch `(cycle << 3) | (phase & 7)` (0 when no `PublicGC` is attached), or
/// `PublicShapeEpochUncacheable` during `PubPhaseSweeping` or a concurrent `(cycle, phase)` transition,
/// allowing per-agent shape caches to invalidate cleanly across S20 public shape sweeps.
export OldCycle.PublicShapeEpoch(&self): u32 {
    if pgc := self.pub_gc {
        var s := sync.EngineSync.New()
        for _ in 0..8 {
            c1 := pgc.proto.Cycle(mut s)
            ph1 := pgc.proto.Phase(mut s)
            c2 := pgc.proto.Cycle(mut s)
            ph2 := pgc.proto.Phase(mut s)
            if c1 == c2 && ph1 == ph2 {
                if ph1 == PubPhaseSweeping {
                    return PublicShapeEpochUncacheable
                }
                return (c1 << 3) | (ph1 & 7)
            }
        }
        return PublicShapeEpochUncacheable
    }
    return 0
}

/// Returns the worklist's pages to trusted space.
export OldCycle.Release(self) {
    OldCycle(owner, phases, c_epoch, work, public_work, scratch, pending, idle, c_markings, c_live_after, alloc_at_end, large_live_after, large_alloc_at_end, large_triggered, assist_alloc, sweep_live, fallbacks_at_start, may_rescan, c_stats, ev, evac_budget, final_retries, requests, external_requests, weak, pub_starts, pub_gc, pub_slot, pub_noticed_cycle, pub_report_needed, pub_report_cycle, pub_mixed_swept_cycle, pub_weak_cleared_cycle, walk_ids) := self
    _ = pub_gc
    _ = pub_slot
    _ = pub_noticed_cycle
    _ = pub_report_needed
    _ = pub_report_cycle
    _ = pub_mixed_swept_cycle
    _ = pub_weak_cleared_cycle
    _ = requests
    _ = external_requests
    _ = evac_budget
    _ = final_retries
    walk_ids.Close()
    ev.Done()
    weak.Done()
    pub_starts.Done()
    _ = owner
    _ = phases
    _ = c_epoch
    _ = c_markings
    _ = c_live_after
    _ = alloc_at_end
    _ = large_live_after
    _ = large_alloc_at_end
    _ = large_triggered
    _ = assist_alloc
    _ = sweep_live
    _ = fallbacks_at_start
    _ = may_rescan
    _ = c_stats
    work.Release()
    public_work.Release()
    _ = scratch.Done()
    _ = pending.Done()
    _ = idle.Done()
}

/// The cycle's phase (`PhaseIdle` to `PhaseSweeping`).
export OldCycle.Phase(&self): u32 {
    return self.phases.Current()
}

/// The epoch of the latest marking, which its line marks carry (IM3).
export OldCycle.Epoch(&self): u8 {
    return self.c_epoch
}

/// Markings finished.
export OldCycle.Markings(&self): u32 {
    return self.c_markings
}

/// OS1: the old live bytes after the last finished cycle's sweep.
export OldCycle.LiveAfter(&self): u64 {
    return self.c_live_after
}

/// Private large-object live bytes recorded at the end of the last final-pause sweep .
export OldCycle.LargeLiveAfter(&self): u64 {
    return self.large_live_after
}

/// True while the current old-space cycle was triggered by private large-object allocation growth .
export OldCycle.LargeTriggered(&self): bool {
    return self.large_triggered
}

/// The final pause's returns to marking in the running or last cycle (OS13 rule 2).
export OldCycle.FinalRetries(&self): u32 {
    return self.final_retries
}

/// The helpers' announcements as the final pause reads them (OS3): a helper calls `Enter` before a packet and `Exit`
/// after it, through the engine's atomics.
export OldCycle.Phases(&self): &CyclePhases from self {
    return &self.phases
}

/// The cycles' counters.
export OldCycle.Stats(&self): MarkStats {
    return self.c_stats
}

/// Local old-space cycle trigger (OS1 old + private large allocation ratio, `marking-always`, or pending PC1 report).
OldCycle.LocalDue(&self, old: &OldAllocator, large: ?&LargeAllocator, stress: u32): bool {
    if (stress & StressMarkingAlways) != 0 || self.pub_report_needed {
        return true
    }
    since := old.AllocatedBytes() -% self.alloc_at_end
    half := self.c_live_after >> 1
    if since > half && since > OldTriggerMinBytes {
        return true
    }
    if lg := large {
        large_since := lg.PrivateAllocatedBytes() -% self.large_alloc_at_end
        if large_since > (self.large_live_after >> 1) && large_since > LargeTriggerMinBytes {
            return true
        }
    }
    return false
}

/// OS1's allocation-ratio trigger (old space) plus pending public-collector duties (`PC1`, `PC4`, `WK7`, `PC6`).
export OldCycle.Due(&self, old: &OldAllocator, stress: u32): bool {
    return self.DueWithLarge(old, none, stress)
}

/// OS1's old-space and private large-object allocation-ratio triggers plus pending public-collector duties so
/// `SafepointDue` wakes the agent on the next safepoint / back-edge.
export OldCycle.DueWithLarge(&self, old: &OldAllocator, large: ?&LargeAllocator, stress: u32): bool {
    if self.LocalDue(old, large, stress) {
        return true
    }
    if pgc := self.pub_gc {
        var s := sync.EngineSync.New()
        fw := pgc.proto.FlagWord(mut s)
        c := fw >> 1
        if (fw & 1) != 0 {
            if self.pub_noticed_cycle != c || pgc.SlotNeedsReport(mut s, self.pub_slot, c) {
                return true
            }
        }
        ph := pgc.proto.Phase(mut s)
        cur_c := pgc.proto.Cycle(mut s)
        if ph == PubPhaseDrainRound && pgc.SlotNeedsAck(mut s, self.pub_slot, cur_c, pgc.proto.DrainRound(mut s)) {
            return true
        }
        if ph == PubPhaseWeakWait && pgc.SlotNeedsWeakWakeAck(mut s, self.pub_slot, cur_c, pgc.proto.WeakWakeRound(mut s)) {
            return true
        }
        if ph == PubPhaseWeakClear && pgc.SlotNeedsWeakClear(mut s, self.pub_slot, cur_c) {
            return true
        }
        if ph == PubPhaseSweeping && cur_c != 0 && (self.pub_mixed_swept_cycle != cur_c || pgc.SlotNeedsMixedSweep(mut s, self.pub_slot, cur_c)) {
            return true
        }
    }
    return false
}

/// The next mark epoch: 1 to 255, skipping 0, which fresh line-mark tables hold (IM3: 8 bits, wrapping).
NextEpoch(e: u8): u8 {
    return if e == 255 { 1 } else { e +% 1 }
}

/// OS2 step 1, the start pause of an idle agent: true when marking started. A sweep
/// still running finishes first (IM6). The promoting nursery collection must leave the nursery empty (NU6: the
/// marker never traces it); when ML5 kept a survivor young, or the collection could not run (CT6.3), no cycle starts
/// and the next collector entry tries again.
export Nursery.StartMarking[S: RootSource](mut self, a: &Arena, p: mut NurseryParts, r: mut NurseryRoots[S]): bool {
    if !barrier.MayCollect(&*p.agent_cx) {
        return false
    }
    if p.cycle.phases.Current() == PhaseSweeping {
        FinishSweep(mut *p)
    }
    if p.cycle.phases.Current() != PhaseIdle {
        return false
    }
    old_since := p.old.AllocatedBytes() -% p.cycle.alloc_at_end
    old_due := old_since > (p.cycle.c_live_after >> 1) && old_since > OldTriggerMinBytes
    large_since := p.large.PrivateAllocatedBytes() -% p.cycle.large_alloc_at_end
    is_large_triggered := large_since > (p.cycle.large_live_after >> 1) && large_since > LargeTriggerMinBytes
    // 1. The nursery collection, every survivor promoted (NU6).
    _ = self.CollectWith(a, mut *p, mut *r, true) else {
        return false
    }
    if self.BlockCount() != 0 || (p.agent_cx.flags & cx.FlagIntegrity) != 0 {
        return false
    }
    p.cycle.large_triggered = is_large_triggered
    p.cycle.assist_alloc = self.AssistAllocatedBytes(&*p)
    // 3. The mark epoch; old cells placed from here go to fresh blocks (IM6) and carry it (OS7).
    p.cycle.c_epoch = NextEpoch(p.cycle.c_epoch)
    p.old.BeginMarking(p.c, mut *p.bt, p.cycle.c_epoch)
    p.large.sweep_epoch = p.cycle.c_epoch
    // 2. Evacuation candidates (OS9), ranked by the live counts step 4 clears; after BeginMarking, so no cell is placed
    // in a candidate (its holes were retired and the recycled list dropped).
    // : skip evacuation candidate selection on purely large-triggered cycles (non-full, non-evacuate-all, old not due)
    // so freshly promoted blocks do not allocate 2 MiB EvacSlots or delay large-object reclamation with evac slices.
    if is_large_triggered && !old_due && !p.cycle.ev.full && (p.agent_cx.stress & StressEvacuateAll) == 0 {
        p.cycle.ev.cands.Clear()
        p.cycle.ev.slots.list.Clear()
        p.cycle.ev.slots.on = false
        p.cycle.ev.walk = false
    } else {
        p.cycle.SelectCandidates(&*p.bt, p.agent_cx.stress)
    }
    // 4. The agent's mark bitmaps, live counts and rescan flags (IM3, IM7, BR3).
    ResetMarkState(&*p.bt, p.cycle.owner)
    p.cycle.weak.ClearForCycle()
    p.cycle.fallbacks_at_start = p.bctx.SatbRescanFallbackCount()
    p.cycle.may_rescan = false
    p.cycle.final_retries = 0
    // 5. The roots' old referents marked and pushed (RT1's full scope: stacks, `cx.pending`, handles, `Global`s,
    // realm and trusted words).
    var s0 := sync.EngineSync.New()
    active_pub := if pgc := p.cycle.pub_gc { pgc.proto.ActiveCycle(mut s0) } else { u32(0) }
    p.cycle.pub_report_cycle = active_pub
    p.cycle.pub_report_needed = false
    if active_pub != 0 {
        p.cycle.pub_noticed_cycle = active_pub
        p.agent_cx.barrier_state = p.agent_cx.barrier_state | barrier.BarrierStatePublicMark
        p.bctx.SetPublicCycle(true)
    }
    var m := Marker(c: p.c, bt: &*p.bt, layouts: p.layouts, work: mut p.cycle.work, slots: mut p.cycle.ev.slots, weak: mut p.cycle.weak, epoch: p.cycle.c_epoch, pub_gc: p.cycle.pub_gc, pub_cycle: active_pub, skip_private: false, refused: 0, unsized: 0, traced: 0)
    var walked := true
    _ = ScanVmStack(&*p.agent_cx, mut *r.vs, r.code_table, mut m) else {
        walked = false
    }
    _ = ScanPending(mut *p.agent_cx, mut m)
    _ = ScanSource(mut *r.source, ScanScope.Full, mut m)
    out := MarkOut(refused: m.refused, unsized: m.unsized, traced: m.traced)
    p.cycle.Absorb(out)
    if !walked {
        // A broken VM stack (L2-15's errors) hides roots: the next safepoint ends the agent (G1).
        p.agent_cx.flags = p.agent_cx.flags | cx.FlagIntegrity
    }
    // 6. Marking on (CT6.5).
    var s := sync.EngineSync.New()
    if Flagged(&*p.agent_cx) {
        return false
    }
    p.cycle.phases.Set(mut s, PhaseMarking)
    p.agent_cx.barrier_state = p.agent_cx.barrier_state | barrier.BarrierStatePrivateMark
    return true
}

/// A marker's counts, taken out before the cycle state it borrowed is written.
struct MarkOut {
    refused: u32
    unsized: u32
    traced: u64
}

/// Adds a marker's counts to the cycle's.
OldCycle.Absorb(mut self, out: MarkOut) {
    self.c_stats.refused = self.c_stats.refused +% out.refused
    self.c_stats.unsized = self.c_stats.unsized +% out.unsized
    self.c_stats.traced = self.c_stats.traced +% out.traced
    if out.refused != 0 {
        self.may_rescan = true
    }
}

/// Clears the mark bitmap, the live count and the `rescan` flag of every old-private and mixed block of agent
/// `owner` (IM3: per agent at its cycle's start; helpers will do it concurrently before the pause, L2-17).
ResetMarkState(bt: &trusted.BlockTable, owner: u32) {
    blocks := bt.CommittedLen()
    var b: u32 = 0
    for b < blocks {
        b = bt.NextOwnBlock(b, blocks)
        if b >= blocks {
            break
        }
        sf := bt.LoadStateFlags(b)
        if IsAgentOld(bt, b, sf.state, owner) {
            _ = bt.ClearMarkBitmap(b)
            _ = bt.StoreLiveBytes(b, 0)
            if (sf.flags & trusted.BlockFlagRescan) != 0 {
                _ = bt.FetchAndFlags(b, 0xFF ^ trusted.BlockFlagRescan)
            }
        }
        b = b +% 1
    }
}

/// Unified SATB sink routing private entries to `work` (skipping `BlockStateMixed && GcPublic` to `pub_gc`) and
/// public entries to `pub_gc.work` (`BR3`, `PC3`, `H8`).
view struct SatbRouteSink {
    c: &cage.Cage
    bt: &trusted.BlockTable
    work: mut trusted.MarkWorklist
    pub_gc: ?&PublicGC
    pub_cycle: u32
    is_public: bool
    open: bool
}

impl barrier.MarkWorklist for SatbRouteSink {
    Push(mut self, idx: u32): bool {
        if self.is_public {
            if !self.open {
                return false
            }
            if pgc := self.pub_gc {
                var s := sync.EngineSync.New()
                pgc.proto.NotePubMark(mut s)
                ok := pgc.work.Push(idx)
                pgc.proto.NoteWork(mut s)
                return ok
            }
            return false
        }
        if self.bt.LoadState(idx >> 12) == trusted.BlockStateMixed && (self.bt.CellLoadGc(self.c, idx, cage.CellHeaderBytes) & cage.GcPublic) != 0 {
            if pgc := self.pub_gc {
                if self.pub_cycle != 0 {
                    _ = pgc.mixed.Mark(idx, self.pub_cycle)
                    var s := sync.EngineSync.New()
                    pgc.proto.NotePubMark(mut s)
                    ok := pgc.work.Push(idx)
                    pgc.proto.NoteWork(mut s)
                    return ok
                }
            }
            return true
        }
        if !self.open {
            return true
        }
        return self.work.Push(idx)
    }
}

/// BR3's drain into the marker: every logged entry classified, marked and pushed (a refused push flags its block).
/// A scratch list that cannot grow leaves entries unread, which the next pause that moves cells would see stale, so
/// the agent's integrity flag ends it at its next safepoint (G1).
DrainSatbToMarker(p: mut NurseryParts) {
    var s := sync.EngineSync.New()
    pub_c := if pgc := p.cycle.pub_gc { pgc.proto.ActiveCycle(mut s) } else { u32(0) }
    pub_active := pub_c != 0 && (p.agent_cx.barrier_state & barrier.BarrierStatePublicMark) != 0
    priv_open := p.cycle.phases.Current() == PhaseMarking || p.cycle.phases.Current() == PhaseFinal
    var private := SatbRouteSink(
        c: p.c,
        bt: &*p.bt,
        work: mut p.cycle.work,
        pub_gc: p.cycle.pub_gc,
        pub_cycle: pub_c,
        is_public: false,
        open: priv_open,
    )
    var public := SatbRouteSink(
        c: p.c,
        bt: &*p.bt,
        work: mut p.cycle.public_work,
        pub_gc: p.cycle.pub_gc,
        pub_cycle: pub_c,
        is_public: true,
        open: pub_active,
    )
    d := p.bctx.DrainSatb(mut *p.agent_cx, &*p.bt, mut p.cycle.scratch, mut private, mut public) else {
        p.agent_cx.flags = p.agent_cx.flags | cx.FlagIntegrity
        return
    }
    pushed := d.Pushed()
    rescanned := d.Rescanned()
    p.cycle.c_stats.satb_pushed = p.cycle.c_stats.satb_pushed +% pushed
    if rescanned != 0 {
        p.cycle.c_stats.refused = p.cycle.c_stats.refused +% rescanned
        p.cycle.may_rescan = true
        if pub_active {
            if pgc := p.cycle.pub_gc {
                pgc.proto.NoteWork(mut s)
            }
        }
    }
}

/// OS2 step 2 (OS13 rule 1): the SATB buffers drained, then up to `budget` cells traced.
/// True when the worklist is empty, so the final pause may run.
export MarkStep(p: mut NurseryParts, budget: u64): bool {
    DrainSatbToMarker(mut *p)
    if Flagged(&*p.agent_cx) {
        return false
    }
    var s := sync.EngineSync.New()
    active_pub := if pgc := p.cycle.pub_gc { pgc.proto.ActiveCycle(mut s) } else { u32(0) }
    var m := Marker(c: p.c, bt: &*p.bt, layouts: p.layouts, work: mut p.cycle.work, slots: mut p.cycle.ev.slots, weak: mut p.cycle.weak, epoch: p.cycle.c_epoch, pub_gc: p.cycle.pub_gc, pub_cycle: active_pub, skip_private: false, refused: 0, unsized: 0, traced: 0)
    empty := m.Drain(budget)
    out := MarkOut(refused: m.refused, unsized: m.unsized, traced: m.traced)
    p.cycle.Absorb(out)
    return empty
}

/// OS2 step 3, the final pause: no helper may be inside a packet (a busy helper sends the pause back to marking, at most
/// `MaxFinalRetries` times, then the pause waits for it: OS13 rule 2); the SATB buffers and the worklist drained, the `rescan`
/// blocks traced again (BR3); then marking off, the old allocator's holes retired so no cell is placed in a block
/// before it is swept (IM6), OS1's allocation count taken, and the agent's blocks queued for sweeping. Returns false
/// when a helper was busy and marking goes on.
export FinishMarking(p: mut NurseryParts): bool {
    if p.cycle.phases.Current() != PhaseMarking {
        return false
    }
    var s := sync.EngineSync.New()
    p.cycle.phases.Set(mut s, PhaseFinal)
    if p.cycle.phases.Busy(mut s) != 0 {
        if p.cycle.final_retries < MaxFinalRetries {
            // A helper's packet is running: back to concurrent marking, the pause retried at a later assist (OS2
            // step 3).
            p.cycle.final_retries = p.cycle.final_retries +% 1
            p.cycle.phases.Set(mut s, PhaseMarking)
            return false
        }
        // OS13 rule 2: past the retries the pause waits for the packets running to end (bounded, OS3); no helper starts
        // one now, since each reads the final phase after announcing itself (Dekker, phases.mk).
        for p.cycle.phases.Busy(mut s) != 0 {
            atomic.Pause()
        }
    }
    DrainSatbToMarker(mut *p)
    if Flagged(&*p.agent_cx) {
        return false
    }
    rescan := p.cycle.may_rescan || p.bctx.SatbRescanFallbackCount() != p.cycle.fallbacks_at_start
    active_pub := if pgc := p.cycle.pub_gc { pgc.proto.ActiveCycle(mut s) } else { u32(0) }
    var m := Marker(c: p.c, bt: &*p.bt, layouts: p.layouts, work: mut p.cycle.work, slots: mut p.cycle.ev.slots, weak: mut p.cycle.weak, epoch: p.cycle.c_epoch, pub_gc: p.cycle.pub_gc, pub_cycle: active_pub, skip_private: false, refused: 0, unsized: 0, traced: 0)
    _ = m.Drain(Unbounded)
    var rescanned: u32 = 0
    if rescan || m.refused != 0 {
        rescanned = m.Rescan(p.cycle.owner)
    }
    rescanned = rescanned +% RunWeakMarkingAndClearing(p.c, &*p.bt, p.layouts, &*p.agent_cx, p.cycle.owner, mut m, rescan)
    out := MarkOut(refused: m.refused, unsized: m.unsized, traced: m.traced)
    p.cycle.Absorb(out)
    p.cycle.c_stats.rescanned = p.cycle.c_stats.rescanned +% rescanned
    if p.cycle.c_stats.unsized != 0 {
        // A reference named no sizable cell: the heap is corrupt, so the next safepoint ends the agent (G1).
        p.agent_cx.flags = p.agent_cx.flags | cx.FlagIntegrity
        return false
    }
    p.agent_cx.barrier_state = p.agent_cx.barrier_state & (0xFFFF_FFFF ^ barrier.BarrierStatePrivateMark)
    p.old.RetireCursors(p.c, mut *p.bt)
    if pgc := p.cycle.pub_gc {
        if p.cycle.pub_report_cycle != 0 {
            pgc.SlotMarkReported(mut s, p.cycle.pub_slot, p.cycle.pub_report_cycle)
        }
        if p.cycle.weak.wk7_pending.Len() > 0 {
            p_phase := pgc.proto.Phase(mut s)
            cur_c := pgc.proto.Cycle(mut s)
            // WK7: if public marking is still running (or entering WeakWait), hold sweeping in `PhaseWk7Wait`
            // and keep newly promoted/large cells allocation-black until resolved; otherwise resolve immediately
            // using the now-final public marks before local large/old sweeping runs.
            if active_pub != 0 && p_phase != PubPhaseWeakClear && p_phase != PubPhaseSweeping && p_phase != PubPhaseIdle {
                p.old.SetMarkingHold(true)
                p.large.SetMarkingHold(true)
                p.cycle.phases.Set(mut s, PhaseWk7Wait)
                return true
            }
            wake_c := if cur_c != 0 { cur_c } else { p.cycle.pub_report_cycle }
            if wake_c != 0 {
                var wm := Marker(
                    c: p.c,
                    bt: &*p.bt,
                    layouts: p.layouts,
                    work: mut p.cycle.work,
                    slots: mut p.cycle.ev.slots,
                    weak: mut p.cycle.weak,
                    epoch: p.cycle.c_epoch,
                    pub_gc: some(pgc),
                    pub_cycle: wake_c,
                    skip_private: false,
                    refused: 0,
                    unsized: 0,
                    traced: 0,
                )
                woken := StepWk7Wake(p.c, &*p.bt, p.cycle.owner, mut wm, pgc, wake_c)
                p.cycle.Absorb(MarkOut(refused: wm.refused, unsized: wm.unsized, traced: wm.traced))
                if woken != 0 {
                    var g := pgc.coord.Lock()
                    g.Mut().stats.wk7_woken = g.Ref().stats.wk7_woken +% woken
                    g.Unlock()
                }
            }
        }
    }
    FinishMarkingPostWeak(mut *p, mut s)
    return true
}

FinishMarkingPostWeak(p: mut NurseryParts, s: mut sync.EngineSync) {
    // Retire any OldAllocator cursors opened during PhaseWk7Wait while marking_hold is still active so QueueSweep
    // never schedules an open mutator/promotion block alongside unmarked PhaseEvacuating placements!
    p.old.RetireCursors(p.c, mut *p.bt)
    // OS8 here, before any large cell is placed unmarked: the large cells this marking left unmarked are freed.
    freed_large := p.large.SweepUnmarkedWithIds(p.c, p.tbl, mut *p.bt, mut p.cycle.walk_ids)
    p.cycle.large_alloc_at_end = p.large.PrivateAllocatedBytes()
    p.cycle.large_live_after = p.large.LiveBytes()
    p.old.SetMarkingHold(false)
    p.large.SetMarkingHold(false)
    p.bctx.DropReclaimedCards(&*p.bt)
    p.cycle.c_stats.freed_large = p.cycle.c_stats.freed_large +% freed_large
    p.cycle.alloc_at_end = p.old.AllocatedBytes()
    p.cycle.c_markings = p.cycle.c_markings +% 1
    // OS9's final cut, then the sweep queue without the candidates left; OS2 step 4 while any is left (OS10).
    left := p.cycle.KeepCandidates(&*p.bt, p.agent_cx.stress)
    p.cycle.QueueSweep(&*p.bt)
    if left != 0 {
        p.agent_cx.barrier_state = p.agent_cx.barrier_state | barrier.BarrierStateEvacuating
        p.cycle.phases.Set(mut *s, PhaseEvacuating)
    } else {
        p.cycle.ev.slots.on = false
        p.cycle.phases.Set(mut *s, PhaseSweeping)
    }
}

/// OS13 charges mutator placements. A promotion keeps the nursery placement's original credit.
Nursery.AssistAllocatedBytes(&self, p: &NurseryParts): u64 {
    return self.n_allocated +% (p.old.AllocatedBytes() -% p.old.o_promotion_bytes) +% p.old.pinned_credit.bytes +% p.large.l_private_allocated
}

/// Preserve excess credit across safepoints and compare wrapping counts like OS1.
OldCycle.AssistBudget(mut self, allocated: u64): u64 {
    return self.AssistBudgetWithBounds(allocated, AssistFloorCells, AssistCells)
}

/// Preserve excess credit across safepoints with caller-selected `[floor, cap]` assist bounds .
OldCycle.AssistBudgetWithBounds(mut self, allocated: u64, floor: u64, cap: u64): u64 {
    cells := (allocated -% self.assist_alloc) / AssistBytesPerCell
    if cells > cap {
        self.assist_alloc = self.assist_alloc +% (cap *% AssistBytesPerCell)
        return cap
    }
    self.assist_alloc = allocated
    return if cells < floor { floor } else { cells }
}

GreyPublicRoots[S: RootSource](p: mut NurseryParts, r: mut NurseryRoots[S], pgc: &PublicGC, pub_cycle: u32) {
    var m := Marker(
        c: p.c,
        bt: &*p.bt,
        layouts: p.layouts,
        work: mut p.cycle.public_work,
        slots: mut p.cycle.ev.slots,
        weak: mut p.cycle.weak,
        epoch: p.cycle.c_epoch,
        pub_gc: some(pgc),
        pub_cycle: pub_cycle,
        skip_private: true,
        refused: 0,
        unsized: 0,
        traced: 0,
    )
    _ = ScanVmStack(&*p.agent_cx, mut *r.vs, r.code_table, mut m) else {}
    _ = ScanPending(mut *p.agent_cx, mut m)
    _ = ScanSource(mut *r.source, ScanScope.Full, mut m)
}

StepWk7Wait(p: mut NurseryParts, pgc: &PublicGC, cur_c: u32, p_phase: u32, pub_marking_active: bool, s: mut sync.EngineSync) {
    if p.cycle.phases.Current() != PhaseWk7Wait {
        return
    }
    if cur_c != 0 && p.cycle.weak.wk7_pending.Len() > 0 {
        var m := Marker(
            c: p.c,
            bt: &*p.bt,
            layouts: p.layouts,
            work: mut p.cycle.work,
            slots: mut p.cycle.ev.slots,
            weak: mut p.cycle.weak,
            epoch: p.cycle.c_epoch,
            pub_gc: some(pgc),
            pub_cycle: cur_c,
            skip_private: false,
            refused: 0,
            unsized: 0,
            traced: 0,
        )
        woken := StepWk7Wake(p.c, &*p.bt, p.cycle.owner, mut m, pgc, cur_c)
        out := MarkOut(refused: m.refused, unsized: m.unsized, traced: m.traced)
        p.cycle.Absorb(out)
        if woken != 0 {
            var g := pgc.coord.Lock()
            g.Mut().stats.wk7_woken = g.Ref().stats.wk7_woken +% woken
            g.Unlock()
        }
    }
    cycle_advanced := cur_c != 0 && p.cycle.pub_report_cycle != 0 && cur_c != p.cycle.pub_report_cycle
    if !pub_marking_active || p_phase == PubPhaseWeakClear || p_phase == PubPhaseSweeping || p_phase == PubPhaseIdle || cycle_advanced {
        clear_c := if cycle_advanced { p.cycle.pub_report_cycle } else { cur_c }
        if clear_c != 0 && p.cycle.pub_weak_cleared_cycle != clear_c && !cycle_advanced {
            cleared := ClearDeadPublicWeakInHeap(p.c, &*p.bt, p.layouts, &*p.agent_cx, mut p.cycle.weak, p.cycle.owner, pgc, clear_c, false)
            if cleared != 0 {
                var g := pgc.coord.Lock()
                g.Mut().stats.wk7_cleared = g.Ref().stats.wk7_cleared +% cleared
                g.Unlock()
            }
            p.cycle.pub_weak_cleared_cycle = clear_c
        } else {
            p.cycle.weak.wk7_pending.Clear()
        }
        if p_phase == PubPhaseWeakClear && cur_c != 0 {
            pgc.SlotAckWeakClear(mut *s, p.cycle.pub_slot, cur_c)
        }
        FinishMarkingPostWeak(mut *p, mut *s)
    }
}

/// Synchronizes this agent with an attached cluster `PublicGC` at safepoints or parked helper scans (`PC1`, `PC4`,
/// `WK7`, `PC6` mixed-block sweep).
export SyncPublicCycle[S: RootSource](p: mut NurseryParts, r: mut NurseryRoots[S]) {
    pgc := p.cycle.pub_gc else {
        return
    }
    var s := sync.EngineSync.New()
    fw := pgc.proto.FlagWord(mut s)
    pub_active := (fw & 1) != 0
    if pub_active {
        c := fw >> 1
        p.agent_cx.barrier_state = p.agent_cx.barrier_state | barrier.BarrierStatePublicMark
        p.bctx.SetPublicCycle(true)
        if p.cycle.pub_noticed_cycle != c {
            p.cycle.pub_noticed_cycle = c
            p.cycle.pub_report_needed = true
            GreyPublicRoots(mut *p, mut *r, pgc, c)
        }
    } else {
        p.agent_cx.barrier_state = p.agent_cx.barrier_state & (0xFFFF_FFFF ^ barrier.BarrierStatePublicMark)
        p.bctx.SetPublicCycle(false)
        p.cycle.pub_report_needed = false
    }
    p_phase := pgc.proto.Phase(mut s)
    cur_c := pgc.proto.Cycle(mut s)
    if p_phase == PubPhaseDrainRound && cur_c != 0 {
        round := pgc.proto.DrainRound(mut s)
        if pgc.SlotNeedsAck(mut s, p.cycle.pub_slot, cur_c, round) {
            DrainSatbToMarker(mut *p)
            pgc.SlotAckDrainRound(mut s, p.cycle.pub_slot, cur_c, round)
        }
    }
    if p_phase == PubPhaseWeakWait && cur_c != 0 {
        wround := pgc.proto.WeakWakeRound(mut s)
        if pgc.SlotNeedsWeakWakeAck(mut s, p.cycle.pub_slot, cur_c, wround) {
            DrainSatbToMarker(mut *p)
            StepWk7Wait(mut *p, pgc, cur_c, p_phase, pub_active, mut s)
            pgc.SlotAckWeakWakeRound(mut s, p.cycle.pub_slot, cur_c, wround)
        }
    } else if p.cycle.phases.Current() == PhaseWk7Wait && p_phase != PubPhaseWeakClear {
        StepWk7Wait(mut *p, pgc, cur_c, p_phase, pub_active, mut s)
    }
    if p_phase == PubPhaseWeakClear && cur_c != 0 {
        if pgc.SlotNeedsWeakClear(mut s, p.cycle.pub_slot, cur_c) || p.cycle.phases.Current() == PhaseWk7Wait {
            in_wait := p.cycle.phases.Current() == PhaseWk7Wait
            if in_wait && p.cycle.weak.wk7_pending.Len() > 0 {
                var wm := Marker(
                    c: p.c,
                    bt: &*p.bt,
                    layouts: p.layouts,
                    work: mut p.cycle.work,
                    slots: mut p.cycle.ev.slots,
                    weak: mut p.cycle.weak,
                    epoch: p.cycle.c_epoch,
                    pub_gc: some(pgc),
                    pub_cycle: cur_c,
                    skip_private: false,
                    refused: 0,
                    unsized: 0,
                    traced: 0,
                )
                woken := StepWk7Wake(p.c, &*p.bt, p.cycle.owner, mut wm, pgc, cur_c)
                p.cycle.Absorb(MarkOut(refused: wm.refused, unsized: wm.unsized, traced: wm.traced))
                if woken != 0 {
                    var g := pgc.coord.Lock()
                    g.Mut().stats.wk7_woken = g.Ref().stats.wk7_woken +% woken
                    g.Unlock()
                }
            }
            if p.cycle.pub_weak_cleared_cycle != cur_c {
                cleared := ClearDeadPublicWeakInHeap(p.c, &*p.bt, p.layouts, &*p.agent_cx, mut p.cycle.weak, p.cycle.owner, pgc, cur_c, !in_wait)
                if cleared != 0 {
                    var g := pgc.coord.Lock()
                    g.Mut().stats.wk7_cleared = g.Ref().stats.wk7_cleared +% cleared
                    g.Unlock()
                }
                p.cycle.pub_weak_cleared_cycle = cur_c
            }
            if p.cycle.phases.Current() == PhaseWk7Wait {
                FinishMarkingPostWeak(mut *p, mut s)
            }
            pgc.SlotAckWeakClear(mut s, p.cycle.pub_slot, cur_c)
        }
    }
    if p_phase == PubPhaseSweeping && cur_c != 0 {
        if p.cycle.pub_mixed_swept_cycle != cur_c || pgc.SlotNeedsMixedSweep(mut s, p.cycle.pub_slot, cur_c) {
            if p.cycle.pub_mixed_swept_cycle != cur_c {
                _ = SweepMixedPublicCellsWithIds(p.c, mut *p.bt, p.layouts, mut p.cycle.pub_starts, pgc, p.cycle.owner, mut p.cycle.walk_ids)
                p.cycle.pub_mixed_swept_cycle = cur_c
            }
            pgc.SlotAckMixedSweep(mut s, p.cycle.pub_slot, cur_c)
        }
    }
}

/// Marks cluster/agent shape trees referenced by any cell sitting in `self`'s nursery blocks so `S20` never
/// reclaims shapes held only by unpromoted nursery cells during an active public cycle (`01 S20`, `02 NU6`).
Nursery.MarkPublicShapes(&self, p: &NurseryParts) {
    pgc := p.cycle.pub_gc else {
        return
    }
    var s := sync.EngineSync.New()
    ph := pgc.proto.Phase(mut s)
    if ph == PubPhaseIdle || ph == PubPhaseSweeping {
        return
    }
    c := pgc.proto.Cycle(mut s)
    if c == 0 {
        return
    }
    ph2 := pgc.proto.Phase(mut s)
    if ph2 == PubPhaseIdle || ph2 == PubPhaseSweeping {
        return
    }
    blks := self.blocks.Items()
    for bi in 0..blks.Len() {
        b := blks[bi]
        base := b *% trusted.GranulesPerBlock
        end := if b == self.open { self.OpenTop(&*p.agent_cx) } else { base +% trusted.GranulesPerBlock }
        var idx := base
        for idx < end {
            hdr := p.bt.ReadCell(p.c, idx, cage.CellHeaderBytes) else {
                break
            }
            plan := p.layouts.Plan(&hdr, idx, end) else {
                break
            }
            gran := Trunc[u32](plan.bytes >> 3)
            if gran == 0 || gran > end -% idx {
                break
            }
            if !plan.filler {
                sid := hdr.U32(cage.OffShapeId)
                if sid >= trusted.FirstDynamicShapeId {
                    pgc.MarkShapeTree(p.c, &*p.bt, p.layouts.shapes, sid, c)
                }
            }
            idx = idx +% gran
        }
    }
}

/// Runs a parked agent's pending public-collector work (`PC1` full local mark report, `PC4` SATB flush, `WK7` wake/clear,
/// or `PC6` mixed sweep) while a helper holds `AgentSlot.TryClaim` (`A25`).
export Nursery.DriveParkedPublicStep[S: RootSource](mut self, a: &Arena, p: mut NurseryParts, r: mut NurseryRoots[S]) {
    if !barrier.MayCollect(&*p.agent_cx) {
        return
    }
    self.MarkPublicShapes(&*p)
    SyncPublicCycle(mut *p, mut *r)
    pgc := p.cycle.pub_gc else {
        return
    }
    var s := sync.EngineSync.New()
    c := pgc.proto.ActiveCycle(mut s)
    if c != 0 && pgc.SlotNeedsReport(mut s, p.cycle.pub_slot, c) {
        if p.cycle.phases.Current() == PhaseMarking {
            _ = MarkStep(mut *p, Unbounded)
            _ = FinishMarking(mut *p)
        }
        if pgc.SlotNeedsReport(mut s, p.cycle.pub_slot, c) {
            _ = self.RunOldCycle(a, mut *p, mut *r)
        }
        SyncPublicCycle(mut *p, mut *r)
    }
}

/// The agent's old-space duties at a safepoint (or a standalone slow path) (OS1, OS2, OS13 rule 1, IM6): while marking, an assist,
/// and the final pause once the worklist is empty; while sweeping, a few blocks swept on demand; when idle and OS1's
/// trigger is due, the start pause. True when a collection ran (the start pause's), so the caller rereads its
/// cursors.
export Nursery.DriveOldSpace[S: RootSource](mut self, a: &Arena, p: mut NurseryParts, r: mut NurseryRoots[S]): bool {
    if !barrier.MayCollect(&*p.agent_cx) {
        return false
    }
    self.MarkPublicShapes(&*p)
    SyncPublicCycle(mut *p, mut *r)
    ph := p.cycle.phases.Current()
    if ph == PhaseMarking {
        large_since := p.large.PrivateAllocatedBytes() -% p.cycle.large_alloc_at_end
        allocated := if self.attached { self.AssistAllocatedBytes(&*p) } else { u64(0) }
        high_debt := self.attached && (allocated -% p.cycle.assist_alloc) >= FastAssistDebtBytes
        fast_large := p.cycle.large_triggered || large_since > LargeTriggerMinBytes || high_debt
        cap := if fast_large { LargeAssistCells } else { AssistCells }
        floor := if p.cycle.large_triggered || large_since > LargeTriggerMinBytes { LargeAssistFloorCells } else { AssistFloorCells }
        var budget := cap
        if self.attached {
            budget = p.cycle.AssistBudgetWithBounds(allocated, floor, cap)
        }
        if MarkStep(mut *p, budget) {
            if FinishMarking(mut *p) && fast_large && p.cycle.phases.Current() == PhaseSweeping && p.cycle.pending.Len() <= LargeSweepInlineMaxBlocks {
                SweepSome(mut *p, LargeSweepInlineMaxBlocks)
            }
            if p.cycle.phases.Current() == PhaseIdle {
                p.cycle.large_triggered = false
            }
        }
        return false
    }
    if ph == PhaseWk7Wait {
        return false
    }
    if ph == PhaseEvacuating {
        // OS10: a slice; its nursery collection moved the cursors.
        _ = self.EvacuateSlice(a, mut *p, mut *r, SliceBytes)
        return true
    }
    if ph == PhaseSweeping {
        sweep_n := if p.cycle.large_triggered || p.cycle.pending.Len() >= 32 { LargeSweepInlineMaxBlocks } else { SweepBlocksPerSlowPath }
        SweepSome(mut *p, sweep_n)
        if p.cycle.phases.Current() == PhaseIdle {
            p.cycle.large_triggered = false
        }
        return false
    }
    if ph == PhaseIdle && p.cycle.LocalDue(&*p.old, some(&*p.large), p.agent_cx.stress) {
        if !self.StartMarking(a, mut *p, mut *r) {
            return false
        }
        // : a large-triggered cycle with a small promoted live set (<= LargeAssistCells) drains marking
        // immediately in the same safepoint so dead large allocations are swept right away instead of keeping
        // new large allocations black across subsequent iterations. Preserve active marking windows under StressMarkingAlways.
        if p.cycle.large_triggered && (p.agent_cx.stress & StressMarkingAlways) == 0 {
            if MarkStep(mut *p, LargeAssistCells) {
                if FinishMarking(mut *p) && p.cycle.phases.Current() == PhaseSweeping && p.cycle.pending.Len() <= LargeSweepInlineMaxBlocks {
                    SweepSome(mut *p, LargeSweepInlineMaxBlocks)
                }
                if p.cycle.phases.Current() == PhaseIdle {
                    p.cycle.large_triggered = false
                }
            }
        }
        return true
    }
    return false
}

/// BR3's drain at a safepoint while marking (private or public).
export SafepointDrain(p: mut NurseryParts) {
    ph := p.cycle.phases.Current()
    if ph == PhaseMarking || (p.agent_cx.barrier_state & barrier.BarrierStatePublicMark) != 0 {
        DrainSatbToMarker(mut *p)
    }
}

/// A whole old-space cycle at once: a running one finished, then the start pause, marking to the end, the final pause,
/// every candidate evacuated without a budget and every block swept. What OS11's full collection reuses and what tests
/// drive. False when the start pause could not run.
export Nursery.RunOldCycle[S: RootSource](mut self, a: &Arena, p: mut NurseryParts, r: mut NurseryRoots[S]): bool {
    self.FinishCycle(a, mut *p, mut *r)
    if !self.StartMarking(a, mut *p, mut *r) {
        return false
    }
    if !MarkStep(mut *p, Unbounded) || !FinishMarking(mut *p) {
        return false
    }
    self.FinishEvacuation(a, mut *p, mut *r)
    if Flagged(&*p.agent_cx) {
        return false
    }
    FinishSweep(mut *p)
    return true
}

/// OS7 for the cells a nursery collection promoted in place while marking (pinned survivors, ML5's last resort):
/// the promotion cleared their block's mark bitmap, so each is marked black with its lines and counted live.
BlackenPinned(p: mut NurseryParts, pinned: []u32, hold: bool) {
    if (p.agent_cx.barrier_state & barrier.BarrierStatePrivateMark) == 0 && !hold {
        return
    }
    for idx in pinned {
        hdr := p.bt.ReadCell(p.c, idx, cage.CellHeaderBytes) else {
            continue
        }
        plan := OldPlan(p.layouts, &*p.bt, &hdr, idx) else {
            continue
        }
        _ = p.bt.MarkGranuleAtomic(idx)
        _ = p.bt.MarkCellLines(idx, plan.bytes, p.cycle.c_epoch)
        _ = p.bt.AddLiveBytes(idx >> 12, Trunc[u32](plan.bytes))
    }
}

/// Retires the allocator's open holes (a filler over each one's rest, AL2), so its next cell takes a recycled block
/// or a fresh one; the start pause and the final pause call it (IM6).
OldAllocator.RetireCursors(mut self, c: &cage.Cage, bt: mut trusted.BlockTable) {
    if self.has_active {
        FillHoleTail(c, mut *bt, &self.active, false)
        self.has_active = false
    }
    if self.has_overflow {
        FillHoleTail(c, mut *bt, &self.overflow, false)
        self.has_overflow = false
    }
}

/// The start pause's part of the old allocator (IM6, OS7): its holes retired and its recycled blocks dropped (each
/// is swept again for the new epoch before it is reused), and `epoch` the one its black cells' lines carry.
OldAllocator.BeginMarking(mut self, c: &cage.Cage, bt: mut trusted.BlockTable, epoch: u8) {
    self.RetireCursors(c, mut *bt)
    self.recycled.Clear()
    self.o_sweep_epoch = epoch
}
