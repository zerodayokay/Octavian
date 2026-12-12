// Why: fragmented old-space blocks must be selected for evacuation within a bounded live-byte budget while tracking incoming slots from the mutator and collector.
// What: EvacStats, EvacBudgetBytes, EvacLiveMaxBytes, SliceBytes, DefaultEvacSlots, OldCycle.EvacStats, OldCycle.SetEvacBudget, and OldCycle.CandidateCount.
// How: ranks movable old-private blocks under half live at the start pause (or all movable blocks under full collection or evacuate-all), records incoming traced slots alongside the barrier's evacuation set, and drops any candidate whose slot list overflows or that acquires a pinned cell.

import barrier
import cage
import oct_base.sync
import trusted

// Evacuation candidates and their slot records. At the start pause the agent's old-private blocks are ranked
// pause the agent's old-private blocks are ranked by their live bytes, which are the last marking's plus what was
// placed since (IM7: the allocator counts each placement); blocks under half live become candidates, emptiest first,
// until their live bytes reach the cycle's budget. `evacuate-all` (HV2) and a full collection (OS11) take every
// movable block instead, and the final pause keeps, for a full collection, those this marking found under half live.
// While a budgeted cycle runs, the marker and the copier record each traced slot of an old cell that refers into a
// candidate (OS2 step 2, OS9, NU4), and the barrier records the mutator's stores into its own set (BR2 (b)); a full
// list drops the target's block from the candidates (BR3), so no slot is lost.
//
// OCT: the barrier keeps one evacuation set per agent that halo cannot clear directly, so halo keeps its own
// list for the slots it records and reads the barrier's without mutating it. Prototype pins exclude a block
// from selection and can drop a selected block before it evacuates.

/// OS9's budget: the candidates' live bytes per cycle (4 MiB, a target).
export const EvacBudgetBytes: u64 = 4 << 20

/// OS9's threshold: a block becomes a candidate while its live bytes are under half the block (50%, a target).
export const EvacLiveMaxBytes: u64 = cage.BlockSize >> 1

/// OS10's bound on one slice: the live bytes it copies at most, standing for the 1 ms pause target (a target).
export const SliceBytes: u64 = 1 << 20

/// The slot records halo keeps per budgeted cycle: one per 16 bytes of the budget, enough for cells of two words that
/// hold two references each (8 bytes a record, so 2 MiB, reserved at the first budgeted cycle with a candidate; a
/// target). A fuller list drops candidates (BR3), so a heap denser in references evacuates less.
export const DefaultEvacSlots: int = Cast[int](EvacBudgetBytes >> 4)

/// The live-byte buckets OS9 ranks blocks by: 32 buckets of 512 bytes cover the half block a candidate may hold.
const RankBuckets: int = 32
const RankShift: u64 = 9

/// What the cycles' evacuations have done (provisional counters for tests and HW's statistics).
export struct EvacStats {
    /// Slices run (OS10).
    export slices: u32
    /// Candidates chosen at start pauses, and blocks evacuated and freed.
    export candidates: u32
    export evacuated: u32
    /// Candidates dropped: a pinned cell, a full slot list, old space full, or over half live at the final pause.
    export dropped: u32
    /// Otherwise eligible blocks excluded for prototype pins, counted once per cycle.
    export prototype_pinned: u32
    /// Cells moved and their bytes.
    export moved: u32
    export moved_bytes: u64
    /// References rewritten through slot records, root words and the walk.
    export rewritten: u64
    /// References into an evacuated block that named no moved cell (none in a sound heap).
    export unforwarded: u32
}

const NoEvacStats: EvacStats = EvacStats(candidates: 0, slices: 0, evacuated: 0, dropped: 0, prototype_pinned: 0, moved: 0, moved_bytes: 0, rewritten: 0, unforwarded: 0)

/// Halo's slot records of a budgeted cycle (OS9): `(holder << 32) | byte offset`, holder the cell's cage index. Filled
/// only while `on`; the list's capacity is reserved once, so no record allocates.
view struct EvacSlots {
    list: List[u64]
    cap: int
    on: bool
}

/// Records slot `off` of cell `holder`, which refers to `target` in a candidate block; a full list drops the target's
/// block from the candidates instead (BR3).
EvacSlots.Note(mut self, bt: &trusted.BlockTable, holder: u32, off: u64, target: u32) {
    if !self.on {
        return
    }
    if self.list.Len() < self.cap {
        self.list.Push((u64(holder) << 32) | (off & 0xFFFF_FFFF)) else {
            _ = bt.FetchAndFlags(target >> 12, 0xFF ^ trusted.BlockFlagEvacCandidate)
        }
        return
    }
    _ = bt.FetchAndFlags(target >> 12, 0xFF ^ trusted.BlockFlagEvacCandidate)
}

/// Records slot `off` of old cell `holder` when `target` lies in a candidate block (one descriptor load).
EvacSlots.NoteIfCandidate(mut self, bt: &trusted.BlockTable, holder: u32, off: u64, target: u32) {
    if self.on && (bt.LoadStateFlags(target >> 12).flags & trusted.BlockFlagEvacCandidate) != 0 {
        self.Note(bt, holder, off, target)
    }
}

/// A cycle's evacuation (OS9 to OS11): its candidate blocks, the slot records, the running slice's blocks as a bitmap
/// by block number and as a list, the slice's moves as `(old << 32) | new`, and the mode.
view struct Evacuation {
    cands: List[u32]
    slots: EvacSlots
    from: List[u64]
    batch: List[u32]
    moves: List[u64]
    /// The slice rewrites holders by walking the agent's old cells (evacuate-all, OS11), not by slot records.
    walk: bool
    /// A full collection (OS11) is running: every movable block is a provisional candidate.
    full: bool
    ev_stats: EvacStats
}

/// No candidates, nothing recorded.
NewEvacuation(a: &Arena): Evacuation from a {
    return Evacuation(
        cands: List[u32].New(a),
        slots: EvacSlots(list: List[u64].New(a), cap: 0, on: false),
        from: List[u64].New(a),
        batch: List[u32].New(a),
        moves: List[u64].New(a),
        walk: false,
        full: false,
        ev_stats: NoEvacStats,
    )
}

/// Gives the lists back to their arena.
Evacuation.Done(self) {
    Evacuation(cands, slots, from, batch, moves, walk, full, ev_stats) := self
    _ = walk
    _ = full
    _ = ev_stats
    EvacSlots(list, cap, on) := slots
    _ = cap
    _ = on
    _ = list.Done()
    _ = cands.Done()
    _ = from.Done()
    _ = batch.Done()
    _ = moves.Done()
}

/// The evacuations' counters.
export OldCycle.EvacStats(&self): EvacStats {
    return self.ev.ev_stats
}

/// Sets OS9's budget of a budgeted cycle; 0 evacuates nothing (a test of the sweep alone). OS11 and `evacuate-all`
/// take every movable block whatever it is.
export OldCycle.SetEvacBudget(mut self, bytes: u64) {
    self.evac_budget = bytes
}

/// The candidates left in the running cycle.
export OldCycle.CandidateCount(&self): int {
    return self.ev.cands.Len()
}

/// True for an old-private block of agent `owner` that may move: not large, not pinned-only.
MovableBlock(bt: &trusted.BlockTable, b: u32, owner: u32): bool {
    sf := bt.LoadStateFlags(b)
    if sf.state != trusted.BlockStateOldPrivate || (sf.flags & (trusted.BlockFlagLarge | trusted.BlockFlagPinnedOnly)) != 0 {
        return false
    }
    return bt.GetDesc(b).owner == owner
}

/// OS9 at the start pause, before the live counts are cleared: flags the cycle's candidates (every movable block under
/// `evacuate-all` or a full collection, else the emptiest blocks under half live within the budget) and turns the slot
/// records on for a budgeted cycle. A list that cannot grow selects fewer blocks, which costs fragmentation only.
OldCycle.SelectCandidates(mut self, bt: &trusted.BlockTable, stress: u32) {
    self.ev.cands.Clear()
    self.ev.slots.list.Clear()
    self.ev.walk = self.ev.full || (stress & StressEvacuateAll) != 0
    if self.ev.walk {
        self.SelectAll(bt)
    } else {
        self.SelectByLive(bt)
    }
    n := Trunc[u32](self.ev.cands.Len())
    self.ev.ev_stats.candidates = self.ev.ev_stats.candidates +% n
    self.ev.slots.on = n != 0 && !self.ev.walk && self.ev.slots.Reserve()
    if n != 0 && !self.ev.walk && !self.ev.slots.on {
        // Budgeted rewriting cannot move a block without its collector slot records.
        for b in self.ev.cands.Items() {
            _ = bt.FetchAndFlags(b, 0xFF ^ trusted.BlockFlagEvacCandidate)
        }
        self.ev.cands.Clear()
        self.ev.ev_stats.dropped = self.ev.ev_stats.dropped +% n
    }
}

/// Reserves the slot list's capacity once; false when the arena cannot (the cycle then evacuates nothing). Capacity
/// only: no element is written, so the 2 MiB of a full budget's records stay untouched pages until records fill them,
/// and an agent whose cycles record few slots keeps a few resident pages instead of all 2 MiB for its lifetime.
EvacSlots.Reserve(mut self): bool {
    if self.cap == 0 {
        self.list.Reserve(DefaultEvacSlots) else {
            return false
        }
        self.cap = DefaultEvacSlots
    }
    return true
}

/// Every movable block of the agent (evacuate-all, OS11).
OldCycle.SelectAll(mut self, bt: &trusted.BlockTable) {
    blocks := bt.CommittedLen()
    var b: u32 = 0
    for b < blocks {
        b = bt.NextOwnBlock(b, blocks)
        if b >= blocks {
            break
        }
        if MovableBlock(bt, b, self.owner) {
            if bt.GetDesc(b).pinned_count == 0 {
                self.AddCandidate(bt, b)
            } else {
                self.CountPrototypePinned()
            }
        }
        b = b +% 1
    }
}

/// OS9's ranking in two passes, no sort: the live bytes of the blocks under half live summed per 512-byte bucket,
/// then the buckets taken emptiest first while the budget lasts, the last one block by block.
OldCycle.SelectByLive(mut self, bt: &trusted.BlockTable) {
    if self.evac_budget == 0 {
        return
    }
    var sums: [32]u64 = [0; 32]
    blocks := bt.CommittedLen()
    var b: u32 = 0
    for b < blocks {
        b = bt.NextOwnBlock(b, blocks)
        if b >= blocks {
            break
        }
        if MovableBlock(bt, b, self.owner) {
            desc := bt.GetDesc(b)
            live := u64(desc.live_bytes)
            if live < EvacLiveMaxBytes {
                if desc.pinned_count == 0 {
                    k := Cast[int](live >> RankShift)
                    sums[k] = sums[k] +% live
                } else {
                    self.CountPrototypePinned()
                }
            }
        }
        b = b +% 1
    }
    // The first bucket the budget does not cover whole, and the bytes left for it.
    var cut := RankBuckets
    var left := self.evac_budget
    for k in 0..RankBuckets {
        if sums[k] > left {
            cut = k
            break
        }
        left = left -% sums[k]
    }
    b = 0
    for b < blocks {
        b = bt.NextOwnBlock(b, blocks)
        if b >= blocks {
            break
        }
        if MovableBlock(bt, b, self.owner) {
            desc := bt.GetDesc(b)
            live := u64(desc.live_bytes)
            k := Cast[int](live >> RankShift)
            if desc.pinned_count == 0 && live < EvacLiveMaxBytes && k <= cut {
                if k < cut {
                    self.AddCandidate(bt, b)
                } else if live <= left {
                    left = left -% live
                    self.AddCandidate(bt, b)
                }
            }
        }
        b = b +% 1
    }
}

/// Accounts for a block excluded by a prototype pin.
OldCycle.CountPrototypePinned(mut self) {
    self.ev.ev_stats.prototype_pinned = self.ev.ev_stats.prototype_pinned +% 1
}

/// Flags block `b` a candidate and lists it.
OldCycle.AddCandidate(mut self, bt: &trusted.BlockTable, b: u32) {
    self.ev.cands.Push(b) else {
        return
    }
    _ = bt.FetchOrFlags(b, trusted.BlockFlagEvacCandidate)
}

/// The final pause's part (OS9, OS11): the candidates that lost their flag (a full slot list) are dropped; a full
/// collection keeps only the blocks this marking found under half live; every other dropped block loses its flag, so
/// the sweep queue, built after this, takes it. Returns the candidates left.
OldCycle.KeepCandidates(mut self, bt: &trusted.BlockTable, stress: u32): int {
    filter := self.ev.full && (stress & StressEvacuateAll) == 0
    items := self.ev.cands.ItemsMut()
    var kept := 0
    var dropped: u32 = 0
    var pinned: u32 = 0
    for j in 0..items.Len() {
        b := items[j]
        flagged := (bt.LoadStateFlags(b).flags & trusted.BlockFlagEvacCandidate) != 0
        desc := bt.GetDesc(b)
        if flagged && desc.pinned_count != 0 {
            pinned = pinned +% 1
        }
        if flagged && desc.pinned_count == 0 && (!filter || u64(desc.live_bytes) < EvacLiveMaxBytes) {
            items[kept] = b
            kept += 1
        } else {
            _ = bt.FetchAndFlags(b, 0xFF ^ trusted.BlockFlagEvacCandidate)
            dropped = dropped +% 1
        }
    }
    self.ev.cands.Truncate(kept)
    self.ev.ev_stats.dropped = self.ev.ev_stats.dropped +% dropped
    self.ev.ev_stats.prototype_pinned = self.ev.ev_stats.prototype_pinned +% pinned
    return kept
}

/// The end of a cycle's evacuation (OS2 step 4 to 5): every candidate left (dropped by a slice) loses its flag and
/// joins the sweep queue; the slot records stop; the evacuating bit clears (OS10) and sweeping starts.
EndEvacuation(p: mut NurseryParts) {
    for b in p.cycle.ev.cands.Items() {
        _ = p.bt.FetchAndFlags(b, 0xFF ^ trusted.BlockFlagEvacCandidate)
        if MovableBlock(&*p.bt, b, p.cycle.owner) {
            // A queue that cannot grow leaves the block unswept this cycle, which costs its holes only (QueueSweep).
            p.cycle.pending.Push(b) else {}
        }
    }
    p.cycle.ev.cands.Clear()
    p.cycle.ev.slots.list.Clear()
    p.cycle.ev.slots.on = false
    p.cycle.ev.walk = false
    p.agent_cx.barrier_state = p.agent_cx.barrier_state & (0xFFFF_FFFF ^ barrier.BarrierStateEvacuating)
    p.cycle.EnterPhase(PhaseSweeping)
}

/// The agent moves its cycle to phase `ph` (OS2).
OldCycle.EnterPhase(mut self, ph: u32) {
    var s := sync.EngineSync.New()
    self.phases.Set(mut s, ph)
}
