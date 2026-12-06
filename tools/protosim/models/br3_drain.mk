// Why: Simulates the SATB buffer drain protocol (`BR3`) under `oct_heap.verify` interleaved scheduling.
// What: `DrainRace`, `SimHeap`, `NewDrainRace`, `DrainRace.Tasks`, `DrainRace.Reset`, `DrainRace.Step`, and `DrainRace.Check`.
// How: Drives two concurrent agent drains and a marker over `oct_heap.barrier` steps to verify every kept cell is marked or its block rescan flag is set.

import oct_base.sync
import oct_heap.barrier
import oct_heap.trusted
import oct_heap.verify
import std.atomic

const OldB: u32 = 1
const PubB: u32 = 2
const NurB: u32 = 3

SimCell(block: u32, granule: u32): u32 {
    return (block << 12) +% granule
}

// The simulated heap: one block of each kind, the first 64 granules of the old and public blocks markable.
struct SimHeap {
    mark_old: atomic.Atomic[u64]
    mark_pub: atomic.Atomic[u64]
    rescan_old: atomic.Atomic[u64]
    rescan_pub: atomic.Atomic[u64]
    // The planted fault: every mark claims to be the first, as a mark by load and store would under a race.
    broken: bool
}

SimHeap.MarkWord(&self, idx: u32): &atomic.Atomic[u64] from self {
    return if (idx >> 12) == OldB { &self.mark_old } else { &self.mark_pub }
}

SimHeap.RescanWord(&self, idx: u32): &atomic.Atomic[u64] from self {
    return if (idx >> 12) == OldB { &self.rescan_old } else { &self.rescan_pub }
}

impl barrier.SatbHeap for SimHeap {
    BlockState(&self, idx: u32): u8 {
        b := idx >> 12
        if b == OldB {
            return trusted.BlockStateOldPrivate
        }
        if b == PubB {
            return trusted.BlockStatePublic
        }
        return trusted.BlockStateNursery
    }

    Mark[S: sync.Sync](&self, s: mut S, idx: u32): bool {
        bit := u64(1) << u64(idx & 63)
        // acq_rel, as the block table's mark (IM3): pairs with the other drains' and the marker's fetch-or.
        old := sync.FetchOr(mut *s, self.MarkWord(idx), bit, atomic.AcqRel)
        return self.broken || (old & bit) == 0
    }

    SetRescan[S: sync.Sync](&self, s: mut S, idx: u32) {
        // release; pairs with the final pause's read of the flag after every drain has stopped (Check stands for it).
        _ = sync.FetchOr(mut *s, self.RescanWord(idx), 1, atomic.Release)
    }
}

// The marker, tracing from its own worklist: one fetch-or per step, pushing what it marked first.
const MarkerCells: [2]u32 = [SimCell(OldB, 2), SimCell(PubB, 1)]

const EntriesA: [6]u32 = [SimCell(NurB, 0), SimCell(OldB, 0), SimCell(OldB, 1), SimCell(PubB, 0), SimCell(OldB, 2), SimCell(OldB, 3)]

const EntriesB: [6]u32 = [SimCell(OldB, 1), SimCell(PubB, 0), SimCell(OldB, 2), SimCell(PubB, 1), SimCell(NurB, 1), SimCell(OldB, 3)]

// Every cell some entry or the marker names and the drain keeps: old cells, and public cells in the cycle.
const KeptCells: [6]u32 = [SimCell(OldB, 0), SimCell(OldB, 1), SimCell(OldB, 2), SimCell(OldB, 3), SimCell(PubB, 0), SimCell(PubB, 1)]

// The marker pushes at most its two cells; a fixed array keeps its pushes off the allocator.
view struct DrainRace {
    heap: SimHeap
    drain_a: barrier.SatbDrain
    drain_b: barrier.SatbDrain
    a_private: barrier.BoundedWorklist
    a_public: barrier.BoundedWorklist
    b_private: barrier.BoundedWorklist
    b_public: barrier.BoundedWorklist
    marker_pc: u32
    marker_pushed: [2]u32
    marker_pushes: u32
}

// A race over a fresh heap, its worklists in `a`; `broken` plants the mark that misses races.
NewDrainRace(a: &Arena, broken: bool): DrainRace from a {
    return DrainRace(
        heap: SimHeap(
            mark_old: atomic.Atomic[u64].New(0),
            mark_pub: atomic.Atomic[u64].New(0),
            rescan_old: atomic.Atomic[u64].New(0),
            rescan_pub: atomic.Atomic[u64].New(0),
            broken: broken,
        ),
        drain_a: barrier.SatbDrain.New(true),
        drain_b: barrier.SatbDrain.New(true),
        // Two private entries fit: the rest of each drain's old cells take the rescan fallback in some schedules.
        a_private: barrier.BoundedWorklist.New(a, 2),
        a_public: barrier.BoundedWorklist.New(a, 4),
        b_private: barrier.BoundedWorklist.New(a, 2),
        b_public: barrier.BoundedWorklist.New(a, 4),
        marker_pc: 0,
        marker_pushed: [0; 2],
        marker_pushes: 0,
    )
}

CountIn(list: []u32, cell: u32): u32 {
    var n: u32 = 0
    for x in list {
        if x == cell {
            n = n +% 1
        }
    }
    return n
}

DrainRace.Pushes(&self, cell: u32): u32 {
    marker := self.marker_pushed[0..Cast[int](self.marker_pushes)]
    return CountIn(self.a_private.Items(), cell) +% CountIn(self.a_public.Items(), cell) +%
        CountIn(self.b_private.Items(), cell) +% CountIn(self.b_public.Items(), cell) +% CountIn(marker, cell)
}

impl verify.Protocol for DrainRace {
    Tasks(&self): u32 {
        return 3
    }

    Reset(mut self) {
        for w in [&self.heap.mark_old, &self.heap.mark_pub, &self.heap.rescan_old, &self.heap.rescan_pub] {
            // relaxed; pairs with nothing: the scheduler runs Reset alone, before any task's step.
            w.Store(0, atomic.Relaxed)
        }
        self.drain_a = barrier.SatbDrain.New(true)
        self.drain_b = barrier.SatbDrain.New(true)
        self.a_private.Clear()
        self.a_public.Clear()
        self.b_private.Clear()
        self.b_public.Clear()
        self.marker_pc = 0
        self.marker_pushes = 0
    }

    Step(mut self, s: mut verify.SimSync, task: u32): bool {
        if task == 0 {
            return self.drain_a.Step(mut *s, &self.heap, EntriesA[..], mut self.a_private, mut self.a_public)
        }
        if task == 1 {
            return self.drain_b.Step(mut *s, &self.heap, EntriesB[..], mut self.b_private, mut self.b_public)
        }
        cell := MarkerCells[Cast[int](self.marker_pc)]
        self.marker_pc = self.marker_pc +% 1
        if self.heap.Mark(mut *s, cell) {
            self.marker_pushed[Cast[int](self.marker_pushes)] = cell
            self.marker_pushes = self.marker_pushes +% 1
        }
        return self.marker_pc == 2
    }

    // 1: a kept cell is unmarked; 2: a cell was pushed twice; 3: a marked cell is on no worklist and its block is not
    // flagged for rescan (lost).
    Check(&self): u32 {
        for cell in KeptCells {
            bit := u64(1) << u64(cell & 63)
            // relaxed; pairs with nothing: the scheduler runs Check alone, after every task has finished.
            if (self.heap.MarkWord(cell).Load(atomic.Relaxed) & bit) == 0 {
                return 1
            }
            pushes := self.Pushes(cell)
            if pushes > 1 {
                return 2
            }
            // relaxed; pairs with nothing, as the mark word's load above.
            if pushes == 0 && self.heap.RescanWord(cell).Load(atomic.Relaxed) == 0 {
                return 3
            }
        }
        return 0
    }
}
