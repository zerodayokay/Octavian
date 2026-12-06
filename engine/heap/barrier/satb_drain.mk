// Why: SATB log buffers must be drained at safepoints, flushes, and moving pauses so no logged reference outlives its target cell.
// What: `SatbClass`, `ClassifySatb`, `SatbHeap`, `MarkWorklist`, `SatbDrain`, `DrainSatb`, `TableHeap`, `BoundedWorklist`, and `PublicWorkSink`.
// How: steps through one shared-memory operation at a time over `sync.Sync` and `SatbHeap` so both the engine block table and deterministic protocol simulations share the exact drain state machine.

import oct_base.sync
import trusted

// Orderings: `Mark` is an acq_rel fetch-or in the engine: exactly one of the drains and markers racing on one
// cell sees the bit clear, so a cell is pushed at most once; the rescan flag's fetch-or happens after the mark,
// and the final pause reads both after every drain has stopped, so a cell that lost its push is found again
// by its block's flag.

/// What a drain does with one entry, from the state of its block (BR3).
export enum SatbClass {
    /// Nursery cells (old-space marking never traces the nursery, NU6), image cells, free blocks, and public cells
    /// outside a public cycle.
    Drop
    /// An old-private or mixed cell: the agent's own marker's worklist.
    Private
    /// A public cell during a public cycle: the public worklist (PC3).
    Public
}

/// BR3's classification of an entry whose block is in `state`. Every private block an entry can name is this agent's:
/// a cell refers to another agent's private cell never (02 H2), so the state alone decides.
export ClassifySatb(state: u8, public_cycle: bool): SatbClass {
    if state == trusted.BlockStateOldPrivate || state == trusted.BlockStateMixed {
        return SatbClass.Private
    }
    if public_cycle && state == trusted.BlockStatePublic {
        return SatbClass.Public
    }
    return SatbClass.Drop
}

/// The heap a drain marks in: the block table in the engine (`TableHeap`), a simulated heap in oct_heap.verify.
export interface SatbHeap {
    /// The state of the block holding cage index `idx`. Block states do not change while a drain runs (a drain runs
    /// at safepoints and pause starts, where no block is transitioned), so this is no synchronization point.
    BlockState(&self, idx: u32): u8
    /// Sets `idx`'s mark bit by one fetch-or through `s`; true when this call set it.
    Mark[S: sync.Sync](&self, s: mut S, idx: u32): bool
    /// Sets the rescan flag of `idx`'s block by one fetch-or through `s` (BR3, IM3).
    SetRescan[S: sync.Sync](&self, s: mut S, idx: u32)
}

/// A marker's worklist as the drain sees it: bounded, refusing a push when full (BR3's fallback then applies).
export interface MarkWorklist {
    /// Pushes `idx`; false when the worklist is full.
    Push(mut self, idx: u32): bool
}

/// One drain over a list of SATB entries, a step at a time (HV3): each step does at most one shared-memory operation.
export struct SatbDrain {
    next: u32
    // A cell this drain marked whose push the worklist refused; the next step sets its block's rescan flag.
    pending: u32
    public_cycle: bool
    d_pushed: u32
    d_rescanned: u32
    d_dropped: u32
}

/// A drain from the first entry; `public_cycle` says whether a public cycle runs (PC1).
export SatbDrain.New(public_cycle: bool): SatbDrain {
    return SatbDrain(next: 0, pending: 0, public_cycle: public_cycle, d_pushed: 0, d_rescanned: 0, d_dropped: 0)
}

/// Entries pushed on a worklist.
export SatbDrain.Pushed(&self): u32 {
    return self.d_pushed
}

/// Entries marked but refused by a full worklist, whose blocks were flagged for rescan (BR3's fallback).
export SatbDrain.Rescanned(&self): u32 {
    return self.d_rescanned
}

/// Entries dropped: zero, nursery, image, free, public outside a cycle, or already marked.
export SatbDrain.Dropped(&self): u32 {
    return self.d_dropped
}

/// Runs one step over `entries`: one entry classified and, if kept, marked and pushed, or one pending rescan flag
/// set. Returns true when every entry has been handled.
export SatbDrain.Step[S: sync.Sync, H: SatbHeap, W: MarkWorklist](
    mut self,
    s: mut S,
    h: &H,
    entries: []u32,
    private: mut W,
    public: mut W,
): bool {
    n := Trunc[u32](Cast[u64](entries.Len()))
    // BR3's fallback, second half: the cell is marked, so the final pause's rescan of its block traces it.
    if self.pending != 0 {
        h.SetRescan(mut *s, self.pending)
        self.pending = 0
        self.d_rescanned = self.d_rescanned +% 1
        return self.next >= n
    }
    if self.next >= n {
        return true
    }
    idx := entries[Cast[int](self.next)]
    self.next = self.next +% 1
    class := if idx == 0 { SatbClass.Drop } else { ClassifySatb(h.BlockState(idx), self.public_cycle) }
    if class == SatbClass.Drop || !h.Mark(mut *s, idx) {
        // Dropped, or another drain or the marker set the bit first and pushed the cell itself.
        self.d_dropped = self.d_dropped +% 1
        return self.next >= n
    }
    pushed := if class == SatbClass.Private { private.Push(idx) } else { public.Push(idx) }
    if pushed {
        self.d_pushed = self.d_pushed +% 1
        return self.next >= n
    }
    self.pending = idx
    return false
}

/// Drains every entry of `entries` to completion and returns the drain's counts (the engine's form of the steps).
export DrainSatb[S: sync.Sync, H: SatbHeap, W: MarkWorklist](
    s: mut S,
    h: &H,
    entries: []u32,
    public_cycle: bool,
    private: mut W,
    public: mut W,
): SatbDrain {
    var d := SatbDrain.New(public_cycle)
    for !d.Step(mut *s, h, entries, mut *private, mut *public) {}
    return d
}

/// The engine's heap for the drain: the block table's states, mark bitmaps and flags (IM2, IM3).
export view struct TableHeap {
    bt: &trusted.BlockTable
}

/// The drain's view of `bt`.
export TableHeap.Of(bt: &trusted.BlockTable): TableHeap from bt {
    return TableHeap(bt: bt)
}

impl SatbHeap for TableHeap {
    BlockState(&self, idx: u32): u8 {
        return self.bt.LoadState(idx >> 12)
    }

    // OCT: uses the block table's own acq_rel fetch-or directly until `oct_heap.trusted` exposes bitmap words as `&atomic.Atomic` to a `Sync`.
    Mark[S: sync.Sync](&self, s: mut S, idx: u32): bool {
        _ = s
        return self.bt.MarkGranuleAtomic(idx).newly_marked
    }

    // OCT: uses the block table's own fetch-or flags directly until `oct_heap.trusted` exposes flag words through a `Sync`.
    SetRescan[S: sync.Sync](&self, s: mut S, idx: u32) {
        _ = s
        _ = self.bt.FetchOrFlags(idx >> 12, trusted.BlockFlagRescan)
    }
}

/// A bounded worklist in an arena, used by unit tests and callers without a trusted-space worklist.
/// 1-entry worklist.
export view struct BoundedWorklist {
    entries: List[u32]
    cap: u32
}

/// An empty worklist of at most `cap` entries.
export BoundedWorklist.New(a: &Arena, cap: u32): BoundedWorklist from a {
    return BoundedWorklist(entries: List[u32].New(a), cap: cap)
}

/// The pushed entries, oldest first.
export BoundedWorklist.Items(&self): []u32 from self {
    return self.entries.Items()
}

/// Empties the worklist.
export BoundedWorklist.Clear(mut self) {
    self.entries.Clear()
}

impl MarkWorklist for BoundedWorklist {
    // An arena that cannot grow refuses the push like a full worklist: BR3's fallback loses nothing either way.
    Push(mut self, idx: u32): bool {
        if Trunc[u32](Cast[u64](self.entries.Len())) >= self.cap {
            return false
        }
        self.entries.Push(idx) else {
            return false
        }
        return true
    }
}

/// A `MarkWorklist` adapter forwarding SATB public entries onto the cluster's `PublicWorklist` (BR3, PC3).
export view struct PublicWorkSink {
    work: &trusted.PublicWorklist
}

/// Wraps `work` as a SATB public sink.
export PublicWorkSink.Of(work: &trusted.PublicWorklist): PublicWorkSink from work {
    return PublicWorkSink(work: work)
}

impl MarkWorklist for PublicWorkSink {
    Push(mut self, idx: u32): bool {
        return self.work.Push(idx)
    }
}
