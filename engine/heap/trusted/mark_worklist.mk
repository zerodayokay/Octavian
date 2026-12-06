// Why: old-space and public garbage collectors need pre-reserved trusted-space worklists that never allocate or panic during a collection.
// What: DefaultMarkWorklistEntries, MarkWorklist, and PublicWorklist.
// How: MarkWorklist reserves a single PageRun for a fixed-capacity LIFO stack of cage indexes (returning 0 on empty), while PublicWorklist provides an atomic spin-locked bounded stack with batch pop for concurrent public marking.

import oct_platform.vm
import std.atomic

// The old-space marker's worklist: a bounded stack of cage indexes in trusted space beside the block
// space beside the block descriptors, so `oct_heap.barrier`, which pushes on it at a flush's drain (BR3), needs no
// module listed after it. It is reserved ahead of use and never grows: a refused push is BR3's fallback (the cell is
// already marked; its block gets the `rescan` flag and the final pause traces it again), so a full worklist loses no
// cell. One owner pushes and pops during single-agent marking.

/// The worklist's default capacity in entries: 64 Ki cage indexes, 256 KiB of trusted space per agent (a target).
export const DefaultMarkWorklistEntries: u32 = 65_536

/// A bounded stack of 32-bit cage indexes in one trusted page run. Index 0 is never a cell, so
/// `Pop` returns 0 for empty.
export linear view struct MarkWorklist {
    pool: &TrustedPool
    run: PageRun
    w_cap: u32
    w_len: u32
}

/// Reserves a worklist of `capacity` (at least 1) entries in trusted space (never grown while marking).
export MarkWorklist.New(pool: &TrustedPool, capacity: u32): vm.Error!MarkWorklist from pool {
    if capacity == 0 {
        fail vm.RangeError
    }
    pages := (u64(capacity) *% 4 +% (PageSize -% 1)) / PageSize
    run := try pool.AllocPages(Trunc[u32](pages))
    return MarkWorklist(pool: pool, run: run, w_cap: capacity, w_len: 0)
}

/// Entries on the worklist.
export MarkWorklist.Len(&self): u32 {
    return self.w_len
}

/// The worklist's capacity in entries.
export MarkWorklist.Cap(&self): u32 {
    return self.w_cap
}

/// Pushes `idx`, a cell's index and so never 0, which `Pop` returns for empty; false when the worklist is full
/// (BR3's fallback is the caller's).
export MarkWorklist.Push(mut self, idx: u32): bool {
    if self.w_len >= self.w_cap {
        return false
    }
    addr := self.run.Addr() +% (u64(self.w_len) << 2)
    RawWrite[u32](addr, idx)
    self.w_len = self.w_len +% 1
    return true
}

/// Pops the last pushed index, 0 when empty.
export MarkWorklist.Pop(mut self): u32 {
    if self.w_len == 0 {
        return 0
    }
    self.w_len = self.w_len -% 1
    addr := self.run.Addr() +% (u64(self.w_len) << 2)
    return RawRead[u32](addr)
}

/// Empties the worklist.
export MarkWorklist.Clear(mut self) {
    self.w_len = 0
}

/// Returns the page run to trusted space.
export MarkWorklist.Release(self) {
    MarkWorklist(pool, run, w_cap, w_len) := self
    _ = w_cap
    _ = w_len
    pool.FreePages(run) else {}
}

struct PublicWorklistState {
    w_len: u32
    pushed: u64
    open: bool
}

/// Thread-safe cluster public marking worklist in trusted space.
/// Backed by a pre-committed `vm.TrustedTable[u32]` (`0` unsafe blocks); a refused push returns false so BR3 sets the
/// block's `rescan` flag. Index 0 is never a cell, so `Pop` returns 0 when empty.
export linear view struct PublicWorklist {
    tbl: vm.TrustedTable[u32]
    w_cap: u32
    // lock PublicWorklist queue lock
    state: atomic.Spin[PublicWorklistState]
}

/// Reserves a pre-committed public worklist with capacity rounded up to a power of two >= `capacity` (at least 1).
export PublicWorklist.New(capacity: u32): vm.Error!PublicWorklist {
    if capacity == 0 {
        fail vm.RangeError
    }
    var cap: u32 = 1
    for cap < capacity {
        next := cap << 1
        if next == 0 {
            fail vm.RangeError
        }
        cap = next
    }
    tbl := try vm.TrustedTable[u32].New(cap, cap, 0)
    return PublicWorklist(
        tbl: tbl,
        w_cap: cap,
        state: atomic.Spin[PublicWorklistState].New(PublicWorklistState(w_len: 0, pushed: 0, open: true)),
    )
}

/// Current number of queued cage indexes.
export PublicWorklist.Len(&self): u32 {
    var g := self.state.Lock()
    n := g.Ref().w_len
    g.Unlock()
    return n
}

/// Capacity of the public worklist in entries.
export PublicWorklist.Cap(&self): u32 {
    return self.w_cap
}

/// Cumulative count of accepted pushes since `New` or `Clear`.
export PublicWorklist.PushedCount(&self): u64 {
    var g := self.state.Lock()
    p := g.Ref().pushed
    g.Unlock()
    return p
}

/// Sets whether `Push` accepts new public entries (PC3/PC4).
export PublicWorklist.SetOpen(&self, open: bool) {
    var g := self.state.Lock()
    g.Mut().open = open
    g.Unlock()
}

/// Pushes public cell index `idx` (nonzero); returns false if `idx == 0`, closed, or full (BR3 fallback sets `rescan`).
export PublicWorklist.Push(&self, idx: u32): bool {
    if idx == 0 {
        return false
    }
    var g := self.state.Lock()
    if !g.Ref().open || g.Ref().w_len >= self.w_cap {
        g.Unlock()
        return false
    }
    pos := g.Ref().w_len
    g.Mut().w_len = pos +% 1
    g.Mut().pushed = g.Ref().pushed +% 1
    _ = self.tbl.Set(pos, idx)
    g.Unlock()
    return true
}

/// Pops one public cell index (LIFO), or 0 when empty.
export PublicWorklist.Pop(&self): u32 {
    var g := self.state.Lock()
    if g.Ref().w_len == 0 {
        g.Unlock()
        return 0
    }
    pos := g.Ref().w_len -% 1
    g.Mut().w_len = pos
    idx := self.tbl.Get(pos)
    g.Unlock()
    return idx
}

/// Pops up to `buf.Len()` entries into `buf`, returning the count popped.
export PublicWorklist.PopBatch(&self, buf: mut []u32): u32 {
    var g := self.state.Lock()
    avail := g.Ref().w_len
    if avail == 0 || buf.Len() == 0 {
        g.Unlock()
        return 0
    }
    take := if Cast[int](avail) < buf.Len() { avail } else { Trunc[u32](buf.Len()) }
    var i: u32 = 0
    for i < take {
        pos := g.Ref().w_len -% 1
        g.Mut().w_len = pos
        buf[Cast[int](i)] = self.tbl.Get(pos)
        i = i +% 1
    }
    g.Unlock()
    return take
}

/// Empties the worklist and resets the push counter.
export PublicWorklist.Clear(&self) {
    var g := self.state.Lock()
    g.Mut().w_len = 0
    g.Mut().pushed = 0
    g.Unlock()
}

/// Releases the underlying trusted reservation.
export PublicWorklist.Release(self) {
    PublicWorklist(tbl, w_cap, state) := self
    _ = w_cap
    _ = state
    tbl.Release()
}
