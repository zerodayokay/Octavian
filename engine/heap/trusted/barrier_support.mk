// Why: write barriers require pre-reserved trusted-space SATB page pools, remembered sets, evacuation sets, and atomic element-wise cell copy primitives.
// What: EvacSlot, SatbPool, RememberedSet, EvacuationSet, CopyRelaxedWordsInCell, CopyRelaxedRef32InCell, and capacity constants.
// How: pre-reserves 4 KiB SATB buffers and fixed-capacity remembered/evacuation tables in TrustedPool with rescan fallback on overflow, and uses atomic element-wise copies to avoid tearing concurrent marker reads.

import cage
import cx
import oct_platform.vm
import std.math

/// Default number of 32-bit cage-index entries in one SATB buffer (4 KiB = 1 page).
export const DefaultSatbBufferEntries: u32 = 1024

/// Byte size of one SATB buffer (4096 bytes = 1 TrustedSpace page, BR3).
export const SatbBufferBytes: u64 = 4096

/// Default capacity of an agent's pre-reserved remembered set in entries (16 Ki entries, BR3).
export const DefaultRememberedSetCap: u32 = 16_384

/// Default capacity of a pre-reserved evacuation set in slot records (4096 entries, BR3, OS9).
export const DefaultEvacSetCap: u32 = 4096

/// One recorded slot `(obj_idx, field_off)` referencing an evacuation candidate block (BR2 (b), OS9).
export struct EvacSlot {
    /// Cage index of the referring cell.
    export obj_idx: u32
    /// Byte offset of the slot inside the referring cell.
    export field_off: u32
}

/// Per-agent pre-reserved SATB buffer pool in trusted space.
/// Never allocates in the object cage and never triggers GC; falls back to marking + BlockFlagRescan on exhaustion.
export linear view struct SatbPool {
    pool: &TrustedPool
    runs: List[PageRun]
    free_indices: List[u32]
    filled_indices: List[u32]
    active_idx: int
    s_total_logged: u64
    s_flush_count: u64
    s_rescan_fallback_count: u64
}

/// Reserves `buffer_count` 4 KiB SATB buffers in trusted space and wires `agent_cx.satb_cursor` and
/// `agent_cx.satb_limit` to the first active buffer (BR1, BR3, CT6.3).
export SatbPool.New(
    a: &Arena,
    pool: &TrustedPool,
    buffer_count: u32,
    agent_cx: mut cx.Cx,
): vm.Error!SatbPool from a, pool {
    if buffer_count == 0 {
        fail vm.RangeError
    }
    var runs := List[PageRun].New(a)
    var free_indices := List[u32].New(a)
    var filled_indices := List[u32].New(a)

    var i: u32 = 0
    for i < buffer_count {
        r := pool.AllocPages(1) else err {
            for existing in runs.Items() {
                pool.FreePages(existing) else {}
            }
            fail err
        }
        runs.Push(r) else {
            pool.FreePages(r) else {}
            for existing in runs.Items() {
                pool.FreePages(existing) else {}
            }
            fail OutOfMemory
        }
        if i > 0 {
            free_indices.Push(i) else {
                for existing in runs.Items() {
                    pool.FreePages(existing) else {}
                }
                fail OutOfMemory
            }
        }
        i = i +% 1
    }

    active_base := runs.Items()[0].Addr()
    agent_cx.satb_cursor = Trunc[uint](active_base)
    agent_cx.satb_limit = Trunc[uint](active_base +% SatbBufferBytes)

    return SatbPool(
        pool: pool,
        runs: runs,
        free_indices: free_indices,
        filled_indices: filled_indices,
        active_idx: 0,
        s_total_logged: 0,
        s_flush_count: 0,
        s_rescan_fallback_count: 0,
    )
}

/// Returns total entries appended into this SATB pool.
export SatbPool.TotalLogged(&self): u64 {
    return self.s_total_logged
}

/// Returns number of full-buffer flushes performed.
export SatbPool.FlushCount(&self): u64 {
    return self.s_flush_count
}

/// Returns number of entries handled via BR3's rescan fallback when no fresh buffer was left.
export SatbPool.RescanFallbackCount(&self): u64 {
    return self.s_rescan_fallback_count
}

/// Returns number of filled buffers currently awaiting drain.
export SatbPool.FilledBufferCount(&self): int {
    return self.filled_indices.Items().Len()
}

/// Returns number of spare free buffers currently available in the pool.
export SatbPool.FreeBufferCount(&self): int {
    return self.free_indices.Items().Len()
}

/// Appends one 32-bit cage index at `agent_cx.satb_cursor` and advances the cursor by 4 bytes.
/// Returns `(stored: true, needs_flush: true)` when the write filled the active buffer to `satb_limit`,
/// or `(stored: false, needs_flush: true)` if the cursor was already full/unwired.
export SatbPool.AppendInline(mut self, agent_cx: mut cx.Cx, cage_idx: u32): (stored: bool, needs_flush: bool) {
    if self.active_idx < 0 || self.active_idx >= self.runs.Items().Len() {
        return (stored: false, needs_flush: true)
    }
    active_run := self.runs.Items()[self.active_idx]
    active_base := active_run.Addr()
    active_end := active_base +% SatbBufferBytes
    cur := u64(agent_cx.satb_cursor)
    lim := u64(agent_cx.satb_limit)
    if cur < active_base || lim != active_end || cur > lim || (lim -% cur) < 4 {
        return (stored: false, needs_flush: true)
    }
    RawWrite[u32](cur, cage_idx)
    next_cur := cur +% 4
    agent_cx.satb_cursor = Trunc[uint](next_cur)
    self.s_total_logged = self.s_total_logged +% 1
    return (stored: true, needs_flush: next_cur == lim)
}

ReadSatbEntryAt(run: PageRun, entry_idx: u32): u32 {
    addr := run.Addr() +% (u64(entry_idx) *% 4)
    return RawRead[u32](addr)
}

/// Handles BR1 `FLUSH` on a full SATB buffer (BR2 (a), BR3, CT6.3): hands the filled buffer over and swaps in
/// a fresh buffer if available; if no fresh buffer remains, classifies entries inline and marks old/public cells
/// with `BlockFlagRescan` on their block descriptors so nothing is lost. Never collects.
export SatbPool.Flush(mut self, bt: mut BlockTable, agent_cx: mut cx.Cx, public_cycle: bool): u32 {
    if self.active_idx < 0 || self.active_idx >= self.runs.Items().Len() {
        return 0
    }
    cur_idx := self.active_idx
    active_run := self.runs.Items()[cur_idx]
    active_base := active_run.Addr()
    cur := u64(agent_cx.satb_cursor)
    used_bytes := if cur >= active_base && cur <= (active_base +% SatbBufferBytes) {
        cur -% active_base
    } else {
        0
    }
    entries := Trunc[u32](used_bytes >> 2)
    self.s_flush_count = self.s_flush_count +% 1

    if self.free_indices.Items().Len() > 0 {
        if next_idx := self.free_indices.Pop() {
            var pushed := true
            self.filled_indices.Push(Trunc[u32](cur_idx)) else {
                pushed = false
            }
            if pushed {
                self.active_idx = Cast[int](next_idx)
                next_base := self.runs.Items()[self.active_idx].Addr()
                agent_cx.satb_cursor = Trunc[uint](next_base)
                agent_cx.satb_limit = Trunc[uint](next_base +% SatbBufferBytes)
                return entries
            } else {
                // Arena OOM for metadata push: return popped buffer to free list and fall through to BR3 rescan fallback.
                self.free_indices.Push(next_idx) else {}
            }
        }
    }

    // BR3 overflow fallback: no fresh buffer left; mark surviving old/public referents and set BlockFlagRescan.
    var i: u32 = 0
    for i < entries {
        idx := ReadSatbEntryAt(active_run, i)
        if idx != 0 {
            state := bt.LoadState(idx >> 12)
            keep_priv := state == BlockStateOldPrivate || state == BlockStateMixed
            keep_pub := public_cycle && state == BlockStatePublic
            if keep_priv || keep_pub {
                _ = bt.MarkGranuleAtomic(idx)
                _ = bt.FetchOrFlags(idx >> 12, BlockFlagRescan)
                self.s_rescan_fallback_count = self.s_rescan_fallback_count +% 1
            }
        }
        i = i +% 1
    }
    agent_cx.satb_cursor = Trunc[uint](active_base)
    agent_cx.satb_limit = Trunc[uint](active_base +% SatbBufferBytes)
    return entries
}

/// Drains all entries from filled buffers and the active buffer into `out`, returning filled buffers to the free list
/// and resetting `agent_cx.satb_cursor` to the start of the active buffer (BR3).
export SatbPool.DrainInto(mut self, agent_cx: mut cx.Cx, out: mut List[u32]): OutOfMemory!u32 {
    var total: u32 = 0
    for self.filled_indices.Items().Len() > 0 {
        if buf_idx_opt := self.filled_indices.Pop() {
            run := self.runs.Items()[Cast[int](buf_idx_opt)]
            var i: u32 = 0
            for i < DefaultSatbBufferEntries {
                out.Push(ReadSatbEntryAt(run, i)) else err {
                    self.filled_indices.Push(buf_idx_opt) else {}
                    fail err
                }
                total = total +% 1
                i = i +% 1
            }
            self.free_indices.Push(buf_idx_opt) else err {
                self.filled_indices.Push(buf_idx_opt) else {}
                fail err
            }
        }
    }
    if self.active_idx >= 0 && self.active_idx < self.runs.Items().Len() {
        run := self.runs.Items()[self.active_idx]
        base := run.Addr()
        cur := u64(agent_cx.satb_cursor)
        if cur >= base && cur <= (base +% SatbBufferBytes) {
            entries := Trunc[u32]((cur -% base) >> 2)
            var i: u32 = 0
            for i < entries {
                try out.Push(ReadSatbEntryAt(run, i))
                total = total +% 1
                i = i +% 1
            }
        }
        agent_cx.satb_cursor = Trunc[uint](base)
        agent_cx.satb_limit = Trunc[uint](base +% SatbBufferBytes)
    }
    return total
}

/// Releases all SATB PageRuns back to TrustedPool and consumes this SatbPool.
export SatbPool.Release(self) {
    SatbPool(pool, runs, free_indices, filled_indices, active_idx, s_total_logged, s_flush_count, s_rescan_fallback_count) := self
    _ = active_idx
    _ = s_total_logged
    _ = s_flush_count
    _ = s_rescan_fallback_count
    for r in runs.Items() {
        pool.FreePages(r) else {}
    }
    var m_runs := runs
    for m_runs.Items().Len() > 0 {
        _ = m_runs.Pop()
    }
    var m_free := free_indices
    for m_free.Items().Len() > 0 {
        _ = m_free.Pop()
    }
    var m_fill := filled_indices
    for m_fill.Items().Len() > 0 {
        _ = m_fill.Pop()
    }
}

/// Per-agent pre-reserved remembered set in trusted space (BR2 (c), BR3, CT6.3).
/// On capacity overflow, falls back to setting `BlockFlagDirty` on the object's block descriptor (BR3).
export linear view struct RememberedSet {
    pool: &TrustedPool
    run: PageRun
    r_cap: u32
    r_count: u32
    r_overflow_count: u64
}

/// Allocates a remembered set of `capacity` 32-bit cage-index entries in trusted space.
export RememberedSet.New(pool: &TrustedPool, capacity: u32): vm.Error!RememberedSet from pool {
    if capacity == 0 {
        fail vm.RangeError
    }
    bytes := u64(capacity) *% 4
    pages_u64 := (bytes +% (PageSize -% 1)) / PageSize
    if pages_u64 == 0 || pages_u64 > 0xFFFF_FFFF {
        fail vm.RangeError
    }
    run := try pool.AllocPages(Trunc[u32](pages_u64))
    return RememberedSet(
        pool: pool,
        run: run,
        r_cap: capacity,
        r_count: 0,
        r_overflow_count: 0,
    )
}

/// Returns the number of entries currently recorded in this remembered set.
export RememberedSet.Len(&self): u32 {
    return self.r_count
}

/// Returns the entry capacity of this remembered set.
export RememberedSet.Cap(&self): u32 {
    return self.r_cap
}

/// Returns how many times Record fell back to setting BlockFlagDirty due to capacity exhaustion (BR3).
export RememberedSet.OverflowCount(&self): u64 {
    return self.r_overflow_count
}

/// Records `obj_idx` in the remembered set; if full, sets `BlockFlagDirty` on `obj_idx >> 12` in `bt` (BR3).
/// Returns true if recorded in the array, false if handled via dirty-block fallback.
export RememberedSet.Record(mut self, bt: mut BlockTable, obj_idx: u32): bool {
    if obj_idx == 0 {
        return false
    }
    if self.r_count < self.r_cap {
        addr := self.run.Addr() +% (u64(self.r_count) *% 4)
        RawWrite[u32](addr, obj_idx)
        self.r_count = self.r_count +% 1
        return true
    }
    _ = bt.FetchOrFlags(obj_idx >> 12, BlockFlagDirty)
    self.r_overflow_count = self.r_overflow_count +% 1
    return false
}

/// Reads entry `idx` from the remembered set, or 0 if out of bounds.
export RememberedSet.Get(&self, idx: u32): u32 {
    if idx >= self.r_count {
        return 0
    }
    addr := self.run.Addr() +% (u64(idx) *% 4)
    return RawRead[u32](addr)
}

/// Clears all entries in the remembered set (called after a nursery collection rebuilds it, NU4).
export RememberedSet.Clear(mut self) {
    self.r_count = 0
}

/// Releases the underlying PageRun back to TrustedPool and consumes this RememberedSet.
export RememberedSet.Release(self) {
    RememberedSet(pool, run, r_cap, r_count, r_overflow_count) := self
    _ = r_cap
    _ = r_count
    _ = r_overflow_count
    pool.FreePages(run) else {}
}

/// Pre-reserved evacuation set in trusted space holding `(obj_idx, field_off)` pairs (BR2 (b), BR3, OS9).
/// On capacity overflow, removes the target block's `BlockFlagEvacCandidate` flag (BR3).
export linear view struct EvacuationSet {
    pool: &TrustedPool
    run: PageRun
    e_cap: u32
    e_count: u32
    e_overflow_count: u64
}

/// Allocates an evacuation set of `capacity` EvacSlot entries in trusted space (BR3, OS9).
export EvacuationSet.New(pool: &TrustedPool, capacity: u32): vm.Error!EvacuationSet from pool {
    if capacity == 0 {
        fail vm.RangeError
    }
    bytes := u64(capacity) *% 8
    pages_u64 := (bytes +% (PageSize -% 1)) / PageSize
    if pages_u64 == 0 || pages_u64 > 0xFFFF_FFFF {
        fail vm.RangeError
    }
    run := try pool.AllocPages(Trunc[u32](pages_u64))
    return EvacuationSet(
        pool: pool,
        run: run,
        e_cap: capacity,
        e_count: 0,
        e_overflow_count: 0,
    )
}

/// Returns the number of recorded evacuation slot entries.
export EvacuationSet.Len(&self): u32 {
    return self.e_count
}

/// Returns the entry capacity of this evacuation set.
export EvacuationSet.Cap(&self): u32 {
    return self.e_cap
}

/// Returns how many times Record fell back to clearing BlockFlagEvacCandidate on overflow (BR3).
export EvacuationSet.OverflowCount(&self): u64 {
    return self.e_overflow_count
}

/// Records `(obj_idx, field_off)` referencing `target_idx`; on overflow clears `BlockFlagEvacCandidate` on `target_idx >> 12` (BR3).
export EvacuationSet.Record(
    mut self,
    bt: mut BlockTable,
    obj_idx: u32,
    field_off: u64,
    target_idx: u32,
): bool {
    if obj_idx == 0 || target_idx == 0 || field_off > 0xFFFF_FFFF {
        return false
    }
    if self.e_count < self.e_cap {
        addr := self.run.Addr() +% (u64(self.e_count) *% 8)
        slot := EvacSlot(obj_idx: obj_idx, field_off: Trunc[u32](field_off))
        RawWrite[EvacSlot](addr, slot)
        self.e_count = self.e_count +% 1
        return true
    }
    _ = bt.FetchAndFlags(target_idx >> 12, ~BlockFlagEvacCandidate)
    self.e_overflow_count = self.e_overflow_count +% 1
    return false
}

/// Reads entry `idx` from the evacuation set, or `(0, 0)` if out of bounds.
export EvacuationSet.Get(&self, idx: u32): EvacSlot {
    if idx >= self.e_count {
        return EvacSlot(obj_idx: 0, field_off: 0)
    }
    addr := self.run.Addr() +% (u64(idx) *% 8)
    return RawRead[EvacSlot](addr)
}

/// Clears all entries in the evacuation set.
export EvacuationSet.Clear(mut self) {
    self.e_count = 0
}

/// Releases the underlying PageRun back to TrustedPool and consumes this EvacuationSet.
export EvacuationSet.Release(self) {
    EvacuationSet(pool, run, e_cap, e_count, e_overflow_count) := self
    _ = e_cap
    _ = e_count
    _ = e_overflow_count
    pool.FreePages(run) else {}
}

/// Copies `count` 64-bit value words from `src_off` to `dst_off` inside cell `cell_idx` using
/// `raw.AtomicCopy[u64]` (element-wise relaxed atomic copy, overlap-safe in both directions).
/// Precondition: `cell_idx` lies in a committed block with `[dst_off, dst_off + count * 8)` and
/// `[src_off, src_off + count * 8)` inside `cell_size`.
export CopyRelaxedWordsInCell(
    c: &cage.Cage,
    bt: &BlockTable,
    cell_idx: u32,
    cell_size: u64,
    dst_off: u64,
    src_off: u64,
    count: u64,
): bool {
    if count == 0 {
        return bt.CheckCellAccess(cell_idx, cage.OffShapeId, 4, cell_size) == cage.Hv4Status.Ok
    }
    if dst_off < cage.ObjectHeaderBytes || src_off < cage.ObjectHeaderBytes {
        return false
    }
    if (dst_off & 7) != 0 || (src_off & 7) != 0 {
        return false
    }
    mul := math.MulOverflow[u64](count, 8)
    if mul.overflow || mul.value > 0x7FFF_FFFF_FFFF_FFFF {
        return false
    }
    byte_len := mul.value
    if dst_off > cell_size || byte_len > (cell_size -% dst_off) {
        return false
    }
    if src_off > cell_size || byte_len > (cell_size -% src_off) {
        return false
    }
    if bt.CheckCellAccess(cell_idx, dst_off, 8, cell_size) != cage.Hv4Status.Ok {
        return false
    }
    if bt.CheckCellAccess(cell_idx, src_off, 8, cell_size) != cage.Hv4Status.Ok {
        return false
    }
    dst_addr := c.DecodeOffset(cell_idx, dst_off)
    src_addr := c.DecodeOffset(cell_idx, src_off)
    RawAtomicCopy(dst_addr, src_addr, 8, Cast[int](count))
    return true
}

/// Copies `count` 32-bit `ref32` fields from `src_off` to `dst_off` inside cell `cell_idx` using
/// `raw.AtomicCopy[u32]` (element-wise relaxed atomic copy, overlap-safe in both directions).
export CopyRelaxedRef32InCell(
    c: &cage.Cage,
    bt: &BlockTable,
    cell_idx: u32,
    cell_size: u64,
    dst_off: u64,
    src_off: u64,
    count: u64,
): bool {
    if count == 0 {
        return bt.CheckCellAccess(cell_idx, cage.OffShapeId, 4, cell_size) == cage.Hv4Status.Ok
    }
    if dst_off < cage.CellHeaderBytes || src_off < cage.CellHeaderBytes {
        return false
    }
    if (dst_off & 3) != 0 || (src_off & 3) != 0 {
        return false
    }
    mul := math.MulOverflow[u64](count, 4)
    if mul.overflow || mul.value > 0x7FFF_FFFF_FFFF_FFFF {
        return false
    }
    byte_len := mul.value
    if dst_off > cell_size || byte_len > (cell_size -% dst_off) {
        return false
    }
    if src_off > cell_size || byte_len > (cell_size -% src_off) {
        return false
    }
    if bt.CheckCellAccess(cell_idx, dst_off, 4, cell_size) != cage.Hv4Status.Ok {
        return false
    }
    if bt.CheckCellAccess(cell_idx, src_off, 4, cell_size) != cage.Hv4Status.Ok {
        return false
    }
    dst_addr := c.DecodeOffset(cell_idx, dst_off)
    src_addr := c.DecodeOffset(cell_idx, src_off)
    RawAtomicCopy(dst_addr, src_addr, 4, Cast[int](count))
    return true
}
