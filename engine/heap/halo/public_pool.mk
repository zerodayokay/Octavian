// Why: cluster-shared immutable cells need a shared block pool and per-agent allocation buffers that support safe lock-free block recycling.
// What: RecycledBlockClaim, AdvanceToNextFreeHoleFromMask, PublicBlockPool, and PublicBlockAllocator.
// How: PublicBlockPool tracks all registered public blocks and recycles swept holey blocks with per-block generation counters to prevent ABA races, while PublicBlockAllocator bumps through private-to-agent public buffers and flushes back to the pool.

import barrier
import cage
import cx
import oct_platform.vm
import std.atomic
import trusted

const PublicPoolLowBlocks: u32 = 65_536
const PublicPoolHiSlots: u32 = 512
const PublicPoolLowWords: u32 = PublicPoolLowBlocks >> 6

NewAtomic64Array64(): [64]atomic.Atomic[u64] {
    return [
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0),
    ]
}

NewAtomic64Banks16(): [16][64]atomic.Atomic[u64] {
    return [
        NewAtomic64Array64(), NewAtomic64Array64(), NewAtomic64Array64(), NewAtomic64Array64(),
        NewAtomic64Array64(), NewAtomic64Array64(), NewAtomic64Array64(), NewAtomic64Array64(),
        NewAtomic64Array64(), NewAtomic64Array64(), NewAtomic64Array64(), NewAtomic64Array64(),
        NewAtomic64Array64(), NewAtomic64Array64(), NewAtomic64Array64(), NewAtomic64Array64(),
    ]
}

NewAtomic32Array64(): [64]atomic.Atomic[u32] {
    return [
        atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0),
    ]
}

NewAtomic32Banks8(): [8][64]atomic.Atomic[u32] {
    return [
        NewAtomic32Array64(), NewAtomic32Array64(), NewAtomic32Array64(), NewAtomic32Array64(),
        NewAtomic32Array64(), NewAtomic32Array64(), NewAtomic32Array64(), NewAtomic32Array64(),
    ]
}

/// Exclusive recycled public block claim with a quiescent snapshot of its 128 dead-hole lines.
/// Taking `hole_mask` under `recycled_lock` while public GC is idle ensures a later public cycle marking
/// live cells in this block can never race with hole advancement or cause live lines to be overwritten.
export struct RecycledBlockClaim {
    export block_idx: u32
    export hole_mask: [2]u64
    export recycle_gen: u64
}

struct PublicRecycledState {
    len: u32
    accept_pop: bool
    recycle_gen: u64
}

/// Advances `cur` to the next contiguous free-line run indicated by `hole_mask` (`[2]u64`, 128 lines).
export AdvanceToNextFreeHoleFromMask(cur: mut BlockHoleCursor, hole_mask: [2]u64): bool {
    var line := cur.next_scan_line
    for line < LinesPerBlock && ((hole_mask[Cast[int](line >> 6)] >> u64(line & 63)) & 1) == 0 {
        line = line +% 1
    }
    if line >= LinesPerBlock {
        cur.hole_cur_gran = GranulesPerBlock
        cur.hole_end_gran = GranulesPerBlock
        cur.next_scan_line = LinesPerBlock
        return false
    }
    start_line := line
    for line < LinesPerBlock && ((hole_mask[Cast[int](line >> 6)] >> u64(line & 63)) & 1) != 0 {
        line = line +% 1
    }
    cur.hole_cur_gran = start_line *% GranulesPerLine
    cur.hole_end_gran = line *% GranulesPerLine
    cur.next_scan_line = line
    return true
}

/// Shared cluster pool of public blocks: lock-free log of all public blocks
/// acquired by per-agent `PublicBlockAllocator` buffers, swept recycled-block queue with idle-snapshot claiming,
/// and cluster-wide PC2 counters. 100% safe Mk, `Send + Share`.
export linear view struct PublicBlockPool {
    pool_table: vm.TrustedTable[u32]
    // lock PublicBlockPool pool_table growth lock
    pool_grow: atomic.Spin[u32]
    recycled_table: vm.TrustedTable[u32]
    recycled_bits: vm.TrustedTable[u64]
    // lock PublicBlockPool recycled stack + accept_pop gate lock
    recycled_lock: atomic.Spin[PublicRecycledState]
    recycled_reused: atomic.Atomic[u64]
    open_bits: [16][64]atomic.Atomic[u64]
    seen_bits: [16][64]atomic.Atomic[u64]
    open_hi: [8][64]atomic.Atomic[u32]
    open_hi_hwm: atomic.Atomic[u32]
    next_slot: atomic.Atomic[u32]
    block_count: atomic.Atomic[u32]
    full_count: atomic.Atomic[u32]
    alloc_count: atomic.Atomic[u64]
    alloc_bytes: atomic.Atomic[u64]
    marking_epoch: atomic.Atomic[u32]
}

/// Creates a shared PublicBlockPool with lazy table commit.
export PublicBlockPool.New(): vm.Error!PublicBlockPool {
    max_blocks := trusted.DefaultMaxBlocks
    t := try vm.TrustedTable[u32].New(max_blocks, 1024, 0)
    rt := vm.TrustedTable[u32].New(max_blocks, 256, 0) else err {
        t.Release()
        fail err
    }
    rb := vm.TrustedTable[u64].New(PublicPoolLowWords, PublicPoolLowWords, 0) else err {
        rt.Release()
        t.Release()
        fail err
    }
    return PublicBlockPool(
        pool_table: t,
        pool_grow: atomic.Spin[u32].New(0),
        recycled_table: rt,
        recycled_bits: rb,
        recycled_lock: atomic.Spin[PublicRecycledState].New(PublicRecycledState(len: 0, accept_pop: true, recycle_gen: 1)),
        recycled_reused: atomic.Atomic[u64].New(0),
        open_bits: NewAtomic64Banks16(),
        seen_bits: NewAtomic64Banks16(),
        open_hi: NewAtomic32Banks8(),
        open_hi_hwm: atomic.Atomic[u32].New(0),
        next_slot: atomic.Atomic[u32].New(0),
        block_count: atomic.Atomic[u32].New(0),
        full_count: atomic.Atomic[u32].New(0),
        alloc_count: atomic.Atomic[u64].New(0),
        alloc_bytes: atomic.Atomic[u64].New(0),
        marking_epoch: atomic.Atomic[u32].New(0),
    )
}

/// Releases trusted-table memory held by `PublicBlockPool`.
export PublicBlockPool.Release(self) {
    PublicBlockPool(pool_table, pool_grow, recycled_table, recycled_bits, recycled_lock, recycled_reused, open_bits, seen_bits, open_hi, open_hi_hwm, next_slot, block_count, full_count, alloc_count, alloc_bytes, marking_epoch) := self
    _ = pool_grow
    _ = recycled_lock
    _ = recycled_reused
    _ = open_bits
    _ = seen_bits
    _ = open_hi
    _ = open_hi_hwm
    _ = next_slot
    _ = block_count
    _ = full_count
    _ = alloc_count
    _ = alloc_bytes
    _ = marking_epoch
    pool_table.Release()
    recycled_table.Release()
    recycled_bits.Release()
}

/// Sets active public sweep epoch (`1..255`) while public marking runs, or `0` when inactive (`PC2`, `OS7`).
export PublicBlockPool.SetMarkingEpoch(&self, epoch: u8) {
    // release; pairs with acquire load in AllocPublic/MarkingEpoch.
    self.marking_epoch.Store(u32(epoch), atomic.Release)
}

/// Returns active public sweep epoch (`1..255`) when public marking is active, else `0`.
export PublicBlockPool.MarkingEpoch(&self): u8 {
    // acquire; pairs with release in SetMarkingEpoch.
    return Trunc[u8](self.marking_epoch.Load(atomic.Acquire) & 0xFF)
}

/// Closes recycled popping and drains all queued recycled blocks before a public GC cycle starts or sweeps.
/// Guarantees no mutator can pop a block with stale line marks concurrently with marking or sweeping.
export PublicBlockPool.DisableAndDrainRecycled(&self) {
    var g := self.recycled_lock.Lock()
    g.Mut().accept_pop = false
    g.Mut().recycle_gen = g.Ref().recycle_gen +% 1
    n := g.Ref().len
    var i: u32 = 0
    for i < n {
        v := self.recycled_table.Get(i)
        _ = self.recycled_table.Set(i, 0)
        if v != 0 {
            blk := v -% 1
            if blk < PublicPoolLowBlocks {
                w := blk >> 6
                bit := u64(1) << u64(blk & 63)
                _ = self.recycled_bits.Set(w, self.recycled_bits.Get(w) & (~bit))
            }
        }
        i = i +% 1
    }
    g.Mut().len = 0
    g.Unlock()
}

/// Re-opens recycled popping after `SweepPublicSpace` finishes and `marking_epoch` is cleared to 0.
export PublicBlockPool.EnableRecycled(&self) {
    var g := self.recycled_lock.Lock()
    g.Mut().accept_pop = true
    g.Unlock()
}

/// Returns true if `blk` is currently an active open PC2 buffer held by an agent (`SweepPublicSpace` skips open buffers).
export PublicBlockPool.IsOpenBlock(&self, blk: u32): bool {
    if blk < PublicPoolLowBlocks {
        bank := blk >> 12
        w := (blk >> 6) & 63
        bit := u64(1) << u64(blk & 63)
        // acquire; pairs with AcqRel FetchOr/FetchAnd in MarkBlockOpen/UnmarkOpenBlock
        return (self.open_bits[Cast[int](bank)][Cast[int](w)].Load(atomic.Acquire) & bit) != 0
    }
    if blk == 0xFFFF_FFFF {
        return false
    }
    // acquire; pairs with AcqRel CAS in MarkBlockOpen
    hwm := self.open_hi_hwm.Load(atomic.Acquire)
    lim := if hwm > PublicPoolHiSlots { PublicPoolHiSlots } else { hwm }
    var i: u32 = 0
    for i < lim {
        // acquire; pairs with AcqRel CAS in MarkBlockOpen/UnmarkOpenBlock
        if self.open_hi[Cast[int](i >> 6)][Cast[int](i & 63)].Load(atomic.Acquire) == blk +% 1 {
            return true
        }
        i = i +% 1
    }
    return false
}

/// Marks `blk` open as an active per-agent PC2 buffer.
PublicBlockPool.MarkBlockOpen(&self, blk: u32): bool {
    if blk < PublicPoolLowBlocks {
        bank := blk >> 12
        w := (blk >> 6) & 63
        bit := u64(1) << u64(blk & 63)
        // acq_rel; pairs with acquire in IsOpenBlock
        _ = self.open_bits[Cast[int](bank)][Cast[int](w)].FetchOr(bit, atomic.AcqRel)
        return true
    }
    if blk == 0xFFFF_FFFF {
        return false
    }
    // acquire; pairs with AcqRel CAS in MarkBlockOpen
    hwm := self.open_hi_hwm.Load(atomic.Acquire)
    lim := if hwm > PublicPoolHiSlots { PublicPoolHiSlots } else { hwm }
    var j: u32 = 0
    for j < lim {
        // acquire; pairs with the acq_rel in MarkBlockOpen
        if self.open_hi[Cast[int](j >> 6)][Cast[int](j & 63)].Load(atomic.Acquire) == blk +% 1 {
            return true
        }
        j = j +% 1
    }
    var i: u32 = 0
    for i < PublicPoolHiSlots {
        // acq_rel; pairs with the acquire in IsOpenBlock
        r := self.open_hi[Cast[int](i >> 6)][Cast[int](i & 63)].CompareExchange(0, blk +% 1, atomic.AcqRel, atomic.Acquire)
        if r.ok {
            for {
                // acquire; pairs with the acq_rel in MarkBlockOpen
                cur := self.open_hi_hwm.Load(atomic.Acquire)
                if cur > i {
                    break
                }
                // acq_rel; pairs with the acquire in IsOpenBlock
                rh := self.open_hi_hwm.CompareExchange(cur, i +% 1, atomic.AcqRel, atomic.Acquire)
                if rh.ok {
                    break
                }
            }
            return true
        }
        i = i +% 1
    }
    return false
}

/// Clears open flag for `blk` without counting a full-block return (rollback path).
PublicBlockPool.UnmarkOpenBlock(&self, blk: u32) {
    if blk < PublicPoolLowBlocks {
        bank := blk >> 12
        w := (blk >> 6) & 63
        bit := u64(1) << u64(blk & 63)
        // acq_rel; pairs with acquire in IsOpenBlock
        _ = self.open_bits[Cast[int](bank)][Cast[int](w)].FetchAnd(~bit, atomic.AcqRel)
        return
    }
    if blk == 0xFFFF_FFFF {
        return
    }
    // acquire; pairs with AcqRel CAS in MarkBlockOpen
    hwm := self.open_hi_hwm.Load(atomic.Acquire)
    lim := if hwm > PublicPoolHiSlots { PublicPoolHiSlots } else { hwm }
    var i: u32 = 0
    for i < lim {
        // acquire; pairs with AcqRel CAS in MarkBlockOpen
        if self.open_hi[Cast[int](i >> 6)][Cast[int](i & 63)].Load(atomic.Acquire) == blk +% 1 {
            // acq_rel; pairs with acquire in IsOpenBlock
            _ = self.open_hi[Cast[int](i >> 6)][Cast[int](i & 63)].CompareExchange(blk +% 1, 0, atomic.AcqRel, atomic.Acquire)
            return
        }
        i = i +% 1
    }
}

/// Atomically claims `blk` as open iff it was NOT already open (exclusive ownership for recycled reuse).
PublicBlockPool.TryMarkBlockOpen(&self, blk: u32): bool {
    if blk < PublicPoolLowBlocks {
        bank := blk >> 12
        w := (blk >> 6) & 63
        bit := u64(1) << u64(blk & 63)
        // acq_rel; pairs with acquire in IsOpenBlock and UnmarkOpenBlock
        prev := self.open_bits[Cast[int](bank)][Cast[int](w)].FetchOr(bit, atomic.AcqRel)
        return (prev & bit) == 0
    }
    if blk == 0xFFFF_FFFF {
        return false
    }
    // acquire; pairs with AcqRel CAS in MarkBlockOpen
    hwm := self.open_hi_hwm.Load(atomic.Acquire)
    lim := if hwm > PublicPoolHiSlots { PublicPoolHiSlots } else { hwm }
    var j: u32 = 0
    for j < lim {
        // acquire; pairs with the acq_rel in MarkBlockOpen
        if self.open_hi[Cast[int](j >> 6)][Cast[int](j & 63)].Load(atomic.Acquire) == blk +% 1 {
            return false
        }
        j = j +% 1
    }
    var i: u32 = 0
    for i < PublicPoolHiSlots {
        // acq_rel; pairs with the acquire in IsOpenBlock
        r := self.open_hi[Cast[int](i >> 6)][Cast[int](i & 63)].CompareExchange(0, blk +% 1, atomic.AcqRel, atomic.Acquire)
        if r.ok {
            for {
                // acquire; pairs with the acq_rel in MarkBlockOpen
                cur := self.open_hi_hwm.Load(atomic.Acquire)
                if cur > i {
                    break
                }
                // acq_rel; pairs with the acquire in IsOpenBlock
                rh := self.open_hi_hwm.CompareExchange(cur, i +% 1, atomic.AcqRel, atomic.Acquire)
                if rh.ok {
                    break
                }
            }
            return true
        }
        i = i +% 1
    }
    return false
}

PublicBlockPool.PushRecycledLocked(&self, st: mut PublicRecycledState, blk: u32): bool {
    if blk == 0xFFFF_FFFF || blk >= self.recycled_table.MaxLen() {
        return false
    }
    n := st.len
    if blk < PublicPoolLowBlocks {
        w := blk >> 6
        bit := u64(1) << u64(blk & 63)
        if (self.recycled_bits.Get(w) & bit) != 0 {
            return false
        }
    } else {
        var i: u32 = 0
        for i < n {
            if self.recycled_table.Get(i) == blk +% 1 {
                return false
            }
            i = i +% 1
        }
    }
    if n >= self.recycled_table.MaxLen() {
        return false
    }
    for n >= self.recycled_table.CommittedLen() {
        _ = self.recycled_table.GrowZeroed() else {
            return false
        }
    }
    _ = self.recycled_table.Set(n, blk +% 1)
    if blk < PublicPoolLowBlocks {
        w := blk >> 6
        bit := u64(1) << u64(blk & 63)
        _ = self.recycled_bits.Set(w, self.recycled_bits.Get(w) | bit)
    }
    st.len = n +% 1
    return true
}

/// Pushes a closed, swept, holey `BlockStatePublic` block onto the shared pool's recycled stack for reuse (PC6).
export PublicBlockPool.PushRecycledBlock(&self, blk: u32): bool {
    var g := self.recycled_lock.Lock()
    ok := self.PushRecycledLocked(g.Mut(), blk)
    g.Unlock()
    return ok
}

/// Atomically unmarks a skipped recycled block open under `recycled_lock` and re-queues it ONLY when the
/// pool is still in the same idle generation (`accept_pop && recycle_gen == claim.recycle_gen`), preventing ABA
/// live-cell overwrites across an intervening GC cycle (`B-3`).
export PublicBlockPool.ReturnSkippedRecycledBlock(&self, blk: u32, recycle_gen: u64): bool {
    if blk == 0xFFFF_FFFF {
        return false
    }
    var g := self.recycled_lock.Lock()
    self.UnmarkOpenBlock(blk)
    if !g.Ref().accept_pop || g.Ref().recycle_gen != recycle_gen {
        g.Unlock()
        return false
    }
    ok := self.PushRecycledLocked(g.Mut(), blk)
    g.Unlock()
    return ok
}

/// Pops a recycled holey `BlockStatePublic` block when the public GC is idle, atomically marks it open,
/// and captures its 128-line dead-hole mask and idle generation before releasing `recycled_lock`.
export PublicBlockPool.PopRecycledBlock(&self, bt: &trusted.BlockTable): ?RecycledBlockClaim {
    var g := self.recycled_lock.Lock()
    for g.Ref().accept_pop && g.Ref().len > 0 {
        top := g.Ref().len -% 1
        v := self.recycled_table.Get(top)
        _ = self.recycled_table.Set(top, 0)
        g.Mut().len = top
        if v == 0 {
            continue
        }
        blk := v -% 1
        if blk < PublicPoolLowBlocks {
            w := blk >> 6
            bit := u64(1) << u64(blk & 63)
            _ = self.recycled_bits.Set(w, self.recycled_bits.Get(w) & (~bit))
        }
        sf := bt.LoadStateFlags(blk)
        if sf.state != trusted.BlockStatePublic || (sf.flags & trusted.BlockFlagLarge) != 0 {
            continue
        }
        desc := bt.GetDesc(blk)
        if desc.free_lines == 0 || desc.sweep_epoch == 0 {
            continue
        }
        if !self.TryMarkBlockOpen(blk) {
            continue
        }
        sf2 := bt.LoadStateFlags(blk)
        if sf2.state != trusted.BlockStatePublic || (sf2.flags & trusted.BlockFlagLarge) != 0 {
            self.UnmarkOpenBlock(blk)
            continue
        }
        hole_ep := desc.sweep_epoch
        var mask: [2]u64 = [0, 0]
        for i in 0..Cast[int](LinesPerBlock) {
            if bt.GetLineMark(blk, Cast[u32](i)) != hole_ep {
                mask[i >> 6] = mask[i >> 6] | (u64(1) << Cast[u64](i & 63))
            }
        }
        if mask[0] == 0 && mask[1] == 0 {
            self.UnmarkOpenBlock(blk)
            continue
        }
        claim_gen := g.Ref().recycle_gen
        g.Unlock()
        return some(RecycledBlockClaim(block_idx: blk, hole_mask: mask, recycle_gen: claim_gen))
    }
    g.Unlock()
    return none
}

/// Number of recycled public blocks currently queued in this pool.
export PublicBlockPool.RecycledCount(&self): u32 {
    var g := self.recycled_lock.Lock()
    n := g.Ref().len
    g.Unlock()
    return n
}

/// Cumulative count of recycled public blocks reused by PC2 allocators.
export PublicBlockPool.RecycledReusedCount(&self): u64 {
    // relaxed; monotonic telemetry counter
    return self.recycled_reused.Load(atomic.Relaxed)
}

/// Records unique `blk` once into `pool_table` for `BlockCount`/`BlockAt` inspection.
PublicBlockPool.RecordPoolBlock(&self, blk: u32): bool {
    if blk == 0xFFFF_FFFF || blk >= self.pool_table.MaxLen() {
        return false
    }
    if blk < PublicPoolLowBlocks {
        bank := blk >> 12
        w := (blk >> 6) & 63
        bit := u64(1) << u64(blk & 63)
        // acq_rel; pairs with the acq_rel in RecordPoolBlock
        prev := self.seen_bits[Cast[int](bank)][Cast[int](w)].FetchOr(bit, atomic.AcqRel)
        if (prev & bit) != 0 {
            return true
        }
    }
    max_cap := self.pool_table.MaxLen()
    var slot: u32 = 0
    for {
        // acquire; pairs with the acq_rel in RecordPoolBlock
        cur := self.next_slot.Load(atomic.Acquire)
        if cur >= max_cap {
            return false
        }
        // acq_rel; pairs with the acquire in RecordPoolBlock
        r := self.next_slot.CompareExchange(cur, cur +% 1, atomic.AcqRel, atomic.Acquire)
        if r.ok {
            slot = cur
            break
        }
        atomic.Pause()
    }
    var ok := true
    if slot >= self.pool_table.CommittedLen() {
        var g := self.pool_grow.Lock()
        for slot >= self.pool_table.CommittedLen() {
            _ = self.pool_table.GrowZeroed() else {
                ok = false
                break
            }
        }
        g.Unlock()
    }
    if ok {
        ok = self.pool_table.Set(slot, blk +% 1)
    }
    // acquire; pairs with the release in RecordPoolBlock
    for self.block_count.Load(atomic.Acquire) != slot {
        atomic.Pause()
    }
    // release; pairs with acquire in BlockCount/BlockAt so pool_table[0..slot] are visible
    self.block_count.Store(slot +% 1, atomic.Release)
    return ok
}

/// Records a newly acquired `BlockStatePublic` block as open and logged in the pool.
export PublicBlockPool.RegisterBlock(&self, blk: u32): bool {
    if blk == 0xFFFF_FFFF {
        return false
    }
    if !self.MarkBlockOpen(blk) {
        return false
    }
    return self.RecordPoolBlock(blk)
}

/// Records a closed `BlockStatePublic` block (e.g., handed off mixed block) without marking it open.
export PublicBlockPool.RegisterClosedBlock(&self, blk: u32): bool {
    if blk == 0xFFFF_FFFF {
        return false
    }
    return self.RecordPoolBlock(blk)
}

/// Records a full public block returned by an agent's PC2 buffer (`PC2`).
export PublicBlockPool.ReturnFullBlock(&self, blk: u32): bool {
    self.UnmarkOpenBlock(blk)
    // acq_rel; pairs with the acquire in FullBlockCount
    _ = self.full_count.FetchAdd(1, atomic.AcqRel)
    return true
}

/// Records one PC2 allocation of `bytes` into the cluster counters.
PublicBlockPool.RecordAlloc(&self, bytes: u64) {
    // relaxed; monotonic telemetry counter
    _ = self.alloc_count.FetchAdd(1, atomic.Relaxed)
    // relaxed; monotonic telemetry counter
    _ = self.alloc_bytes.FetchAdd(bytes, atomic.Relaxed)
}

/// Number of public blocks registered with this pool.
export PublicBlockPool.BlockCount(&self): u32 {
    // acquire; pairs with release in RegisterBlock
    return self.block_count.Load(atomic.Acquire)
}

/// Public block index at slot `i` (`i < BlockCount()`), or `0` if out of bounds.
export PublicBlockPool.BlockAt(&self, i: u32): u32 {
    // acquire; pairs with release in RegisterBlock
    n := self.block_count.Load(atomic.Acquire)
    if i >= n {
        return 0
    }
    v := self.pool_table.Get(i)
    return if v == 0 { 0 } else { v -% 1 }
}

/// Number of full blocks returned by per-agent PC2 buffers (`PC2`).
export PublicBlockPool.FullBlockCount(&self): u32 {
    // acquire; pairs with AcqRel in ReturnFullBlock
    return self.full_count.Load(atomic.Acquire)
}

/// Total cells allocated across all attached PC2 buffers.
export PublicBlockPool.AllocCount(&self): u64 {
    // relaxed; monotonic telemetry counter
    return self.alloc_count.Load(atomic.Relaxed)
}

/// Total bytes allocated across all attached PC2 buffers.
export PublicBlockPool.AllocBytes(&self): u64 {
    // relaxed; monotonic telemetry counter
    return self.alloc_bytes.Load(atomic.Relaxed)
}

/// Per-agent public allocation buffer (`BlockStatePublic`, owner = 0): small and medium
/// cells bump-allocated in a 32 KiB public block (`BarrierStatePublicMark` for allocation-black OS7), returning full
/// blocks to the shared `PublicBlockPool`; large ones (above `MediumMaxBytes`) go to public large chunks (`AL6`).
export linear view struct PublicBlockAllocator {
    o_sweep_epoch: u8
    has_active: bool
    active: BlockHoleCursor
    active_hole_mask: [2]u64
    blocks: List[u32]
    large: LargeAllocator
    pub_pool: ?&PublicBlockPool
    pc2_alloc_count: u64
    pc2_alloc_bytes: u64
    pc2_blocks_acquired: u64
    pc2_blocks_returned: u64
    backstop: bool
}

/// Enables or disables H9 backstop `GcBarrier` stamping on public cells allocated through this allocator.
export PublicBlockAllocator.SetBackstop(mut self, enabled: bool) {
    self.backstop = enabled
    self.large.SetBackstop(enabled)
}

/// Returns true iff H9 backstop `GcBarrier` stamping is enabled on this allocator.
export PublicBlockAllocator.Backstop(&self): bool {
    return self.backstop
}

/// Sweeps unmarked public large cells owned by this allocator.
export PublicBlockAllocator.SweepUnmarkedPublic(mut self, c: &cage.Cage, tbl: &vm.ReservationTable, bt: mut trusted.BlockTable): u32 {
    return self.large.SweepUnmarkedPublic(c, tbl, mut *bt)
}

/// Pops one surviving `is_public` large record out of this exiting allocator, if any.
PublicBlockAllocator.PopPublicLargeRecord(mut self): ?LargeAllocRec {
    var i: int = 0
    for i < self.large.active.Items().Len() {
        rec := self.large.active.Items()[i]
        if rec.is_public {
            return some(self.large.active.Remove(i))
        }
        i += 1
    }
    return none
}

/// Creates a per-agent PublicBlockAllocator (PC2 buffer) without a shared pool.
export PublicBlockAllocator.New(a: &Arena, sweep_epoch: u8): PublicBlockAllocator from a {
    empty := BlockHoleCursor(block_idx: 0, hole_cur_gran: 0, hole_end_gran: 0, next_scan_line: LinesPerBlock)
    return PublicBlockAllocator(
        o_sweep_epoch: sweep_epoch,
        has_active: false,
        active: empty,
        active_hole_mask: [0, 0],
        blocks: List[u32].New(a),
        large: LargeAllocator.New(a, 0, sweep_epoch),
        pub_pool: none,
        pc2_alloc_count: 0,
        pc2_alloc_bytes: 0,
        pc2_blocks_acquired: 0,
        pc2_blocks_returned: 0,
        backstop: false,
    )
}

/// Creates a per-agent PublicBlockAllocator attached to cluster `PublicBlockPool` (`PC2`).
export PublicBlockAllocator.NewWithPool(a: &Arena, sweep_epoch: u8, p: &PublicBlockPool): PublicBlockAllocator from a, p {
    empty := BlockHoleCursor(block_idx: 0, hole_cur_gran: 0, hole_end_gran: 0, next_scan_line: LinesPerBlock)
    return PublicBlockAllocator(
        o_sweep_epoch: sweep_epoch,
        has_active: false,
        active: empty,
        active_hole_mask: [0, 0],
        blocks: List[u32].New(a),
        large: LargeAllocator.New(a, 0, sweep_epoch),
        pub_pool: some(p),
        pc2_alloc_count: 0,
        pc2_alloc_bytes: 0,
        pc2_blocks_acquired: 0,
        pc2_blocks_returned: 0,
        backstop: false,
    )
}

/// Returns number of public blocks acquired by this allocator.
export PublicBlockAllocator.BlockCount(&self): int {
    return self.blocks.Items().Len()
}

/// Debug counter: number of cells allocated through this public block buffer.
export PublicBlockAllocator.Pc2AllocCount(&self): u64 {
    return self.pc2_alloc_count
}

/// Debug counter: total cell bytes allocated through this public block buffer.
export PublicBlockAllocator.Pc2AllocBytes(&self): u64 {
    return self.pc2_alloc_bytes
}

/// Debug counter: number of 32 KiB public blocks acquired by this PC2 buffer.
export PublicBlockAllocator.Pc2BlocksAcquired(&self): u64 {
    return self.pc2_blocks_acquired
}

/// Debug counter: number of full public blocks returned by this PC2 buffer to the shared pool.
export PublicBlockAllocator.Pc2BlocksReturned(&self): u64 {
    return self.pc2_blocks_returned
}

/// Returns the active public buffer block (if any) back to the pool, padding its tail so it remains walkable.
export PublicBlockAllocator.FlushBuffer(mut self, c: &cage.Cage, bt: mut trusted.BlockTable) {
    if !self.has_active {
        return
    }
    blk := self.active.block_idx
    FillHoleTail(c, mut *bt, &self.active, true)
    self.has_active = false
    self.active_hole_mask = [0, 0]
    self.pc2_blocks_returned = self.pc2_blocks_returned +% 1
    if p := self.pub_pool {
        _ = p.ReturnFullBlock(blk)
    }
}

/// Updates the public sweep epoch seen by new allocation-black cells in this PC2 buffer.
export PublicBlockAllocator.SetSweepEpoch(mut self, epoch: u8) {
    self.o_sweep_epoch = epoch
    self.large.SetSweepEpoch(epoch)
}

/// Allocates a public cell (`GcPublic`, optionally `GcPinned`) in this agent's PC2 `BlockStatePublic` block
/// block; a large cell goes in a public large chunk, pinned like every large cell.
export PublicBlockAllocator.AllocPublic(
    mut self,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    chunks: mut ChunkPool,
    agent_cx: &cx.Cx,
    size_bytes: u64,
    shape_id: u32,
    aux8: u8,
    pinned: bool,
    hook: ?Hv4FailHook,
): AllocError!u32 {
    cls := ClassifySize(size_bytes)
    if cls == SizeClass.Invalid {
        fail InvalidSize
    }
    if cls == SizeClass.Large {
        pub_ep := if p := self.pub_pool { p.MarkingEpoch() } else { u8(0) }
        if pub_ep != 0 {
            self.large.SetSweepEpoch(pub_ep)
        } else {
            self.large.SetSweepEpoch(self.o_sweep_epoch)
        }
        idx := try self.large.AllocLarge(c, tbl, pool, mut *bt, mut *chunks, agent_cx, size_bytes, shape_id, aux8, true, hook)
        // Always stamp the mark bit on fresh public large cells so an in-flight `PubPhaseSweeping`
        // (`SweepUnmarkedPublic` / `SweepOrphanLarge`) never reclaims a fresh cell even if `marking_epoch`
        // just dropped to 0 (`B-2`). The next cycle's `PreparePublicBlockStates` clears mark bitmaps first.
        _ = bt.MarkGranuleAtomic(idx)
        if pub_ep != 0 {
            _ = bt.MarkCellLines(idx, size_bytes, pub_ep)
        }
        if p := self.pub_pool {
            p.RecordAlloc(size_bytes)
        }
        self.pc2_alloc_count = self.pc2_alloc_count +% 1
        self.pc2_alloc_bytes = self.pc2_alloc_bytes +% size_bytes
        return idx
    }
    barrier_bit: u8 = if self.backstop || (agent_cx.stress & barrier.StressBarrierSlow) != 0 { cage.GcBarrier } else { 0 }
    gc_bits: u8 = (if pinned { cage.GcPublic | cage.GcPinned } else { cage.GcPublic }) | barrier_bit
    pub_ep := if p := self.pub_pool { p.MarkingEpoch() } else { u8(0) }
    mark_ep := if pub_ep != 0 { pub_ep } else { self.o_sweep_epoch }
    force_black := pub_ep != 0
    pub_mark_mask: u32 = barrier.BarrierStatePublicMark
    if self.has_active {
        if idx := BlockBumpInitCell(c, mut *bt, agent_cx, mut self.active, size_bytes, shape_id, aux8, gc_bits, mark_ep, pub_mark_mask, force_black) {
            if pinned {
                _ = bt.IncPinned(self.active.block_idx)
            }
            self.pc2_alloc_count = self.pc2_alloc_count +% 1
            self.pc2_alloc_bytes = self.pc2_alloc_bytes +% size_bytes
            if p := self.pub_pool {
                p.RecordAlloc(size_bytes)
            }
            return idx
        }
        FillHoleTail(c, mut *bt, &self.active, true)
        for AdvanceToNextFreeHoleFromMask(mut self.active, self.active_hole_mask) {
            if idx := BlockBumpInitCell(c, mut *bt, agent_cx, mut self.active, size_bytes, shape_id, aux8, gc_bits, mark_ep, pub_mark_mask, force_black) {
                if pinned {
                    _ = bt.IncPinned(self.active.block_idx)
                }
                self.pc2_alloc_count = self.pc2_alloc_count +% 1
                self.pc2_alloc_bytes = self.pc2_alloc_bytes +% size_bytes
                if p := self.pub_pool {
                    p.RecordAlloc(size_bytes)
                }
                return idx
            }
        }
        full_blk := self.active.block_idx
        self.has_active = false
        self.active_hole_mask = [0, 0]
        self.pc2_blocks_returned = self.pc2_blocks_returned +% 1
        if p := self.pub_pool {
            _ = p.ReturnFullBlock(full_blk)
        }
    }
    if p := self.pub_pool {
        var skipped_blk: [4]u32 = [0; 4]
        var skipped_gen: [4]u64 = [0; 4]
        var skipped_n := 0
        for _ in 0..4 {
            claim := p.PopRecycledBlock(&*bt) else {
                break
            }
            rblk := claim.block_idx
            var cur := BlockHoleCursor(block_idx: rblk, hole_cur_gran: 0, hole_end_gran: 0, next_scan_line: 0)
            var found_idx: ?u32 = none
            for AdvanceToNextFreeHoleFromMask(mut cur, claim.hole_mask) {
                if idx := BlockBumpInitCell(c, mut *bt, agent_cx, mut cur, size_bytes, shape_id, aux8, gc_bits, mark_ep, pub_mark_mask, force_black) {
                    found_idx = some(idx)
                    break
                }
            }
            if idx := found_idx {
                for si in 0..skipped_n {
                    _ = p.ReturnSkippedRecycledBlock(skipped_blk[si], skipped_gen[si])
                }
                self.active = cur
                self.has_active = true
                self.active_hole_mask = claim.hole_mask
                self.pc2_blocks_acquired = self.pc2_blocks_acquired +% 1
                // relaxed; monotonic telemetry counter
                _ = p.recycled_reused.FetchAdd(1, atomic.Relaxed)
                if pinned {
                    _ = bt.IncPinned(rblk)
                }
                self.pc2_alloc_count = self.pc2_alloc_count +% 1
                self.pc2_alloc_bytes = self.pc2_alloc_bytes +% size_bytes
                p.RecordAlloc(size_bytes)
                return idx
            }
            // Keep `rblk` marked open until `ReturnSkippedRecycledBlock` unmarks + checks `recycle_gen` atomically (`B-3`).
            if skipped_n < 4 {
                skipped_blk[skipped_n] = rblk
                skipped_gen[skipped_n] = claim.recycle_gen
                skipped_n += 1
            } else {
                _ = p.ReturnSkippedRecycledBlock(rblk, claim.recycle_gen)
            }
        }
        for si in 0..skipped_n {
            _ = p.ReturnSkippedRecycledBlock(skipped_blk[si], skipped_gen[si])
        }
    }
    blk := chunks.AcquireBlockWithOpenHook(c, tbl, pool, mut *bt, trusted.BlockStatePublic, 0, 0, self.pub_pool, hook) else {
        fail OutOfMemory
    }
    self.blocks.Push(blk) else {
        if p := self.pub_pool {
            p.UnmarkOpenBlock(blk)
        }
        _ = chunks.ReleaseBlock(c, tbl, mut *bt, blk, false, hook)
        fail OutOfMemory
    }
    if p := self.pub_pool {
        _ = p.RecordPoolBlock(blk)
    }
    self.active = NewFreshCursor(blk)
    self.has_active = true
    self.active_hole_mask = [0, 0]
    self.pc2_blocks_acquired = self.pc2_blocks_acquired +% 1
    idx := BlockBumpInitCell(c, mut *bt, agent_cx, mut self.active, size_bytes, shape_id, aux8, gc_bits, mark_ep, pub_mark_mask, force_black) else {
        fail OutOfMemory
    }
    if pinned {
        _ = bt.IncPinned(blk)
    }
    self.pc2_alloc_count = self.pc2_alloc_count +% 1
    self.pc2_alloc_bytes = self.pc2_alloc_bytes +% size_bytes
    if p := self.pub_pool {
        p.RecordAlloc(size_bytes)
    }
    return idx
}

/// Releases arena-backed metadata owned by this PublicBlockAllocator.
export PublicBlockAllocator.Close(self) {
    PublicBlockAllocator(o_sweep_epoch, has_active, active, active_hole_mask, blocks, large, pub_pool, pc2_alloc_count, pc2_alloc_bytes, pc2_blocks_acquired, pc2_blocks_returned, backstop) := self
    _ = o_sweep_epoch
    _ = has_active
    _ = active
    _ = active_hole_mask
    _ = pub_pool
    _ = pc2_alloc_count
    _ = pc2_alloc_bytes
    _ = pc2_blocks_acquired
    _ = pc2_blocks_returned
    _ = backstop
    _ = blocks.Done()
    large.Close()
}
