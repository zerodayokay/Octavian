// Why: per-agent trusted metadata needs a fast, single-owner allocator over 64 KiB slabs and large PageRuns with leak tracking on agent teardown.
// What: AgentTrustedAlloc (New, AllocBytes, FreeBytes, WriteU64, ReadU64, AsAlloc, Release, and accounting accessors).
// How: segregates allocations <= 2048 bytes into 21 size-class slab lists backed by TrustedPool PageRuns, serves larger requests as direct PageRuns, enforces a byte cap, and returns a LeakCensus on Release.

import std.mem
import std.raw

/// Single-owner, lock-free per-agent trusted allocator over 64 KiB slabs and large PageRuns.
/// Tracks live block count and live bytes for AL8 leak census on Release().
export linear view struct AgentTrustedAlloc {
    pool: &TrustedPool
    heads: [21]Cell[u64]
    large_head: Cell[u64]
    a_live_blocks: Cell[u64]
    a_live_bytes: Cell[u64]
    a_committed_bytes: Cell[u64]
    a_slab_count: Cell[u32]
    a_large_run_count: Cell[u32]
    a_byte_cap: Cell[u64]
}

/// Creates a new single-owner AgentTrustedAlloc backed by `pool` with configurable `byte_cap` (ML3).
export AgentTrustedAlloc.New(pool: &TrustedPool, byte_cap: u64): AgentTrustedAlloc from pool {
    return AgentTrustedAlloc(
        pool: pool,
        heads: [
            Cell.New(0), Cell.New(0), Cell.New(0), Cell.New(0), Cell.New(0),
            Cell.New(0), Cell.New(0), Cell.New(0), Cell.New(0), Cell.New(0),
            Cell.New(0), Cell.New(0), Cell.New(0), Cell.New(0), Cell.New(0),
            Cell.New(0), Cell.New(0), Cell.New(0), Cell.New(0), Cell.New(0),
            Cell.New(0),
        ],
        large_head: Cell.New(0),
        a_live_blocks: Cell.New(0),
        a_live_bytes: Cell.New(0),
        a_committed_bytes: Cell.New(0),
        a_slab_count: Cell.New(0),
        a_large_run_count: Cell.New(0),
        a_byte_cap: Cell.New(byte_cap),
    )
}

/// Updates the trusted-byte cap for this allocator (ML3).
export AgentTrustedAlloc.SetByteCap(&self, byte_cap: u64) {
    self.a_byte_cap.Store(byte_cap)
}

/// Returns the configured trusted-byte cap.
export AgentTrustedAlloc.ByteCap(&self): u64 {
    return self.a_byte_cap.Load()
}

/// Returns the number of live allocated blocks currently held by this allocator.
export AgentTrustedAlloc.LiveBlocks(&self): u64 {
    return self.a_live_blocks.Load()
}

/// Returns the total live allocated bytes currently held by this allocator.
export AgentTrustedAlloc.LiveBytes(&self): u64 {
    return self.a_live_bytes.Load()
}

/// Returns the total committed slab and page-run bytes currently held from TrustedSpace.
export AgentTrustedAlloc.CommittedBytes(&self): u64 {
    return self.a_committed_bytes.Load()
}

/// Returns the number of active 64 KiB slabs currently held by this allocator.
export AgentTrustedAlloc.SlabCount(&self): u32 {
    return self.a_slab_count.Load()
}

/// Returns the number of active large PageRuns currently held by this allocator.
export AgentTrustedAlloc.LargeRunCount(&self): u32 {
    return self.a_large_run_count.Load()
}

/// Allocates `size` bytes aligned to `align` in trusted space, failing cleanly with OutOfMemory at cap or exhaustion (AL8, ML3).
export AgentTrustedAlloc.AllocBytes(&self, size: u64, align: u64): OutOfMemory!u64 {
    cls := ClassifyRequest(size, align)
    if cls == -2 {
        fail OutOfMemory
    }
    charge := ChargeForRequest(size, align) else {
        fail OutOfMemory
    }
    cap := self.a_byte_cap.Load()
    cur_live := self.a_live_bytes.Load()
    if charge > cap || cur_live > (cap -% charge) {
        fail OutOfMemory
    }

    if cls >= 0 {
        var hdr_addr := FindFreeInSlabList(self.heads[cls].Load())
        if hdr_addr == 0 {
            run := self.pool.AllocPages(SlabPages) else {
                fail OutOfMemory
            }
            hdr_addr = InitSlabRun(run, cls)
            self.heads[cls].Store(LinkSlabHead(self.heads[cls].Load(), hdr_addr))
            self.a_slab_count.Store(self.a_slab_count.Load() +% 1)
            self.a_committed_bytes.Store(self.a_committed_bytes.Load() +% SlabBytes)
        }
        addr := PopSlabSlot(hdr_addr)
        if addr == 0 {
            fail OutOfMemory
        }
        self.a_live_blocks.Store(self.a_live_blocks.Load() +% 1)
        self.a_live_bytes.Store(cur_live +% charge)
        return addr
    }

    pages := Trunc[u32](charge / PageSize)
    run := self.pool.AllocPages(pages) else {
        fail OutOfMemory
    }
    eff_size := if size == 0 { u64(1) } else { size }
    node_addr := InitLargeNode(run, charge, eff_size)
    self.large_head.Store(LinkLargeHead(self.large_head.Load(), node_addr))
    self.a_large_run_count.Store(self.a_large_run_count.Load() +% 1)
    self.a_committed_bytes.Store(self.a_committed_bytes.Load() +% charge)
    self.a_live_blocks.Store(self.a_live_blocks.Load() +% 1)
    self.a_live_bytes.Store(cur_live +% charge)
    return run.Addr()
}

/// Frees a block previously returned by AllocBytes with matching `size` and `align` (AL8).
/// Returns empty 64 KiB slabs and large PageRuns immediately back to TrustedSpace.
export AgentTrustedAlloc.FreeBytes(&self, addr: u64, size: u64, align: u64): bool {
    if addr == 0 {
        return false
    }
    cls := ClassifyRequest(size, align)
    if cls == -2 {
        return false
    }
    if cls >= 0 {
        res := FreeInSlabList(self.heads[cls].Load(), addr, cls)
        if !res.ok {
            return false
        }
        self.heads[cls].Store(res.new_head)
        if empty_run := res.empty_run {
            self.a_slab_count.Store(self.a_slab_count.Load() -% 1)
            self.a_committed_bytes.Store(self.a_committed_bytes.Load() -% SlabBytes)
            self.pool.FreePages(empty_run) else {}
        }
        self.a_live_blocks.Store(self.a_live_blocks.Load() -% 1)
        self.a_live_bytes.Store(self.a_live_bytes.Load() -% SizeClasses[cls])
        return true
    }

    lres := RemoveLargeNode(self.large_head.Load(), addr)
    if !lres.ok {
        return false
    }
    self.large_head.Store(lres.new_head)
    if r := lres.run {
        self.a_large_run_count.Store(self.a_large_run_count.Load() -% 1)
        self.a_committed_bytes.Store(self.a_committed_bytes.Load() -% lres.charge)
        self.pool.FreePages(r) else {}
    }
    self.a_live_blocks.Store(self.a_live_blocks.Load() -% 1)
    self.a_live_bytes.Store(self.a_live_bytes.Load() -% lres.charge)
    return true
}

AgentTrustedAlloc.IsValidLiveAccess(&self, addr: u64, byte_off: u64): bool {
    if addr == 0 || (byte_off & 7) != 0 {
        return false
    }
    for cls in 0..SizeClassCount {
        csize := SizeClasses[cls]
        var cur := self.heads[cls].Load()
        for cur != 0 {
            hdr := RawRead[SlabHeader](cur)
            if hdr.magic != SlabMagic {
                break
            }
            base := hdr.run.Addr()
            end := base +% (u64(hdr.total_slots) *% csize)
            if addr >= base && addr < end && ((addr -% base) % csize) == 0 {
                if hdr.live_count == 0 || csize < 8 || byte_off > (csize -% 8) {
                    return false
                }
                slot_idx := (addr -% base) / csize
                word_addr := base +% SlabPayloadBytes +% ((slot_idx >> 6) *% 8)
                word := RawRead[u64](word_addr)
                return (word & (u64(1) << (slot_idx & 63))) != 0
            }
            cur = hdr.next_slab
        }
    }
    var lcur := self.large_head.Load()
    for lcur != 0 {
        node := RawRead[LargeNode](lcur)
        if node.magic != LargeMagic {
            break
        }
        if node.run.Addr() == addr {
            return node.req_bytes >= 8 && byte_off <= (node.req_bytes -% 8)
        }
        lcur = node.next_node
    }
    return false
}

/// Writes a u64 at `byte_off` inside an active allocated trusted block owned by this allocator (SX4).
/// Returns false if `addr` is not an active allocation of `self` or `byte_off` is misaligned/out of bounds.
export AgentTrustedAlloc.WriteU64(&self, addr: u64, byte_off: u64, val: u64): bool {
    if !self.IsValidLiveAccess(addr, byte_off) {
        return false
    }
    RawWrite[u64](addr +% byte_off, val)
    return true
}

/// Reads a u64 at `byte_off` inside an active allocated trusted block owned by this allocator (SX4).
/// Returns 0 if `addr` is not an active allocation of `self` or `byte_off` is misaligned/out of bounds.
export AgentTrustedAlloc.ReadU64(&self, addr: u64, byte_off: u64): u64 {
    if !self.IsValidLiveAccess(addr, byte_off) {
        return 0
    }
    return RawRead[u64](addr +% byte_off)
}

CanResizeInPlace(old: int, new: int, align: int): bool {
    if old <= 0 || new <= 0 || align <= 0 {
        return false
    }
    old_cls := ClassifyRequest(Cast[u64](old), Cast[u64](align))
    new_cls := ClassifyRequest(Cast[u64](new), Cast[u64](align))
    if old_cls >= 0 && old_cls == new_cls {
        return true
    }
    if old_cls == -1 && new_cls == -1 {
        old_c := ChargeForRequest(Cast[u64](old), Cast[u64](align)) else { return false }
        new_c := ChargeForRequest(Cast[u64](new), Cast[u64](align)) else { return false }
        return old_c == new_c
    }
    return false
}

ResizeTrustedCommon(p: *u8, old: int, new: int, align: int): bool {
    if raw.IsNull(p) {
        return false
    }
    return CanResizeInPlace(old, new, align)
}

AgentMemAllocCb(ctx: *u8, n: int, align: int): *u8 {
    if raw.IsNull(ctx) || n < 0 || align <= 0 {
        return raw.Null[u8]()
    }
    a := RawContextRef[AgentTrustedAlloc](raw.Addr(ctx))
    addr := a.AllocBytes(Cast[u64](n), Cast[u64](align)) else {
        return raw.Null[u8]()
    }
    return RawPtrU8(addr)
}

AgentMemResizeCb(ctx: *u8, p: *u8, old: int, new: int, align: int): bool {
    if raw.IsNull(ctx) {
        return false
    }
    return ResizeTrustedCommon(p, old, new, align)
}

AgentMemFreeCb(ctx: *u8, p: *u8, n: int, align: int) {
    if raw.IsNull(ctx) || raw.IsNull(p) || n < 0 || align <= 0 {
        return
    }
    a := RawContextRef[AgentTrustedAlloc](raw.Addr(ctx))
    _ = a.FreeBytes(u64(raw.Addr(p)), Cast[u64](n), Cast[u64](align))
}

const AgentAllocTable = mem.AllocTable(alloc: AgentMemAllocCb, resize: AgentMemResizeCb, free: AgentMemFreeCb)

/// Returns a safe std.core Alloc adapter backed by this AgentTrustedAlloc via mem.Custom (C15, SX4).
export AgentTrustedAlloc.AsAlloc(&self): Alloc from self {
    return RawCustomAlloc[AgentTrustedAlloc](self, RawPtrU8(u64(raw.Addr(raw.Of(self)))), &AgentAllocTable)
}

/// Performs the AL8 leak census, releases all remaining slabs and large PageRuns back to TrustedSpace,
/// and consumes this linear AgentTrustedAlloc.
export AgentTrustedAlloc.Release(self): LeakCensus {
    AgentTrustedAlloc(
        pool,
        heads,
        large_head,
        a_live_blocks,
        a_live_bytes,
        a_committed_bytes,
        a_slab_count,
        a_large_run_count,
        a_byte_cap,
    ) := self
    _ = a_committed_bytes
    _ = a_slab_count
    _ = a_large_run_count
    _ = a_byte_cap
    leaked_b := a_live_blocks.Load()
    leaked_bytes := a_live_bytes.Load()
    var freed_slabs: u32 = 0
    for i in 0..SizeClassCount {
        var cur := heads[i].Load()
        for cur != 0 {
            hdr := RawRead[SlabHeader](cur)
            pool.FreePages(hdr.run) else {}
            freed_slabs = freed_slabs +% 1
            cur = hdr.next_slab
        }
    }
    var freed_large: u32 = 0
    var lcur := large_head.Load()
    for lcur != 0 {
        node := RawRead[LargeNode](lcur)
        pool.FreePages(node.run) else {}
        freed_large = freed_large +% 1
        lcur = node.next_node
    }
    return LeakCensus(
        leaked_blocks: leaked_b,
        leaked_bytes: leaked_bytes,
        freed_slabs: freed_slabs,
        freed_large_runs: freed_large,
    )
}
