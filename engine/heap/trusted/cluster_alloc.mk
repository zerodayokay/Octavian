// Why: cluster-wide trusted metadata such as shape descriptors and function code images needs a thread-safe allocator with leak accounting.
// What: ClusterTrustedAlloc (New, SetByteCap, ByteCap, LiveBlocks, LiveBytes, CommittedBytes, SlabCount, LargeRunCount, AllocBytes, AsAlloc, Release).
// How: guards each of the 21 slab size classes and the large-run list with striped leaf atomic.Spin locks, tracks counts atomically, and delegates PageRun management to TrustedPool.

import std.atomic
import std.mem
import std.raw

struct BinHead {
    head_addr: u64
}

/// Thread-safe per-cluster trusted allocator over 64 KiB slabs and large PageRuns.
/// Each size class and the large-run list are guarded by their own striped leaf `atomic.Spin`.
export linear view struct ClusterTrustedAlloc {
    pool: &TrustedPool
    // lock trusted allocator's cluster lock
    bins: [21]atomic.Spin[BinHead]
    // lock trusted allocator's cluster lock
    large_lock: atomic.Spin[BinHead]
    c_live_blocks: atomic.Atomic[u64]
    c_live_bytes: atomic.Atomic[u64]
    c_committed_bytes: atomic.Atomic[u64]
    c_slab_count: atomic.Atomic[u32]
    c_large_run_count: atomic.Atomic[u32]
    c_byte_cap: atomic.Atomic[u64]
}

/// Creates a new striped-lock ClusterTrustedAlloc backed by `pool` with configurable `byte_cap` (ML3).
export ClusterTrustedAlloc.New(pool: &TrustedPool, byte_cap: u64): ClusterTrustedAlloc from pool {
    return ClusterTrustedAlloc(
        pool: pool,
        bins: [
            atomic.Spin[BinHead].New(BinHead(head_addr: 0)),
            atomic.Spin[BinHead].New(BinHead(head_addr: 0)),
            atomic.Spin[BinHead].New(BinHead(head_addr: 0)),
            atomic.Spin[BinHead].New(BinHead(head_addr: 0)),
            atomic.Spin[BinHead].New(BinHead(head_addr: 0)),
            atomic.Spin[BinHead].New(BinHead(head_addr: 0)),
            atomic.Spin[BinHead].New(BinHead(head_addr: 0)),
            atomic.Spin[BinHead].New(BinHead(head_addr: 0)),
            atomic.Spin[BinHead].New(BinHead(head_addr: 0)),
            atomic.Spin[BinHead].New(BinHead(head_addr: 0)),
            atomic.Spin[BinHead].New(BinHead(head_addr: 0)),
            atomic.Spin[BinHead].New(BinHead(head_addr: 0)),
            atomic.Spin[BinHead].New(BinHead(head_addr: 0)),
            atomic.Spin[BinHead].New(BinHead(head_addr: 0)),
            atomic.Spin[BinHead].New(BinHead(head_addr: 0)),
            atomic.Spin[BinHead].New(BinHead(head_addr: 0)),
            atomic.Spin[BinHead].New(BinHead(head_addr: 0)),
            atomic.Spin[BinHead].New(BinHead(head_addr: 0)),
            atomic.Spin[BinHead].New(BinHead(head_addr: 0)),
            atomic.Spin[BinHead].New(BinHead(head_addr: 0)),
            atomic.Spin[BinHead].New(BinHead(head_addr: 0)),
        ],
        large_lock: atomic.Spin[BinHead].New(BinHead(head_addr: 0)),
        c_live_blocks: atomic.Atomic[u64].New(0),
        c_live_bytes: atomic.Atomic[u64].New(0),
        c_committed_bytes: atomic.Atomic[u64].New(0),
        c_slab_count: atomic.Atomic[u32].New(0),
        c_large_run_count: atomic.Atomic[u32].New(0),
        c_byte_cap: atomic.Atomic[u64].New(byte_cap),
    )
}

/// Updates the trusted-byte cap atomically (ML3).
export ClusterTrustedAlloc.SetByteCap(&self, byte_cap: u64) {
    // release; pairs with the acquire in ClusterTrustedAlloc.AllocBytes / ByteCap
    self.c_byte_cap.Store(byte_cap, atomic.Release)
}

/// Returns the configured trusted-byte cap.
export ClusterTrustedAlloc.ByteCap(&self): u64 {
    // acquire; pairs with the release in ClusterTrustedAlloc.SetByteCap
    return self.c_byte_cap.Load(atomic.Acquire)
}

/// Returns the number of live allocated blocks across all stripes.
export ClusterTrustedAlloc.LiveBlocks(&self): u64 {
    // acquire; pairs with FetchAdd/FetchSub in ClusterTrustedAlloc.AllocBytes/FreeBytes
    return self.c_live_blocks.Load(atomic.Acquire)
}

/// Returns the total live allocated bytes across all stripes.
export ClusterTrustedAlloc.LiveBytes(&self): u64 {
    // acquire; pairs with AcqRel CAS/FetchSub in ClusterTrustedAlloc.AllocBytes/FreeBytes
    return self.c_live_bytes.Load(atomic.Acquire)
}

/// Returns the total committed slab and page-run bytes currently held from TrustedSpace.
export ClusterTrustedAlloc.CommittedBytes(&self): u64 {
    // acquire; pairs with FetchAdd/FetchSub in ClusterTrustedAlloc.AllocBytes/FreeBytes
    return self.c_committed_bytes.Load(atomic.Acquire)
}

/// Returns the number of active 64 KiB slabs across all size classes.
export ClusterTrustedAlloc.SlabCount(&self): u32 {
    // acquire; pairs with FetchAdd/FetchSub in ClusterTrustedAlloc.AllocBytes/FreeBytes
    return self.c_slab_count.Load(atomic.Acquire)
}

/// Returns the number of active large PageRuns held by this cluster allocator.
export ClusterTrustedAlloc.LargeRunCount(&self): u32 {
    // acquire; pairs with FetchAdd/FetchSub in ClusterTrustedAlloc.AllocBytes/FreeBytes
    return self.c_large_run_count.Load(atomic.Acquire)
}

ClusterTrustedAlloc.TryReserveCap(&self, charge: u64): bool {
    // acquire; pairs with the release in SetByteCap
    cap := self.c_byte_cap.Load(atomic.Acquire)
    // acquire; pairs with AcqRel CAS/FetchSub in TryReserveCap / FreeBytes
    var cur := self.c_live_bytes.Load(atomic.Acquire)
    for {
        if charge > cap || cur > (cap -% charge) {
            return false
        }
        // acq_rel/acquire; pairs with live_bytes updates across threads
        res := self.c_live_bytes.CompareExchange(cur, cur +% charge, atomic.AcqRel, atomic.Acquire)
        if res.ok {
            return true
        }
        cur = res.value
    }
}

ClusterTrustedAlloc.ReleaseCap(&self, charge: u64) {
    // acq_rel; pairs with TryReserveCap / LiveBytes
    _ = self.c_live_bytes.FetchSub(charge, atomic.AcqRel)
}

/// Allocates `size` bytes aligned to `align` under striped leaf locks, failing cleanly with OutOfMemory at cap or exhaustion (AL8, ML3).
export ClusterTrustedAlloc.AllocBytes(&self, size: u64, align: u64): OutOfMemory!u64 {
    cls := ClassifyRequest(size, align)
    if cls == -2 {
        fail OutOfMemory
    }
    charge := ChargeForRequest(size, align) else {
        fail OutOfMemory
    }
    if !self.TryReserveCap(charge) {
        fail OutOfMemory
    }

    if cls >= 0 {
        var addr: u64 = 0
        {
            var g_pop := self.bins[cls].Lock()
            defer g_pop.Unlock()
            hdr_addr := FindFreeInSlabList(g_pop.Ref().head_addr)
            if hdr_addr != 0 {
                addr = PopSlabSlot(hdr_addr)
            }
        }
        if addr == 0 {
            // Allocate a fresh 64 KiB slab outside the bin lock so leaf locks never nest (CS18).
            run := self.pool.AllocPages(SlabPages) else {
                self.ReleaseCap(charge)
                fail OutOfMemory
            }
            new_hdr := InitSlabRun(run, cls)
            addr = PopSlabSlot(new_hdr)
            if addr == 0 {
                self.pool.FreePages(run) else {}
                self.ReleaseCap(charge)
                fail OutOfMemory
            }
            // acq_rel; pairs with Acquire in SlabCount / CommittedBytes (published before slab enters bin)
            _ = self.c_slab_count.FetchAdd(1, atomic.AcqRel)
            // acq_rel; pairs with Acquire in CommittedBytes
            _ = self.c_committed_bytes.FetchAdd(SlabBytes, atomic.AcqRel)
            var g_link := self.bins[cls].Lock()
            g_link.Mut().head_addr = LinkSlabHead(g_link.Ref().head_addr, new_hdr)
            g_link.Unlock()
        }
        // acq_rel; pairs with Acquire in LiveBlocks
        _ = self.c_live_blocks.FetchAdd(1, atomic.AcqRel)
        return addr
    }

    pages := Trunc[u32](charge / PageSize)
    run := self.pool.AllocPages(pages) else {
        self.ReleaseCap(charge)
        fail OutOfMemory
    }
    eff_size := if size == 0 { u64(1) } else { size }
    node_addr := InitLargeNode(run, charge, eff_size)
    // acq_rel; pairs with Acquire in LargeRunCount (published before run enters large list)
    _ = self.c_large_run_count.FetchAdd(1, atomic.AcqRel)
    // acq_rel; pairs with Acquire in CommittedBytes
    _ = self.c_committed_bytes.FetchAdd(charge, atomic.AcqRel)
    // acq_rel; pairs with Acquire in LiveBlocks
    _ = self.c_live_blocks.FetchAdd(1, atomic.AcqRel)
    {
        var g_large := self.large_lock.Lock()
        defer g_large.Unlock()
        g_large.Mut().head_addr = LinkLargeHead(g_large.Ref().head_addr, node_addr)
    }
    return run.Addr()
}

/// Frees a block previously returned by ClusterTrustedAlloc.AllocBytes with matching `size` and `align` (AL8).
/// Private to this module: a cluster block is freed only by the structure that owns it (a function's image through
/// FnStateTable.FreeImage, the code table's FreeImages; the shape store's blocks at epoch reclamation), never by address
/// from outside, where any holder of the allocator could free a live verified image or shape table and have the next
/// allocation reuse it.
ClusterTrustedAlloc.FreeBytes(&self, addr: u64, size: u64, align: u64): bool {
    if addr == 0 {
        return false
    }
    cls := ClassifyRequest(size, align)
    if cls == -2 {
        return false
    }
    if cls >= 0 {
        var freed := false
        var to_free: ?PageRun = none
        {
            var g_bin := self.bins[cls].Lock()
            defer g_bin.Unlock()
            res := FreeInSlabList(g_bin.Ref().head_addr, addr, cls)
            if res.ok {
                g_bin.Mut().head_addr = res.new_head
                to_free = res.empty_run
                freed = true
            }
        }
        if !freed {
            return false
        }
        if empty_run := to_free {
            // acq_rel; pairs with Acquire in SlabCount
            _ = self.c_slab_count.FetchSub(1, atomic.AcqRel)
            // acq_rel; pairs with Acquire in CommittedBytes
            _ = self.c_committed_bytes.FetchSub(SlabBytes, atomic.AcqRel)
            self.pool.FreePages(empty_run) else {}
        }
        // acq_rel; pairs with Acquire in LiveBlocks
        _ = self.c_live_blocks.FetchSub(1, atomic.AcqRel)
        self.ReleaseCap(SizeClasses[cls])
        return true
    }

    var freed_large := false
    var run_opt: ?PageRun = none
    var charge: u64 = 0
    {
        var g_large := self.large_lock.Lock()
        defer g_large.Unlock()
        lres := RemoveLargeNode(g_large.Ref().head_addr, addr)
        if lres.ok {
            g_large.Mut().head_addr = lres.new_head
            run_opt = lres.run
            charge = lres.charge
            freed_large = true
        }
    }
    if !freed_large {
        return false
    }
    if r := run_opt {
        // acq_rel; pairs with Acquire in LargeRunCount
        _ = self.c_large_run_count.FetchSub(1, atomic.AcqRel)
        // acq_rel; pairs with Acquire in CommittedBytes
        _ = self.c_committed_bytes.FetchSub(charge, atomic.AcqRel)
        self.pool.FreePages(r) else {}
    }
    // acq_rel; pairs with Acquire in LiveBlocks
    _ = self.c_live_blocks.FetchSub(1, atomic.AcqRel)
    self.ReleaseCap(charge)
    return true
}

ClusterMemAllocCb(ctx: *u8, n: int, align: int): *u8 {
    if raw.IsNull(ctx) || n < 0 || align <= 0 {
        return raw.Null[u8]()
    }
    c := RawContextRef[ClusterTrustedAlloc](raw.Addr(ctx))
    addr := c.AllocBytes(Cast[u64](n), Cast[u64](align)) else {
        return raw.Null[u8]()
    }
    return RawPtrU8(addr)
}

ClusterMemResizeCb(ctx: *u8, p: *u8, old: int, new: int, align: int): bool {
    if raw.IsNull(ctx) {
        return false
    }
    return ResizeTrustedCommon(p, old, new, align)
}

ClusterMemFreeCb(ctx: *u8, p: *u8, n: int, align: int) {
    if raw.IsNull(ctx) || raw.IsNull(p) || n < 0 || align <= 0 {
        return
    }
    c := RawContextRef[ClusterTrustedAlloc](raw.Addr(ctx))
    _ = c.FreeBytes(u64(raw.Addr(p)), Cast[u64](n), Cast[u64](align))
}

const ClusterAllocTable = mem.AllocTable(alloc: ClusterMemAllocCb, resize: ClusterMemResizeCb, free: ClusterMemFreeCb)

/// Returns a safe std.core Alloc adapter backed by this ClusterTrustedAlloc via mem.Custom (C15, SX4).
export ClusterTrustedAlloc.AsAlloc(&self): Alloc from self {
    return RawCustomAlloc[ClusterTrustedAlloc](self, RawPtrU8(u64(raw.Addr(raw.Of(self)))), &ClusterAllocTable)
}

/// Performs the AL8 leak census, releases all remaining slabs and large PageRuns back to TrustedSpace,
/// and consumes this linear ClusterTrustedAlloc.
export ClusterTrustedAlloc.Release(self): LeakCensus {
    ClusterTrustedAlloc(
        pool,
        bins,
        large_lock,
        c_live_blocks,
        c_live_bytes,
        c_committed_bytes,
        c_slab_count,
        c_large_run_count,
        c_byte_cap,
    ) := self
    _ = c_committed_bytes
    _ = c_slab_count
    _ = c_large_run_count
    _ = c_byte_cap
    // acquire; pairs with AcqRel FetchAdd/FetchSub in AllocBytes/FreeBytes
    leaked_b := c_live_blocks.Load(atomic.Acquire)
    // acquire; pairs with AcqRel CAS/FetchSub in TryReserveCap/ReleaseCap
    leaked_bytes := c_live_bytes.Load(atomic.Acquire)
    var freed_slabs: u32 = 0
    for i in 0..SizeClassCount {
        var g_bin := bins[i].Lock()
        var cur := g_bin.Ref().head_addr
        g_bin.Mut().head_addr = 0
        g_bin.Unlock()
        for cur != 0 {
            hdr := RawRead[SlabHeader](cur)
            pool.FreePages(hdr.run) else {}
            freed_slabs = freed_slabs +% 1
            cur = hdr.next_slab
        }
    }
    var freed_large: u32 = 0
    var lcur := large_lock.Into().head_addr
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
