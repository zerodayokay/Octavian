// Why: both per-agent and cluster-wide trusted allocators share slab size classes, intrusive freelist headers, large-run headers, and TrustedPool page management.
// What: SizeClassCount, SlabPages, SlabBytes, MaxSlabAllocBytes, UnlimitedTrustedBytes, SizeClassBytes, LeakCensus, TrustedPool, TrustedAlloc, and internal slab/large-node helpers.
// How: TrustedPool serializes PageRun allocation, retirement, and coalesced frees on TrustedSpace, while TrustedAlloc provides a unified view over AgentTrustedAlloc and ClusterTrustedAlloc.

import oct_base.bits
import oct_platform.vm
import std.atomic
import std.raw

/// Number of segregated size classes served from 64 KiB slabs.
export const SizeClassCount: int = 21

/// Number of 4 KiB pages per trusted-allocator slab (64 KiB = 16 pages, AL8).
export const SlabPages: u32 = 16

/// Byte size of one trusted-allocator slab (65536 bytes).
export const SlabBytes: u64 = 65536

/// Maximum allocation size served from segregated slabs; larger allocations use direct PageRuns (AL8).
export const MaxSlabAllocBytes: u64 = 2048

/// Sentinel byte cap meaning unlimited (bounded only by TrustedSpace reservation).
export const UnlimitedTrustedBytes: u64 = 0xFFFF_FFFF_FFFF_FFFF

const SlabHeaderBytes: u64 = 64
const SlabBitmapWords: u64 = 64
const SlabBitmapBytes: u64 = SlabBitmapWords *% 8
const SlabPayloadBytes: u64 = SlabBytes -% SlabBitmapBytes -% SlabHeaderBytes
const SlabMagic: u32 = 0x534C_4142

const LargeNodeBytes: u64 = 64
const LargeMagic: u32 = 0x4C41_5247

const SizeClasses: [21]u64 = [
    16, 24, 32, 40, 48, 64, 80, 96,
    128, 160, 192, 256, 320, 384, 512, 640,
    768, 1024, 1280, 1536, 2048,
]

/// Returns the segregated size class byte size for index `idx`, or 0 if out of range.
export SizeClassBytes(idx: int): u64 {
    if idx < 0 || idx >= SizeClassCount {
        return 0
    }
    return SizeClasses[idx]
}

/// Leak census returned when releasing an AgentTrustedAlloc or ClusterTrustedAlloc.
export struct LeakCensus {
    /// Number of blocks still live (unfreed) at release time.
    export leaked_blocks: u64
    /// Number of bytes still live (unfreed) at release time.
    export leaked_bytes: u64
    /// Number of 64 KiB slabs forcefully reclaimed at release time.
    export freed_slabs: u32
    /// Number of large PageRuns forcefully reclaimed at release time.
    export freed_large_runs: u32
}

struct PoolHandles {
    ts_addr: uint
    tbl_addr: uint
}

/// Thread-safe handle synchronizing access to a cluster's TrustedSpace and ReservationTable.
/// Linear: must be closed via Close() before the borrowed TrustedSpace and ReservationTable end.
export linear view struct TrustedPool {
    // lock trusted allocator's cluster lock
    lock: atomic.Spin[PoolHandles]
    ts_base: u64
    marker_ts: [0]mut TrustedSpace
    marker_tbl: [0]&vm.ReservationTable
}

unsafe impl Send for TrustedPool {}
unsafe impl Share for TrustedPool {}

/// Creates a synchronized TrustedPool borrowing `ts` and `res_table` for the cluster lifetime.
export TrustedPool.New(ts: mut TrustedSpace, res_table: &vm.ReservationTable): TrustedPool from ts, res_table {
    ts_addr := raw.Addr(raw.OfMut(ts))
    tbl_addr := raw.Addr(raw.Of(res_table))
    return TrustedPool(
        lock: atomic.Spin[PoolHandles].New(PoolHandles(ts_addr: ts_addr, tbl_addr: tbl_addr)),
        ts_base: ts.Base(),
        marker_ts: [],
        marker_tbl: [],
    )
}

/// Returns the base virtual address of the underlying TrustedSpace.
export TrustedPool.Base(&self): u64 {
    return self.ts_base
}

/// Allocates and commits `pages` contiguous 4 KiB pages from the underlying TrustedSpace.
export TrustedPool.AllocPages(&self, pages: u32): vm.Error!PageRun {
    var g := self.lock.Lock()
    defer g.Unlock()
    h := *g.Ref()
    ts := RawRefMut[PoolHandles, TrustedSpace](g.Mut(), u64(h.ts_addr))
    tbl := RawRef[TrustedPool, vm.ReservationTable](self, u64(h.tbl_addr))
    return try ts.AllocPages(tbl, pages)
}

/// Decommits and frees `run` back to the underlying TrustedSpace. Private to this module, as the space's: a `PageRun`
/// is a plain value, so a copy kept past its free names whatever run takes those pages next (a cluster slab of live
/// verified images), and only the structure that allocated a run may free it.
TrustedPool.FreePages(&self, run: PageRun): vm.Error!void {
    var g := self.lock.Lock()
    defer g.Unlock()
    h := *g.Ref()
    ts := RawRefMut[PoolHandles, TrustedSpace](g.Mut(), u64(h.ts_addr))
    tbl := RawRef[TrustedPool, vm.ReservationTable](self, u64(h.tbl_addr))
    try ts.FreePages(tbl, run)
}

/// Records a replaced table/page run on the underlying TrustedSpace's retired list until cluster teardown;
/// private to this module, as FreePages.
TrustedPool.RetireRun(&self, run: PageRun): vm.Error!void {
    var g := self.lock.Lock()
    defer g.Unlock()
    h := *g.Ref()
    ts := RawRefMut[PoolHandles, TrustedSpace](g.Mut(), u64(h.ts_addr))
    try ts.RetireRun(run)
}

/// Returns the number of retired runs currently held by the underlying TrustedSpace.
export TrustedPool.RetiredCount(&self): int {
    var g := self.lock.Lock()
    defer g.Unlock()
    h := *g.Ref()
    ts := RawRef[PoolHandles, TrustedSpace](g.Ref(), u64(h.ts_addr))
    return ts.RetiredCount()
}

/// Returns the number of coalesced free runs currently tracked by the underlying TrustedSpace.
export TrustedPool.FreeRunCount(&self): int {
    var g := self.lock.Lock()
    defer g.Unlock()
    h := *g.Ref()
    ts := RawRef[PoolHandles, TrustedSpace](g.Ref(), u64(h.ts_addr))
    return ts.FreeRunCount()
}

/// Writes an aligned u64 inside a live `PageRun` of the underlying TrustedSpace (SX4).
export TrustedPool.WriteU64(&self, run: PageRun, byte_off: u64, val: u64): bool {
    var g := self.lock.Lock()
    defer g.Unlock()
    h := *g.Ref()
    ts := RawRef[PoolHandles, TrustedSpace](g.Ref(), u64(h.ts_addr))
    return ts.WriteU64(run, byte_off, val)
}

/// Reads an aligned u64 inside a live or retired `PageRun` of the underlying TrustedSpace (SX4).
export TrustedPool.ReadU64(&self, run: PageRun, byte_off: u64): u64 {
    var g := self.lock.Lock()
    defer g.Unlock()
    h := *g.Ref()
    ts := RawRef[PoolHandles, TrustedSpace](g.Ref(), u64(h.ts_addr))
    return ts.ReadU64(run, byte_off)
}

/// Consumes this TrustedPool, releasing its loans on TrustedSpace and ReservationTable.
export TrustedPool.Close(self) {
    TrustedPool(lock, ts_base, marker_ts, marker_tbl) := self
    _ = lock
    _ = ts_base
    _ = marker_ts
    _ = marker_tbl
}

struct SlabHeader {
    run: PageRun
    next_slab: u64
    prev_slab: u64
    free_head: u64
    live_count: u32
    total_slots: u32
    class_idx: u32
    magic: u32
}

struct LargeNode {
    run: PageRun
    next_node: u64
    prev_node: u64
    live_charge: u64
    req_bytes: u64
    magic: u32
    reserved: u32
}

// Classifies `(size, align)` into `-1` (large PageRun), `0..SizeClassCount-1` (slab class), or `-2` (invalid).
ClassifyRequest(size: u64, align: u64): int {
    eff_align := if align == 0 { u64(1) } else { align }
    if !bits.IsPowerOfTwo(eff_align) || eff_align > PageSize {
        return -2
    }
    eff_size := if size == 0 { u64(1) } else { size }
    if eff_size > MaxSlabAllocBytes || eff_align > MaxSlabAllocBytes {
        return -1
    }
    amask := eff_align -% 1
    for i in 0..SizeClassCount {
        csize := SizeClasses[i]
        if csize >= eff_size && (csize & amask) == 0 {
            return i
        }
    }
    return -1
}

ChargeForRequest(size: u64, align: u64): ?u64 {
    cls := ClassifyRequest(size, align)
    if cls == -2 {
        return none
    }
    if cls >= 0 {
        return some(SizeClasses[cls])
    }
    eff_size := if size == 0 { u64(1) } else { size }
    if eff_size > (0x7FFF_FFFF_FFFF_FFFF -% LargeNodeBytes -% PageSize) {
        return none
    }
    total := eff_size +% LargeNodeBytes
    pages := (total +% (PageSize -% 1)) / PageSize
    if pages == 0 || pages > 0xFFFF_FFFF {
        return none
    }
    return some(pages *% PageSize)
}

InitSlabRun(run: PageRun, class_idx: int): u64 {
    csize := SizeClasses[class_idx]
    base := run.Addr()
    slots := Trunc[u32](SlabPayloadBytes / csize)
    // Link slots in ascending order so allocations start at slab base.
    var i: u32 = 0
    for i < slots {
        slot_addr := base +% (u64(i) *% csize)
        next_addr := if i +% 1 < slots { base +% (u64(i +% 1) *% csize) } else { 0 }
        RawWrite[u64](slot_addr, next_addr)
        i = i +% 1
    }
    bmp_addr := base +% SlabPayloadBytes
    hdr_addr := bmp_addr +% SlabBitmapBytes
    hdr := SlabHeader(
        run: run,
        next_slab: 0,
        prev_slab: 0,
        free_head: if slots > 0 { base } else { 0 },
        live_count: 0,
        total_slots: slots,
        class_idx: Trunc[u32](class_idx),
        magic: SlabMagic,
    )
    RawZeroU64Words(bmp_addr, SlabBitmapWords)
    RawWrite[SlabHeader](hdr_addr, hdr)
    return hdr_addr
}

PopSlabSlot(hdr_addr: u64): u64 {
    var hdr := RawRead[SlabHeader](hdr_addr)
    slot_addr := hdr.free_head
    if slot_addr == 0 {
        return 0
    }
    csize := SizeClasses[Cast[int](hdr.class_idx)]
    base := hdr.run.Addr()
    slot_idx := (slot_addr -% base) / csize
    word_addr := base +% SlabPayloadBytes +% ((slot_idx >> 6) *% 8)
    RawWrite[u64](word_addr, RawRead[u64](word_addr) | (u64(1) << (slot_idx & 63)))
    next := RawRead[u64](slot_addr)
    hdr.free_head = next
    hdr.live_count = hdr.live_count +% 1
    RawWrite[SlabHeader](hdr_addr, hdr)
    return slot_addr
}

FindFreeInSlabList(head_addr: u64): u64 {
    var cur := head_addr
    for cur != 0 {
        hdr := RawRead[SlabHeader](cur)
        if hdr.magic == SlabMagic && hdr.free_head != 0 {
            return cur
        }
        cur = hdr.next_slab
    }
    return 0
}

LinkSlabHead(head_addr: u64, hdr_addr: u64): u64 {
    var hdr := RawRead[SlabHeader](hdr_addr)
    hdr.prev_slab = 0
    hdr.next_slab = head_addr
    RawWrite[SlabHeader](hdr_addr, hdr)
    if head_addr != 0 {
        var old_hdr := RawRead[SlabHeader](head_addr)
        old_hdr.prev_slab = hdr_addr
        RawWrite[SlabHeader](head_addr, old_hdr)
    }
    return hdr_addr
}

UnlinkSlab(head_addr: u64, hdr_addr: u64): u64 {
    hdr := RawRead[SlabHeader](hdr_addr)
    prev := hdr.prev_slab
    next := hdr.next_slab
    if prev != 0 {
        var ph := RawRead[SlabHeader](prev)
        ph.next_slab = next
        RawWrite[SlabHeader](prev, ph)
    }
    if next != 0 {
        var nh := RawRead[SlabHeader](next)
        nh.prev_slab = prev
        RawWrite[SlabHeader](next, nh)
    }
    return if prev == 0 { next } else { head_addr }
}

FreeInSlabList(head_addr: u64, slot_addr: u64, class_idx: int): (ok: bool, new_head: u64, empty_run: ?PageRun) {
    csize := SizeClasses[class_idx]
    var cur := head_addr
    for cur != 0 {
        var hdr := RawRead[SlabHeader](cur)
        if hdr.magic != SlabMagic {
            return (ok: false, new_head: head_addr, empty_run: none)
        }
        base := hdr.run.Addr()
        end := base +% (u64(hdr.total_slots) *% csize)
        if slot_addr >= base && slot_addr < end && ((slot_addr -% base) % csize) == 0 {
            if hdr.live_count == 0 {
                return (ok: false, new_head: head_addr, empty_run: none)
            }
            slot_idx := (slot_addr -% base) / csize
            word_addr := base +% SlabPayloadBytes +% ((slot_idx >> 6) *% 8)
            mask := u64(1) << (slot_idx & 63)
            word := RawRead[u64](word_addr)
            if (word & mask) == 0 {
                return (ok: false, new_head: head_addr, empty_run: none)
            }
            RawWrite[u64](word_addr, word & (0xFFFF_FFFF_FFFF_FFFF ^ mask))
            RawWrite[u64](slot_addr, hdr.free_head)
            hdr.free_head = slot_addr
            hdr.live_count = hdr.live_count -% 1
            RawWrite[SlabHeader](cur, hdr)
            if hdr.live_count == 0 {
                nh := UnlinkSlab(head_addr, cur)
                return (ok: true, new_head: nh, empty_run: some(hdr.run))
            }
            return (ok: true, new_head: head_addr, empty_run: none)
        }
        cur = hdr.next_slab
    }
    return (ok: false, new_head: head_addr, empty_run: none)
}

InitLargeNode(run: PageRun, live_charge: u64, req_bytes: u64): u64 {
    run_bytes := u64(run.Pages()) *% PageSize
    node_addr := run.Addr() +% (run_bytes -% LargeNodeBytes)
    node := LargeNode(
        run: run,
        next_node: 0,
        prev_node: 0,
        live_charge: live_charge,
        req_bytes: req_bytes,
        magic: LargeMagic,
        reserved: 0,
    )
    RawWrite[LargeNode](node_addr, node)
    return node_addr
}

LinkLargeHead(head_addr: u64, node_addr: u64): u64 {
    var node := RawRead[LargeNode](node_addr)
    node.prev_node = 0
    node.next_node = head_addr
    RawWrite[LargeNode](node_addr, node)
    if head_addr != 0 {
        var old_node := RawRead[LargeNode](head_addr)
        old_node.prev_node = node_addr
        RawWrite[LargeNode](head_addr, old_node)
    }
    return node_addr
}

RemoveLargeNode(head_addr: u64, addr: u64): (ok: bool, new_head: u64, run: ?PageRun, charge: u64) {
    var cur := head_addr
    for cur != 0 {
        node := RawRead[LargeNode](cur)
        if node.magic != LargeMagic {
            return (ok: false, new_head: head_addr, run: none, charge: 0)
        }
        if node.run.Addr() == addr {
            prev := node.prev_node
            next := node.next_node
            if prev != 0 {
                var pn := RawRead[LargeNode](prev)
                pn.next_node = next
                RawWrite[LargeNode](prev, pn)
            }
            if next != 0 {
                var nxn := RawRead[LargeNode](next)
                nxn.prev_node = prev
                RawWrite[LargeNode](next, nxn)
            }
            nh := if prev == 0 { next } else { head_addr }
            return (ok: true, new_head: nh, run: some(node.run), charge: node.live_charge)
        }
        cur = node.next_node
    }
    return (ok: false, new_head: head_addr, run: none, charge: 0)
}

/// Polymorphic safe view adapter exposing `AsAlloc()` over either AgentTrustedAlloc or ClusterTrustedAlloc (C15, SX4).
export view struct TrustedAlloc {
    is_cluster: bool
    agent: ?&AgentTrustedAlloc
    cluster: ?&ClusterTrustedAlloc
}

/// Creates a TrustedAlloc view wrapping a single-owner AgentTrustedAlloc.
export TrustedAlloc.FromAgent(a: &AgentTrustedAlloc): TrustedAlloc from a {
    return TrustedAlloc(is_cluster: false, agent: some(a), cluster: none)
}

/// Creates a TrustedAlloc view wrapping a thread-safe ClusterTrustedAlloc.
export TrustedAlloc.FromCluster(c: &ClusterTrustedAlloc): TrustedAlloc from c {
    return TrustedAlloc(is_cluster: true, agent: none, cluster: some(c))
}

/// Returns a std.core Alloc backed by the wrapped trusted allocator via mem.Custom (C15, SX4).
export TrustedAlloc.AsAlloc(&self): Alloc from self {
    if self.is_cluster {
        if c := self.cluster {
            return c.AsAlloc()
        }
    }
    if a := self.agent {
        return a.AsAlloc()
    }
    // Fallback null allocator (unreachable when constructed via FromAgent / FromCluster).
    return RawCustomAlloc[TrustedAlloc](self, raw.Null[u8](), &AgentAllocTable)
}

/// Returns the live block count of the wrapped trusted allocator.
export TrustedAlloc.LiveBlocks(&self): u64 {
    if self.is_cluster {
        if c := self.cluster {
            return c.LiveBlocks()
        }
    }
    if a := self.agent {
        return a.LiveBlocks()
    }
    return 0
}

/// Returns the live byte count of the wrapped trusted allocator.
export TrustedAlloc.LiveBytes(&self): u64 {
    if self.is_cluster {
        if c := self.cluster {
            return c.LiveBytes()
        }
    }
    if a := self.agent {
        return a.LiveBytes()
    }
    return 0
}

/// Returns the committed page bytes held by the wrapped trusted allocator.
export TrustedAlloc.CommittedBytes(&self): u64 {
    if self.is_cluster {
        if c := self.cluster {
            return c.CommittedBytes()
        }
    }
    if a := self.agent {
        return a.CommittedBytes()
    }
    return 0
}
