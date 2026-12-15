// Why: Manages the process-wide pool of dual-mapped `std.vm.CodeRegion`s, handing out 64 KiB W^X chunks, tracking unwind tables, and supporting lock-free per-chunk emit leases.
// What: `CodeSpaceFull`, `CodeSpaceError`, `CodeRegionBytes`, `MaxCodeRegions`, `MaxDynamicCodeRegions`, `CodeChunkBytes`, `CodeRegionCount`, `Chunk`, `CodeSpace`, `CodeSpaceGuard`, and `FreshCodeWrite`.
// How: Allocates zero regions until the first chunk request, grows `HeapList[RegionSlot]` dynamically with hole reuse, guards multi-space lifetimes with an odd/even generation counter, and routes `std.vm` mutations through audited ops.

import native
import oct_base.bits
import std.atomic
import std.mem
import std.raw
import stdvm = std.vm

/// The code space has no free chunk and holds as many regions as its cap allows. `oct_jit.rt` runs code GC on
/// it, then maps it to `CompileError.CodeSpace`. `std.vm.CodeRegion` itself has no process-wide cap (its
/// table grows dynamically): a region std cannot make reports its error (`OutOfMemory` when the table cannot grow).
export error CodeSpaceFull

/// What a code-space operation can fail with: `vm.Error`'s members and `CodeSpaceFull`.
export type CodeSpaceError = CodeSpaceFull | OutOfMemory | Misaligned | Unsupported | Os | RangeError

/// One code region's size: 64 MiB (reserved regions charge no OS commit until chunks are committed).
export const CodeRegionBytes: int = 67_108_864

/// Default region cap for a code space (1 GiB). Callers may configure up to `MaxDynamicCodeRegions`.
export const MaxCodeRegions: int = 16

/// Upper bound on dynamically grown code regions per `CodeSpace` (4,096 x 64 MiB = 256 GiB; fits `Chunk.region: u16`).
export const MaxDynamicCodeRegions: int = 4096

/// The size of a chunk, the unit a cluster's code GC owns.
export const CodeChunkBytes: int = 65_536

// Chunks per region, and the 64-bit words of a region's chunk bitmap.
const ChunksPerRegion: int = 1024
const ChunkWords: int = 16

/// Returns the OS page size used by `std.vm.CodeRegion` (4 KiB on x86-64, 16 KiB on Apple Silicon).
export CodePageBytes(): int {
    is_macos := match Target.os {
        .Macos { true }
        _ { false }
    }
    return if is_macos && Target.arch == Arch.Arm64 { 16_384 } else { Cast[int](PageBytes) }
}

// Chunk 0 of each region is reserved for the region's header, shim table, and unwind data (offsets 0 and
// 64), committed with the region and never handed to a cluster. Its bit is set while the region lives.
const RegionChunkBit: u64 = 1

// Windows ERROR_BUSY, also used by Mk 0.9 `CodeRegion.Split` for overlapping slice claims on all targets.
const BusyOsCode: i64 = 170

// Process-wide count of live code regions (read by lockdown checks).
var CodeRegionsLive: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)

// Process-wide claim on the one code space, since the code map's ring (code_map_store.mk) is one per process, and its
// generation: odd while a `CodeSpace` lives, even otherwise. `CodeSpace.New` moves it from g to g + 1 and `Release`
// to g + 2, so each space has its own odd value, which its chunks carry; the last one stays claimed after its space
// (`LastSpaceGeneration`), so no value is handed out twice.
var CodeSpaceClaim: atomic.Atomic[u32] = atomic.Atomic[u32].New(0)

// The last generation: after its space is released the claim stays odd, and every later `CodeSpace.New` is
// `Unsupported`, since a wrap would hand an earlier space's generation, and its kept chunks, to a new space.
// Engines may follow each other sequentially in a process, so 2^31 spaces exceeds normal process lifetimes.
const LastSpaceGeneration: u32 = 0xFFFF_FFFF

// Offsets inside the lazily allocated `VmReserve`/`VmCommit` backing block used by `CodeSpace.New` / `NewFresh`
// when no `&Heap` is passed (`NewWithHeap` uses `h.Alloc()` directly). Layout:
//   [0]                   HeapList[RegionSlot]  (same offset 0 as Heap-allocated boxes so Slots/SlotsMut share one path)
//   [VmBoxFhOff()]        std.mem.FixedHeap     (pinned immovable address so FixedHeap.Alloc stays valid until Release)
//   [VmBoxSizeOff()]      u64 total_bytes       (saved for native.VmRelease on CodeSpace.Release)
//   [VmBoxBufOff() ..)    backing byte buffer for std.mem.FixedHeap.New
AlignUpSmall(v: int, align: int): int {
    return (v + align - 1) & ~(align - 1)
}

VmBoxFhOff(): int {
    return AlignUpSmall(SizeOf[HeapList[RegionSlot]](), AlignOf[mem.FixedHeap]())
}

VmBoxSizeOff(): int {
    return AlignUpSmall(VmBoxFhOff() + SizeOf[mem.FixedHeap](), 8)
}

VmBoxBufOff(): int {
    return AlignUpSmall(VmBoxSizeOff() + 8, 64)
}

CodePoolVmBoxBytes(limit: int): ?u64 {
    var cap: u64 = 4
    lim := Cast[u64](limit)
    for cap < lim {
        cap = cap << 1
    }
    hdr := Cast[u64](VmBoxBufOff())
    slot_bytes := Cast[u64](SizeOf[RegionSlot]())
    // Room for power-of-two doubling (old cap/2 + new cap live simultaneously during growth) plus TLSF metadata.
    need := hdr +% (cap *% slot_bytes *% 2) +% (cap *% 32) +% 65536
    return bits.AlignUpU64(need, GranuleAlign)
}

// Single audited storage helper for `CodePool.regions_box`: lazily allocates the `HeapList[RegionSlot]` box on the
// first `AddRegion` (keeping `CodeSpace.New` free of OS calls), pushes a new `RegionSlot`, and releases all
// slots plus the backing storage on `CodeSpace.Release`.
CodePoolRegionsOp(box_addr: mut uint, heap_alloc: uint, limit: int, push_slot: ?RegionSlot, free_all: bool): bool {
    unsafe "invariant: heap_alloc is either 0 (box_addr is 0 or a 64 KiB-aligned VmReserve/VmCommit block holding HeapList[RegionSlot] at 0, pinned std.mem.FixedHeap at VmBoxFhOff(), u64 total_bytes at VmBoxSizeOff(), and FixedHeap's buffer from VmBoxBufOff()) or a permanent Heap.Alloc() address (box_addr is 0 or a HeapList[RegionSlot] allocated from that &Alloc); caller exclusively owns this CodePool under space.pool lock or CodeSpace.Release; established by: CodeSpace.New/NewWithHeap, Spin[CodePool], and CodeSpace.Release" {
        if heap_alloc != 0 {
            alloc := &*raw.FromAddr[Alloc](heap_alloc)
            if free_all {
                if s := push_slot {
                    s.Drop()
                }
                if *box_addr == 0 {
                    return true
                }
                lp := raw.FromAddr[HeapList[RegionSlot]](*box_addr)
                var list := raw.Read[HeapList[RegionSlot]](lp)
                for slot := list.Pop() {
                    slot.Drop()
                }
                list.FreeEmpty(alloc)
                alloc.FreeBytes(raw.PtrCast[HeapList[RegionSlot], u8](lp), SizeOf[HeapList[RegionSlot]](), AlignOf[HeapList[RegionSlot]]())
                *box_addr = 0
                return true
            }
            if slot := push_slot {
                if *box_addr == 0 {
                    raw_mem := alloc.Bytes(SizeOf[HeapList[RegionSlot]](), AlignOf[HeapList[RegionSlot]]())
                    if raw.IsNull(raw_mem) {
                        slot.Drop()
                        return false
                    }
                    lp := raw.PtrCast[u8, HeapList[RegionSlot]](raw_mem)
                    raw.Write[HeapList[RegionSlot]](lp, HeapList[RegionSlot].New(alloc))
                    *box_addr = raw.Addr(lp)
                }
                lp := raw.FromAddr[HeapList[RegionSlot]](*box_addr)
                (*lp).Push(alloc, slot) else {
                    slot.Drop()
                    return false
                }
                return true
            }
            return true
        }
        if free_all {
            if s := push_slot {
                s.Drop()
            }
            if *box_addr == 0 {
                return true
            }
            base := raw.FromAddr[u8](*box_addr)
            fh_ptr := raw.PtrCast[u8, mem.FixedHeap](raw.Offset(base, VmBoxFhOff()))
            sz_ptr := raw.PtrCast[u8, u64](raw.Offset(base, VmBoxSizeOff()))
            alloc := (*fh_ptr).Alloc()
            lp := raw.PtrCast[u8, HeapList[RegionSlot]](base)
            var list := raw.Read[HeapList[RegionSlot]](lp)
            for slot := list.Pop() {
                slot.Drop()
            }
            list.FreeEmpty(alloc)
            total_bytes := raw.Read[u64](sz_ptr)
            _ = native.VmRelease(u64(*box_addr), total_bytes)
            *box_addr = 0
            return true
        }
        if slot := push_slot {
            if *box_addr == 0 {
                total_bytes := CodePoolVmBoxBytes(limit) else {
                    slot.Drop()
                    return false
                }
                res := native.VmReserve(total_bytes)
                if !res.ok || res.addr == 0 {
                    slot.Drop()
                    return false
                }
                com := native.VmCommit(res.addr, total_bytes)
                if !com.ok {
                    _ = native.VmRelease(res.addr, total_bytes)
                    slot.Drop()
                    return false
                }
                base := raw.FromAddr[u8](Trunc[uint](res.addr))
                fh_ptr := raw.PtrCast[u8, mem.FixedHeap](raw.Offset(base, VmBoxFhOff()))
                sz_ptr := raw.PtrCast[u8, u64](raw.Offset(base, VmBoxSizeOff()))
                buf_off := VmBoxBufOff()
                buf := raw.SliceMut[u8](raw.Offset(base, buf_off), Cast[int](total_bytes) - buf_off)
                raw.Write[mem.FixedHeap](fh_ptr, mem.FixedHeap.New(buf))
                raw.Write[u64](sz_ptr, total_bytes)
                alloc := (*fh_ptr).Alloc()
                lp := raw.PtrCast[u8, HeapList[RegionSlot]](base)
                raw.Write[HeapList[RegionSlot]](lp, HeapList[RegionSlot].New(alloc))
                *box_addr = raw.Addr(base)
            }
            base := raw.FromAddr[u8](*box_addr)
            fh_ptr := raw.PtrCast[u8, mem.FixedHeap](raw.Offset(base, VmBoxFhOff()))
            alloc := (*fh_ptr).Alloc()
            lp := raw.PtrCast[u8, HeapList[RegionSlot]](base)
            (*lp).Push(alloc, slot) else {
                slot.Drop()
                return false
            }
            return true
        }
        return true
    }
}

CodePool.Slots(&self): []RegionSlot from self {
    unsafe "invariant: when regions_box == 0 returns a zero-length slice with a nonnull aligned dangling pointer (never dereferenced, matching std/core/mem_internal.mk Dangling); otherwise regions_box points to a live HeapList[RegionSlot] owned by self while self is borrowed; established by: CodePoolRegionsOp and Spin[CodePool]" {
        if self.regions_box == 0 {
            return raw.Slice[RegionSlot](raw.FromAddr[RegionSlot](Trunc[uint](AlignOf[RegionSlot]())), 0)
        }
        return (*raw.FromAddr[HeapList[RegionSlot]](self.regions_box)).Items()
    }
}

CodePool.SlotsMut(mut self): mut []RegionSlot from self {
    unsafe "invariant: when regions_box == 0 returns a zero-length mutable slice with a nonnull aligned dangling pointer (never dereferenced, matching std/core/mem_internal.mk Dangling); otherwise regions_box points to a live HeapList[RegionSlot] exclusively owned by mut self; established by: CodePoolRegionsOp and Spin[CodePool]" {
        if self.regions_box == 0 {
            return raw.SliceMut[RegionSlot](raw.FromAddr[RegionSlot](Trunc[uint](AlignOf[RegionSlot]())), 0)
        }
        return (*raw.FromAddr[HeapList[RegionSlot]](self.regions_box)).ItemsMut()
    }
}

/// Returns the number of code regions live in this process: 0 until the first chunk request.
export CodeRegionCount(): int {
    // acquire; pairs with the release in AddRegion, ReleaseSlotRegion, and CodeSpace.Release
    return Cast[int](CodeRegionsLive.Load(atomic.Acquire))
}

/// A chunk handed out by `CodeSpaceGuard.NewChunk`: a 64 KiB sub-range of one region. Plain, so its fields
/// are private: only this module makes one, and `Write` checks it names a handed-out chunk of the live code space.
export struct Chunk {
    // The generation of the code space that handed it out (`CodeSpaceClaim`).
    space: u32
    region: u16
    index: u16
    exec: u64
}

/// Returns the executable address of the chunk's first byte, the base its code objects are relocated against.
export Chunk.Base(&self): u64 {
    return self.exec
}

/// The index of the region this chunk lies in, within its code space.
export Chunk.RegionIndex(&self): int {
    return Cast[int](self.region)
}

/// Returns the chunk 0 of this chunk's region: the region's own chunk, for its header, shim table and unwind data.
export Chunk.RegionChunk(&self): Chunk {
    return Chunk(
        space: self.space,
        region: self.region,
        index: 0,
        exec: self.exec -% u64(self.index) *% Trunc[u64](CodeChunkBytes),
    )
}

// One dynamically allocated region entry inside `CodePool.regions`. Emptied regions leave a `none` hole reused by the
// next `AddRegion`, keeping existing `Chunk.region` indices stable.
linear struct RegionSlot {
    region: ?stdvm.CodeRegion
    // Executable base (`CodeRegion.Entry(0)`), cached so chunk address math needs no unsafe call.
    exec_base: u64
    // One bit per chunk (0..1023), set while handed out (chunk 0 always set while the region is live).
    used: [16]u64
    // One bit per chunk (0..1023), set while a concurrent `CodeChunkSlice` lease holds that chunk.
    leased: [16]u64
    // One bit per 4 KiB page of each chunk (16 pages/chunk). Fresh writes seal pages permanently until FreeChunk.
    sealed_pages: [1024]u16
    // Active `CodeChunkSlice` leases targeting this region (blocks empty-region release while > 0).
    active_slices: u32
    // True once `RegisterUnwind` has registered metadata on this region; cleared on `UnregisterUnwind` / release.
    unwind_registered: bool
    // One bit per chunk (0..1023) that currently holds registered OS unwind metadata.
    unwind_chunks: [16]u64
}

RegionSlot.New(r: stdvm.CodeRegion, exec: u64): RegionSlot {
    var used: [16]u64 = [0; 16]
    used[0] = RegionChunkBit | 2
    return RegionSlot(
        region: some(r),
        exec_base: exec,
        used: used,
        leased: [0; 16],
        sealed_pages: [0; 1024],
        active_slices: 0,
        unwind_registered: false,
        unwind_chunks: [0; 16],
    )
}

RegionSlot.IsChunkUsed(&self, ci: int): bool {
    if self.region.IsNone() || ci < 0 || ci >= ChunksPerRegion {
        return false
    }
    return (self.used[ci >> 6] >> Cast[u64](ci & 63)) & 1 != 0
}

RegionSlot.IsChunkLeased(&self, ci: int): bool {
    if ci < 0 || ci >= ChunksPerRegion {
        return false
    }
    return (self.leased[ci >> 6] >> Cast[u64](ci & 63)) & 1 != 0
}

RegionSlot.HasUnwindChunk(&self, ci: int): bool {
    if ci < 0 || ci >= ChunksPerRegion {
        return false
    }
    return (self.unwind_chunks[ci >> 6] >> Cast[u64](ci & 63)) & 1 != 0
}

RegionSlot.FirstFreeChunk(&self): int {
    if self.region.IsNone() {
        return -1
    }
    for wi in 0..ChunkWords {
        w := self.used[wi]
        if w != 0xFFFF_FFFF_FFFF_FFFF {
            return wi * 64 + Cast[int](raw.Ctz64(~w))
        }
    }
    return -1
}

RegionSlot.HasOnlyRegionChunk(&self): bool {
    if self.region.IsNone() || self.used[0] != RegionChunkBit {
        return false
    }
    for wi in 1..ChunkWords {
        if self.used[wi] != 0 {
            return false
        }
    }
    return true
}

RegionSlot.HasOnlyRegionChunkExcept(&self, ci: int): bool {
    if self.region.IsNone() || ci <= 0 || ci >= ChunksPerRegion {
        return false
    }
    bit := u64(1) << Cast[u64](ci & 63)
    word_idx := ci >> 6
    for wi in 0..ChunkWords {
        var w := self.used[wi]
        if wi == word_idx {
            w &= ~bit
        }
        expected := if wi == 0 { RegionChunkBit } else { u64(0) }
        if w != expected {
            return false
        }
    }
    return true
}

RegionSlot.ReleaseInner(mut self): bool {
    var old: ?stdvm.CodeRegion = none
    Swap(mut self.region, mut old)
    self.exec_base = 0
    self.used = [0; 16]
    self.leased = [0; 16]
    self.sealed_pages = [0; 1024]
    self.active_slices = 0
    self.unwind_registered = false
    self.unwind_chunks = [0; 16]
    return EndRegion(old)
}

RegionSlot.Drop(self) {
    RegionSlot(region, exec_base: _, used: _, leased: _, sealed_pages: _, active_slices: _, unwind_registered: _, unwind_chunks: _) := self
    _ = EndRegion(region)
}

// The dynamic region list and pool state, guarded by the process code-space spinlock.
linear struct CodePool {
    // 0 for static VM-backed `CodePoolVmAlloc`, or permanent address from `Heap.Alloc()` (`NewWithHeap`).
    heap_alloc: uint
    // Address of lazily allocated `HeapList[RegionSlot]` box, or 0 before the first `AddRegion`.
    regions_box: uint
    live_regions: int
    limit: int
    // This space's generation (`CodeSpaceClaim`), odd.
    space: u32
    // First OS refusal that left write protection unverified. Keep every region until CodeSpace.Release.
    write_fault: ?i64
    region_init_failed: bool
    fresh_pages: bool
}

/// The process code space. Linear: end it with `Release` once no compile worker, agent, `CodeChunkSlice`, or fault
/// filter can use it.
export linear view struct CodeSpace {
    // lock process code-space lock
    pool: atomic.Spin[CodePool]
}

/// Makes the process's code space, holding at most `max_regions` regions (1 to `MaxDynamicCodeRegions`).
/// Makes no region and no OS call. Fails with `RangeError` for a cap outside that range, and `Unsupported`
/// while another code space lives in the process or once 2^31 code spaces have lived in it.
export CodeSpace.New(max_regions: int): CodeSpaceError!CodeSpace {
    return try MakeCodeSpace(0, max_regions, false)
}

/// Staged code space that never opens a second write window on successfully written pages.
export CodeSpace.NewFresh(max_regions: int): CodeSpaceError!CodeSpace {
    page := CodePageBytes()
    if page <= 0 || CodeChunkBytes % page != 0 || CodeChunkBytes / page > 16 {
        fail Unsupported
    }
    return try MakeCodeSpace(0, max_regions, true)
}

/// Makes the process's code space with its dynamic `HeapList` of regions backed by `h`.
export CodeSpace.NewWithHeap(h: &Heap, max_regions: int): CodeSpaceError!CodeSpace {
    return try MakeCodeSpace(raw.Addr(raw.Of(h.Alloc())), max_regions, false)
}

/// Makes a fresh-page staged code space with its dynamic `HeapList` of regions backed by `h`.
export CodeSpace.NewFreshWithHeap(h: &Heap, max_regions: int): CodeSpaceError!CodeSpace {
    page := CodePageBytes()
    if page <= 0 || CodeChunkBytes % page != 0 || CodeChunkBytes / page > 16 {
        fail Unsupported
    }
    return try MakeCodeSpace(raw.Addr(raw.Of(h.Alloc())), max_regions, true)
}

MakeCodeSpace(heap_alloc: uint, max_regions: int, fresh_pages: bool): CodeSpaceError!CodeSpace {
    if max_regions < 1 || max_regions > MaxDynamicCodeRegions {
        fail RangeError
    }
    // acquire; pairs with the release store in CodeSpace.Release
    g := CodeSpaceClaim.Load(atomic.Acquire)
    if g & 1 != 0 {
        fail Unsupported
    }
    // acq_rel on success, acquire on failure; pairs with the release store in CodeSpace.Release
    claim := CodeSpaceClaim.CompareExchange(g, g +% 1, atomic.AcqRel, atomic.Acquire)
    if !claim.ok {
        fail Unsupported
    }
    pool := CodePool(
        heap_alloc: heap_alloc,
        regions_box: 0,
        live_regions: 0,
        limit: max_regions,
        space: g +% 1,
        write_fault: none,
        region_init_failed: false,
        fresh_pages: fresh_pages,
    )
    return CodeSpace(pool: atomic.Spin[CodePool].New(pool))
}

/// Takes the process code-space lock (ordered after a cluster's code lock, with only the
/// code-map area's leaf). Hold it only across chunk handout, metadata updates, and code-map publication, which never
/// suspend (Spin's rule). For concurrent multi-worker codegen emission without holding this lock, use `SplitChunk`.
export CodeSpace.Lock(&self): CodeSpaceGuard from self {
    return CodeSpaceGuard(g: self.pool.Lock())
}

/// Claims chunk `c` as an exclusive linear `CodeChunkSlice` backed by Mk 0.9 `std.vm.CodeRegion.Split` so a worker
/// task can emit and flush code into `c` concurrently without holding the global process code-space spinlock.
/// Other workers may concurrently split disjoint chunks of the same or other regions, allocate chunks, or execute
/// published code. End the lease with `CodeChunkSlice.Finish` before publishing or freeing `c`.
/// Fails with `RangeError` for an unowned chunk, `Os(170)` (`ERROR_BUSY`) if `c` is already leased, or the space's
/// latched write/init error.
export CodeSpace.SplitChunk(&self, c: Chunk): CodeSpaceError!CodeChunkSlice from self {
    var g := self.pool.Lock()
    defer g.Unlock()
    try CheckPoolWritable(g.Ref())
    pool := g.Mut()
    if !pool.OwnsChunk(c) {
        fail RangeError
    }
    ri := Cast[int](c.region)
    ci := Cast[int](c.index)
    slot := mut pool.SlotsMut()[ri]
    if slot.IsChunkLeased(ci) {
        fail Os(code: BusyOsCode)
    }
    if r := &slot.region {
        sl := SplitRegionSlice(self, r, ci * CodeChunkBytes, CodeChunkBytes) else err {
            fail AsCodeSpaceError(err)
        }
        slot.leased[ci >> 6] |= u64(1) << Cast[u64](ci & 63)
        slot.active_slices = slot.active_slices +% 1
        sealed := slot.sealed_pages[ci]
        has_unwind := slot.HasUnwindChunk(ci)
        floor := if pool.fresh_pages { (64 - raw.Clz64(u64(sealed))) * CodePageBytes() } else { 0 }
        return CodeChunkSlice(
            space: self,
            chunk: c,
            slice: sl,
            sealed_mask: sealed,
            fresh_floor: floor,
            fresh_pages: pool.fresh_pages,
            has_unwind: has_unwind,
            write_fault: none,
        )
    }
    fail RangeError
}

/// Releases every region (unregistering any unwind tables), frees the dynamic region list, and gives the process's
/// code-space claim back. The published code map is cleared first, by a release store, so a later reader finds none;
/// the code-map area itself is process-global and is never unmapped (code_map_store.mk). Precondition: no
/// compile worker, agent, `CodeChunkSlice`, or fault filter can use any code address of this space.
export CodeSpace.Release(self) {
    CodeSpace(pool) := self
    CodePool(heap_alloc, regions_box, live_regions: _, limit, space, write_fault: _, region_init_failed: _, fresh_pages: _) := pool.Into()
    CodeMap.Retire()
    var box_addr := regions_box
    _ = CodePoolRegionsOp(mut box_addr, heap_alloc, limit, none, true)
    next := if space == LastSpaceGeneration { space } else { space + 1 }
    // release; pairs with the acquire loads in CodeSpace.New: the next space's generation follows this one's
    CodeSpaceClaim.Store(next, atomic.Release)
}

/// Proof the process code-space lock is held, returned by `CodeSpace.Lock`. Linear: end it with `Unlock`.
export linear view struct CodeSpaceGuard {
    // The guard of `CodeSpace.pool`'s lock, not a second lock.
    // lock process code-space lock
    g: atomic.SpinGuard[CodePool]
}

/// Releases the process code-space lock.
export CodeSpaceGuard.Unlock(self) {
    CodeSpaceGuard(g) := self
    g.Unlock()
}

/// Whether this guard owns the committed chunk and its executable mapping.
export CodeSpaceGuard.OwnsChunk(&self, c: Chunk): bool {
    return self.g.Ref().OwnsChunk(c)
}

/// True iff handed-out chunk `c` currently holds registered OS unwind metadata (`O10` B-1): read-only, so the
/// sibling-close probe can show one agent's close never strips another's unwind rows.
export CodeSpaceGuard.ChunkHasUnwind(&self, c: Chunk): bool {
    pool := self.g.Ref()
    if !pool.OwnsChunk(c) {
        return false
    }
    return pool.Slots()[Cast[int](c.region)].HasUnwindChunk(Cast[int](c.index))
}

/// Whether this space uses append-only, page-sealed writes for staged installation.
export CodeSpaceGuard.FreshPages(&self): bool {
    return self.g.Ref().fresh_pages
}

/// Number of currently live `CodeRegion`s in this code space.
export CodeSpaceGuard.LiveRegions(&self): int {
    return self.g.Ref().live_regions
}

/// Configured maximum number of concurrent `CodeRegion`s in this code space.
export CodeSpaceGuard.RegionCap(&self): int {
    return self.g.Ref().limit
}

CheckPoolWritable(pool: &CodePool): CodeSpaceError!void {
    if code := pool.write_fault {
        fail Os(code: code)
    }
    if pool.region_init_failed {
        fail Unsupported
    }
}

/// Checks the process-wide hold before any handout, write or publication. Lookup and quiescent release remain valid.
export CodeSpaceGuard.CheckWritable(&self): CodeSpaceError!void {
    try CheckPoolWritable(self.g.Ref())
}

/// Holds this space through quiescent teardown after the completed handout's region initialization refused.
export CodeSpaceGuard.HoldAfterRegionInitFailure(mut self) {
    self.g.Mut().region_init_failed = true
}

/// Earliest writable byte of `c` in fresh mode, rounded past every successfully written page.
/// A stale or foreign chunk is unusable. Adjacent synthetic placements have no floor.
export CodeSpaceGuard.FreshFloor(&self, c: Chunk): int {
    pool := self.g.Ref()
    if !pool.OwnsChunk(c) {
        return CodeChunkBytes
    }
    return pool.FreshFloor(Cast[int](c.region), Cast[int](c.index))
}

/// Hands out a free chunk, committed, sealed, and reading zero: the first free chunk of the first live
/// region that has one, else chunk 1 of a new region while the space holds fewer than its cap, the first one
/// at the first request. `new_region` says the region was made by this call, so its chunk 0 (`RegionChunk`)
/// still needs its header and shim table. Fails with `CodeSpaceFull` when no chunk is free and no region can be made,
/// and with the OS's error when a commit fails or an earlier write left protection unverified. `Unsupported` after a
/// region-init hold.
export CodeSpaceGuard.NewChunk(mut self): CodeSpaceError!(chunk: Chunk, new_region: bool) {
    try self.CheckWritable()
    pool := self.g.Mut()
    n := pool.Slots().Len()
    for ri in 0..n {
        ci := pool.Slots()[ri].FirstFreeChunk()
        if ci >= 0 {
            try CommitChunk(pool, ri, ci)
            return (chunk: pool.ChunkAt(ri, ci), new_region: false)
        }
    }
    ri := try AddRegion(pool)
    return (chunk: pool.ChunkAt(ri, 1), new_region: true)
}

/// Decommits and frees handed-out chunk `c` (`c.index != 0`), clearing its bit and fresh-page seal mask.
/// When all chunks `1..1023` of `c`'s region are now free and no `CodeChunkSlice` is active on that region,
/// unregisters its unwind metadata and releases the empty `CodeRegion` back to the OS, returning `true`.
/// Fails with `RangeError` for an unowned chunk or region chunk 0, `Os(170)` if `c` is leased by a `CodeChunkSlice`,
/// or the latched write-fault error if write protection was unverified.
export CodeSpaceGuard.FreeChunk(mut self, c: Chunk): CodeSpaceError!bool {
    if c.index == 0 || !self.OwnsChunk(c) {
        fail RangeError
    }
    pool := self.g.Mut()
    if code := pool.write_fault {
        fail Os(code: code)
    }
    ri := Cast[int](c.region)
    ci := Cast[int](c.index)
    slot := mut pool.SlotsMut()[ri]
    if slot.IsChunkLeased(ci) {
        fail Os(code: BusyOsCode)
    }
    will_release := slot.active_slices == 0 && slot.HasOnlyRegionChunkExcept(ci)
    if !will_release && slot.HasUnwindChunk(ci) {
        fail Os(code: BusyOsCode)
    }
    empty: [0]u8 = []
    var ignored_fault: ?i64 = none
    if will_release {
        // Unregister OS unwind tables BEFORE releasing/decommitting so Linux __deregister_frame and concurrent Win64
        // stack walks never read uncommitted unwind metadata.
        if slot.unwind_registered {
            if ru := mut slot.region {
                _ = CodeRegionMutOp(ru, RegionOpKind.UnregisterUnwind, 0, 0, 0, &empty, mut ignored_fault) else {}
            }
            slot.unwind_registered = false
            slot.unwind_chunks = [0; 16]
        }
        if slot.ReleaseInner() {
            pool.live_regions -= 1
        }
        return true
    }
    if r := mut slot.region {
        try CodeRegionMutOp(r, RegionOpKind.DecommitChunk, ci * CodeChunkBytes, CodeChunkBytes, 0, &empty, mut ignored_fault)
    } else {
        fail RangeError
    }
    slot.used[ci >> 6] &= ~(u64(1) << Cast[u64](ci & 63))
    slot.sealed_pages[ci] = 0
    return false
}

/// Releases an empty region whose chunks `1..1023` are all free and whose `active_slices == 0` (e.g., after a
/// `CodeChunkSlice` on chunk 0 finishes following `FreeChunk`). Returns `true` iff the region was released.
export CodeSpaceGuard.ReleaseEmptyRegion(mut self, region_chunk: Chunk): bool {
    pool := self.g.Mut()
    if pool.write_fault.IsSome() || region_chunk.space != pool.space {
        return false
    }
    ri := Cast[int](region_chunk.region)
    slots := pool.SlotsMut()
    if ri < 0 || ri >= slots.Len() {
        return false
    }
    slot := mut slots[ri]
    if slot.region.IsNone() || slot.exec_base != region_chunk.RegionChunk().Base() || slot.active_slices != 0 || !slot.HasOnlyRegionChunk() {
        return false
    }
    empty: [0]u8 = []
    var ignored_fault: ?i64 = none
    if slot.unwind_registered {
        if ru := mut slot.region {
            _ = CodeRegionMutOp(ru, RegionOpKind.UnregisterUnwind, 0, 0, 0, &empty, mut ignored_fault) else {}
        }
        slot.unwind_registered = false
        slot.unwind_chunks = [0; 16]
    }
    if slot.ReleaseInner() {
        pool.live_regions -= 1
        return true
    }
    return false
}

/// Registers unwind metadata at `[offset, offset + len)` inside handed-out chunk `c` using Mk 0.9's native
/// `std.vm.CodeRegion.RegisterUnwind` (Win64 `.pdata` `RUNTIME_FUNCTION` rows on Windows; DWARF `.eh_frame` records
/// on Linux/macOS). Multiple disjoint tables may be registered per region; all are unregistered by
/// `UnregisterUnwind`, empty-region `FreeChunk` release, or `CodeSpace.Release`.
/// Fails with `Os(170)` (`ERROR_BUSY`) if `c` is currently leased by a `CodeChunkSlice`.
export CodeSpaceGuard.RegisterUnwind(mut self, c: Chunk, offset: int, len: int): CodeSpaceError!void {
    if offset < 0 || len <= 0 || offset > CodeChunkBytes || len > CodeChunkBytes - offset {
        fail RangeError
    }
    if !self.OwnsChunk(c) {
        fail RangeError
    }
    pool := self.g.Mut()
    ri := Cast[int](c.region)
    ci := Cast[int](c.index)
    slot := mut pool.SlotsMut()[ri]
    if slot.IsChunkLeased(ci) {
        fail Os(code: BusyOsCode)
    }
    empty: [0]u8 = []
    var ignored_fault: ?i64 = none
    if r := mut slot.region {
        try CodeRegionMutOp(r, RegionOpKind.RegisterUnwind, ci * CodeChunkBytes + offset, len, 0, &empty, mut ignored_fault)
        slot.unwind_registered = true
        slot.unwind_chunks[ci >> 6] |= u64(1) << Cast[u64](ci & 63)
        return
    }
    fail RangeError
}

/// Unregisters all unwind metadata previously registered on `c`'s region via `std.vm.CodeRegion.UnregisterUnwind`.
/// Returns `true` iff `c` named a live region of this code space (safe to call when nothing was registered).
export CodeSpaceGuard.UnregisterUnwind(mut self, c: Chunk): bool {
    pool := self.g.Mut()
    if c.space != pool.space {
        return false
    }
    ri := Cast[int](c.region)
    slots := pool.SlotsMut()
    if ri < 0 || ri >= slots.Len() {
        return false
    }
    slot := mut slots[ri]
    if slot.region.IsNone() || slot.exec_base != c.RegionChunk().Base() {
        return false
    }
    empty: [0]u8 = []
    var ignored_fault: ?i64 = none
    if r := mut slot.region {
        _ = CodeRegionMutOp(r, RegionOpKind.UnregisterUnwind, 0, 0, 0, &empty, mut ignored_fault) else {}
    }
    slot.unwind_registered = false
    slot.unwind_chunks = [0; 16]
    return true
}

/// Copies `code` to `[offset, offset + code.Len())` of chunk `c` in one write window: `CodeRegion.Split` +
/// `CodeSlice.EditRange` over only the pages that range spans, a copy through `Bytes`, `Flush` over the
/// bytes written, and `Done` to close the window. Fails with `RangeError` for an empty or out-of-chunk
/// range or a chunk this space has not handed out, `Os(170)` if `c` is currently leased by a `CodeChunkSlice`, and
/// with `Os` when the OS refuses to open the window.
export CodeSpaceGuard.Write(mut self, c: Chunk, offset: int, code: []u8): CodeSpaceError!void {
    n := code.Len()
    if n == 0 || offset < 0 || offset > CodeChunkBytes - n {
        fail RangeError
    }
    if !self.OwnsChunk(c) {
        fail RangeError
    }
    try self.CheckWritable()
    pool := self.g.Mut()
    ri := Cast[int](c.region)
    ci := Cast[int](c.index)
    if offset < pool.FreshFloor(ri, ci) {
        fail RangeError
    }
    fresh := pool.fresh_pages
    var fault := pool.write_fault
    slot := mut pool.SlotsMut()[ri]
    if slot.IsChunkLeased(ci) {
        fail Os(code: BusyOsCode)
    }
    if r := mut slot.region {
        span := WriteSpan(ci * CodeChunkBytes + offset, n)
        CodeRegionMutOp(r, RegionOpKind.Write, span.off, span.len, span.rel, code, mut fault) else err {
            pool.write_fault = fault
            fail err
        }
        if fresh {
            slot.sealed_pages[ci] |= PageMask(span.off - ci * CodeChunkBytes, span.len)
        }
        return
    }
    fail RangeError
}

/// Evidence of the exact object extent covered by one successful fresh write. Padding and earlier sealed bytes
/// cannot be substituted later. The chunk's generation identifies the issuing space.
export struct FreshCodeWrite {
    chunk: Chunk
    start: u64
    end: u64
}

/// Writes and seals one fresh object and its padding. `lead` and `len` select the object bytes inside `code`.
/// A refused write issues no receipt. The region's metadata chunk cannot hold a code object.
export CodeSpaceGuard.WriteFreshCode(mut self, c: Chunk, offset: int, code: []u8, lead: int, len: int): CodeSpaceError!FreshCodeWrite {
    if !self.FreshPages() || c.index == 0 || lead < 0 || len <= 0 || lead > code.Len() - len {
        fail RangeError
    }
    try self.Write(c, offset, code)
    start := c.Base() + Cast[u64](offset + lead)
    return FreshCodeWrite(chunk: c, start: start, end: start + Cast[u64](len))
}

/// The precise object extent, excluding any padding in the write window.
export FreshCodeWrite.Extent(&self): (chunk: Chunk, start: u64, end: u64) {
    return (chunk: self.chunk, start: self.start, end: self.end)
}

/// Matches the exact receipt range and issuing chunk, including its code-space generation.
export FreshCodeWrite.MatchesExtent(&self, c: Chunk, start: u64, end: u64): bool {
    return self.start == start && self.end == end && self.chunk.space == c.space &&
        self.chunk.region == c.region && self.chunk.index == c.index && self.chunk.exec == c.exec
}

/// Only the live fresh space that issued the receipt can use it.
export CodeSpaceGuard.OwnsFreshWrite(&self, write: &FreshCodeWrite): bool {
    return self.FreshPages() && self.OwnsChunk(write.chunk)
}

// The rounded-up end of the last successful write, or 0 in legacy mode. The chunk has been validated.
CodePool.FreshFloor(&self, ri: int, ci: int): int {
    if !self.fresh_pages {
        return 0
    }
    pages := self.Slots()[ri].sealed_pages[ci]
    return (64 - raw.Clz64(u64(pages))) * CodePageBytes()
}

// Pages of a nonempty span within one chunk. The aligned offset is relative to the chunk's base.
PageMask(off: int, len: int): u16 {
    page := CodePageBytes()
    return Trunc[u16](((u32(1) << Cast[u32](len / page)) - 1) << Cast[u32](off / page))
}

CodePool.RegionContaining(&self, addr: u64): int {
    items := self.Slots()
    for ri in 0..items.Len() {
        if items[ri].region.IsNone() {
            continue
        }
        base := items[ri].exec_base
        if addr >= base && addr - base < Trunc[u64](CodeRegionBytes) {
            return ri
        }
    }
    return -1
}

// A fresh snapshot can describe only covered pages successfully written through this pool. Handout is the
// commit witness for both views. The region header chunk is metadata and never holds mapped code objects.
CodePool.HasSealedRanges(&self, ranges: []CodeRange): bool {
    items := self.Slots()
    var ri := -1
    var base: u64 = 0
    var end: u64 = 0
    // The snapshot is sorted. Find each owning region once while walking its ranges.
    for r in ranges {
        if r.start >= end {
            ri = self.RegionContaining(r.start)
            if ri < 0 {
                return false
            }
            base = items[ri].exec_base
            end = base + Trunc[u64](CodeRegionBytes)
        }
        region_start := Cast[int](r.start - base)
        ci := region_start / CodeChunkBytes
        offset := region_start % CodeChunkBytes
        len := r.end - r.start
        if ci == 0 || len > Trunc[u64](CodeChunkBytes - offset) || !self.IsHandedOut(ri, ci) {
            return false
        }
        span := WriteSpan(offset, Cast[int](len))
        bits := PageMask(span.off, span.len)
        if items[ri].sealed_pages[ci] & bits != bits {
            return false
        }
    }
    return true
}

// The page-aligned range `[off, off + len)` a write of `n` bytes at region or chunk offset `at` edits, and the write's
// offset `rel` inside it. A chunk is whole pages, so the range stays inside the chunk holding `at`.
WriteSpan(at: int, n: int): (off: int, len: int, rel: int) {
    page := CodePageBytes()
    lo := at & ~(page - 1)
    hi := (at + n + page - 1) & ~(page - 1)
    return (off: lo, len: hi - lo, rel: at - lo)
}

WriteOpenError(fault: mut ?i64, err: stdvm.Error): CodeSpaceError {
    // A refused OS operation after range and commit validation leaves protection unverified.
    match err {
        stdvm.Os(code) { *fault = some(code) }
        _ {}
    }
    return AsCodeSpaceError(MapStdVmError(err))
}

CodePool.IsHandedOut(&self, ri: int, ci: int): bool {
    items := self.Slots()
    if ri < 0 || ri >= items.Len() {
        return false
    }
    return items[ri].IsChunkUsed(ci)
}

CodePool.OwnsChunk(&self, c: Chunk): bool {
    ri := Cast[int](c.region)
    ci := Cast[int](c.index)
    return c.space == self.space && self.IsHandedOut(ri, ci) && c.exec == self.ChunkAt(ri, ci).exec
}

CodePool.ChunkAt(&self, ri: int, ci: int): Chunk {
    return Chunk(
        space: self.space,
        region: Trunc[u16](ri),
        index: Trunc[u16](ci),
        exec: self.Slots()[ri].exec_base +% Trunc[u64](ci) *% Trunc[u64](CodeChunkBytes),
    )
}

// Commits chunk `ci` of region `ri` and marks it handed out; on a refusal the chunk stays free.
CommitChunk(pool: mut CodePool, ri: int, ci: int): CodeSpaceError!void {
    slot := mut pool.SlotsMut()[ri]
    if r := mut slot.region {
        empty: [0]u8 = []
        var ignored_fault: ?i64 = none
        try CodeRegionMutOp(r, RegionOpKind.CommitChunk, ci * CodeChunkBytes, CodeChunkBytes, 0, &empty, mut ignored_fault)
        slot.used[ci >> 6] |= u64(1) << Cast[u64](ci & 63)
        return
    }
    fail RangeError
}

// Makes the next region (the first at the first chunk request), commits its chunk 0 and chunk 1 in one call so
// a new region always comes with the chunk it is made for, reuses any emptied hole slot or appends to `HeapList`, and
// returns its slot index. Fails with `CodeSpaceFull` at the space's cap.
AddRegion(pool: mut CodePool): CodeSpaceError!int {
    if pool.live_regions >= pool.limit {
        fail CodeSpaceFull
    }
    // Check if an emptied hole exists first so we never allocate when reusing a released slot.
    var hole := -1
    n := pool.Slots().Len()
    for i in 0..n {
        if pool.Slots()[i].region.IsNone() {
            hole = i
            break
        }
    }
    if hole < 0 && n >= MaxDynamicCodeRegions {
        fail CodeSpaceFull
    }
    var exec: u64 = 0
    r := MakeRegion(mut exec, pool.fresh_pages) else err {
        fail AsCodeSpaceError(err)
    }
    if hole >= 0 {
        var fresh_slot := RegionSlot.New(r, exec)
        Swap(mut pool.SlotsMut()[hole], mut fresh_slot)
        fresh_slot.Drop()
        pool.live_regions += 1
        return hole
    }
    new_slot := RegionSlot.New(r, exec)
    if !CodePoolRegionsOp(mut pool.regions_box, pool.heap_alloc, pool.limit, some(new_slot), false) {
        fail OutOfMemory
    }
    pool.live_regions += 1
    return n
}
