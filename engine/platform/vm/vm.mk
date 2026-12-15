// Why: Defines cluster virtual-memory presets, cage layout constants, `Reservation` wrappers over `std.vm.Region` and native OS memory, and the root-task `ReservationTable`.
// What: `Misaligned`, `Unsupported`, `Os`, `RangeError`, `Error`, `Prot`, `ClusterPreset`, cage/page/block size constants, `QuerySupported`, `Layer`, `Reservation`, `ReservationHandle`, and `ReservationTable`.
// How: Uses `std.vm.Region` for `Compact` presets and `oct_platform.native` for 1 TiB `BrowserSite` data cages and Wasm guards, tracking ownership per cluster in `ReservationTable` for bulk teardown.

import oct_base.bits
import native
import std.raw
import stdvm = std.vm

/// An offset, length, or size is misaligned or violates alignment constraints.
export error Misaligned

/// The requested VM operation is unsupported on this preset or platform.
export error Unsupported

/// The OS refused the VM operation with its native error code.
export error Os(code: i64)

/// The requested range lies outside the valid usable bounds of the reservation.
export error RangeError

/// Unified error type for all virtual-memory operations.
export type Error = OutOfMemory | Misaligned | Unsupported | Os | RangeError

/// Page protection modes supported by Octavian reservations (W^X: never executable).
export enum Prot {
    None
    Read
    ReadWrite
}

/// Cluster virtual-memory reservation preset (02-heap.md C10; L-326).
export enum ClusterPreset {
    /// Default: 65 GiB Object Cage + 64 GiB + 64 KiB Data Cage, both on std.vm.Region (zero raw OS syscalls).
    Compact
    /// Opt-in: 65 GiB Object Cage on std.vm.Region + 1 TiB + 64 KiB Data Cage + up to 16 x 10 GiB Wasm guards via native backend.
    BrowserSite
    /// Multi-tenant compact preset: 4 GiB Object Cage (2 GiB usable + 2 GiB guard) + 4 GiB + 64 KiB Data Cage via std.vm.Region.
    Micro
}

/// OS reservation granularity in bytes (64 KiB).
export const GranuleAlign: u64 = 65536

/// OS page size in bytes (4 KiB).
export const PageBytes: u64 = 4096

/// Halo Immix block size in bytes (32 KiB).
export const BlockBytes: u64 = 32768

/// Object-cage chunk size in bytes (4 MiB).
export const ChunkBytes: u64 = 4_194_304

/// Usable object-cage size in bytes (32 GiB).
export const ObjCageUsableBytes: u64 = 34_359_738_368

/// Total object-cage reservation size in bytes (65 GiB: 32 GiB usable + 33 GiB high guard).
export const ObjCageTotalBytes: u64 = 69_793_218_560

/// Usable data-cage size under ClusterPreset.Compact (64 GiB).
export const CompactDataUsableBytes: u64 = 68_719_476_736

/// Data-cage offset mask under ClusterPreset.Compact (2^36 - 1).
export const CompactDataMask: u64 = 68_719_476_735

/// Total data-cage reservation size under ClusterPreset.Compact (64 GiB + 64 KiB tail guard).
export const CompactDataTotalBytes: u64 = 68_719_542_272

/// Usable data-cage size under ClusterPreset.BrowserSite (1 TiB).
export const BrowserDataUsableBytes: u64 = 1_099_511_627_776

/// Data-cage offset mask under ClusterPreset.BrowserSite (2^40 - 1).
export const BrowserDataMask: u64 = 1_099_511_627_775

/// Total data-cage reservation size under ClusterPreset.BrowserSite (1 TiB + 64 KiB tail guard).
export const BrowserDataTotalBytes: u64 = 1_099_511_693_312

/// Usable object-cage size under ClusterPreset.Micro (2 GiB = 512 x 4 MiB chunks).
export const MicroObjUsableBytes: u64 = 2_147_483_648

/// High guard size of the object cage under ClusterPreset.Micro (2 GiB).
export const MicroObjGuardBytes: u64 = 2_147_483_648

/// Total object-cage reservation size under ClusterPreset.Micro (4 GiB: 2 GiB usable + 2 GiB high guard).
export const MicroObjTotalBytes: u64 = 4_294_967_296

/// Usable data-cage size under ClusterPreset.Micro (4 GiB = 2^32).
export const MicroDataUsableBytes: u64 = 4_294_967_296

/// Data-cage offset mask under ClusterPreset.Micro (2^32 - 1).
export const MicroDataMask: u64 = 4_294_967_295

/// Total data-cage reservation size under ClusterPreset.Micro (4 GiB + 64 KiB tail guard).
export const MicroDataTotalBytes: u64 = 4_295_032_832

/// Wasm guard memory reservation size under ClusterPreset.BrowserSite (10 GiB).
export const WasmGuardBytes: u64 = 10_737_418_240

/// Maximum number of Wasm guard reservations per BrowserSite cluster.
export const MaxBrowserWasmGuards: int = 16

/// Returns true on targets where OS page-state queries (QueryPage / VmQuery) are implemented.
export QuerySupported(): bool {
    return native.VmQuerySupported
}

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + bits.Layer() + native.Layer()
}

MapStdVmError(e: stdvm.Error): Error {
    return match e {
        OutOfMemory { OutOfMemory }
        stdvm.Misaligned { Misaligned }
        stdvm.Unsupported { Unsupported }
        stdvm.Os(code) { Os(code: code) }
        // A member a later std.vm adds is a refusal this engine has no use for (E0306: std.vm.Error is open).
        _ { Unsupported }
    }
}

StdVmProt(p: Prot): stdvm.Prot {
    return match p {
        .None { stdvm.Prot.None }
        .Read { stdvm.Prot.Read }
        .ReadWrite { stdvm.Prot.ReadWrite }
    }
}

NativeProt(p: Prot): u32 {
    return match p {
        .None { native.ProtNone }
        .Read { native.ProtRead }
        .ReadWrite { native.ProtReadWrite }
    }
}

CheckPageRange(total_size: u64, offset: u64, len: u64): Error!void {
    if len == 0 || (offset & (PageBytes -% 1)) != 0 || (len & (PageBytes -% 1)) != 0 {
        fail Misaligned
    }
    if offset > total_size || len > (total_size -% offset) {
        fail RangeError
    }
}

/// Linear virtual-memory reservation backed either by std.vm.Region (Compact / Object Cage / Trusted)
/// or by oct_platform.native (BrowserSite 1 TiB Data Cage and Wasm guard memories).
export linear struct Reservation {
    region: ?stdvm.Region
    base_addr: u64
    byte_size: u64
    native_backend: bool
}

/// Reserves `size` bytes (64 KiB-aligned multiple) via std.vm.Region with zero raw OS syscalls.
export Reservation.ReserveRegion(size: u64): Error!Reservation {
    if size == 0 || (size & (GranuleAlign -% 1)) != 0 || size > 0x7FFF_FFFF_FFFF_FFFF {
        fail Misaligned
    }
    unsafe "invariant: size is a positive 64 KiB-aligned i64-representable length and returned linear std.vm.Region is stored inside linear Reservation; established by: alignment and range check above" {
        r := stdvm.Reserve(Trunc[int](size), Trunc[int](GranuleAlign)) else err {
            fail MapStdVmError(err)
        }
        base := u64(r.Base())
        return Reservation(region: some(r), base_addr: base, byte_size: size, native_backend: false)
    }
}

/// Reserves `size` bytes (64 KiB-aligned multiple) via the native OS backend (BrowserSite 1 TiB Data Cage / Wasm guards).
export Reservation.ReserveNative(size: u64): Error!Reservation {
    if size == 0 || (size & (GranuleAlign -% 1)) != 0 || size > 0x7FFF_FFFF_FFFF_FFFF {
        fail Misaligned
    }
    res := native.VmReserve(size)
    if !res.ok || res.addr == 0 {
        if res.os_err == 8 || res.os_err == 14 || res.os_err == 1455 || res.os_err == 12 {
            fail OutOfMemory
        }
        fail Os(code: res.os_err)
    }
    if (res.addr & (GranuleAlign -% 1)) != 0 {
        _ = native.VmRelease(res.addr, size)
        fail Misaligned
    }
    return Reservation(region: none, base_addr: res.addr, byte_size: size, native_backend: true)
}

/// Returns the base address of the reservation.
export Reservation.Base(&self): u64 {
    return self.base_addr
}

/// Returns the total reserved size in bytes.
export Reservation.Size(&self): u64 {
    return self.byte_size
}

/// Returns true iff this reservation uses the native OS extern/syscall backend.
export Reservation.IsNative(&self): bool {
    return self.native_backend
}

enum StdRegionAction {
    Commit
    Decommit
    Protect
    Release
}

// Single audited std.vm.Region lifecycle/mutation boundary (non-throwing `?Error` avoids E0411 on linear Release).
StdRegionOp(r: ?&stdvm.Region, owned: ?stdvm.Region, action: StdRegionAction, offset: u64, len: u64, p: Prot): ?Error {
    unsafe "invariant: on Commit/Decommit/Protect, [offset, offset + len) is page-aligned and inside r.Size() (checked by CheckPageRange); on Release, no raw pointer derived from owned remains in use (linear Reservation ownership); established by: CheckPageRange and linear Reservation" {
        if rel := owned {
            rel.Release()
            return none
        }
        reg := r else {
            return some(Unsupported)
        }
        ps := Cast[u64](stdvm.PageSize())
        mask := ps -% 1
        match action {
            .Commit {
                lo := offset & (0xFFFF_FFFF_FFFF_FFFF ^ mask)
                hi := (offset +% len +% mask) & (0xFFFF_FFFF_FFFF_FFFF ^ mask)
                reg.Commit(Trunc[int](lo), Trunc[int](hi -% lo)) else err {
                    return some(MapStdVmError(err))
                }
            }
            .Decommit {
                lo := (offset +% mask) & (0xFFFF_FFFF_FFFF_FFFF ^ mask)
                hi := (offset +% len) & (0xFFFF_FFFF_FFFF_FFFF ^ mask)
                if offset < lo || hi < offset +% len {
                    head_end := if lo < offset +% len { lo } else { offset +% len }
                    if offset < head_end {
                        raw.Fill(raw.FromAddr[u8](reg.Base() + Trunc[uint](offset)), 0, Trunc[int](head_end -% offset))
                    }
                    if hi >= head_end && hi < offset +% len {
                        raw.Fill(raw.FromAddr[u8](reg.Base() + Trunc[uint](hi)), 0, Trunc[int](offset +% len -% hi))
                    }
                }
                if lo < hi {
                    reg.Decommit(Trunc[int](lo), Trunc[int](hi -% lo))
                }
            }
            .Protect {
                lo := offset & (0xFFFF_FFFF_FFFF_FFFF ^ mask)
                hi := (offset +% len +% mask) & (0xFFFF_FFFF_FFFF_FFFF ^ mask)
                reg.Protect(Trunc[int](lo), Trunc[int](hi -% lo), StdVmProt(p)) else err {
                    return some(MapStdVmError(err))
                }
            }
            .Release {}
        }
        return none
    }
}

/// Commits `[offset, offset + len)` as read-write memory.
export Reservation.Commit(&self, offset: u64, len: u64): Error!void {
    try CheckPageRange(self.byte_size, offset, len)
    if self.native_backend {
        res := native.VmCommit(self.base_addr +% offset, len)
        if !res.ok {
            if res.os_err == 8 || res.os_err == 14 || res.os_err == 1455 || res.os_err == 12 {
                fail OutOfMemory
            }
            fail Os(code: res.os_err)
        }
        return
    }
    if r := &self.region {
        if err := StdRegionOp(some(r), none, StdRegionAction.Commit, offset, len, Prot.ReadWrite) {
            fail err
        }
        return
    }
    fail Unsupported
}

/// Decommits `[offset, offset + len)`, dropping contents and commit charge back to reserved no-access pages.
export Reservation.Decommit(&self, offset: u64, len: u64): Error!void {
    try CheckPageRange(self.byte_size, offset, len)
    if self.native_backend {
        res := native.VmDecommit(self.base_addr +% offset, len)
        if !res.ok {
            fail Os(code: res.os_err)
        }
        return
    }
    if r := &self.region {
        if err := StdRegionOp(some(r), none, StdRegionAction.Decommit, offset, len, Prot.None) {
            fail err
        }
        return
    }
    fail Unsupported
}

/// Changes page protection of committed pages `[offset, offset + len)` to None, Read, or ReadWrite.
export Reservation.Protect(&self, offset: u64, len: u64, p: Prot): Error!void {
    try CheckPageRange(self.byte_size, offset, len)
    if self.native_backend {
        res := native.VmProtect(self.base_addr +% offset, len, NativeProt(p))
        if !res.ok {
            fail Os(code: res.os_err)
        }
        return
    }
    if r := &self.region {
        if err := StdRegionOp(some(r), none, StdRegionAction.Protect, offset, len, p) {
            fail err
        }
        return
    }
    fail Unsupported
}

/// Queries OS page state at `offset` inside the reservation.
/// For tests and checking bins only; never called from shipping binaries.
export Reservation.QueryPage(&self, offset: u64): native.VmQueryInfo {
    if offset >= self.byte_size {
        return native.VmQueryInfo(ok: false, is_reserved: false, is_committed: false, prot: native.ProtNone)
    }
    return native.VmQuery(self.base_addr +% offset)
}

/// Releases the entire reservation back to the OS, consuming this linear value.
export Reservation.Release(self) {
    Reservation(region, base_addr, byte_size, native_backend) := self
    if r := region {
        _ = StdRegionOp(none, some(r), StdRegionAction.Release, 0, 0, Prot.None)
    } else if native_backend && base_addr != 0 {
        _ = native.VmRelease(base_addr, byte_size)
    }
}

/// Plain handle identifying a reservation owned by the root task's ReservationTable.
export struct ReservationHandle {
    /// Slot index in the ReservationTable.
    export slot: u32
    /// Monotonic generation to reject stale handles.
    export epoch: u32
    /// Owning cluster id.
    export cluster_id: u32
    /// Base virtual address of the reservation.
    export base: u64
    /// Reserved size in bytes.
    export size: u64
    /// True iff backed by the native OS backend.
    export is_native: bool
}

linear struct TrackedSlot {
    active: bool
    epoch: u32
    cluster_id: u32
    res: ?Reservation
}

TrackedSlot.DropEmpty(self) {
    TrackedSlot(active, epoch, cluster_id, res) := self
    _ = active
    _ = epoch
    _ = cluster_id
    if r := res {
        r.Release()
    }
}

/// Root-task table owning all per-cluster virtual-memory reservations.
/// Linear: must be ended with Close(), which releases any remaining reservations.
export linear view struct ReservationTable {
    slots: HeapList[TrackedSlot]
    alloc: &Alloc
    next_epoch: u32
    active_count: int
}

// INVARIANT: Every `&self` method (`Commit`, `Decommit`, `Protect`,
// `QueryPage`, `LiveCount`) reads only immutable `self.slots.Items()`, while all mutating methods
// (`Reserve`, `Release`, `ReleaseCluster`, `Close`) take `mut self` or `self` and are statically excluded
// by Mk's borrow checker while `&ReservationTable` is shared. Underneath, `std.vm.Region` is `Send + Share`
// (`std/vm/vm.mk:47,162-183,233-297`) with atomic page-state bitmap RMWs requiring disjoint-range
// synchronization (`ChunkWindowAllocator` gives disjoint chunks per spawned agent, and `TrustedPool`
// serializes shared slab commits under its spinlock).
unsafe impl Share for ReservationTable {}

/// Creates an empty root-task ReservationTable backed by arena `a`.
export ReservationTable.New(a: &Arena): ReservationTable from a {
    alloc := a.Alloc()
    return ReservationTable(
        slots: HeapList[TrackedSlot].New(alloc),
        alloc: alloc,
        next_epoch: 1,
        active_count: 0,
    )
}

/// Reserves virtual memory for `cluster_id` and records it in the root-task table.
export ReservationTable.Reserve(
    mut self,
    cluster_id: u32,
    size: u64,
    use_native: bool,
): Error!ReservationHandle {
    r := if use_native {
        try Reservation.ReserveNative(size)
    } else {
        try Reservation.ReserveRegion(size)
    }
    base := r.Base()
    ep := self.next_epoch
    self.next_epoch = self.next_epoch +% 1
    if self.next_epoch == 0 {
        self.next_epoch = 1
    }

    var free_idx := -1
    n := self.slots.Items().Len()
    for i in 0..n {
        if !self.slots.Items()[i].active {
            free_idx = i
            break
        }
    }
    if free_idx >= 0 {
        var replacement := TrackedSlot(active: true, epoch: ep, cluster_id: cluster_id, res: some(r))
        Swap(mut self.slots.ItemsMut()[free_idx], mut replacement)
        replacement.DropEmpty()
        self.active_count += 1
        return ReservationHandle(
            slot: Trunc[u32](free_idx),
            epoch: ep,
            cluster_id: cluster_id,
            base: base,
            size: size,
            is_native: use_native,
        )
    }

    slot_idx := n
    slot := TrackedSlot(active: true, epoch: ep, cluster_id: cluster_id, res: some(r))
    self.slots.Push(self.alloc, slot) else err {
        slot.DropEmpty()
        fail err
    }
    self.active_count += 1
    return ReservationHandle(
        slot: Trunc[u32](slot_idx),
        epoch: ep,
        cluster_id: cluster_id,
        base: base,
        size: size,
        is_native: use_native,
    )
}

/// Commits `[offset, offset + len)` in the reservation identified by `h`.
export ReservationTable.Commit(&self, h: ReservationHandle, offset: u64, len: u64): Error!void {
    idx := Cast[int](h.slot)
    items := self.slots.Items()
    if idx < 0 || idx >= items.Len() {
        fail RangeError
    }
    s := &items[idx]
    if !s.active || s.epoch != h.epoch || s.cluster_id != h.cluster_id {
        fail RangeError
    }
    if r := &s.res {
        try r.Commit(offset, len)
        return
    }
    fail RangeError
}

/// Decommits `[offset, offset + len)` in the reservation identified by `h`.
export ReservationTable.Decommit(&self, h: ReservationHandle, offset: u64, len: u64): Error!void {
    idx := Cast[int](h.slot)
    items := self.slots.Items()
    if idx < 0 || idx >= items.Len() {
        fail RangeError
    }
    s := &items[idx]
    if !s.active || s.epoch != h.epoch || s.cluster_id != h.cluster_id {
        fail RangeError
    }
    if r := &s.res {
        try r.Decommit(offset, len)
        return
    }
    fail RangeError
}

/// Changes page protection of committed pages `[offset, offset + len)` in the reservation identified by `h`.
export ReservationTable.Protect(&self, h: ReservationHandle, offset: u64, len: u64, p: Prot): Error!void {
    idx := Cast[int](h.slot)
    items := self.slots.Items()
    if idx < 0 || idx >= items.Len() {
        fail RangeError
    }
    s := &items[idx]
    if !s.active || s.epoch != h.epoch || s.cluster_id != h.cluster_id {
        fail RangeError
    }
    if r := &s.res {
        try r.Protect(offset, len, p)
        return
    }
    fail RangeError
}

/// Queries OS page state at `offset` inside reservation `h`.
/// For tests and checking bins only; never called from shipping binaries.
export ReservationTable.QueryPage(&self, h: ReservationHandle, offset: u64): native.VmQueryInfo {
    idx := Cast[int](h.slot)
    items := self.slots.Items()
    if idx < 0 || idx >= items.Len() {
        return native.VmQueryInfo(ok: false, is_reserved: false, is_committed: false, prot: native.ProtNone)
    }
    s := &items[idx]
    if !s.active || s.epoch != h.epoch || s.cluster_id != h.cluster_id {
        return native.VmQueryInfo(ok: false, is_reserved: false, is_committed: false, prot: native.ProtNone)
    }
    if r := &s.res {
        return r.QueryPage(offset)
    }
    return native.VmQueryInfo(ok: false, is_reserved: false, is_committed: false, prot: native.ProtNone)
}

/// Releases a single reservation by handle, returning true iff it was live and released.
export ReservationTable.Release(mut self, h: ReservationHandle): bool {
    idx := Cast[int](h.slot)
    if idx < 0 || idx >= self.slots.Items().Len() {
        return false
    }
    s := &self.slots.Items()[idx]
    if !s.active || s.epoch != h.epoch || s.cluster_id != h.cluster_id {
        return false
    }
    var empty := TrackedSlot(active: false, epoch: 0, cluster_id: 0, res: none)
    Swap(mut self.slots.ItemsMut()[idx], mut empty)
    empty.DropEmpty()
    self.active_count -= 1
    return true
}

/// Releases every reservation owned by `cluster_id`, returning the number of reservations released.
export ReservationTable.ReleaseCluster(mut self, cluster_id: u32): int {
    var released := 0
    n := self.slots.Items().Len()
    for i in 0..n {
        if self.slots.Items()[i].active && self.slots.Items()[i].cluster_id == cluster_id {
            var empty := TrackedSlot(active: false, epoch: 0, cluster_id: 0, res: none)
            Swap(mut self.slots.ItemsMut()[i], mut empty)
            empty.DropEmpty()
            self.active_count -= 1
            released += 1
        }
    }
    return released
}

/// Returns the number of currently live reservations in the table.
export ReservationTable.LiveCount(&self): int {
    return self.active_count
}

/// Releases every remaining reservation in the table and consumes this linear value.
export ReservationTable.Close(self) {
    ReservationTable(slots, alloc, next_epoch, active_count) := self
    _ = next_epoch
    _ = active_count
    var mut_slots := slots
    for slot := mut_slots.Pop() {
        slot.DropEmpty()
    }
    // INVARIANT: the table uses its original allocator and the loop drained every slot.
    mut_slots.FreeEmpty(alloc)
}
