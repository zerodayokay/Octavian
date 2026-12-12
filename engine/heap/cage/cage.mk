// Why: JS objects and typed-array backing stores need contiguous virtual address cages with guard regions for branchless 32-bit cage indexing and fault isolation.
// What: cage layout constants (`NullRegionStart`..`TotalUsableChunks`), `Layer`, and `Cage` (`Reserve`, `Release`, `Decode`, `DecodeOffset`, `DecodeData`, chunk/block helpers, and commit/protect operations).
// How: reserves a 65 GiB object cage and preset-sized data cage in the root `ReservationTable`, registers them in the fault claim table, and uses wrapping arithmetic on masked indices.

import cx
import oct_base.bits
import oct_platform.fault
import oct_platform.vm
import word

/// Start byte offset of the object-cage null region.
export const NullRegionStart: u64 = 0

/// Size of the object-cage null region: one 4 MiB chunk, never committed.
export const NullRegionSize: u64 = 4_194_304

/// Start byte offset of the cluster image region inside the usable object cage (4 MiB).
export const DefaultImageRegionStart: u64 = 4_194_304

/// Default size of the cluster image region (1 GiB, always a multiple of 4 MiB).
export const DefaultImageRegionSize: u64 = 1_073_741_824

/// Object-cage chunk size in bytes (4 MiB).
export const ChunkSize: u64 = 4_194_304

/// Halo Immix block size in bytes (32 KiB).
export const BlockSize: u64 = 32_768

/// Number of 32 KiB blocks per 4 MiB chunk.
export const BlocksPerChunk: u32 = 128

/// Usable object-cage size in bytes (32 GiB).
export const UsableCageSize: u64 = 34_359_738_368

/// Total object-cage reservation size in bytes (65 GiB: 32 GiB usable + 33 GiB high guard).
export const ObjectCageTotalSize: u64 = 69_793_218_560

/// Start byte offset of the object-cage high guard region (32 GiB, never committed, SX7).
export const ObjectGuardStart: u64 = 34_359_738_368

/// Size of the object-cage high guard region (33 GiB).
export const ObjectGuardSize: u64 = 35_433_480_192

/// Total number of 4 MiB chunks in the 32 GiB usable object cage (8192; chunk 0 is null region).
export const TotalUsableChunks: u32 = 8192

/// Usable object-cage size in bytes under ClusterPreset.Micro (2 GiB).
export const MicroUsableCageSize: u64 = vm.MicroObjUsableBytes

/// Total object-cage reservation size in bytes under ClusterPreset.Micro (4 GiB: 2 GiB usable + 2 GiB guard).
export const MicroObjectCageTotalSize: u64 = vm.MicroObjTotalBytes

/// Total number of 4 MiB chunks in the 2 GiB Micro usable object cage (512; chunk 0 is null region).
export const MicroTotalUsableChunks: u32 = 512

/// Bit shift dividing a byte offset by `ChunkSize` (4 MiB = 2^22).
const ChunkByteShift: u64 = 22

/// Returns the usable object-cage byte size for `preset` (32 GiB Compact/BrowserSite, 2 GiB Micro).
export ObjUsableSizeForPreset(preset: vm.ClusterPreset): u64 {
    return match preset {
        .Compact { UsableCageSize }
        .BrowserSite { UsableCageSize }
        .Micro { MicroUsableCageSize }
    }
}

/// Returns the total object-cage reservation byte size (usable + high guard) for `preset`.
export ObjTotalSizeForPreset(preset: vm.ClusterPreset): u64 {
    return match preset {
        .Compact { ObjectCageTotalSize }
        .BrowserSite { ObjectCageTotalSize }
        .Micro { MicroObjectCageTotalSize }
    }
}

/// Returns the number of usable 4 MiB chunks (including chunk 0 null region) for `preset`.
export TotalChunksForPreset(preset: vm.ClusterPreset): u32 {
    return match preset {
        .Compact { TotalUsableChunks }
        .BrowserSite { TotalUsableChunks }
        .Micro { MicroTotalUsableChunks }
    }
}

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + cx.Layer() + fault.Layer() + vm.Layer() + word.Layer()
}

/// Linear per-cluster Cage descriptor owning the object-cage, data-cage, and Wasm-guard reservation handles
/// All underlying VM reservations live in the root task's `ReservationTable`,
/// and all address/bounds fields are private so safe code outside the perimeter cannot forge out-of-cage addresses (SX4).
export linear struct Cage {
    cid: u32
    kind: vm.ClusterPreset
    obj_h: vm.ReservationHandle
    data_h: vm.ReservationHandle
    obj_addr: u64
    data_addr: u64
    jit_entropy_issuer: u64
    o_usable: u64
    o_total: u64
    total_chunks: u32
    d_mask: u64
    d_usable: u64
    d_total: u64
    img_start: u64
    img_size: u64
    first_chunk: u32
    wg_count: u32
    wg_handles: [16]vm.ReservationHandle
}

EmptyHandle(): vm.ReservationHandle {
    return vm.ReservationHandle(slot: 0, epoch: 0, cluster_id: 0, base: 0, size: 0, is_native: false)
}

/// Reserves a cluster's object cage and data cage through the root task's `ReservationTable`.
/// Returns a status error on invalid layout or OS reservation failure; never panics.
export Cage.Reserve(
    table: mut vm.ReservationTable,
    cluster_id: u32,
    preset: vm.ClusterPreset,
    image_region_size: u64,
): vm.Error!Cage {
    obj_usable := ObjUsableSizeForPreset(preset)
    obj_total := ObjTotalSizeForPreset(preset)
    total_chunks := TotalChunksForPreset(preset)
    if (image_region_size & (ChunkSize -% 1)) != 0 {
        fail vm.Misaligned
    }
    if image_region_size > (obj_usable -% NullRegionSize -% ChunkSize) {
        fail vm.RangeError
    }

    // Object cage: 65 GiB (Compact/BrowserSite) or 4 GiB (Micro) via std.vm.Region (02-heap.md C10).
    obj_h := try table.Reserve(cluster_id, obj_total, false)

    // Data cage: Compact/Micro use std.vm.Region (64 GiB / 4 GiB + 64 KiB); BrowserSite uses native backend (1 TiB + 64 KiB).
    use_native_data := match preset {
        .Compact { false }
        .BrowserSite { true }
        .Micro { false }
    }
    data_usable := match preset {
        .Compact { vm.CompactDataUsableBytes }
        .BrowserSite { vm.BrowserDataUsableBytes }
        .Micro { vm.MicroDataUsableBytes }
    }
    data_total := match preset {
        .Compact { vm.CompactDataTotalBytes }
        .BrowserSite { vm.BrowserDataTotalBytes }
        .Micro { vm.MicroDataTotalBytes }
    }
    data_mask := match preset {
        .Compact { vm.CompactDataMask }
        .BrowserSite { vm.BrowserDataMask }
        .Micro { vm.MicroDataMask }
    }

    data_h := table.Reserve(cluster_id, data_total, use_native_data) else err {
        _ = table.Release(obj_h)
        fail err
    }
    try ClaimRanges(table, cluster_id, obj_h, data_h)

    img_chunks := Trunc[u32](image_region_size >> ChunkByteShift)
    first_chunk := 1 +% img_chunks
    empty := EmptyHandle()
    return Cage(
        cid: cluster_id,
        kind: preset,
        obj_h: obj_h,
        data_h: data_h,
        obj_addr: obj_h.base,
        data_addr: data_h.base,
        jit_entropy_issuer: 0,
        o_usable: obj_usable,
        o_total: obj_total,
        total_chunks: total_chunks,
        d_mask: data_mask,
        d_usable: data_usable,
        d_total: data_total,
        img_start: DefaultImageRegionStart,
        img_size: image_region_size,
        first_chunk: first_chunk,
        wg_count: 0,
        wg_handles: [empty; 16],
    )
}

// Registers the cage's two ranges in the fault filter's claim table, so a fault
// anywhere in them, the null region and the guards included, ends the process with status 71. On a full table both
// reservations are released.
ClaimRanges(table: mut vm.ReservationTable, cluster_id: u32, obj_h: vm.ReservationHandle, data_h: vm.ReservationHandle): vm.Error!void {
    if fault.Claim(obj_h.base, obj_h.size, fault.ClaimKind.CageObject, cluster_id, fault.NoAgent) {
        if fault.Claim(data_h.base, data_h.size, fault.ClaimKind.CageData, cluster_id, fault.NoAgent) {
            return
        }
        _ = fault.Unclaim(obj_h.base)
    }
    _ = table.Release(data_h)
    _ = table.Release(obj_h)
    fail OutOfMemory
}

/// Returns the owning cluster identifier.
export Cage.ClusterId(&self): u32 {
    return self.cid
}

/// Returns the cluster reservation preset (Compact or BrowserSite).
export Cage.Preset(&self): vm.ClusterPreset {
    return self.kind
}

/// Returns the root-task handle for the 65 GiB object cage.
export Cage.ObjHandle(&self): vm.ReservationHandle {
    return self.obj_h
}

/// Records the cluster creator's live function-state reservation token while it exclusively owns this Cage.
export Cage.BindJitEntropyIssuer(mut self, issuer: u64): bool {
    if issuer == 0 || self.jit_entropy_issuer != 0 {
        return false
    }
    self.jit_entropy_issuer = issuer
    return true
}

/// Confirms the issuer recorded by this Cage, including when a VM address has been reused.
export Cage.HasJitEntropyIssuer(&self, issuer: u64): bool {
    return issuer != 0 && self.jit_entropy_issuer == issuer
}

/// Returns the root-task handle for the data cage.
export Cage.DataHandle(&self): vm.ReservationHandle {
    return self.data_h
}

/// Returns the 64 KiB-aligned base address of the 65 GiB object cage.
export Cage.ObjBase(&self): u64 {
    return self.obj_addr
}

/// Returns the 64 KiB-aligned base address of the data cage.
export Cage.DataBase(&self): u64 {
    return self.data_addr
}

/// Returns the usable byte size of the object cage (32 GiB Compact/BrowserSite, 2 GiB Micro).
export Cage.ObjUsableSize(&self): u64 {
    return self.o_usable
}

/// Returns the total reserved byte size of the object cage (65 GiB Compact/BrowserSite, 4 GiB Micro).
export Cage.ObjTotalSize(&self): u64 {
    return self.o_total
}

/// Returns the total number of usable 4 MiB chunks in the object cage (8192 Compact/BrowserSite, 512 Micro).
export Cage.TotalChunks(&self): u32 {
    return self.total_chunks
}

/// Returns the data-cage offset mask (2^36 - 1 Compact, 2^40 - 1 BrowserSite).
export Cage.DataMask(&self): u64 {
    return self.d_mask
}

/// Returns the usable byte size of the data cage (excluding the 64 KiB tail guard).
export Cage.DataUsableSize(&self): u64 {
    return self.d_usable
}

/// Returns the total reserved byte size of the data cage (including the 64 KiB tail guard).
export Cage.DataTotalSize(&self): u64 {
    return self.d_total
}

/// Returns the start byte offset of the image region (4 MiB).
export Cage.ImageRegionStart(&self): u64 {
    return self.img_start
}

/// Returns the size of the image region in bytes (multiple of 4 MiB).
export Cage.ImageRegionSize(&self): u64 {
    return self.img_size
}

/// Returns the first 4 MiB chunk index available for general heap chunks (after null + image regions).
export Cage.FirstHeapChunk(&self): u32 {
    return self.first_chunk
}

/// Returns the number of BrowserSite Wasm guard reservations currently held (0..=16).
export Cage.WasmGuardCount(&self): u32 {
    return self.wg_count
}

/// Reserves one 10 GiB Wasm guard memory under ClusterPreset.BrowserSite (up to 16 per cluster).
export Cage.ReserveWasmGuard(
    mut self,
    table: mut vm.ReservationTable,
): vm.Error!vm.ReservationHandle {
    is_browser := match self.kind {
        .Compact { false }
        .BrowserSite { true }
        .Micro { false }
    }
    if !is_browser {
        fail vm.Unsupported
    }
    if self.wg_count >= 16 {
        fail OutOfMemory
    }
    h := try table.Reserve(self.cid, vm.WasmGuardBytes, true)
    idx := Cast[int](self.wg_count)
    self.wg_handles[idx] = h
    self.wg_count = self.wg_count +% 1
    return h
}

/// Releases one previously reserved BrowserSite Wasm guard memory, freeing its slot for reuse.
export Cage.ReleaseWasmGuard(
    mut self,
    table: mut vm.ReservationTable,
    h: vm.ReservationHandle,
): bool {
    limit := if self.wg_count <= 16 { self.wg_count } else { 16 }
    var i: u32 = 0
    for i < limit {
        idx := Cast[int](i)
        cur := self.wg_handles[idx]
        if cur.slot == h.slot && cur.epoch == h.epoch && cur.cluster_id == h.cluster_id {
            _ = table.Release(cur)
            last := limit -% 1
            last_idx := Cast[int](last)
            if idx != last_idx {
                self.wg_handles[idx] = self.wg_handles[last_idx]
            }
            self.wg_handles[last_idx] = EmptyHandle()
            self.wg_count = last
            return true
        }
        i = i +% 1
    }
    return false
}

/// Releases the object cage, data cage, and any Wasm guard reservations through the root-task table,
/// consuming this linear Cage.
export Cage.Release(self, table: mut vm.ReservationTable) {
    Cage(
        cid,
        kind,
        obj_h,
        data_h,
        obj_addr,
        data_addr,
        jit_entropy_issuer: _,
        o_usable: _,
        o_total: _,
        total_chunks: _,
        d_mask,
        d_usable,
        d_total,
        img_start,
        img_size,
        first_chunk,
        wg_count,
        wg_handles,
    ) := self
    _ = cid
    _ = kind
    _ = obj_addr
    _ = data_addr
    _ = d_mask
    _ = d_usable
    _ = d_total
    _ = img_start
    _ = img_size
    _ = first_chunk
    limit := if wg_count <= 16 { wg_count } else { 16 }
    var i: u32 = 0
    for i < limit {
        _ = table.Release(wg_handles[Cast[int](i)])
        i = i +% 1
    }
    // Unclaimed before release, so an address reused after it is never claimed for this cage.
    _ = fault.Unclaim(data_h.base)
    _ = fault.Unclaim(obj_h.base)
    _ = table.Release(data_h)
    _ = table.Release(obj_h)
}

/// Decodes a 32-bit cage index to its virtual address `obj_base + index * 8` using wrapping u64 arithmetic.
export Cage.Decode(&self, index: u32): u64 {
    return self.obj_addr +% bits.CageOffset(index)
}

/// Decodes a 32-bit cage index plus a bounded byte offset using wrapping u64 arithmetic.
export Cage.DecodeOffset(&self, index: u32, offset: u64): u64 {
    return self.obj_addr +% bits.C8AddressOffset(index, offset)
}

/// Decodes a 64-bit data-cage offset by masking to the cluster's data-cage mask.
export Cage.DecodeData(&self, offset: u64): u64 {
    return self.data_addr +% (offset & self.d_mask)
}

/// C11 usable-cage membership check: returns true iff `addr - obj_base < ObjUsableSize()`.
export Cage.InCage(&self, addr: u64): bool {
    return (addr -% self.obj_addr) < self.o_usable
}

/// Returns the 4 MiB chunk number for a 32-bit cage index (`index >> 19`).
export Cage.ChunkIndex(index: u32): u32 {
    return index >> 19
}

/// Returns the 32 KiB Immix block number for a 32-bit cage index (`index >> 12`).
export Cage.BlockIndex(index: u32): u32 {
    return index >> 12
}

/// Commits an entire 4 MiB usable chunk (`1 <= chunk_idx < TotalChunks()`), refusing null and guard regions (SX7).
export Cage.CommitChunk(&self, table: &vm.ReservationTable, chunk_idx: u32): vm.Error!void {
    if chunk_idx == 0 || chunk_idx >= self.total_chunks {
        fail vm.RangeError
    }
    off := u64(chunk_idx) *% ChunkSize
    try table.Commit(self.obj_h, off, ChunkSize)
}

/// Decommits an entire 4 MiB usable chunk (`1 <= chunk_idx < TotalChunks()`), refusing null and guard regions (SX7).
export Cage.DecommitChunk(&self, table: &vm.ReservationTable, chunk_idx: u32): vm.Error!void {
    if chunk_idx == 0 || chunk_idx >= self.total_chunks {
        fail vm.RangeError
    }
    off := u64(chunk_idx) *% ChunkSize
    try table.Decommit(self.obj_h, off, ChunkSize)
}

/// Commits `[offset, offset + len)` inside the usable object cage past the 4 MiB null region (SX7).
export Cage.CommitObjectRange(&self, table: &vm.ReservationTable, offset: u64, len: u64): vm.Error!void {
    if len == 0 || offset < NullRegionSize || offset >= self.o_usable || len > (self.o_usable -% offset) {
        fail vm.RangeError
    }
    try table.Commit(self.obj_h, offset, len)
}

/// Decommits `[offset, offset + len)` inside the usable object cage past the 4 MiB null region (SX7).
export Cage.DecommitObjectRange(&self, table: &vm.ReservationTable, offset: u64, len: u64): vm.Error!void {
    if len == 0 || offset < NullRegionSize || offset >= self.o_usable || len > (self.o_usable -% offset) {
        fail vm.RangeError
    }
    try table.Decommit(self.obj_h, offset, len)
}

/// Protects committed pages `[offset, offset + len)` inside the usable object cage past the 4 MiB null region.
export Cage.ProtectObjectRange(&self, table: &vm.ReservationTable, offset: u64, len: u64, p: vm.Prot): vm.Error!void {
    if len == 0 || offset < NullRegionSize || offset >= self.o_usable || len > (self.o_usable -% offset) {
        fail vm.RangeError
    }
    try table.Protect(self.obj_h, offset, len, p)
}

/// Commits `[offset, offset + len)` inside the usable data cage, refusing the 64 KiB tail guard (SX7).
export Cage.CommitDataRange(&self, table: &vm.ReservationTable, offset: u64, len: u64): vm.Error!void {
    if len == 0 || offset >= self.d_usable || len > (self.d_usable -% offset) {
        fail vm.RangeError
    }
    try table.Commit(self.data_h, offset, len)
}

/// Decommits `[offset, offset + len)` inside the usable data cage, refusing the 64 KiB tail guard (SX7).
export Cage.DecommitDataRange(&self, table: &vm.ReservationTable, offset: u64, len: u64): vm.Error!void {
    if len == 0 || offset >= self.d_usable || len > (self.d_usable -% offset) {
        fail vm.RangeError
    }
    try table.Decommit(self.data_h, offset, len)
}

/// Protects committed pages `[offset, offset + len)` inside the usable data cage.
export Cage.ProtectDataRange(&self, table: &vm.ReservationTable, offset: u64, len: u64, p: vm.Prot): vm.Error!void {
    if len == 0 || offset >= self.d_usable || len > (self.d_usable -% offset) {
        fail vm.RangeError
    }
    try table.Protect(self.data_h, offset, len, p)
}

/// Writes one byte at `offset` inside a committed usable object-cage range; returns false if outside usable bounds.
/// Precondition: caller has committed the page containing `offset` as read-write.
export Cage.WriteObjectByte(&self, offset: u64, val: u8): bool {
    if offset < NullRegionSize || offset >= self.o_usable {
        return false
    }
    CageWrite[u8](Trunc[uint](self.obj_addr +% offset), val)
    return true
}

/// Reads one byte at `offset` inside a committed usable object-cage range; returns 0 if outside usable bounds.
/// Precondition: caller has committed the page containing `offset` as readable.
export Cage.ReadObjectByte(&self, offset: u64): u8 {
    if offset < NullRegionSize || offset >= self.o_usable {
        return 0
    }
    return Trunc[u8](CageReadData(Trunc[uint](self.obj_addr +% offset), 1))
}

/// Writes one byte at `offset` inside a committed usable data-cage range; returns false if outside usable bounds.
/// Precondition: caller has committed the page containing `offset` as read-write.
export Cage.WriteDataByte(&self, offset: u64, val: u8): bool {
    if offset >= self.d_usable {
        return false
    }
    self.DataStore8(offset, val)
    return true
}

/// Reads one byte at `offset` inside a committed usable data-cage range; returns 0 if outside usable bounds.
/// Precondition: caller has committed the page containing `offset` as readable.
export Cage.ReadDataByte(&self, offset: u64): u8 {
    if offset >= self.d_usable {
        return 0
    }
    return self.DataLoad8(offset)
}
