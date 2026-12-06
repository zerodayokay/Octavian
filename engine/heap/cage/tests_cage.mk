// Why: verifies virtual address reservation, layout constants, decode arithmetic, guard-page protection, and multi-cluster scalability.
// What: tests for `Cage.Decode`, chunk/block bounds, `Compact` and `BrowserSite` presets with Wasm guards, 64 simultaneous clusters, and repeated commit/decommit cycles.
// How: queries OS VM protection state across 1,000 commit/decommit iterations to confirm null and guard regions remain inaccessible.

import oct_base.bits
import oct_platform.vm

IsGuardUncommitted(tbl: &vm.ReservationTable, h: vm.ReservationHandle, off: u64): bool {
    if !vm.QuerySupported() {
        return true
    }
    q := tbl.QueryPage(h, off)
    return q.ok && q.is_reserved && !q.is_committed && q.prot == 0
}

test "cage layout, Decode, C11 ends, null/image/4MiB chunk boundaries" (sys: &System) {
    Assert(Layer() >= 4)
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()

    // Misaligned image_region_size -> Misaligned; oversized image_region_size -> RangeError.
    var bad_align := false
    match Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 4096) {
        ok(c_err) { c_err.Release(mut tbl) }
        err(e) {
            match e {
                vm.Misaligned { bad_align = true }
                _ {}
            }
        }
    }
    Assert(bad_align)

    var bad_oversize := false
    match Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, UsableCageSize -% NullRegionSize) {
        ok(c_err) { c_err.Release(mut tbl) }
        err(e) {
            match e {
                vm.RangeError { bad_oversize = true }
                _ {}
            }
        }
    }
    Assert(bad_oversize)
    Assert(tbl.LiveCount() == 0)

    // Zero image region -> first_heap_chunk == 1 (right after 4 MiB null chunk).
    c0 := Cage.Reserve(mut tbl, 2, vm.ClusterPreset.Compact, 0) else {
        Assert(false)
        return
    }
    Assert(c0.FirstHeapChunk() == 1)
    Assert(c0.ImageRegionStart() == NullRegionSize)
    Assert(c0.ImageRegionSize() == 0)
    c0.Release(mut tbl)

    // Default 1 GiB image region -> first_heap_chunk == 257 (1 null + 256 image chunks).
    c := Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, DefaultImageRegionSize) else {
        Assert(false)
        return
    }
    defer c.Release(mut tbl)

    Assert(c.ClusterId() == 1)
    Assert(c.ObjBase() != 0 && (c.ObjBase() & 65535) == 0)
    Assert(c.DataBase() != 0 && (c.DataBase() & 65535) == 0)
    Assert(c.DataMask() == vm.CompactDataMask)
    Assert(c.DataUsableSize() == vm.CompactDataUsableBytes)
    Assert(c.DataTotalSize() == vm.CompactDataTotalBytes)
    Assert(c.FirstHeapChunk() == 257)

    // Decode & chunk/block indexing.
    Assert(c.Decode(0) == c.ObjBase())
    Assert(c.Decode(1) == c.ObjBase() +% 8)
    Assert(c.Decode(0xFFFF_FFFF) == c.ObjBase() +% (u64(0xFFFF_FFFF) << 3))
    Assert(Cage.ChunkIndex(0) == 0)
    Assert(Cage.ChunkIndex(1 << 19) == 1)
    Assert(Cage.ChunkIndex(0xFFFF_FFFF) == 8191)
    Assert(Cage.BlockIndex(1 << 12) == 1)

    // C11 boundaries at both ends of usable 32 GiB cage.
    Assert(c.InCage(c.ObjBase()))
    Assert(c.InCage(c.ObjBase() +% UsableCageSize -% 1))
    Assert(!c.InCage(c.ObjBase() -% 1))
    Assert(!c.InCage(c.ObjBase() +% UsableCageSize))
    Assert(!c.InCage(c.ObjBase() +% ObjectCageTotalSize -% 1))

    // C9 data-cage masking under Compact (2^36 - 1).
    Assert(c.DecodeData(0) == c.DataBase())
    Assert(c.DecodeData(vm.CompactDataUsableBytes) == c.DataBase())
    Assert(c.DecodeData(0xFFFF_FFFF_FFFF_FFFF) == c.DataBase() +% vm.CompactDataMask)

    // C8 synthetic instance layout offsets remain inside the 65 GiB reservation.
    max_field := bits.FieldOffsetBound(16, 65535, 64)
    Assert(bits.WithinC8Bound(bits.C8AddressOffset(0xFFFF_FFFF, max_field)))
    elem_off := bits.ElemOffset(0xFFFF_FFFF, 0, 8, 8)
    Assert(bits.WithinC8Bound(bits.C8AddressOffset(0xFFFF_FFFF, elem_off)))
    Assert(c.DecodeOffset(0xFFFF_FFFF, max_field) < c.ObjBase() +% ObjectCageTotalSize)

    // 4 MiB chunk boundary checks: chunk 0 refused, chunk 1 and chunk 8191 allowed, chunk 8192 refused.
    var bad_c0 := false
    c.CommitChunk(&tbl, 0) else { bad_c0 = true }
    Assert(bad_c0)
    c.CommitChunk(&tbl, 1) else { Assert(false) }
    c.DecommitChunk(&tbl, 1) else { Assert(false) }
    c.CommitChunk(&tbl, TotalUsableChunks -% 1) else { Assert(false) }
    c.DecommitChunk(&tbl, TotalUsableChunks -% 1) else { Assert(false) }
    var bad_c8192 := false
    c.CommitChunk(&tbl, TotalUsableChunks) else { bad_c8192 = true }
    Assert(bad_c8192)

    // Object/data ranges crossing null or guard boundaries are refused with RangeError.
    var bad_span := false
    c.CommitObjectRange(&tbl, NullRegionSize -% vm.PageBytes, vm.PageBytes *% 2) else { bad_span = true }
    Assert(bad_span)
    bad_span = false
    c.CommitObjectRange(&tbl, UsableCageSize -% vm.PageBytes, vm.PageBytes *% 2) else { bad_span = true }
    Assert(bad_span)
    bad_span = false
    c.CommitDataRange(&tbl, c.DataUsableSize() -% vm.PageBytes, vm.PageBytes *% 2) else { bad_span = true }
    Assert(bad_span)
    Assert(!c.WriteObjectByte(0, 1))
    Assert(!c.WriteObjectByte(UsableCageSize, 1))
    Assert(!c.WriteDataByte(c.DataUsableSize(), 1))
}

test "cage Compact and BrowserSite reserve commit protect decommit release and 16 Wasm guards" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()

    // Compact preset: both Object Cage and Data Cage use std.vm.Region (zero raw OS syscalls).
    var cc := Cage.Reserve(mut tbl, 10, vm.ClusterPreset.Compact, DefaultImageRegionSize) else {
        Assert(false)
        return
    }
    Assert(!cc.ObjHandle().is_native && !cc.DataHandle().is_native)
    cc.CommitObjectRange(&tbl, NullRegionSize, BlockSize) else { Assert(false) }
    Assert(cc.WriteObjectByte(NullRegionSize, 0x5A))
    Assert(cc.ReadObjectByte(NullRegionSize) == 0x5A)
    cc.ProtectObjectRange(&tbl, NullRegionSize, BlockSize, vm.Prot.Read) else { Assert(false) }
    Assert(cc.ReadObjectByte(NullRegionSize) == 0x5A)
    cc.ProtectObjectRange(&tbl, NullRegionSize, BlockSize, vm.Prot.None) else { Assert(false) }
    cc.ProtectObjectRange(&tbl, NullRegionSize, BlockSize, vm.Prot.ReadWrite) else { Assert(false) }
    cc.DecommitObjectRange(&tbl, NullRegionSize, BlockSize) else { Assert(false) }
    cc.CommitObjectRange(&tbl, NullRegionSize, BlockSize) else { Assert(false) }
    Assert(cc.ReadObjectByte(NullRegionSize) == 0)

    cc.CommitDataRange(&tbl, 0, BlockSize) else { Assert(false) }
    Assert(cc.WriteDataByte(0, 0xA5))
    Assert(cc.ReadDataByte(0) == 0xA5)
    cc.ProtectDataRange(&tbl, 0, BlockSize, vm.Prot.Read) else { Assert(false) }
    Assert(cc.ReadDataByte(0) == 0xA5)
    cc.ProtectDataRange(&tbl, 0, BlockSize, vm.Prot.ReadWrite) else { Assert(false) }
    cc.DecommitDataRange(&tbl, 0, BlockSize) else { Assert(false) }
    cc.CommitDataRange(&tbl, 0, BlockSize) else { Assert(false) }
    Assert(cc.ReadDataByte(0) == 0)

    // Compact refuses Wasm guard reservation with Unsupported (ML6 status error).
    var wasm_ok := true
    _ = cc.ReserveWasmGuard(mut tbl) else { wasm_ok = false }
    Assert(!wasm_ok)
    cc.Release(mut tbl)

    // BrowserSite preset: Object Cage on std.vm.Region, 1 TiB + 64 KiB Data Cage + up to 16 x 10 GiB Wasm guards on native backend.
    var bc := Cage.Reserve(mut tbl, 20, vm.ClusterPreset.BrowserSite, DefaultImageRegionSize) else {
        Assert(false)
        return
    }
    Assert(!bc.ObjHandle().is_native && bc.DataHandle().is_native)
    Assert(bc.DataMask() == vm.BrowserDataMask)
    Assert(bc.DataUsableSize() == vm.BrowserDataUsableBytes)
    Assert(bc.DecodeData(vm.BrowserDataUsableBytes) == bc.DataBase())
    Assert(bc.DecodeData(0xFFFF_FFFF_FFFF_FFFF) == bc.DataBase() +% vm.BrowserDataMask)

    bc.CommitDataRange(&tbl, 0, BlockSize) else { Assert(false) }
    Assert(bc.WriteDataByte(0, 0x3C))
    Assert(bc.ReadDataByte(0) == 0x3C)
    bc.ProtectDataRange(&tbl, 0, BlockSize, vm.Prot.Read) else { Assert(false) }
    Assert(bc.ReadDataByte(0) == 0x3C)
    bc.ProtectDataRange(&tbl, 0, BlockSize, vm.Prot.None) else { Assert(false) }
    bc.ProtectDataRange(&tbl, 0, BlockSize, vm.Prot.ReadWrite) else { Assert(false) }
    bc.DecommitDataRange(&tbl, 0, BlockSize) else { Assert(false) }
    bc.CommitDataRange(&tbl, 0, BlockSize) else { Assert(false) }
    Assert(bc.ReadDataByte(0) == 0)

    // Reserve all 16 Wasm guards (16 x 10 GiB), verify 17th fails with OutOfMemory, release one, and re-reserve.
    first_wg := bc.ReserveWasmGuard(mut tbl) else {
        bc.Release(mut tbl)
        Assert(false)
        return
    }
    Assert(first_wg.is_native && first_wg.size == vm.WasmGuardBytes && (first_wg.base & 65535) == 0)
    var wi: u32 = 1
    for wi < 16 {
        wg := bc.ReserveWasmGuard(mut tbl) else {
            bc.Release(mut tbl)
            Assert(false)
            return
        }
        Assert(wg.is_native && wg.size == vm.WasmGuardBytes)
        wi = wi +% 1
    }
    Assert(bc.WasmGuardCount() == 16)
    Assert(tbl.LiveCount() == 18) // obj + data + 16 wasm guards

    var wg17_ok := true
    _ = bc.ReserveWasmGuard(mut tbl) else { wg17_ok = false }
    Assert(!wg17_ok)

    // Release one Wasm guard and verify slot reuse.
    Assert(bc.ReleaseWasmGuard(mut tbl, first_wg))
    Assert(!bc.ReleaseWasmGuard(mut tbl, first_wg))
    Assert(bc.WasmGuardCount() == 15)
    Assert(tbl.LiveCount() == 17)
    wg_reused := bc.ReserveWasmGuard(mut tbl) else {
        bc.Release(mut tbl)
        Assert(false)
        return
    }
    Assert(wg_reused.is_native && bc.WasmGuardCount() == 16)

    // ML6: committing null region or guard regions returns RangeError, never panics.
    var bad_null := true
    bc.CommitChunk(&tbl, 0) else { bad_null = false }
    Assert(!bad_null)
    var bad_guard := true
    bc.CommitChunk(&tbl, TotalUsableChunks) else { bad_guard = false }
    Assert(!bad_guard)
    var bad_data_guard := true
    bc.CommitDataRange(&tbl, bc.DataUsableSize(), vm.PageBytes) else { bad_data_guard = false }
    Assert(!bad_data_guard)

    bc.Release(mut tbl)
    Assert(tbl.LiveCount() == 0)
}

test "cage holds 64 simultaneous Compact clusters (~8.25 TiB VA)" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()

    alloc := sys.arena.Alloc()
    var cages := HeapList[Cage].New(alloc)
    defer cages.FreeEmpty(alloc)
    var i: u32 = 1
    for i <= 64 {
        c := Cage.Reserve(mut tbl, i, vm.ClusterPreset.Compact, DefaultImageRegionSize) else {
            for live := cages.Pop() {
                live.Release(mut tbl)
            }
            Assert(false)
            return
        }
        Assert(c.ObjBase() != 0 && c.DataBase() != 0)
        Assert(!c.ObjHandle().is_native && !c.DataHandle().is_native)
        cages.Push(alloc, c) else {
            c.Release(mut tbl)
            for live := cages.Pop() {
                live.Release(mut tbl)
            }
            Assert(false)
            return
        }
        i = i +% 1
    }
    // 64 clusters x 2 reservations (Obj + Data) = 128 live reservations.
    Assert(tbl.LiveCount() == 128)

    for live := cages.Pop() {
        live.Release(mut tbl)
    }
    Assert(tbl.LiveCount() == 0)
}

test "cage SX7 guard and null regions stay MEM_RESERVE PAGE_NOACCESS after 1000 commits and decommits on both presets" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()

    // 1. Compact preset (std.vm.Region for both Object Cage and Data Cage).
    c := Cage.Reserve(mut tbl, 99, vm.ClusterPreset.Compact, DefaultImageRegionSize) else {
        Assert(false)
        return
    }
    var iter: u64 = 0
    for iter < 1000 {
        obj_off := NullRegionSize +% ((iter & 15) *% BlockSize)
        c.CommitObjectRange(&tbl, obj_off, BlockSize) else { Assert(false) }
        c.DecommitObjectRange(&tbl, obj_off, BlockSize) else { Assert(false) }
        data_off := (iter & 15) *% BlockSize
        c.CommitDataRange(&tbl, data_off, BlockSize) else { Assert(false) }
        c.DecommitDataRange(&tbl, data_off, BlockSize) else { Assert(false) }
        iter = iter +% 1
    }
    Assert(IsGuardUncommitted(&tbl, c.ObjHandle(), 0))
    Assert(IsGuardUncommitted(&tbl, c.ObjHandle(), NullRegionSize -% vm.PageBytes))
    Assert(IsGuardUncommitted(&tbl, c.ObjHandle(), ObjectGuardStart))
    Assert(IsGuardUncommitted(&tbl, c.ObjHandle(), ObjectCageTotalSize -% vm.PageBytes))
    Assert(IsGuardUncommitted(&tbl, c.DataHandle(), c.DataUsableSize()))
    Assert(IsGuardUncommitted(&tbl, c.DataHandle(), c.DataTotalSize() -% vm.PageBytes))
    c.Release(mut tbl)

    // 2. BrowserSite preset (std.vm.Region Object Cage + native 1 TiB Data Cage + native 10 GiB Wasm guard).
    var bc := Cage.Reserve(mut tbl, 100, vm.ClusterPreset.BrowserSite, DefaultImageRegionSize) else {
        Assert(false)
        return
    }
    wg := bc.ReserveWasmGuard(mut tbl) else {
        bc.Release(mut tbl)
        Assert(false)
        return
    }
    iter = 0
    for iter < 1000 {
        obj_off := NullRegionSize +% ((iter & 15) *% BlockSize)
        bc.CommitObjectRange(&tbl, obj_off, BlockSize) else { Assert(false) }
        bc.DecommitObjectRange(&tbl, obj_off, BlockSize) else { Assert(false) }
        data_off := (iter & 15) *% BlockSize
        bc.CommitDataRange(&tbl, data_off, BlockSize) else { Assert(false) }
        bc.DecommitDataRange(&tbl, data_off, BlockSize) else { Assert(false) }
        iter = iter +% 1
    }
    Assert(IsGuardUncommitted(&tbl, bc.ObjHandle(), 0))
    Assert(IsGuardUncommitted(&tbl, bc.ObjHandle(), NullRegionSize -% vm.PageBytes))
    Assert(IsGuardUncommitted(&tbl, bc.ObjHandle(), ObjectGuardStart))
    Assert(IsGuardUncommitted(&tbl, bc.ObjHandle(), ObjectCageTotalSize -% vm.PageBytes))
    Assert(IsGuardUncommitted(&tbl, bc.DataHandle(), bc.DataUsableSize()))
    Assert(IsGuardUncommitted(&tbl, bc.DataHandle(), bc.DataTotalSize() -% vm.PageBytes))
    Assert(IsGuardUncommitted(&tbl, wg, 0))
    Assert(IsGuardUncommitted(&tbl, wg, vm.WasmGuardBytes -% vm.PageBytes))
    bc.Release(mut tbl)
    Assert(tbl.LiveCount() == 0)
}
