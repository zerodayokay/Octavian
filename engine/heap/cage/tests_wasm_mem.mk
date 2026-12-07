import oct_platform.vm

WasmPageIsUncommitted(reg: &WasmLinearRegion, off: u64): bool {
    if !vm.QuerySupported() {
        return true
    }
    if r := &reg.reservation {
        q := r.QueryPage(off)
        return q.ok && q.is_reserved && !q.is_committed && q.prot == 0
    }
    return false
}

WasmPageIsReadWrite(reg: &WasmLinearRegion, off: u64): bool {
    if !vm.QuerySupported() {
        return true
    }
    if r := &reg.reservation {
        q := r.QueryPage(off)
        return q.ok && q.is_committed && q.prot != 0
    }
    return false
}

test "wasm_mem: guarded 10 GiB and unguarded allocation, page states, and invalid limit rejection" {
    // Invalid limits fail with vm.RangeError cleanly.
    var bad_init := false
    match NewWasmLinearRegion(5, 4, false) {
        ok(m) { m.Release() }
        err(e) {
            match e {
                vm.RangeError { bad_init = true }
                _ {}
            }
        }
    }
    Assert(bad_init)

    var bad_max := false
    match NewWasmLinearRegion(0, WasmMaxPages +% 1, true) {
        ok(m) { m.Release() }
        err(e) {
            match e {
                vm.RangeError { bad_max = true }
                _ {}
            }
        }
    }
    Assert(bad_max)

    // Guarded 10 GiB reservation starting at 1 page, max 4 pages.
    var gmem := NewWasmLinearRegion(1, 4, true).Must()
    defer gmem.Release()
    Assert(gmem.Base() != 0 && (u64(gmem.Base()) & 65535) == 0)
    Assert(gmem.Pages() == 1 && gmem.MaxPages() == 4)
    Assert(gmem.ByteLen() == WasmPageBytes)
    Assert(gmem.IsGuarded())
    Assert(gmem.ReservedBytes() == vm.WasmGuardBytes)
    Assert(WasmPageIsReadWrite(&gmem, 0))
    Assert(WasmPageIsReadWrite(&gmem, WasmPageBytes -% vm.PageBytes))
    Assert(WasmPageIsUncommitted(&gmem, WasmPageBytes))
    Assert(WasmPageIsUncommitted(&gmem, vm.WasmGuardBytes -% vm.PageBytes))

    // Unguarded reservation starting at 0 pages, max 3 pages.
    var umem := NewWasmLinearRegion(0, 3, false).Must()
    defer umem.Release()
    Assert(umem.Base() != 0 && (u64(umem.Base()) & 65535) == 0)
    Assert(umem.Pages() == 0 && umem.MaxPages() == 3)
    Assert(umem.ByteLen() == 0)
    Assert(!umem.IsGuarded())
    Assert(umem.ReservedBytes() == 3 *% WasmPageBytes)
    Assert(WasmPageIsUncommitted(&umem, 0))
    Assert(umem.LoadU8(0).IsNone())
    Assert(!umem.StoreU8(0, 1))

    // Zero-max unguarded memory still reserves 1 granule cleanly and refuses any positive grow.
    var zmem := NewWasmLinearRegion(0, 0, false).Must()
    defer zmem.Release()
    Assert(zmem.Pages() == 0 && zmem.MaxPages() == 0 && zmem.ByteLen() == 0)
    Assert(zmem.ReservedBytes() == WasmPageBytes)
    Assert(zmem.Grow(0).Must() == 0)
    Assert(zmem.Grow(1).IsNone())
}

test "wasm_mem: Grow commits zeroed pages in place, preserves bytes and fixed base, enforces max_pages" {
    var mem := NewWasmLinearRegion(1, 3, true).Must()
    defer mem.Release()
    orig_base := mem.Base()

    Assert(mem.StoreU64(0, 0x1122_3344_5566_7788))
    Assert(mem.StoreU32(WasmPageBytes -% 4, 0xCAFE_BABE))

    // Grow by 0 is a no-op returning current page count.
    Assert(mem.Grow(0).Must() == 1)
    Assert(mem.Pages() == 1 && mem.ByteLen() == WasmPageBytes)

    // Grow by 2 reaches max_pages == 3; base never moves.
    Assert(mem.Grow(2).Must() == 1)
    Assert(mem.Base() == orig_base)
    Assert(mem.Pages() == 3 && mem.ByteLen() == 3 *% WasmPageBytes)
    Assert(WasmPageIsReadWrite(&mem, WasmPageBytes))
    Assert(WasmPageIsReadWrite(&mem, 3 *% WasmPageBytes -% vm.PageBytes))
    Assert(WasmPageIsUncommitted(&mem, 3 *% WasmPageBytes))

    // Existing bytes preserved.
    Assert(mem.LoadU64(0).Must() == 0x1122_3344_5566_7788)
    Assert(mem.LoadU32(WasmPageBytes -% 4).Must() == 0xCAFE_BABE)

    // Newly committed pages read zero.
    Assert(mem.LoadU64(WasmPageBytes).Must() == 0)
    Assert(mem.LoadU64(2 *% WasmPageBytes).Must() == 0)
    Assert(mem.LoadU64(3 *% WasmPageBytes -% 8).Must() == 0)

    // Exceeding max_pages or overflowing u32 returns none without mutating state.
    Assert(mem.Grow(1).IsNone())
    Assert(mem.Grow(0xFFFF_FFFF).IsNone())
    Assert(mem.Pages() == 3 && mem.ByteLen() == 3 *% WasmPageBytes)
}

test "wasm_mem: exact-boundary OOB refusal, unaligned typed load/store, CopyWithin, Fill, V128, ReleaseBacking" {
    var mem := NewWasmLinearRegion(1, 2, false).Must()
    defer mem.Release()
    n := mem.ByteLen()

    // Exact-end valid accesses at byte_len - width, and OOB refusal at byte_len - width + 1 and u64::MAX.
    Assert(mem.StoreU8(n -% 1, 0xAB))
    Assert(mem.LoadU8(n -% 1).Must() == 0xAB)
    Assert(!mem.StoreU8(n, 0xCD))
    Assert(mem.LoadU8(n).IsNone())

    Assert(mem.StoreU16(n -% 2, 0x1234))
    Assert(mem.LoadU16(n -% 2).Must() == 0x1234)
    Assert(!mem.StoreU16(n -% 1, 0x5678))
    Assert(mem.LoadU16(n -% 1).IsNone())

    Assert(mem.StoreU32(n -% 4, 0x89AB_CDEF))
    Assert(mem.LoadU32(n -% 4).Must() == 0x89AB_CDEF)
    Assert(!mem.StoreU32(n -% 3, 1))
    Assert(mem.LoadU32(n -% 3).IsNone())

    Assert(mem.StoreU64(n -% 8, 0x0102_0304_0506_0708))
    Assert(mem.LoadU64(n -% 8).Must() == 0x0102_0304_0506_0708)
    Assert(!mem.StoreU64(n -% 7, 1))
    Assert(mem.LoadU64(n -% 7).IsNone())
    Assert(mem.LoadU64(0xFFFF_FFFF_FFFF_FFFF).IsNone())

    // Unaligned little-endian byte order check.
    Assert(mem.StoreU64(3, 0x0807_0605_0403_0201))
    Assert(mem.LoadU8(3).Must() == 0x01)
    Assert(mem.LoadU16(3).Must() == 0x0201)
    Assert(mem.LoadU32(3).Must() == 0x0403_0201)
    Assert(mem.LoadU64(3).Must() == 0x0807_0605_0403_0201)

    // V128 unaligned load/store and exact boundary check.
    Assert(mem.StoreV128(n -% 16, 0xDEAD_BEEF_CAFE_BABE, 0x1122_3344_5566_7788))
    v := mem.LoadV128(n -% 16).Must()
    Assert(v.lo == 0xDEAD_BEEF_CAFE_BABE && v.hi == 0x1122_3344_5566_7788)
    Assert(!mem.StoreV128(n -% 15, 1, 2))
    Assert(mem.LoadV128(n -% 15).IsNone())

    // CopyFromSlice / CopyToSlice / Fill / overlapping CopyWithin (both directions).
    Assert(mem.CopyFromSlice(100, b"0123456789"))
    var out: [10]u8 = [0; 10]
    Assert(mem.CopyToSlice(100, mut out[..]))
    Assert(out[0] == 48 && out[9] == 57)

    // Overlapping forward shift: dst > src ("0123456789" at 100 -> copy 8 bytes to 102 -> "0101234567").
    Assert(mem.CopyWithin(102, 100, 8))
    Assert(mem.CopyToSlice(100, mut out[..]))
    Assert(out[0] == 48 && out[1] == 49 && out[2] == 48 && out[3] == 49 && out[9] == 55)

    // Overlapping backward shift: dst < src.
    Assert(mem.CopyWithin(100, 102, 8))
    Assert(mem.CopyToSlice(100, mut out[..]))
    Assert(out[0] == 48 && out[1] == 49 && out[7] == 55)

    // Zero-length ops at exact end succeed; past end fail (Wasm Core 2.0 bulk-memory semantics).
    empty: [0]u8 = []
    Assert(mem.CopyFromSlice(n, empty[..]))
    Assert(!mem.CopyFromSlice(n +% 1, empty[..]))
    Assert(mem.CopyWithin(n, n, 0))
    Assert(!mem.CopyWithin(n +% 1, 0, 0))
    Assert(!mem.CopyWithin(0, n +% 1, 0))
    Assert(mem.Fill(n, 0xEE, 0))
    Assert(!mem.Fill(n +% 1, 0xEE, 0))

    // Non-empty Fill + OOB refusal.
    Assert(mem.Fill(200, 0x5A, 16))
    Assert(mem.LoadU8(200).Must() == 0x5A && mem.LoadU8(215).Must() == 0x5A && mem.LoadU8(216).Must() == 0)
    Assert(!mem.Fill(n -% 4, 0xFF, 5))
    Assert(!mem.CopyWithin(n -% 4, 0, 5))

    // Idempotent early release zeroes state and rejects subsequent ops; defer Release() completes cleanly.
    mem.ReleaseBacking()
    mem.ReleaseBacking()
    Assert(mem.Base() == 0 && mem.ByteLen() == 0 && mem.Pages() == 0 && mem.ReservedBytes() == 0)
    Assert(mem.LoadU8(0).IsNone())
    Assert(!mem.StoreU8(0, 1))
    Assert(mem.Grow(1).IsNone())
}
