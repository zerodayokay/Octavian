// Why: AgentTrustedAlloc and ClusterTrustedAlloc must handle all 21 slab size classes, large-run coalescing, leak detection, byte caps, double-free rejection, and multi-carrier contention.
// What: unit tests covering SlabHeader/LargeNode sizes, all 21 slab classes, large PageRuns, LeakCensus, AsAlloc OOM handling, concurrent ClusterTrustedAlloc, and double-free safety.
// How: exercises sequential and multi-carrier slab/large allocations against TrustedSpace and checks exact leak-census and corruption invariants.

import oct_platform.vm
import std.atomic
import std.runtime

test "trusted allocator SlabHeader and LargeNode are 64 bytes and all 21 size classes cover 16..2048" {
    Assert(SizeOf[SlabHeader]() == 64)
    Assert(SizeOf[LargeNode]() == 64)
    Assert(SizeClassCount == 21)
    Assert(SizeClassBytes(0) == 16)
    Assert(SizeClassBytes(SizeClassCount - 1) == 2048)
    Assert(SizeClassBytes(-1) == 0)
    Assert(SizeClassBytes(SizeClassCount) == 0)
}

RunAllSizeClassesCheck(ata: mut AgentTrustedAlloc): vm.Error!bool {
    // Allocate one block in every size class (16..2048), write/read sentinel words, then free.
    var addrs: [21]u64 = [0; 21]
    for i in 0..SizeClassCount {
        sz := SizeClassBytes(i)
        addr := try ata.AllocBytes(sz, 8)
        if addr == 0 || (addr & 7) != 0 {
            return false
        }
        if !ata.WriteU64(addr, 0, 0xA5A5_0000_0000_0000 | sz) {
            return false
        }
        if !ata.WriteU64(addr, sz -% 8, 0x5A5A_0000_0000_0000 | sz) {
            return false
        }
        addrs[i] = addr
    }
    if ata.LiveBlocks() != 21 || ata.SlabCount() != 21 || ata.CommittedBytes() != 21 *% SlabBytes {
        return false
    }

    for i in 0..SizeClassCount {
        sz := SizeClassBytes(i)
        if ata.ReadU64(addrs[i], 0) != (0xA5A5_0000_0000_0000 | sz) {
            return false
        }
        if ata.ReadU64(addrs[i], sz -% 8) != (0x5A5A_0000_0000_0000 | sz) {
            return false
        }
        if !ata.FreeBytes(addrs[i], sz, 8) {
            return false
        }
    }
    if ata.LiveBlocks() != 0 || ata.LiveBytes() != 0 || ata.SlabCount() != 0 || ata.CommittedBytes() != 0 {
        return false
    }

    // Fill more than one 64 KiB slab of 2048-byte class (31 slots/slab -> 35 slots needs 2 slabs).
    var s2048: [35]u64 = [0; 35]
    for j in 0..35 {
        addr := try ata.AllocBytes(2048, 2048)
        if (addr & 2047) != 0 || !ata.WriteU64(addr, 0, Trunc[u64](j + 1)) {
            return false
        }
        s2048[j] = addr
    }
    if ata.SlabCount() != 2 || ata.LiveBlocks() != 35 {
        return false
    }
    for j in 0..35 {
        if ata.ReadU64(s2048[j], 0) != Trunc[u64](j + 1) || !ata.FreeBytes(s2048[j], 2048, 2048) {
            return false
        }
    }
    if ata.SlabCount() != 0 {
        return false
    }

    // Alignment promotion: 24-byte request with 16-byte alignment uses the 32-byte class.
    p24 := try ata.AllocBytes(24, 16)
    if (p24 & 15) != 0 || ata.LiveBytes() != 32 {
        return false
    }
    if !ata.FreeBytes(p24, 24, 16) || ata.LiveBytes() != 0 {
        return false
    }
    return true
}

test "trusted allocator allocates, writes, frees, and returns slabs across all 21 size classes" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()

    var ts := try TrustedSpace.New(&a, mut res_tbl, 1, 4 * 1024 * 1024)
    var pool := TrustedPool.New(mut ts, &res_tbl)
    var ata := AgentTrustedAlloc.New(&pool, UnlimitedTrustedBytes)

    ok := RunAllSizeClassesCheck(mut ata) else { false }
    census := ata.Release()
    pool.Close()
    Assert(ts.Teardown(mut res_tbl) == 0)
    Assert(ok)
    Assert(census.leaked_blocks == 0 && census.leaked_bytes == 0)
    Assert(census.freed_slabs == 0 && census.freed_large_runs == 0)
}

RunLargeRunCheck(ata: mut AgentTrustedAlloc, pool: &TrustedPool): vm.Error!bool {
    // Invalid alignments (non-power-of-two or > PageSize) fail cleanly with OutOfMemory, never panic.
    var bad_align := false
    _ = ata.AllocBytes(64, 3) else { bad_align = true }
    if !bad_align {
        return false
    }
    var huge_align := false
    _ = ata.AllocBytes(64, 8192) else { huge_align = true }
    if !huge_align {
        return false
    }

    // Three adjacent large allocations (> 2048 bytes): 8192 (3 pages with LargeNode), 12288 (4 pages), 8192 (3 pages).
    r1 := try ata.AllocBytes(8192, 4096)
    r2 := try ata.AllocBytes(12288, 64)
    r3 := try ata.AllocBytes(8192, 8)
    if (r1 & 4095) != 0 || ata.LargeRunCount() != 3 {
        return false
    }
    if !ata.WriteU64(r1, 0, 0x1111) || !ata.WriteU64(r2, 8192, 0x2222) || !ata.WriteU64(r3, 8184, 0x3333) {
        return false
    }
    if ata.ReadU64(r1, 0) != 0x1111 || ata.ReadU64(r2, 8192) != 0x2222 || ata.ReadU64(r3, 8184) != 0x3333 {
        return false
    }

    // Free outer runs first (2 free runs), then middle run -> coalesces into 1 free run.
    if !ata.FreeBytes(r1, 8192, 4096) || ata.FreeBytes(r1, 8192, 4096) || !ata.FreeBytes(r3, 8192, 8) {
        return false
    }
    if pool.FreeRunCount() != 2 || !ata.FreeBytes(r2, 12288, 64) || pool.FreeRunCount() != 1 || ata.LargeRunCount() != 0 {
        return false
    }

    // Allocate combined 28672-byte run (8 pages <= 10 coalesced pages) -> reuses coalesced run at r1!
    r4 := try ata.AllocBytes(28672, 4096)
    if r4 != r1 || !ata.FreeBytes(r4, 28672, 4096) {
        return false
    }
    return true
}

test "trusted allocator large PageRuns coalesce and reuse on FreePages, and rejects invalid requests without panic" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()

    var ts := try TrustedSpace.New(&a, mut res_tbl, 2, 1024 * 1024)
    var pool := TrustedPool.New(mut ts, &res_tbl)
    var ata := AgentTrustedAlloc.New(&pool, UnlimitedTrustedBytes)

    ok := RunLargeRunCheck(mut ata, &pool) else { false }
    census := ata.Release()
    pool.Close()
    Assert(ts.Teardown(mut res_tbl) == 0)
    Assert(ok)
    Assert(census.leaked_blocks == 0 && census.leaked_bytes == 0)
}

RunLeakCase1(ata: mut AgentTrustedAlloc): vm.Error!bool {
    b1 := try ata.AllocBytes(32, 8)
    b2 := try ata.AllocBytes(128, 8)
    b3 := try ata.AllocBytes(8192, 8) // 3 pages = 12288 bytes (8192 + 64 node)
    if !ata.FreeBytes(b2, 128, 8) {
        return false
    }
    _ = b1
    _ = b3
    return true
}

RunLeakCase2(ata: mut AgentTrustedAlloc): vm.Error!bool {
    x1 := try ata.AllocBytes(64, 8)
    x2 := try ata.AllocBytes(4096, 8)
    if !ata.FreeBytes(x1, 64, 8) || !ata.FreeBytes(x2, 4096, 8) {
        return false
    }
    return true
}

test "trusted allocator AL8 leak census detects leaked blocks and reports 0 when all freed" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()

    var ts := try TrustedSpace.New(&a, mut res_tbl, 3, 1024 * 1024)
    var pool := TrustedPool.New(mut ts, &res_tbl)

    // Case 1: Leaked allocations reported accurately on Release().
    var ata1 := AgentTrustedAlloc.New(&pool, UnlimitedTrustedBytes)
    ok1 := RunLeakCase1(mut ata1) else { false }
    c1 := ata1.Release()

    // Case 2: Freeing all blocks yields 0 leaks and 0 forcefully freed slabs/runs.
    var ata2 := AgentTrustedAlloc.New(&pool, UnlimitedTrustedBytes)
    ok2 := RunLeakCase2(mut ata2) else { false }
    c2 := ata2.Release()

    pool.Close()
    Assert(ts.Teardown(mut res_tbl) == 0)

    Assert(ok1)
    Assert(c1.leaked_blocks == 2)
    Assert(c1.leaked_bytes == 32 + 12288)
    Assert(c1.freed_slabs == 1)
    Assert(c1.freed_large_runs == 1)

    Assert(ok2)
    Assert(c2.leaked_blocks == 0 && c2.leaked_bytes == 0)
    Assert(c2.freed_slabs == 0 && c2.freed_large_runs == 0)
}

test "std HeapList grown through TrustedAlloc.AsAlloc returns OutOfMemory cleanly at byte cap without panic (ML3)" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()

    var ts := try TrustedSpace.New(&a, mut res_tbl, 4, 2 * 1024 * 1024)
    var pool := TrustedPool.New(mut ts, &res_tbl)

    // Configure a 4 KiB cap on live trusted bytes (ML3).
    var ata := AgentTrustedAlloc.New(&pool, 4096)
    ta := TrustedAlloc.FromAgent(&ata)
    alloc := ta.AsAlloc()

    var list := HeapList[u64].New(&alloc)
    var pushed: u64 = 0
    var hit_oom := false
    for i in 0..1000 {
        list.Push(&alloc, Trunc[u64](i) *% 7) else {
            hit_oom = true
            break
        }
        pushed = pushed +% 1
    }
    Assert(hit_oom)
    // With 4096-byte cap, HeapList grows 32 -> 64 -> 128 -> 256 -> 512 -> 1024 -> 2048 (256 u64s) before 2048 + 4096 > 4096 fails.
    Assert(pushed == 256)
    Assert(ta.LiveBytes() <= 4096)
    Assert(list.Len() == 256)
    for j in 0..256 {
        Assert(list.Items()[j] == Trunc[u64](j) *% 7)
    }

    list.Free(&alloc)
    Assert(ta.LiveBlocks() == 0 && ta.LiveBytes() == 0)
    census := ata.Release()
    Assert(census.leaked_blocks == 0 && census.leaked_bytes == 0)

    // Also verify ClusterTrustedAlloc through TrustedAlloc.AsAlloc() hits cap cleanly with HeapList.
    var cta := ClusterTrustedAlloc.New(&pool, 2048)
    tc := TrustedAlloc.FromCluster(&cta)
    calloc := tc.AsAlloc()
    var clist := HeapList[u64].New(&calloc)
    var cpushed: u64 = 0
    var coom := false
    for i in 0..500 {
        clist.Push(&calloc, Trunc[u64](i)) else {
            coom = true
            break
        }
        cpushed = cpushed +% 1
    }
    Assert(coom)
    Assert(cpushed == 128)
    clist.Free(&calloc)
    ccensus := cta.Release()
    Assert(ccensus.leaked_blocks == 0 && ccensus.leaked_bytes == 0)

    pool.Close()
    Assert(ts.Teardown(mut res_tbl) == 0)
}

ClusterAllocRun(cta: &ClusterTrustedAlloc, worker_id: int, ok_count: &atomic.Atomic[u32]) {
    var ptrs: [64]u64 = [0; 64]
    var sizes: [64]u64 = [0; 64]
    var all_ok := true
    for i in 0..64 {
        cls := (worker_id * 3 + i) % SizeClassCount
        sz := SizeClassBytes(cls)
        addr := cta.AllocBytes(sz, 8) else {
            all_ok = false
            break
        }
        ptrs[i] = addr
        sizes[i] = sz
    }
    for i in 0..64 {
        if ptrs[i] != 0 {
            if !cta.FreeBytes(ptrs[i], sizes[i], 8) {
                all_ok = false
            }
        }
    }
    if all_ok {
        // acq_rel; pairs with Acquire in test verification
        _ = ok_count.FetchAdd(1, atomic.AcqRel)
    }
}

ClusterAllocWorker(d_io: Io, cta: &ClusterTrustedAlloc, worker_id: int, ok_count: &atomic.Atomic[u32]) {
    scope s := d_io.Scope() {
        s.go ClusterAllocRun(cta, worker_id, ok_count)
    }
}

test "cluster trusted allocator handles concurrent multi-carrier allocations and frees under striped locks" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()

    var ts := try TrustedSpace.New(&a, mut res_tbl, 5, 16 * 1024 * 1024)
    var pool := TrustedPool.New(mut ts, &res_tbl)
    var cta := ClusterTrustedAlloc.New(&pool, UnlimitedTrustedBytes)
    ok_count := atomic.Atomic[u32].New(0)

    scope sh := sys.io.Scope() {
        for w in 0..8 {
            d := runtime.Dedicated(sys.io)
            sh.go ClusterAllocWorker(d, &cta, w, &ok_count)
        }
    }

    // acquire; pairs with AcqRel FetchAdd in ClusterAllocWorker
    Assert(ok_count.Load(atomic.Acquire) == 8)
    Assert(cta.LiveBlocks() == 0 && cta.LiveBytes() == 0)
    Assert(cta.SlabCount() == 0)
    census := cta.Release()
    Assert(census.leaked_blocks == 0 && census.leaked_bytes == 0)
    pool.Close()
    Assert(ts.Teardown(mut res_tbl) == 0)
}

test "trusted allocator refuses double-free in shared slab, out-of-bounds WriteU64/ReadU64, and tests AsAlloc resize" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()

    var ts := try TrustedSpace.New(&a, mut res_tbl, 6, 2 * 1024 * 1024)
    var pool := TrustedPool.New(mut ts, &res_tbl)
    var ata := AgentTrustedAlloc.New(&pool, UnlimitedTrustedBytes)

    // Two allocations in the same 32-byte slab: freeing `s1` twice must be rejected without corrupting `s2`.
    s1 := ata.AllocBytes(32, 8) else {
        Assert(false)
        _ = ata.Release()
        pool.Close()
        _ = ts.Teardown(mut res_tbl)
        return
    }
    s2 := ata.AllocBytes(32, 8) else {
        Assert(false)
        _ = ata.Release()
        pool.Close()
        _ = ts.Teardown(mut res_tbl)
        return
    }
    Assert(ata.WriteU64(s1, 0, 0x1111))
    Assert(ata.WriteU64(s2, 24, 0x2222))
    Assert(!ata.WriteU64(s2, 25, 0x9999))    // misaligned
    Assert(!ata.WriteU64(s2, 32, 0x9999))    // out of bounds
    Assert(!ata.WriteU64(0xDEAD_BEEF, 0, 1)) // foreign address
    Assert(ata.ReadU64(0xDEAD_BEEF, 0) == 0)

    Assert(ata.FreeBytes(s1, 32, 8))
    Assert(!ata.FreeBytes(s1, 32, 8))    // double free in same live slab refused
    Assert(!ata.WriteU64(s1, 0, 0x3333)) // freed slot write refused
    Assert(ata.ReadU64(s1, 0) == 0)
    Assert(ata.LiveBlocks() == 1 && ata.LiveBytes() == 32)
    Assert(ata.ReadU64(s2, 24) == 0x2222)
    Assert(ata.FreeBytes(s2, 32, 8))

    // Large run bounds checks on WriteU64/ReadU64.
    lg := ata.AllocBytes(3000, 8) else {
        Assert(false)
        _ = ata.Release()
        pool.Close()
        _ = ts.Teardown(mut res_tbl)
        return
    }
    Assert(ata.WriteU64(lg, 2992, 0xABCD))
    Assert(!ata.WriteU64(lg, 3000, 0xABCD)) // past req_bytes into LargeNode tail
    Assert(ata.ReadU64(lg, 2992) == 0xABCD)
    Assert(ata.FreeBytes(lg, 3000, 8))

    // Resize edges: same class (shrink & grow), cross-class false, and large run same-page vs cross-page.
    Assert(CanResizeInPlace(24, 16, 8) == false)     // 24->16 crosses class 2->0
    Assert(CanResizeInPlace(20, 24, 8) == true)      // both class 1 (24)
    Assert(CanResizeInPlace(24, 20, 8) == true)      // shrink within class 1
    Assert(CanResizeInPlace(24, 32, 8) == false)     // 24->32 crosses class 1->2
    Assert(CanResizeInPlace(3000, 3500, 8) == true)  // both 1 page
    Assert(CanResizeInPlace(3000, 5000, 8) == false) // 1 page -> 2 pages

    // ClusterTrustedAlloc double-free refusal in shared slab.
    var cta := ClusterTrustedAlloc.New(&pool, UnlimitedTrustedBytes)
    c1 := cta.AllocBytes(64, 8) else {
        Assert(false)
        _ = cta.Release()
        _ = ata.Release()
        pool.Close()
        _ = ts.Teardown(mut res_tbl)
        return
    }
    c2 := cta.AllocBytes(64, 8) else {
        Assert(false)
        _ = cta.Release()
        _ = ata.Release()
        pool.Close()
        _ = ts.Teardown(mut res_tbl)
        return
    }
    Assert(cta.FreeBytes(c1, 64, 8))
    Assert(!cta.FreeBytes(c1, 64, 8))
    Assert(cta.LiveBlocks() == 1 && cta.LiveBytes() == 64)
    Assert(cta.FreeBytes(c2, 64, 8))

    c_cen := cta.Release()
    a_cen := ata.Release()
    pool.Close()
    Assert(ts.Teardown(mut res_tbl) == 0)
    Assert(c_cen.leaked_blocks == 0 && a_cen.leaked_blocks == 0)
}
