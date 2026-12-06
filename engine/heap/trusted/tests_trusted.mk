// Why: TrustedSpace must allocate and coalesce contiguous PageRuns, reject zero-page and double-free requests cleanly, and retain retired runs until Teardown.
// What: unit tests covering PageRun allocation, middle/tail coalescing, OOM/RangeError handling, double-free rejection, and retired-run persistence until Teardown.
// How: operates on a small 64 KiB TrustedSpace and verifies page accounting, coalescing reuse, and Teardown leak counts.

import oct_platform.vm

test "trusted space page-run allocator, coalescing, double-free refusal, tail-coalescing, and OOM status" (sys: &System) {
    Assert(Layer() >= 5)
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()

    // Small 64 KiB trusted space (16 pages of 4 KiB).
    var ts := TrustedSpace.New(&a, mut tbl, 1, 65536) else {
        Assert(false)
        return
    }
    Assert(tbl.LiveCount() == 1)
    Assert(ts.ClusterId() == 1 && ts.Size() == 65536 && ts.TotalPages() == 16)

    // Zero-page allocation returns RangeError, never panics.
    var zero_err := false
    _ = ts.AllocPages(&tbl, 0) else { zero_err = true }
    Assert(zero_err)

    r1 := ts.AllocPages(&tbl, 2) else {
        Assert(false)
        _ = ts.Teardown(mut tbl)
        return
    }
    r2 := ts.AllocPages(&tbl, 3) else {
        Assert(false)
        _ = ts.Teardown(mut tbl)
        return
    }
    r3 := ts.AllocPages(&tbl, 2) else {
        Assert(false)
        _ = ts.Teardown(mut tbl)
        return
    }
    Assert(r1.StartPage() == 0 && r2.StartPage() == 2 && r3.StartPage() == 5)
    Assert(r1.Pages() == 2 && r1.Offset() == 0 && r1.Addr() == ts.Base())

    // Write and read u64 words inside committed page runs; out-of-bounds and misaligned rejected.
    Assert(ts.WriteU64(r1, 0, 0xCAFE_BABE_1234_5678))
    Assert(ts.ReadU64(r1, 0) == 0xCAFE_BABE_1234_5678)
    Assert(!ts.WriteU64(r1, 3, 1))    // misaligned
    Assert(!ts.WriteU64(r1, 8192, 1)) // past 2 pages (8192 bytes)

    // Free r1 and r3 (non-adjacent -> 2 free runs), verify double-free is refused and freed run rejects WriteU64.
    ts.FreePages(&tbl, r1) else { Assert(false) }
    var dbl_free := false
    ts.FreePages(&tbl, r1) else { dbl_free = true }
    Assert(dbl_free)
    Assert(!ts.WriteU64(r1, 0, 0xDEAD))
    Assert(ts.ReadU64(r1, 0) == 0)

    ts.FreePages(&tbl, r3) else { Assert(false) }
    Assert(ts.FreeRunCount() == 2)

    // Free r2 between r1 and r3 -> three-way coalesce into 1 run of 7 pages.
    ts.FreePages(&tbl, r2) else { Assert(false) }
    Assert(ts.FreeRunCount() == 1)

    // Allocate 5 pages -> best-fit reuses start_page 0, leaving 2 pages free at [5, 7).
    r4 := ts.AllocPages(&tbl, 5) else {
        Assert(false)
        _ = ts.Teardown(mut tbl)
        return
    }
    Assert(r4.StartPage() == 0 && r4.Pages() == 5)
    Assert(ts.FreeRunCount() == 1)
    // Recommitted pages read zero.
    Assert(ts.ReadU64(r4, 0) == 0)

    // Tail-coalescing fragmentation check: free [5, 7) (2 pages) + fresh tail [7, 16) (9 pages) = 11 contiguous pages!
    r5 := ts.AllocPages(&tbl, 11) else {
        Assert(false)
        _ = ts.Teardown(mut tbl)
        return
    }
    Assert(r5.StartPage() == 5 && r5.Pages() == 11)
    Assert(ts.FreeRunCount() == 0)
    Assert(ts.WriteU64(r5, 11 *% PageSize -% 8, 0x9988_7766_5544_3322))
    Assert(ts.ReadU64(r5, 11 *% PageSize -% 8) == 0x9988_7766_5544_3322)

    // Requesting more pages than remaining capacity returns OutOfMemory, never panics.
    var oom_ok := false
    _ = ts.AllocPages(&tbl, 1) else { oom_ok = true }
    Assert(oom_ok)

    Assert(ts.Teardown(mut tbl) == 0)
    Assert(tbl.LiveCount() == 0)
}

test "trusted space retired list stays committed until cluster teardown and not freed before" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()

    var ts := TrustedSpace.New(&a, mut tbl, 2, 65536) else {
        Assert(false)
        return
    }
    ts_handle := ts.Handle()

    old_table := ts.AllocPages(&tbl, 2) else {
        Assert(false)
        _ = ts.Teardown(mut tbl)
        return
    }
    Assert(ts.WriteU64(old_table, 0, 0x1122_3344_5566_7788))

    // Retire old_table: it must NOT be decommitted or reused while cluster is alive.
    ts.RetireRun(old_table) else { Assert(false) }
    Assert(ts.RetiredCount() == 1)
    Assert(ts.FreeRunCount() == 0)

    // Double-retire and freeing a retired run are both refused with RangeError.
    var dbl_retire := false
    ts.RetireRun(old_table) else { dbl_retire = true }
    Assert(dbl_retire)
    var free_retired := false
    ts.FreePages(&tbl, old_table) else { free_retired = true }
    Assert(free_retired)

    // Subsequent allocation must not overlap the retired run, and retired pages remain committed and readable.
    new_table := ts.AllocPages(&tbl, 2) else {
        Assert(false)
        _ = ts.Teardown(mut tbl)
        return
    }
    Assert(new_table.StartPage() == 2)
    Assert(ts.ReadU64(old_table, 0) == 0x1122_3344_5566_7788)
    if vm.QuerySupported() {
        q_ret := tbl.QueryPage(ts_handle, old_table.Offset())
        Assert(q_ret.ok && q_ret.is_committed && q_ret.prot == 2)
    }

    // Even after freeing and reallocating new_table, old_table remains retired and untouched.
    ts.FreePages(&tbl, new_table) else { Assert(false) }
    reused := ts.AllocPages(&tbl, 2) else {
        Assert(false)
        _ = ts.Teardown(mut tbl)
        return
    }
    Assert(reused.StartPage() == 2)
    Assert(ts.RetiredCount() == 1)
    Assert(ts.ReadU64(old_table, 0) == 0x1122_3344_5566_7788)

    // Cluster teardown frees the retired list and releases the reservation.
    freed := ts.Teardown(mut tbl)
    Assert(freed == 1)
    Assert(tbl.LiveCount() == 0)
    if vm.QuerySupported() {
        // Handle is released from ReservationTable, so QueryPage returns ok == false.
        Assert(!tbl.QueryPage(ts_handle, 0).ok)
    }
}
