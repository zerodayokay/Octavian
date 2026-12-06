// Why: cluster-wide trusted tables need a virtual-memory reservation with safe PageRun handles, coalesced allocation, and teardown-deferred retirement.
// What: DefaultTrustedSpaceSize, PageSize, PageRun, TrustedSpace, and Layer.
// How: reserves virtual space via vm.ReservationTable, commits and frees coalesced 4 KiB page runs, retains retired table runs until Teardown, and keeps PageRun fields private.

import cage
import oct_platform.vm

/// Default per-cluster trusted-space reservation size in bytes (256 MiB).
export const DefaultTrustedSpaceSize: u64 = 268_435_456

/// Page size used by the trusted-space page-run allocator (4 KiB).
export const PageSize: u64 = 4096

/// Descriptor of a contiguous committed page run inside a cluster's trusted space.
/// All fields are private so safe code outside the perimeter cannot forge arbitrary trusted addresses (SX4).
export struct PageRun {
    p_start: u32
    p_count: u32
    p_offset: u64
    p_addr: u64
}

/// Returns the first 4 KiB page index of this run within its TrustedSpace.
export PageRun.StartPage(&self): u32 {
    return self.p_start
}

/// Returns the number of 4 KiB pages in this run.
export PageRun.Pages(&self): u32 {
    return self.p_count
}

/// Returns the byte offset of this run from its TrustedSpace base.
export PageRun.Offset(&self): u64 {
    return self.p_offset
}

/// Returns the virtual address of the start of this run.
export PageRun.Addr(&self): u64 {
    return self.p_addr
}

struct FreeRun {
    start_page: u32
    pages: u32
}

/// Linear per-cluster trusted-space reservation, best-fit coalescing 4 KiB page-run allocator,
/// and retired-table list.
/// The underlying VM reservation is owned by the root task's ReservationTable and released on Teardown.
export linear view struct TrustedSpace {
    ts_cid: u32
    ts_handle: vm.ReservationHandle
    ts_base: u64
    ts_size: u64
    ts_pages: u32
    bump_page: u32
    free_runs: List[FreeRun]
    retired_runs: List[PageRun]
}

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + cage.Layer() + vm.Layer()
}

/// Reserves a cluster's trusted space through the root task's ReservationTable.
export TrustedSpace.New(
    a: &Arena,
    table: mut vm.ReservationTable,
    cluster_id: u32,
    size: u64,
): vm.Error!TrustedSpace from a {
    if size == 0 || (size & (vm.GranuleAlign -% 1)) != 0 || (size >> 12) > 0xFFFF_FFFF {
        fail vm.Misaligned
    }
    h := try table.Reserve(cluster_id, size, false)
    return TrustedSpace(
        ts_cid: cluster_id,
        ts_handle: h,
        ts_base: h.base,
        ts_size: size,
        ts_pages: Trunc[u32](size >> 12),
        bump_page: 0,
        free_runs: List[FreeRun].New(a),
        retired_runs: List[PageRun].New(a),
    )
}

/// Returns the owning cluster identifier.
export TrustedSpace.ClusterId(&self): u32 {
    return self.ts_cid
}

/// Returns the root-task reservation handle for this trusted space.
export TrustedSpace.Handle(&self): vm.ReservationHandle {
    return self.ts_handle
}

/// Returns the base virtual address of this trusted-space reservation.
export TrustedSpace.Base(&self): u64 {
    return self.ts_base
}

/// Returns the reserved size in bytes of this trusted space.
export TrustedSpace.Size(&self): u64 {
    return self.ts_size
}

/// Returns the total number of 4 KiB pages in this trusted space.
export TrustedSpace.TotalPages(&self): u32 {
    return self.ts_pages
}

TrustedSpace.IsValidLiveRun(&self, run: PageRun): bool {
    if run.p_count == 0 || run.p_start >= self.bump_page {
        return false
    }
    run_start := u64(run.p_start)
    run_end := run_start +% u64(run.p_count)
    if run_end > u64(self.bump_page) {
        return false
    }
    expected_off := run_start *% PageSize
    if run.p_offset != expected_off || run.p_addr != (self.ts_base +% expected_off) {
        return false
    }
    for fr in self.free_runs.Items() {
        fr_start := u64(fr.start_page)
        fr_end := fr_start +% u64(fr.pages)
        if run_start < fr_end && fr_start < run_end {
            return false
        }
    }
    return true
}

TrustedSpace.OverlapsRetired(&self, run: PageRun): bool {
    run_start := u64(run.p_start)
    run_end := run_start +% u64(run.p_count)
    for rr in self.retired_runs.Items() {
        rr_start := u64(rr.p_start)
        rr_end := rr_start +% u64(rr.p_count)
        if run_start < rr_end && rr_start < run_end {
            return true
        }
    }
    return false
}

/// Allocates and commits a contiguous run of `pages` 4 KiB pages from trusted space (AL8, ML6).
/// Uses best-fit over coalesced free runs, falling back to bumping the watermark or extending a trailing free run.
export TrustedSpace.AllocPages(
    mut self,
    table: &vm.ReservationTable,
    pages: u32,
): vm.Error!PageRun {
    if pages == 0 {
        fail vm.RangeError
    }

    // Best-fit search over free_runs.
    var best_idx := -1
    var best_pages: u32 = 0
    items := self.free_runs.Items()
    for i in 0..items.Len() {
        r := items[i]
        if r.pages >= pages && (best_idx < 0 || r.pages < best_pages) {
            best_idx = i
            best_pages = r.pages
            if r.pages == pages {
                break
            }
        }
    }

    if best_idx >= 0 {
        chosen := self.free_runs.Items()[best_idx]
        off := u64(chosen.start_page) *% PageSize
        byte_len := u64(pages) *% PageSize
        try table.Commit(self.ts_handle, off, byte_len)
        if chosen.pages == pages {
            // Remove exact-fit entry while preserving sorted order.
            n := self.free_runs.Items().Len()
            var k := best_idx
            for k + 1 < n {
                self.free_runs.ItemsMut()[k] = self.free_runs.Items()[k + 1]
                k += 1
            }
            _ = self.free_runs.Pop()
        } else {
            self.free_runs.ItemsMut()[best_idx] = FreeRun(
                start_page: chosen.start_page +% pages,
                pages: chosen.pages -% pages,
            )
        }
        return PageRun(
            p_start: chosen.start_page,
            p_count: pages,
            p_offset: off,
            p_addr: self.ts_base +% off,
        )
    }

    // Bump allocation from the fresh tail.
    if u64(self.bump_page) +% u64(pages) <= u64(self.ts_pages) {
        start := self.bump_page
        off := u64(start) *% PageSize
        byte_len := u64(pages) *% PageSize
        try table.Commit(self.ts_handle, off, byte_len)
        self.bump_page = start +% pages
        return PageRun(
            p_start: start,
            p_count: pages,
            p_offset: off,
            p_addr: self.ts_base +% off,
        )
    }

    // Tail-coalesce fallback: combine a trailing free run touching bump_page with the remaining fresh tail.
    n := self.free_runs.Items().Len()
    if n > 0 {
        last := self.free_runs.Items()[n - 1]
        if u64(last.start_page) +% u64(last.pages) == u64(self.bump_page) {
            avail := u64(last.pages) +% (u64(self.ts_pages) -% u64(self.bump_page))
            if avail >= u64(pages) {
                off := u64(last.start_page) *% PageSize
                byte_len := u64(pages) *% PageSize
                try table.Commit(self.ts_handle, off, byte_len)
                _ = self.free_runs.Pop()
                self.bump_page = last.start_page +% pages
                return PageRun(
                    p_start: last.start_page,
                    p_count: pages,
                    p_offset: off,
                    p_addr: self.ts_base +% off,
                )
            }
        }
    }

    fail OutOfMemory
}

/// Decommits `run` and returns it to the sorted free-run list, coalescing with adjacent neighbors (AL8).
/// Rejects out-of-bounds, double-freed, overlapping, or retired runs with RangeError, and preserves
/// strong exception safety on arena OOM (no decommitted page run is ever lost). Private to this module: a stale copy of
/// a freed run passes IsValidLiveRun once its pages are handed out again.
TrustedSpace.FreePages(
    mut self,
    table: &vm.ReservationTable,
    run: PageRun,
): vm.Error!void {
    if !self.IsValidLiveRun(run) || self.OverlapsRetired(run) {
        fail vm.RangeError
    }

    n := self.free_runs.Items().Len()
    var pos := 0
    for pos < n && self.free_runs.Items()[pos].start_page < run.p_start {
        pos += 1
    }

    run_start := u64(run.p_start)
    run_end := run_start +% u64(run.p_count)
    merge_left := pos > 0 && (u64(self.free_runs.Items()[pos - 1].start_page) +% u64(self.free_runs.Items()[pos - 1].pages)) == run_start
    merge_right := pos < n && run_end == u64(self.free_runs.Items()[pos].start_page)

    off := run_start *% PageSize
    byte_len := u64(run.p_count) *% PageSize

    if !merge_left && !merge_right {
        // Reserve list capacity before decommitting so arena OOM cannot leak decommitted pages.
        try self.free_runs.Push(FreeRun(start_page: run.p_start, pages: run.p_count))
        table.Decommit(self.ts_handle, off, byte_len) else err {
            _ = self.free_runs.Pop()
            fail err
        }
        var j := n
        for j > pos {
            self.free_runs.ItemsMut()[j] = self.free_runs.Items()[j - 1]
            j -= 1
        }
        self.free_runs.ItemsMut()[pos] = FreeRun(start_page: run.p_start, pages: run.p_count)
        return
    }

    // Coalescing with left and/or right needs zero list allocations.
    try table.Decommit(self.ts_handle, off, byte_len)
    if merge_left && merge_right {
        left := self.free_runs.Items()[pos - 1]
        right := self.free_runs.Items()[pos]
        self.free_runs.ItemsMut()[pos - 1] = FreeRun(
            start_page: left.start_page,
            pages: left.pages +% run.p_count +% right.pages,
        )
        var k := pos
        for k + 1 < n {
            self.free_runs.ItemsMut()[k] = self.free_runs.Items()[k + 1]
            k += 1
        }
        _ = self.free_runs.Pop()
    } else if merge_left {
        left := self.free_runs.Items()[pos - 1]
        self.free_runs.ItemsMut()[pos - 1] = FreeRun(
            start_page: left.start_page,
            pages: left.pages +% run.p_count,
        )
    } else {
        right := self.free_runs.Items()[pos]
        self.free_runs.ItemsMut()[pos] = FreeRun(
            start_page: run.p_start,
            pages: run.p_count +% right.pages,
        )
    }
}

/// Records a replaced table/page run on the cluster's retired list; it remains committed and un-reused
/// until Teardown releases the cluster's trusted space. Private to this module, as FreePages.
TrustedSpace.RetireRun(mut self, run: PageRun): vm.Error!void {
    if !self.IsValidLiveRun(run) || self.OverlapsRetired(run) {
        fail vm.RangeError
    }
    try self.retired_runs.Push(run)
}

/// Returns the number of retired runs waiting for cluster teardown.
export TrustedSpace.RetiredCount(&self): int {
    return self.retired_runs.Items().Len()
}

/// Returns the number of coalesced free runs currently tracked by the page-run allocator.
export TrustedSpace.FreeRunCount(&self): int {
    return self.free_runs.Items().Len()
}

/// Tears down the cluster's trusted space: frees all retired runs, releases the VM reservation
/// from the root task's ReservationTable, and consumes this linear TrustedSpace.
/// Returns the number of retired runs freed at teardown.
export TrustedSpace.Teardown(self, table: mut vm.ReservationTable): int {
    TrustedSpace(ts_cid, ts_handle, ts_base, ts_size, ts_pages, bump_page, free_runs, retired_runs) := self
    _ = ts_cid
    _ = ts_base
    _ = ts_size
    _ = ts_pages
    _ = bump_page
    retired := retired_runs.Items().Len()
    var mut_retired := retired_runs
    for mut_retired.Items().Len() > 0 {
        _ = mut_retired.Pop()
    }
    var mut_free := free_runs
    for mut_free.Items().Len() > 0 {
        _ = mut_free.Pop()
    }
    _ = table.Release(ts_handle)
    return retired
}

/// Writes a u64 at aligned byte offset `byte_off` inside a live committed `PageRun` owned by this TrustedSpace;
/// returns false if `run` is invalid/freed or `byte_off` is misaligned/out of bounds (SX4).
export TrustedSpace.WriteU64(&self, run: PageRun, byte_off: u64, val: u64): bool {
    if !self.IsValidLiveRun(run) {
        return false
    }
    limit := u64(run.p_count) *% PageSize
    if (byte_off & 7) != 0 || limit < 8 || byte_off > (limit -% 8) {
        return false
    }
    addr := self.ts_base +% (u64(run.p_start) *% PageSize) +% byte_off
    RawWrite[u64](addr, val)
    return true
}

/// Reads a u64 at aligned byte offset `byte_off` inside a live or retired committed `PageRun` owned by this TrustedSpace;
/// returns 0 if `run` is invalid/freed or `byte_off` is misaligned/out of bounds (SX4).
export TrustedSpace.ReadU64(&self, run: PageRun, byte_off: u64): u64 {
    if !self.IsValidLiveRun(run) {
        return 0
    }
    limit := u64(run.p_count) *% PageSize
    if (byte_off & 7) != 0 || limit < 8 || byte_off > (limit -% 8) {
        return 0
    }
    addr := self.ts_base +% (u64(run.p_start) *% PageSize) +% byte_off
    return RawRead[u64](addr)
}
