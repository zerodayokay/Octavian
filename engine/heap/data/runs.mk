// Why: backing stores larger than 4 KiB need best-fit 4 KiB page runs in the data cage without storing allocator metadata in script-writable memory.
// What: `DataPageBytes`, `DataLowGuardPages`, and `RunAlloc` (`New`, `NewRange`, `FreeRunCount`, `BumpPage`, `Take`, `Give`).
// How: indexes free page runs in Mk memory by start page, end page, and `(pages, start)` in a B-tree for O(log n) best-fit allocation and immediate neighbor coalescing.

import std.coll

/// The data cage's page size in bytes (XM1; the commit granularity of oct_platform.vm).
export const DataPageBytes: u64 = 4096

/// Pages at the start of the data cage never handed out (64 KiB), so a store offset of 0 is never a store's.
export const DataLowGuardPages: u32 = 16

/// Address-space allocator over the data cage's usable pages.
export view struct RunAlloc {
    by_start: Map[u32, u32]
    by_end: Map[u32, u32]
    by_size: coll.BTree[u64, bool]
    bump: u32
    limit: u32
}

/// An allocator over pages [DataLowGuardPages, usable_bytes / 4 KiB) of a data cage.
export RunAlloc.New(a: &Arena, usable_bytes: u64): RunAlloc from a {
    pages := usable_bytes >> 12
    limit := if pages > 0xFFFF_FFFF { 0xFFFF_FFFF } else { Trunc[u32](pages) }
    return RunAlloc.NewRange(a, DataLowGuardPages, limit)
}

/// An allocator over disjoint data-cage page window [start_page, limit_page).
export RunAlloc.NewRange(a: &Arena, start_page: u32, limit_page: u32): RunAlloc from a {
    s := if start_page < DataLowGuardPages { DataLowGuardPages } else { start_page }
    l := if limit_page < s { s } else { limit_page }
    return RunAlloc(
        by_start: Map[u32, u32].New(a),
        by_end: Map[u32, u32].New(a),
        by_size: coll.BTree[u64, bool].New(a),
        bump: s,
        limit: l,
    )
}

SizeKey(start: u32, pages: u32): u64 {
    return (u64(pages) << 32) | u64(start)
}

/// The number of free runs below the bump page.
export RunAlloc.FreeRunCount(&self): int {
    return self.by_start.Len()
}

/// The first page never handed out.
export RunAlloc.BumpPage(&self): u32 {
    return self.bump
}

// Records free run [start, start + pages) in all three indexes; false, recording nothing, on arena exhaustion.
RunAlloc.AddFree(mut self, start: u32, pages: u32): bool {
    self.by_size.Set(SizeKey(start, pages), true) else {
        return false
    }
    self.by_start.Set(start, pages) else {
        _ = self.by_size.Remove(&SizeKey(start, pages))
        return false
    }
    self.by_end.Set(start +% pages, start) else {
        _ = self.by_start.Remove(&start)
        _ = self.by_size.Remove(&SizeKey(start, pages))
        return false
    }
    return true
}

// Forgets free run [start, start + pages) from all three indexes.
RunAlloc.DropFree(mut self, start: u32, pages: u32) {
    _ = self.by_size.Remove(&SizeKey(start, pages))
    _ = self.by_start.Remove(&start)
    _ = self.by_end.Remove(&(start +% pages))
}

/// Takes `pages` contiguous pages, the smallest free run that holds them first, else from the never-used tail;
/// returns the first page, or none when the data cage has no such run.
export RunAlloc.Take(mut self, pages: u32): ?u32 {
    if pages == 0 {
        return none
    }
    lo := SizeKey(0, pages)
    hi: u64 = 0xFFFF_FFFF_FFFF_FFFF
    var found: ?u64 = none
    var it := self.by_size.Range(&lo, &hi)
    if e := it.Next() {
        found = some(*e.key)
    }
    if key := found {
        start := Trunc[u32](key)
        have := Trunc[u32](key >> 32)
        self.DropFree(start, have)
        if have > pages && !self.AddFree(start +% pages, have -% pages) {
            // The remainder could not be recorded: give the whole run back rather than lose its pages.
            _ = self.AddFree(start, have)
            return none
        }
        return some(start)
    }
    if self.limit -% self.bump < pages || self.bump > self.limit {
        return none
    }
    start := self.bump
    self.bump = start +% pages
    return some(start)
}

/// Returns run [start, start + pages) to the allocator, coalesced with its free neighbours and with the never-used
/// tail. False when the run could not be recorded (arena exhaustion): its address space is then lost, never reused.
export RunAlloc.Give(mut self, start: u32, pages: u32): bool {
    var s := start
    var n := pages
    if left_start := self.by_end.Get(&s) {
        ls := *left_start
        left_pages := s -% ls
        self.DropFree(ls, left_pages)
        s = ls
        n = n +% left_pages
    }
    right := s +% n
    if right_pages := self.by_start.Get(&right) {
        rp := *right_pages
        self.DropFree(right, rp)
        n = n +% rp
    }
    if s +% n == self.bump {
        self.bump = s
        return true
    }
    return self.AddFree(s, n)
}
