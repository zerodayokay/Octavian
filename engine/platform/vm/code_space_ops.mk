// Why: Isolates `std.vm.CodeRegion` / `std.vm.CodeSlice` operations and exposes lock-free exclusive chunk write leases (`CodeChunkSlice`) for parallel JIT workers.
// What: `CodeChunkSlice` (`Chunk`, `Entry`, `FreshPages`, `FreshFloor`, `Write`, `WriteFreshCode`, `Commit`, `Decommit`, `Finish`) and internal `CodeRegionCount` / `CodeSpace` primitive helpers.
// How: Splits a `std.vm.CodeSlice` for one chunk while incrementing `active_slices` to block empty-region release until `Finish()` folds sealed page masks and fault state back under the code-space lock.

import std.atomic
import std.raw
import stdvm = std.vm

/// Exclusive lock-free write lease on one 64 KiB chunk, backed by `std.vm.CodeSlice`.
/// Automatically `Send`: may be passed to a background JIT compile worker task while other workers emit into disjoint
/// chunks in parallel with zero contention on the global code-space spinlock. Linear: must be ended with `Finish`.
export linear view struct CodeChunkSlice {
    space: &CodeSpace
    chunk: Chunk
    slice: stdvm.CodeSlice
    sealed_mask: u16
    fresh_floor: int
    fresh_pages: bool
    has_unwind: bool
    write_fault: ?i64
}

/// Returns the chunk owned by this slice lease.
export CodeChunkSlice.Chunk(&self): Chunk {
    return self.chunk
}

/// Returns the executable address at `offset` within this chunk (clamped to chunk base on out-of-range offset).
export CodeChunkSlice.Entry(&self, offset: int): u64 {
    if offset < 0 || offset >= CodeChunkBytes {
        return self.chunk.Base()
    }
    return self.chunk.Base() +% Trunc[u64](offset)
}

/// Whether the owning space enforces append-only page-sealed writes.
export CodeChunkSlice.FreshPages(&self): bool {
    return self.fresh_pages
}

/// Earliest writable byte offset in this chunk under fresh-page mode.
export CodeChunkSlice.FreshFloor(&self): int {
    return self.fresh_floor
}

/// Writes `code` to `[offset, offset + code.Len())` of this leased chunk via `CodeSlice.EditRange` + `Flush` + `Done`,
/// holding no global code-space lock.
export CodeChunkSlice.Write(mut self, offset: int, code: []u8): CodeSpaceError!void {
    n := code.Len()
    if n == 0 || offset < 0 || offset > CodeChunkBytes - n {
        fail RangeError
    }
    if fault_code := self.write_fault {
        fail Os(code: fault_code)
    }
    if offset < self.fresh_floor {
        fail RangeError
    }
    span := WriteSpan(offset, n)
    try CodeSliceOp(mut self.slice, SliceOpKind.Write, span.off, span.len, span.rel, code, mut self.write_fault)
    if self.fresh_pages {
        self.sealed_mask |= PageMask(span.off, span.len)
        self.fresh_floor = (64 - raw.Clz64(u64(self.sealed_mask))) * CodePageBytes()
    }
}

/// Writes and seals one fresh object and its padding inside this leased chunk without holding the global code-space lock.
export CodeChunkSlice.WriteFreshCode(mut self, offset: int, code: []u8, lead: int, len: int): CodeSpaceError!FreshCodeWrite {
    if !self.fresh_pages || self.chunk.index == 0 || lead < 0 || len <= 0 || lead > code.Len() - len {
        fail RangeError
    }
    try self.Write(offset, code)
    start := self.chunk.Base() +% Cast[u64](offset + lead)
    return FreshCodeWrite(chunk: self.chunk, start: start, end: start +% Cast[u64](len))
}

/// Commits whole-page sub-range `[offset, offset + len)` inside this leased chunk without holding the global lock.
export CodeChunkSlice.Commit(mut self, offset: int, len: int): CodeSpaceError!void {
    if fault_code := self.write_fault {
        fail Os(code: fault_code)
    }
    page := CodePageBytes()
    if len <= 0 || offset < 0 || offset > CodeChunkBytes - len || (offset & (page - 1)) != 0 || (len & (page - 1)) != 0 {
        fail Misaligned
    }
    empty: [0]u8 = []
    try CodeSliceOp(mut self.slice, SliceOpKind.Commit, offset, len, 0, &empty, mut self.write_fault)
}

/// Decommits whole-page sub-range `[offset, offset + len)` inside this leased chunk without holding the global lock.
/// Refuses fresh-page spaces and region chunk 0 with `RangeError`, unwind-bearing chunks with `Os(170)`, and any
/// slice with a latched `write_fault`.
export CodeChunkSlice.Decommit(mut self, offset: int, len: int): CodeSpaceError!void {
    if fault_code := self.write_fault {
        fail Os(code: fault_code)
    }
    if self.fresh_pages || self.chunk.index == 0 {
        fail RangeError
    }
    if self.has_unwind {
        fail Os(code: BusyOsCode)
    }
    page := CodePageBytes()
    if len <= 0 || offset < 0 || offset > CodeChunkBytes - len || (offset & (page - 1)) != 0 || (len & (page - 1)) != 0 {
        fail Misaligned
    }
    empty: [0]u8 = []
    try CodeSliceOp(mut self.slice, SliceOpKind.Decommit, offset, len, 0, &empty, mut self.write_fault)
}

/// Ends the chunk lease: calls `CodeSlice.Done()` to release page claims in `std.vm`, then folds any newly sealed
/// pages and fault state back into the owning `CodeSpace` under its spinlock.
export CodeChunkSlice.Finish(self) {
    CodeChunkSlice(space, chunk, slice, sealed_mask, fresh_floor: _, fresh_pages, has_unwind: _, write_fault) := self
    EndCodeSlice(slice)
    var g := space.pool.Lock()
    defer g.Unlock()
    pool := g.Mut()
    if fault_code := write_fault {
        if pool.write_fault.IsNone() {
            pool.write_fault = some(fault_code)
        }
    }
    ri := Cast[int](chunk.region)
    ci := Cast[int](chunk.index)
    slots := pool.SlotsMut()
    if ri >= 0 && ri < slots.Len() && ci >= 0 && ci < ChunksPerRegion {
        slot := mut slots[ri]
        if fresh_pages {
            slot.sealed_pages[ci] = sealed_mask
        }
        slot.leased[ci >> 6] &= ~(u64(1) << Cast[u64](ci & 63))
        if slot.active_slices > 0 {
            slot.active_slices = slot.active_slices -% 1
        }
    }
}

MakeRegion(exec: mut u64, fresh_pages: bool): Error!stdvm.CodeRegion {
    unsafe "invariant: CodeRegionBytes holds >= 2 whole pages/chunks and failed commits release r before returning; established by: CodeSpace constants and err cleanup below" {
        page := stdvm.PageSize()
        if page != CodePageBytes() || (fresh_pages && (page <= 0 || CodeChunkBytes % page != 0 || CodeChunkBytes / page > 16)) {
            fail Misaligned
        }
        var r := stdvm.CodeRegion.Reserve(CodeRegionBytes) else err {
            fail MapStdVmError(err)
        }
        r.Commit(0, 2 * CodeChunkBytes) else err {
            r.Release()
            fail MapStdVmError(err)
        }
        *exec = u64(r.Entry(0))
        // release; pairs with the acquire in CodeRegionCount (strict 1:1 with EndRegion's FetchSub)
        _ = CodeRegionsLive.FetchAdd(1, atomic.Release)
        return r
    }
}

enum RegionOpKind {
    CommitChunk
    DecommitChunk
    Write
    RegisterUnwind
    UnregisterUnwind
    SliceWrite
    SliceCommit
    SliceDecommit
    ReleaseOnly
}

// Unified audited primitive for all `std.vm.CodeRegion` / `std.vm.CodeSlice` mutations and releases.
// Non-throwing `?CodeSpaceError` return allows consuming linear `old_region`/`done_slice` without E0411.
CodeVmOp(
    r_ptr: *stdvm.CodeRegion,
    s_ptr: *stdvm.CodeSlice,
    old_region: ?stdvm.CodeRegion,
    done_slice: ?stdvm.CodeSlice,
    kind: RegionOpKind,
    off: int,
    len: int,
    rel: int,
    code: []u8,
    fault: mut ?i64,
): ?CodeSpaceError {
    unsafe "invariant: on ReleaseOnly, old_region has no live executable address or CodeSlice (active_slices == 0) and done_slice is an exclusively owned CodeSlice; on Region ops, r_ptr points to a live CodeRegion owned under space.pool lock with bounds/alignment validated by CodeSpaceGuard and Commit/Decommit/Write claim a temporary disjoint CodeSlice via Split; on Slice ops, s_ptr points to a live exclusively owned CodeSlice with bounds validated by CodeChunkSlice; established by: CodeSpaceGuard, CodeChunkSlice linearity, and active_slices == 0" {
        if sl := done_slice {
            sl.Done()
        }
        if old := old_region {
            old.Release()
        }
        match kind {
            .ReleaseOnly {
                return none
            }
            .CommitChunk {
                var s := (*r_ptr).Split(off, len) else err {
                    return some(AsCodeSpaceError(MapStdVmError(err)))
                }
                s.Commit(0, len) else err {
                    s.Done()
                    return some(AsCodeSpaceError(MapStdVmError(err)))
                }
                s.Done()
            }
            .DecommitChunk {
                var s := (*r_ptr).Split(off, len) else err {
                    return some(AsCodeSpaceError(MapStdVmError(err)))
                }
                s.Decommit(0, len) else err {
                    s.Done()
                    return some(AsCodeSpaceError(MapStdVmError(err)))
                }
                s.Done()
            }
            .Write {
                var s := (*r_ptr).Split(off, len) else err {
                    return some(WriteOpenError(fault, err))
                }
                var w := s.EditRange(0, len) else err {
                    s.Done()
                    return some(WriteOpenError(fault, err))
                }
                (mut w.Bytes()[rel..rel + code.Len()]).CopyFrom(code)
                w.Flush(rel, code.Len())
                w.Done()
                s.Done()
            }
            .RegisterUnwind {
                (*r_ptr).RegisterUnwind(off, len) else err {
                    return some(AsCodeSpaceError(MapStdVmError(err)))
                }
            }
            .UnregisterUnwind {
                (*r_ptr).UnregisterUnwind()
            }
            .SliceWrite {
                var w := (*s_ptr).EditRange(off, len) else err {
                    return some(WriteOpenError(fault, err))
                }
                (mut w.Bytes()[rel..rel + code.Len()]).CopyFrom(code)
                w.Flush(rel, code.Len())
                w.Done()
            }
            .SliceCommit {
                (*s_ptr).Commit(off, len) else err {
                    return some(AsCodeSpaceError(MapStdVmError(err)))
                }
            }
            .SliceDecommit {
                (*s_ptr).Decommit(off, len) else err {
                    return some(AsCodeSpaceError(MapStdVmError(err)))
                }
            }
        }
        return none
    }
}

// Releases the region `slot` holds, if any, and counts it out of the live regions. Returns true iff a region ended.
EndRegion(slot: ?stdvm.CodeRegion): bool {
    had := !slot.IsNone()
    empty: [0]u8 = []
    var ignored: ?i64 = none
    _ = CodeVmOp(raw.Null[stdvm.CodeRegion](), raw.Null[stdvm.CodeSlice](), slot, none, RegionOpKind.ReleaseOnly, 0, 0, 0, &empty, mut ignored)
    if had {
        // release; pairs with the acquire in CodeRegionCount
        _ = CodeRegionsLive.FetchSub(1, atomic.Release)
    }
    return had
}

// Ends an exclusively owned `std.vm.CodeSlice` via `CodeSlice.Done()`.
EndCodeSlice(sl: stdvm.CodeSlice) {
    empty: [0]u8 = []
    var ignored: ?i64 = none
    _ = CodeVmOp(raw.Null[stdvm.CodeRegion](), raw.Null[stdvm.CodeSlice](), none, some(sl), RegionOpKind.ReleaseOnly, 0, 0, 0, &empty, mut ignored)
}

CodeRegionMutOp(
    r: mut stdvm.CodeRegion,
    kind: RegionOpKind,
    off: int,
    len: int,
    rel: int,
    code: []u8,
    fault: mut ?i64,
): CodeSpaceError!void {
    if err := CodeVmOp(raw.OfMut(r), raw.Null[stdvm.CodeSlice](), none, none, kind, off, len, rel, code, fault) {
        fail err
    }
}

// Claims `[off, off + len)` of `r` as a `std.vm.CodeSlice` whose borrow is tied to `space: &CodeSpace` rather than
// the temporary `SpinGuard[CodePool]`. `std.vm.CodeSlice` copies `c`/`bits`/`claims` by value (never dereferencing `r`
// after `Split`), and `space`'s `active_slices` counter plus `from space` loan prevent `CodeRegion.Release` until
// `CodeChunkSlice.Finish` has called `CodeSlice.Done()`.
SplitRegionSlice(space: &CodeSpace, r: &stdvm.CodeRegion, off: int, len: int): Error!stdvm.CodeSlice from space {
    unsafe "invariant: r is a live stdvm.CodeRegion owned by space.pool; caller sets slot.leased and increments slot.active_slices under space.pool lock before returning so CodeRegion.Release cannot run before CodeChunkSlice.Finish calls CodeSlice.Done(); CodeSlice stores view/bitmap addresses by value and does not reference r after Split; established by: CodeSpace.SplitChunk, FreeChunk, ReleaseEmptyRegion, CodeSpace.Release, and std/vm/codeslice.mk:56-66" {
        rp := raw.Of(r)
        return (*rp).Split(off, len) else err {
            fail MapStdVmError(err)
        }
    }
}

enum SliceOpKind {
    Write
    Commit
    Decommit
}

CodeSliceOp(
    s: mut stdvm.CodeSlice,
    kind: SliceOpKind,
    off: int,
    len: int,
    rel: int,
    code: []u8,
    fault: mut ?i64,
): CodeSpaceError!void {
    op := match kind {
        .Write { RegionOpKind.SliceWrite }
        .Commit { RegionOpKind.SliceCommit }
        .Decommit { RegionOpKind.SliceDecommit }
    }
    if err := CodeVmOp(raw.Null[stdvm.CodeRegion](), raw.OfMut(s), none, none, op, off, len, rel, code, fault) {
        fail err
    }
}

// `vm.Error` widened to `CodeSpaceError`.
AsCodeSpaceError(e: Error): CodeSpaceError {
    return match e {
        OutOfMemory { OutOfMemory }
        Misaligned { Misaligned }
        Unsupported { Unsupported }
        Os(code) { Os(code: code) }
        RangeError { RangeError }
    }
}
