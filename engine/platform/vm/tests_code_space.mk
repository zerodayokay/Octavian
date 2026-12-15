// Why: Verifies `CodeSpace`, `CodeSpaceGuard`, and `CodeChunkSlice` allocation, W^X dual-view page sealing, dynamic region growth, unwind tracking, and error latches.
// What: `CodeSpaceGuard.CodeViewsSealed` / `TestRefuseWriteOpen` test helpers and 23 `test` blocks covering caps, fresh-page receipts, concurrent slice leases, unwind registration, and OOM rollback.
// How: Combines `CodeSpace` APIs with target `VmQuery` checks to confirm executable views remain RX and writable aliases remain RW at every step.

import native
import std.atomic
import std.mem
import std.raw
import std.runtime
import stdvm = std.vm

// Read the writable base with a zero-length window, which changes no page protection.
// The address stays in this module's tests and query helpers.
WritableRegionBase(r: mut stdvm.CodeRegion): u64 {
    unsafe "invariant: a zero-length window at offset 0 touches no page; established by: EditRange's len == 0 case" {
        var w := r.EditRange(0, 0) else {
            return 0
        }
        addr := u64(raw.Addr(raw.DataMut(w.Bytes())))
        w.Done()
        return addr
    }
}

/// Checks each page covering a non-empty range of a handed-out chunk of this code space. Both views must be
/// committed, with exactly RX on the executable view (never writable) and exactly RW on the writable alias (never
/// executable): Mk 0.9's dual mapping keeps the two views apart instead of toggling protections per window.
/// False on a protection mismatch or failed page query, `RangeError` on an invalid chunk or range, and `Unsupported`
/// without a native query.
/// For tests and checking bins only. Holds the code-space lock and changes no protection.
export CodeSpaceGuard.CodeViewsSealed(mut self, c: Chunk, offset: int, len: int): CodeSpaceError!bool {
    if len <= 0 || offset < 0 || offset > CodeChunkBytes - len {
        fail RangeError
    }
    pool := self.g.Mut()
    ri := Cast[int](c.region)
    ci := Cast[int](c.index)
    if !pool.OwnsChunk(c) {
        fail RangeError
    }
    if !QuerySupported() {
        fail Unsupported
    }
    slot := mut pool.SlotsMut()[ri]
    exec := slot.exec_base
    if r := mut slot.region {
        writable := WritableRegionBase(r)
        if writable == 0 {
            return false
        }
        span := WriteSpan(ci * CodeChunkBytes + offset, len)
        page_u64 := Trunc[u64](CodePageBytes())
        var at := Trunc[u64](span.off)
        end := at + Trunc[u64](span.len)
        for at < end {
            if !native.VmCodePageMatches(exec +% at, true) || !native.VmCodePageMatches(writable +% at, false) {
                return false
            }
            at += page_u64
        }
        return true
    }
    fail RangeError
}

// The writable view's address of region offset `at`, used only by the ranged-window tests for an immediate query.
WritableAddr(cs: &CodeSpace, c: Chunk, at: int): u64 {
    var g := cs.Lock()
    defer g.Unlock()
    pool := g.g.Mut()
    ri := Cast[int](c.region)
    slots := pool.SlotsMut()
    if ri < slots.Len() {
        if r := mut slots[ri].region {
            base := WritableRegionBase(r)
            if base != 0 {
                return base +% Trunc[u64](at)
            }
        }
    }
    return 0
}

// Opens a ranged window over [off, off + len) and reports whether, inside it, the executable view of the edited page
// xa, of another page of the same chunk xa0 and of another chunk's page xb all stay exactly RX, and the edited page's
// writable alias wa is exactly RW: an open window never makes an executable page writable, nor a writable page
// executable.
WindowKeepsViewsApart(r: mut stdvm.CodeRegion, off: int, len: int, xa: u64, xa0: u64, xb: u64, wa: u64): bool {
    unsafe "invariant: [off, off + len) is whole pages of a handed-out chunk, so committed; established by: WriteSpan and NewChunk" {
        var w := r.EditRange(off, len) else {
            return false
        }
        apart := native.VmCodePageMatches(xa, true) && native.VmCodePageMatches(xa0, true) &&
            native.VmCodePageMatches(xb, true) && native.VmCodePageMatches(wa, false)
        w.Done()
        return apart
    }
}

ChunkOffset(c: Chunk): int {
    return Cast[int](c.index) * CodeChunkBytes
}

// True when CodeSpace.New(max) fails; a space it makes is released.
Refused(max: int): bool {
    cs := CodeSpace.New(max) else {
        return true
    }
    cs.Release()
    return false
}

IsFull(e: CodeSpaceError): bool {
    return match e {
        CodeSpaceFull { true }
        _ { false }
    }
}

HasOsCode(e: CodeSpaceError, want: i64): bool {
    return match e {
        Os(code) { code == want }
        _ { false }
    }
}

// Drive the same window-open failure handling used by WriteRegion, without changing live pages' protections. Under
// Mk 0.9 the window's close (`CodeWriter.Done`) and flush are infallible, so an OS refusal to open is the one failure
// that leaves protection unverified.
export CodeSpaceGuard.TestRefuseWriteOpen(mut self, code: i64): CodeSpaceError {
    fault := mut self.g.Mut().write_fault
    return WriteOpenError(fault, stdvm.Os(code: code))
}

test "code space: a range refusal on open leaves protection verified and allows a later write" {
    cs := CodeSpace.New(1) else {
        Assert(false)
        return
    }
    defer cs.Release()
    var g := cs.Lock()
    defer g.Unlock()
    fault := mut g.g.Mut().write_fault
    bad_range := WriteOpenError(fault, stdvm.Misaligned)
    Assert(match bad_range {
        Misaligned { true }
        _ { false }
    })
    Assert((*fault).IsNone())
    got := g.NewChunk() else {
        Assert(false)
        return
    }
    one := [u8(0xC3)]
    g.Write(got.chunk, 0, &one) else { Assert(false) }
}

// Exercise the fatal open status without asking the OS to break page protection.
CheckWriteLatch(cs: &CodeSpace): bool {
    before := [CodeRange(start: 0x1000, end: 0x1010, code_index: 1, cluster_id: 1)]
    after := [CodeRange(start: 0x2000, end: 0x2010, code_index: 2, cluster_id: 1)]
    old := CodeMapSnapshot.Of(&before) else {
        return false
    }
    pending := CodeMapSnapshot.Of(&after) else {
        return false
    }
    var g := cs.Lock()
    got := g.NewChunk() else {
        g.Unlock()
        return false
    }
    _ = g.Publish(&old) else {
        g.Unlock()
        return false
    }
    head := CodeMap.Head()
    fault := mut g.g.Mut().write_fault
    failure := WriteOpenError(fault, stdvm.Os(code: 31))
    g.Unlock()

    var later := cs.Lock()
    defer later.Unlock()
    var refused := 0
    _ = later.NewChunk() else err { if HasOsCode(err, 31) { refused += 1 } }
    one := [u8(0xC3)]
    later.Write(got.chunk, 0, &one) else err { if HasOsCode(err, 31) { refused += 1 } }
    _ = later.Publish(&pending) else err { if HasOsCode(err, 31) { refused += 1 } }
    return HasOsCode(failure, 31) && refused == 3 && CodeRegionCount() == 1 && CodeMap.Head() == head &&
        SameRange(CodeMapLookup(0x1000), before[0]) && CodeMapLookup(0x2000).IsNone()
}

test "code space: an unverified open latches across guards until teardown" {
    cs := CodeSpace.New(1) else {
        Assert(false)
        return
    }
    latched := CheckWriteLatch(&cs)
    cs.Release()
    Assert(latched && CodeRegionCount() == 0 && CodeMap.Head() == 0)
}

test "code space: fresh pages refuse failed writes and preserve published paired views" {
    cs := CodeSpace.NewFresh(1).Must()
    defer cs.Release()
    var g := cs.Lock()
    defer g.Unlock()
    c := g.NewChunk().Must().chunk
    bytes: [2]u8 = [0x90, 0xCC]
    page := CodePageBytes()
    page_u64 := Trunc[u64](page)
    // The old code's range straddles the first two pages. Only a successful close establishes custody.
    g.Write(c, page - 1, &bytes).Must()
    addr := c.Base() + page_u64 - 1
    prior := CodeRange(start: addr, end: addr + 2, code_index: 1, cluster_id: 1)
    old := [prior]
    _ = g.Publish(&CodeMapSnapshot.Of(&old).Must()).Must()
    Assert(g.FreshFloor(c) == 2 * page)
    var refused := false
    g.Write(c, page, &bytes) else { refused = true }
    Assert(refused)
    Assert(SameRange(CodeMapLookup(addr + 1), prior))

    // A range no successful write has sealed (a failed write issues no receipt) is never published.
    later := c.Base() + 2 * page_u64
    pending := CodeRange(start: later, end: later + 2, code_index: 2, cluster_id: 1)
    next := [prior, pending]
    snap := CodeMapSnapshot.Of(&next).Must()
    refused = false
    _ = g.Publish(&snap) else { refused = true }
    Assert(refused && g.FreshFloor(c) == 2 * page)

    // A write of that range seals it. A later fatal open failure on another page blocks even this sealed batch.
    g.Write(c, 2 * page, &bytes).Must()
    Assert(g.FreshFloor(c) == 3 * page)
    h := CodeMap.Head()
    prepared := g.PrepareMap(&snap).Must()
    Assert(CodeMap.Head() == h && SameRange(CodeMapLookup(addr), prior) && CodeMapLookup(later).IsNone())
    prepared.Cancel()
    failure := g.TestRefuseWriteOpen(31)
    Assert(HasOsCode(failure, 31))
    refused = false
    g.Write(c, 3 * page, &bytes) else err { refused = HasOsCode(err, 31) }
    Assert(refused && g.FreshFloor(c) == 3 * page)
    refused = false
    _ = g.Publish(&snap) else err { refused = HasOsCode(err, 31) }
    Assert(refused && SameRange(CodeMapLookup(addr), prior) && CodeMapLookup(later).IsNone())
    if QuerySupported() {
        Assert(g.CodeViewsSealed(c, page - 1, 2).Must())
    }
}

test "code space: fresh pages map only written pages in an exact owned chunk" {
    cs := CodeSpace.NewFresh(1).Must()
    defer cs.Release()
    var g := cs.Lock()
    defer g.Unlock()
    a := g.NewChunk().Must().chunk
    b := g.NewChunk().Must().chunk
    header := a.RegionChunk()
    bytes: [1]u8 = [0xCC]
    page := CodePageBytes()
    page_u64 := Trunc[u64](page)
    g.Write(header, 0, &bytes).Must()
    g.Write(a, page, &bytes).Must()
    g.Write(a, CodeChunkBytes - 1, &bytes).Must()
    g.Write(b, 0, &bytes).Must()
    Assert(g.FreshFloor(a) == CodeChunkBytes && g.FreshFloor(b) == page)

    last := b.Base() - 1
    prior := CodeRange(start: last, end: last + 1, code_index: 1, cluster_id: 1)
    first := CodeRange(start: b.Base(), end: b.Base() + 1, code_index: 2, cluster_id: 1)
    valid := [prior, first]
    _ = g.Publish(&CodeMapSnapshot.Of(&valid).Must()).Must()
    outside := [
        (start: header.Base(), end: header.Base() + 1),
        (start: a.Base(), end: a.Base() + 1),
        (start: a.Base() + page_u64, end: last + 1),
        (start: last, end: last + 2),
        (start: b.Base() + Trunc[u64](CodeChunkBytes), end: b.Base() + Trunc[u64](CodeChunkBytes) + 1),
    ]
    for span in outside {
        bad := [CodeRange(start: span.start, end: span.end, code_index: 3, cluster_id: 1)]
        var refused := false
        _ = g.Publish(&CodeMapSnapshot.Of(&bad).Must()) else err {
            refused = match err {
                RangeError { true }
                _ { false }
            }
        }
        Assert(refused && SameRange(CodeMapLookup(last), prior))
    }

    forged := Chunk(space: b.space, region: b.region, index: b.index, exec: a.Base())
    Assert(!g.OwnsChunk(forged) && g.FreshFloor(forged) == CodeChunkBytes)
    var refused := false
    g.Write(forged, page, &bytes) else { refused = true }
    Assert(refused && g.FreshFloor(b) == page)
    refused = false
    _ = g.CodeViewsSealed(forged, 0, 1) else err {
        refused = match err {
            RangeError { true }
            _ { false }
        }
        false
    }
    Assert(refused)
}

test "code space: fresh write receipt excludes padding, metadata and other generations" {
    bytes: [3]u8 = [0xCC, 0xCC, 0xCC]
    cs := CodeSpace.NewFresh(1).Must()
    var g := cs.Lock()
    c := g.NewChunk().Must().chunk
    var refused := 0
    _ = g.WriteFreshCode(c.RegionChunk(), 0, &bytes, 1, 1) else { refused += 1 }
    _ = g.WriteFreshCode(c, 0, &bytes, -1, 1) else { refused += 1 }
    _ = g.WriteFreshCode(c, 0, &bytes, 2, 2) else { refused += 1 }
    Assert(refused == 3 && g.FreshFloor(c) == 0)

    receipt := g.WriteFreshCode(c, 7, &bytes, 1, 1).Must()
    extent := receipt.Extent()
    Assert(g.OwnsFreshWrite(&receipt) && extent.chunk.Base() == c.Base())
    Assert(extent.start == c.Base() + 8 && extent.end == extent.start + 1)
    Assert(receipt.MatchesExtent(c, extent.start, extent.end))
    Assert(!receipt.MatchesExtent(c, extent.start, extent.end + 1))
    _ = g.WriteFreshCode(c, 7, &bytes, 0, 3) else { refused += 1 }
    Assert(refused == 4)
    g.Unlock()
    cs.Release()

    next := CodeSpace.NewFresh(1).Must()
    defer next.Release()
    var other := next.Lock()
    defer other.Unlock()
    next_chunk := other.NewChunk().Must().chunk
    _ = other.WriteFreshCode(next_chunk, 7, &bytes, 1, 1).Must()
    Assert(!other.OwnsFreshWrite(&receipt))
    // Address reuse does not restore the earlier generation.
    var reused := next_chunk
    reused.exec = extent.chunk.exec
    Assert(!receipt.MatchesExtent(reused, extent.start, extent.end))
}

test "code space: no region exists before the first chunk request, and the first request makes one (L-244)" {
    cs := CodeSpace.New(MaxCodeRegions) else {
        Assert(false)
        return
    }
    Assert(CodeRegionCount() == 0)
    var g := cs.Lock()
    a := g.NewChunk() else {
        g.Unlock()
        cs.Release()
        Assert(false)
        return
    }
    b := g.NewChunk() else {
        g.Unlock()
        cs.Release()
        Assert(false)
        return
    }
    g.Unlock()
    // The first chunk makes the region and is its chunk 1; chunk 0 is the region's own.
    Assert(a.new_region && a.chunk.index == 1 && !b.new_region && b.chunk.index == 2)
    Assert(b.chunk.Base() == a.chunk.Base() + Trunc[u64](CodeChunkBytes))
    rc := a.chunk.RegionChunk()
    Assert(rc.index == 0 && rc.Base() + Trunc[u64](CodeChunkBytes) == a.chunk.Base())
    Assert(CodeRegionCount() == 1)
    cs.Release()
    Assert(CodeRegionCount() == 0)
}

test "code space: the cap is checked, and one code space lives per process" {
    Assert(Refused(0) && Refused(MaxDynamicCodeRegions + 1))
    {
        cs := CodeSpace.New(1) else {
            Assert(false)
            return
        }
        defer cs.Release()
        Assert(Refused(1))
    }
    again := CodeSpace.New(1) else {
        Assert(false)
        return
    }
    again.Release()
}

// Hands out every free chunk of the current region (all but its chunk 0) and says whether all of them came.
DrainRegion(g: mut CodeSpaceGuard): bool {
    for _ in 0..ChunksPerRegion - 2 {
        _ = g.NewChunk() else {
            return false
        }
    }
    return true
}

test "code space: L-167's region cap is enforced, regions past the first work, and exhaustion is CodeSpaceFull" {
    cs := CodeSpace.New(2) else {
        Assert(false)
        return
    }
    var g := cs.Lock()
    // Region 0: its first chunk, then the other 1022.
    first := g.NewChunk() else {
        g.Unlock()
        cs.Release()
        Assert(false)
        return
    }
    Assert(first.new_region && DrainRegion(mut g))
    // Region 1 comes with the next request, at another base.
    second := g.NewChunk() else {
        g.Unlock()
        cs.Release()
        Assert(false)
        return
    }
    Assert(second.new_region && second.chunk.region == 1 && second.chunk.index == 1)
    Assert(second.chunk.RegionChunk().Base() != first.chunk.RegionChunk().Base())
    Assert(CodeRegionCount() == 2)
    // A write into region 1 lands there.
    code := [u8(0x90), 0xC3]
    var wrote := true
    g.Write(second.chunk, 64, &code) else { wrote = false }
    Assert(wrote)
    var b: u8 = 0
    unsafe "invariant: the chunk is committed and readable through the executable view; established by: NewChunk" {
        b = raw.Read[u8](raw.FromAddr[u8](Trunc[uint](second.chunk.Base() + 65)))
    }
    Assert(b == 0xC3)
    // Region 1 drained, the cap of 2 refuses a third region.
    Assert(DrainRegion(mut g))
    var full := false
    _ = g.NewChunk() else err {
        full = IsFull(err)
    }
    g.Unlock()
    Assert(full && CodeRegionCount() == 2)
    cs.Release()
    Assert(CodeRegionCount() == 0)
}

test "code space: after a cross-page write both views are sealed (CT8.3, P-SEAL)" {
    cs := CodeSpace.New(MaxCodeRegions) else {
        Assert(false)
        return
    }
    var g := cs.Lock()
    got := g.NewChunk() else {
        g.Unlock()
        cs.Release()
        Assert(false)
        return
    }
    c := got.chunk
    // mov eax, 42; ret, written across a page boundary of the chunk.
    code := [u8(0xB8), 0x2A, 0x00, 0x00, 0x00, 0xC3]
    at := CodePageBytes() - 3
    var ok := true
    g.Write(c, at, &code) else {
        ok = false
    }
    if ok && QuerySupported() {
        Assert(g.CodeViewsSealed(c, at, code.Len()) else { false })
    }
    g.Unlock()
    Assert(ok)
    // The executable view holds the bytes.
    for i in 0..6 {
        var b: u8 = 0
        unsafe "invariant: c's pages are committed and readable through the executable view; established by: NewChunk's commit" {
            b = raw.Read[u8](raw.FromAddr[u8](Trunc[uint](c.Base() + Trunc[u64](at + i))))
        }
        Assert(b == code[i])
    }
    cs.Release()
}

test "code space: a write window never makes an executable page writable, nor a writable page executable" {
    if !QuerySupported() {
        return
    }
    cs := CodeSpace.New(MaxCodeRegions) else {
        Assert(false)
        return
    }
    var g := cs.Lock()
    a := g.NewChunk() else {
        g.Unlock()
        cs.Release()
        Assert(false)
        return
    }
    b := g.NewChunk() else {
        g.Unlock()
        cs.Release()
        Assert(false)
        return
    }
    g.Unlock()
    // A write of A's last byte spans A's last page only.
    page := CodePageBytes()
    span := WriteSpan(ChunkOffset(a.chunk) + CodeChunkBytes - 1, 1)
    Assert(span.off == ChunkOffset(a.chunk) + CodeChunkBytes - page && span.len == page)
    wa := WritableAddr(&cs, a.chunk, span.off)
    var g2 := cs.Lock()
    pool := g2.g.Mut()
    slot := mut pool.SlotsMut()[0]
    exec := slot.exec_base
    xa := exec +% Trunc[u64](span.off)
    xa0 := exec +% Trunc[u64](ChunkOffset(a.chunk))
    xb := exec +% Trunc[u64](ChunkOffset(b.chunk))
    var inside := false
    if r := mut slot.region {
        inside = WindowKeepsViewsApart(mut *r, span.off, span.len, xa, xa0, xb, wa)
    }
    g2.Unlock()
    // After the window closes the views are still apart: RX on the executable view, RW on the writable alias.
    Assert(inside && wa != 0 && native.VmCodePageMatches(xa, true) && native.VmCodePageMatches(wa, false))
    cs.Release()
}

test "code space: Write refuses an empty or out-of-chunk range, a chunk not handed out and another space's chunk" {
    cs := CodeSpace.New(MaxCodeRegions) else {
        Assert(false)
        return
    }
    var g := cs.Lock()
    got := g.NewChunk() else {
        g.Unlock()
        cs.Release()
        Assert(false)
        return
    }
    c := got.chunk
    one := [u8(0xC3)]
    var none_bytes: [0]u8 = []
    var refused := 0
    g.Write(c, 0, &none_bytes) else { refused += 1 }
    g.Write(c, -1, &one) else { refused += 1 }
    g.Write(c, CodeChunkBytes, &one) else { refused += 1 }
    // Chunk 2 was never handed out, region 3 does not exist, and no live space has generation c.space + 2.
    g.Write(Chunk(space: c.space, region: c.region, index: 2, exec: 0), 0, &one) else { refused += 1 }
    g.Write(Chunk(space: c.space, region: 3, index: 1, exec: 0), 0, &one) else { refused += 1 }
    g.Write(Chunk(space: c.space +% 2, region: c.region, index: c.index, exec: c.exec), 0, &one) else { refused += 1 }
    var wrote := true
    g.Write(c, CodeChunkBytes - 1, &one) else { wrote = false }
    g.Unlock()
    Assert(refused == 6 && wrote)
    cs.Release()
}

test "code space: WriteSpan covers whole pages around the write" {
    page := CodePageBytes()
    s := WriteSpan(page + 10, page)
    Assert(s.off == page && s.len == 2 * page && s.rel == 10)
    t := WriteSpan(65536, 64)
    Assert(t.off == 65536 && t.len == page && t.rel == 0)
}

test "code space: the paired-view query refuses invalid chunk ranges" {
    cs := CodeSpace.New(1).Must()
    defer cs.Release()
    var g := cs.Lock()
    defer g.Unlock()
    c := g.NewChunk().Must().chunk
    unowned := Chunk(space: c.space, region: c.region, index: 2, exec: 0)
    for request in [(chunk: c, offset: 0, len: 0), (chunk: c, offset: -1, len: 1), (chunk: c, offset: CodeChunkBytes - 1, len: 2), (chunk: unowned, offset: 0, len: 1)] {
        var range_error := false
        _ = g.CodeViewsSealed(request.chunk, request.offset, request.len) else err {
            range_error = match err {
                RangeError { true }
                _ { false }
            }
            false
        }
        Assert(range_error)
    }
}

test "code space: a chunk kept from a released code space is refused by the next, whatever address its region gets" {
    one := [u8(0xC3)]
    cs := CodeSpace.New(MaxCodeRegions) else {
        Assert(false)
        return
    }
    var g := cs.Lock()
    a := g.NewChunk() else {
        g.Unlock()
        cs.Release()
        Assert(false)
        return
    }
    g.Unlock()
    cs.Release()
    cs2 := CodeSpace.New(MaxCodeRegions) else {
        Assert(false)
        return
    }
    var g2 := cs2.Lock()
    b := g2.NewChunk() else {
        g2.Unlock()
        cs2.Release()
        Assert(false)
        return
    }
    // The same slot and index, handed out again, by a space of another generation.
    Assert(a.chunk.region == b.chunk.region && a.chunk.index == b.chunk.index && a.chunk.space != b.chunk.space)
    // Write and the paired-view query refuse chunks from the wrong generation, including region chunk 0.
    var refused := 0
    g2.Write(a.chunk, 0, &one) else { refused += 1 }
    g2.Write(a.chunk.RegionChunk(), 0, &one) else { refused += 1 }
    g2.Write(Chunk(space: 0, region: 0, index: 1, exec: 0), 0, &one) else { refused += 1 }
    _ = g2.CodeViewsSealed(a.chunk, 0, 1) else {
        refused += 1
        false
    }
    var wrote := true
    g2.Write(b.chunk, 0, &one) else { wrote = false }
    g2.Write(b.chunk.RegionChunk(), 0, &one) else { wrote = false }
    g2.Unlock()
    cs2.Release()
    Assert(refused == 4 && wrote)
}

test "code space: the last generation is never handed out again, so New is refused after its space" {
    // Each `mk test` test runs in a child process of its own, so moving the process's claim to its last free value
    // reaches no other test.
    // release; pairs with the acquire loads in CodeSpace.New
    CodeSpaceClaim.Store(LastSpaceGeneration - 1, atomic.Release)
    cs := CodeSpace.New(1) else {
        Assert(false)
        return
    }
    var g := cs.Lock()
    got := g.NewChunk() else {
        g.Unlock()
        cs.Release()
        Assert(false)
        return
    }
    one := [u8(0xC3)]
    var wrote := true
    g.Write(got.chunk, 0, &one) else { wrote = false }
    g.Unlock()
    Assert(wrote && got.chunk.space == LastSpaceGeneration)
    cs.Release()
    // A wrap would hand generation 1 out again, so a chunk kept from the first space would write into a new one's.
    Assert(Refused(1) && Refused(MaxCodeRegions))
}

test "code space: 65 other live code regions do not exhaust the process, so a chunk request still succeeds" (sys: &System) {
    // Mk 0.9 grows the fault path's table of code regions dynamically instead of refusing a 65th live region,
    // so the code space's own cap (MaxCodeRegions) is its only limit: with 65 regions of others live,
    // its first chunk request makes its region and succeeds.
    alloc := sys.arena.Alloc()
    var held := HeapList[stdvm.CodeRegion].New(alloc)
    for _ in 0..65 {
        unsafe "invariant: a 64 KiB region with nothing committed, never written or entered, released below; established by: this test" {
            r := stdvm.CodeRegion.Reserve(65536) else {
                break
            }
            held.Push(alloc, r) else {
                r.Release()
                break
            }
        }
    }
    taken := held.Len() == 65
    var full := true
    var empty := false
    match CodeSpace.New(MaxCodeRegions) {
        ok(cs) {
            {
                var g := cs.Lock()
                defer g.Unlock()
                match g.NewChunk() {
                    ok(got) { full = !got.new_region || CodeRegionCount() != 1 }
                    err(_) { full = true }
                }
            }
            cs.Release()
            empty = CodeRegionCount() == 0
        }
        err(_) {}
    }
    for r := held.Pop() {
        unsafe "invariant: no address of the region is in use, since this test reserved it and never wrote or entered it; established by: the reservation loop above" {
            r.Release()
        }
    }
    held.FreeEmpty(alloc)
    Assert(taken && !full && empty)
}

// Compile-time witness that native std.vm.CodeRegion is Send + Share.
AssertCodeRegionSendShare[T: Send + Share](r: &T) {
    _ = r
}

test "code space: native std.vm.CodeRegion is Send + Share with dual-view W^X Flush and Done" {
    unsafe "invariant: a 64 KiB CodeRegion reserved, committed, written through EditRange, flushed, queried, and released within this test with no execution; established by: local linear ownership" {
        var r := stdvm.CodeRegion.Reserve(CodeChunkBytes).Must()
        AssertCodeRegionSendShare(&r)
        r.Commit(0, CodeChunkBytes).Must()
        exec_addr := u64(r.Entry(0))
        var w := r.EditRange(0, CodePageBytes()).Must()
        rw_addr := u64(raw.Addr(raw.DataMut(w.Bytes())))
        (mut w.Bytes()[0..2]).CopyFrom(&[u8(0x90), 0xC3])
        w.Flush(0, 2)
        if QuerySupported() {
            Assert(native.VmCodePageMatches(exec_addr, true) && native.VmCodePageMatches(rw_addr, false))
        }
        w.Done()
        Assert(raw.Read[u8](raw.FromAddr[u8](Trunc[uint](exec_addr + 1))) == 0xC3)
        r.Release()
    }
}

test "code space: dynamic HeapList grows past MaxCodeRegions (16), reuses freed region slots, and releases cleanly" (sys: &System) {
    cs := CodeSpace.NewWithHeap(sys.heap, 20).Must()
    var g := cs.Lock()
    Assert(g.RegionCap() == 20 && g.LiveRegions() == 0 && CodeRegionCount() == 0)
    // Add 18 live regions (> MaxCodeRegions = 16) via AddRegion, forcing HeapList growth past 16 while committing only 2 chunks/region.
    var last_chunk := Chunk(space: 0, region: 0, index: 0, exec: 0)
    var slot10_chunk := Chunk(space: 0, region: 0, index: 0, exec: 0)
    for i in 0..18 {
        ri := AddRegion(g.g.Mut()).Must()
        Assert(ri == i)
        c := g.g.Ref().ChunkAt(ri, 1)
        if i == 10 {
            slot10_chunk = c
        }
        if i == 17 {
            last_chunk = c
        }
    }
    Assert(g.LiveRegions() == 18 && CodeRegionCount() == 18)
    // Write into region 17 (> 16) and verify executable view bytes.
    marker: [2]u8 = [0x90, 0xC3]
    g.Write(last_chunk, 32, &marker).Must()
    var byte17: u8 = 0
    unsafe "invariant: last_chunk is committed and readable through its executable view; established by: AddRegion above" {
        byte17 = raw.Read[u8](raw.FromAddr[u8](Trunc[uint](last_chunk.Base() + 33)))
    }
    Assert(byte17 == 0xC3)
    // Freeing chunk 1 of region 10 empties and releases region 10, creating a reusable hole at slot 10.
    Assert(g.FreeChunk(slot10_chunk).Must())
    Assert(g.LiveRegions() == 17 && CodeRegionCount() == 17)
    reused := AddRegion(g.g.Mut()).Must()
    Assert(reused == 10 && g.LiveRegions() == 18 && CodeRegionCount() == 18)
    g.Unlock()
    cs.Release()
    Assert(CodeRegionCount() == 0)
}

test "code space: FreeChunk decommits, recommits zeroed, releases empty region, and clean Release leaves 0 live" {
    cs := CodeSpace.New(4).Must()
    var g := cs.Lock()
    a := g.NewChunk().Must()
    b := g.NewChunk().Must()
    Assert(a.new_region && !b.new_region && CodeRegionCount() == 1 && g.LiveRegions() == 1)
    // Region chunk 0 cannot be freed directly.
    var refused_header := false
    _ = g.FreeChunk(a.chunk.RegionChunk()) else {
        refused_header = true
        false
    }
    Assert(refused_header)
    // Write non-zero bytes to a, free a (region stays live because b is still used), then re-allocate a and verify zeroing.
    code: [4]u8 = [0x48, 0x31, 0xC0, 0xC3]
    g.Write(a.chunk, 0, &code).Must()
    Assert(!g.FreeChunk(a.chunk).Must())
    Assert(CodeRegionCount() == 1 && !g.OwnsChunk(a.chunk))
    a2 := g.NewChunk().Must()
    Assert(!a2.new_region && a2.chunk.index == a.chunk.index && a2.chunk.Base() == a.chunk.Base())
    var zeroed: u8 = 0xFF
    unsafe "invariant: a2.chunk is freshly recommitted and readable through its executable view; established by: NewChunk" {
        zeroed = raw.Read[u8](raw.FromAddr[u8](Trunc[uint](a2.chunk.Base())))
    }
    Assert(zeroed == 0)
    // Free both chunks -> region becomes empty and is released automatically back to OS.
    Assert(!g.FreeChunk(a2.chunk).Must())
    Assert(g.FreeChunk(b.chunk).Must())
    Assert(CodeRegionCount() == 0 && g.LiveRegions() == 0)
    // Next chunk creates a fresh region in the reused slot.
    c := g.NewChunk().Must()
    Assert(c.new_region && c.chunk.region == 0 && CodeRegionCount() == 1)
    g.Unlock()
    cs.Release()
    Assert(CodeRegionCount() == 0)
}

SliceWorkerEmit(cs: &CodeSpace, c: Chunk, fill: u8, ready: &atomic.Atomic[u32], go_flag: &atomic.Atomic[u32], errs: &atomic.Atomic[u32]) {
    var sl := cs.SplitChunk(c) else {
        _ = errs.FetchAdd(1, atomic.AcqRel)
        return
    }
    _ = ready.FetchAdd(1, atomic.AcqRel)
    for go_flag.Load(atomic.Acquire) == 0 {}
    var buf: [64]u8 = [fill; 64]
    sl.Write(0, &buf) else {
        _ = errs.FetchAdd(1, atomic.AcqRel)
    }
    sl.Write(2 * CodePageBytes() - 4, buf[0..8]) else {
        _ = errs.FetchAdd(1, atomic.AcqRel)
    }
    sl.Finish()
}

SliceWorkerCarrier(d_io: Io, cs: &CodeSpace, c: Chunk, fill: u8, ready: &atomic.Atomic[u32], go_flag: &atomic.Atomic[u32], errs: &atomic.Atomic[u32]) {
    scope s := d_io.Scope() {
        s.go SliceWorkerEmit(cs, c, fill, ready, go_flag, errs)
    }
}

test "code space: CodeRegion.Split / CodeChunkSlice enables lock-free concurrent multi-worker emission and busy guards" (sys: &System) {
    cs := CodeSpace.NewFresh(2).Must()
    defer cs.Release()
    var g := cs.Lock()
    c0 := g.NewChunk().Must().chunk
    c1 := g.NewChunk().Must().chunk
    c2 := g.NewChunk().Must().chunk
    c3 := g.NewChunk().Must().chunk
    g.Unlock()

    // While c0 is leased, duplicate SplitChunk, Write, and FreeChunk on c0 fail with Os(170) (ERROR_BUSY).
    var lease := cs.SplitChunk(c0).Must()
    var dup_busy := false
    match cs.SplitChunk(c0) {
        ok(dup_sl) { dup_sl.Finish() }
        err(e) { dup_busy = HasOsCode(e, 170) }
    }
    var g_busy := cs.Lock()
    one: [1]u8 = [0xC3]
    var write_busy := false
    g_busy.Write(c0, 0, &one) else err {
        write_busy = HasOsCode(err, 170)
    }
    var free_busy := false
    _ = g_busy.FreeChunk(c0) else err {
        free_busy = HasOsCode(err, 170)
        false
    }
    g_busy.Unlock()
    Assert(dup_busy && write_busy && free_busy)
    // Fresh write through CodeChunkSlice folds its sealed pages back on Finish.
    page := CodePageBytes()
    page_u64 := Trunc[u64](page)
    rec := lease.WriteFreshCode(0, &[u8(0x90), 0xC3], 0, 2).Must()
    Assert(rec.Extent().start == c0.Base() && lease.FreshFloor() == page)
    lease.Finish()
    {
        var g_after := cs.Lock()
        defer g_after.Unlock()
        Assert(g_after.FreshFloor(c0) == page)
    }

    // 3 dedicated OS carriers concurrently emit into disjoint chunks (c1, c2, c3) of the SAME region without locking CodeSpace.
    ready := atomic.Atomic[u32].New(0)
    go_flag := atomic.Atomic[u32].New(0)
    errs := atomic.Atomic[u32].New(0)
    scope sh := sys.io.Scope() {
        sh.go SliceWorkerCarrier(runtime.Dedicated(sys.io), &cs, c1, 0xA1, &ready, &go_flag, &errs)
        sh.go SliceWorkerCarrier(runtime.Dedicated(sys.io), &cs, c2, 0xB2, &ready, &go_flag, &errs)
        sh.go SliceWorkerCarrier(runtime.Dedicated(sys.io), &cs, c3, 0xC3, &ready, &go_flag, &errs)
        for ready.Load(atomic.Acquire) < 3 && errs.Load(atomic.Acquire) == 0 {}
        go_flag.Store(1, atomic.Release)
    }
    Assert(errs.Load(atomic.Acquire) == 0)
    // Verify bytes emitted by all 3 parallel workers in the executable view and sealed floors.
    var b1: u8 = 0
    var b2: u8 = 0
    var b3: u8 = 0
    unsafe "invariant: c1, c2, c3 are committed chunks of cs; established by: NewChunk above" {
        b1 = raw.Read[u8](raw.FromAddr[u8](Trunc[uint](c1.Base() + 2 * page_u64)))
        b2 = raw.Read[u8](raw.FromAddr[u8](Trunc[uint](c2.Base() + 2 * page_u64)))
        b3 = raw.Read[u8](raw.FromAddr[u8](Trunc[uint](c3.Base() + 2 * page_u64)))
    }
    Assert(b1 == 0xA1 && b2 == 0xB2 && b3 == 0xC3)
    var g_check := cs.Lock()
    Assert(g_check.FreshFloor(c1) == 3 * page)
    Assert(g_check.FreshFloor(c2) == 3 * page)
    Assert(g_check.FreshFloor(c3) == 3 * page)
    if QuerySupported() {
        Assert(g_check.CodeViewsSealed(c1, 0, 2 * page + 4).Must())
        Assert(g_check.CodeViewsSealed(c2, 0, 2 * page + 4).Must())
        Assert(g_check.CodeViewsSealed(c3, 0, 2 * page + 4).Must())
    }
    g_check.Unlock()
}

test "code space: RegisterUnwind and UnregisterUnwind via Mk 0.9 std.vm.CodeRegion" {
    {
        cs := CodeSpace.New(2).Must()
        defer cs.Release()
        var g := cs.Lock()
        c := g.NewChunk().Must().chunk
        // Write a minimal valid unwind payload into chunk 1 (Win64 .pdata + UNWIND_INFO on Windows; zero-terminated .eh_frame on Linux/macOS).
        var payload: [32]u8 = [0; 32]
        is_windows := match Target.os {
            .Windows { true }
            _ { false }
        }
        if is_windows {
            // Code at chunk 1 offset 0 (RVA = 65536..65540), UNWIND_INFO at chunk 1 offset 16 (RVA = 65552), RUNTIME_FUNCTION at offset 0?
            // Put code at offset 0 (ret), RUNTIME_FUNCTION at offset 4 (12 bytes), UNWIND_INFO at offset 16 (4 bytes: ver=1, prolog=0, codes=0, frame=0).
            payload[0] = 0xC3
            // BeginAddress = CodeChunkBytes (0x0001_0000)
            payload[4] = 0x00
            payload[5] = 0x00
            payload[6] = 0x01
            payload[7] = 0x00
            // EndAddress = CodeChunkBytes + 1 (0x0001_0001)
            payload[8] = 0x01
            payload[9] = 0x00
            payload[10] = 0x01
            payload[11] = 0x00
            // UnwindData = CodeChunkBytes + 16 (0x0001_0010)
            payload[12] = 0x10
            payload[13] = 0x00
            payload[14] = 0x01
            payload[15] = 0x00
            // UNWIND_INFO version 1, flags 0
            payload[16] = 0x01
            g.Write(c, 0, &payload).Must()
            // Misaligned / bad length refused.
            var bad_len := false
            g.RegisterUnwind(c, 4, 8) else { bad_len = true }
            Assert(bad_len)
            g.RegisterUnwind(c, 4, 12).Must()
        } else {
            // Minimal 4-byte zero terminator .eh_frame payload.
            g.Write(c, 0, payload[0..8]).Must()
            g.RegisterUnwind(c, 0, 4).Must()
        }
        Assert(g.UnregisterUnwind(c))
        // Re-register then let FreeChunk automatically unregister unwind and release the empty region.
        if is_windows {
            g.RegisterUnwind(c, 4, 12).Must()
        } else {
            g.RegisterUnwind(c, 0, 4).Must()
        }
        Assert(g.FreeChunk(c).Must())
        Assert(CodeRegionCount() == 0)
        g.Unlock()
    }
    Assert(CodeRegionCount() == 0)
}

WriteMinimalUnwindPayload(g: mut CodeSpaceGuard, c: Chunk): CodeSpaceError!(off: int, len: int) {
    var payload: [32]u8 = [0; 32]
    is_windows := match Target.os {
        .Windows { true }
        _ { false }
    }
    if is_windows {
        rva := Cast[u32](c.index) * Cast[u32](CodeChunkBytes)
        payload[0] = 0xC3
        // RUNTIME_FUNCTION at offset 4: BeginAddress=rva, EndAddress=rva+1, UnwindData=rva+16
        payload[4] = Trunc[u8](rva & 0xFF)
        payload[5] = Trunc[u8]((rva >> 8) & 0xFF)
        payload[6] = Trunc[u8]((rva >> 16) & 0xFF)
        payload[7] = Trunc[u8]((rva >> 24) & 0xFF)
        end_rva := rva + 1
        payload[8] = Trunc[u8](end_rva & 0xFF)
        payload[9] = Trunc[u8]((end_rva >> 8) & 0xFF)
        payload[10] = Trunc[u8]((end_rva >> 16) & 0xFF)
        payload[11] = Trunc[u8]((end_rva >> 24) & 0xFF)
        info_rva := rva + 16
        payload[12] = Trunc[u8](info_rva & 0xFF)
        payload[13] = Trunc[u8]((info_rva >> 8) & 0xFF)
        payload[14] = Trunc[u8]((info_rva >> 16) & 0xFF)
        payload[15] = Trunc[u8]((info_rva >> 24) & 0xFF)
        payload[16] = 0x01
        try g.Write(c, 0, &payload)
        return (off: 4, len: 12)
    }
    try g.Write(c, 0, payload[0..8])
    return (off: 0, len: 4)
}

test "code space: B-1 unwind chunk guards FreeChunk, RegisterUnwind on leased chunk, and last-chunk teardown order" {
    {
        cs := CodeSpace.New(2).Must()
        defer cs.Release()
        var g := cs.Lock()
        c1 := g.NewChunk().Must().chunk
        c2 := g.NewChunk().Must().chunk
        u1 := WriteMinimalUnwindPayload(mut g, c1).Must()
        u2 := WriteMinimalUnwindPayload(mut g, c2).Must()
        g.RegisterUnwind(c1, u1.off, u1.len).Must()
        // (a) FreeChunk on unwind-bearing chunk with live sibling must fail with Os(170) and keep c1 owned.
        var free_unwind_busy := false
        _ = g.FreeChunk(c1) else err {
            free_unwind_busy = HasOsCode(err, 170)
            false
        }
        Assert(free_unwind_busy && g.OwnsChunk(c1))
        g.Unlock()
        // (b) RegisterUnwind on a chunk currently leased by CodeChunkSlice must fail with Os(170).
        var sl := cs.SplitChunk(c2).Must()
        var g2 := cs.Lock()
        var reg_leased_busy := false
        g2.RegisterUnwind(c2, u2.off, u2.len) else err {
            reg_leased_busy = HasOsCode(err, 170)
        }
        g2.Unlock()
        sl.Finish()
        Assert(reg_leased_busy)
        // After UnregisterUnwind, c1 frees cleanly; then c2 (last chunk with unwind) unregisters before teardown.
        var g3 := cs.Lock()
        Assert(g3.UnregisterUnwind(c1))
        Assert(!g3.FreeChunk(c1).Must())
        g3.RegisterUnwind(c2, u2.off, u2.len).Must()
        Assert(g3.FreeChunk(c2).Must())
        Assert(CodeRegionCount() == 0 && g3.LiveRegions() == 0)
        g3.Unlock()
    }
    Assert(CodeRegionCount() == 0)
}

test "code space: B-2 CodeChunkSlice.Decommit refuses fresh_pages, chunk 0, unwind chunks, and latched write_fault" {
    // 1. fresh_pages: Decommit must fail with RangeError and never lower FreshFloor.
    {
        cs_fresh := CodeSpace.NewFresh(1).Must()
        defer cs_fresh.Release()
        var gf := cs_fresh.Lock()
        cf := gf.NewChunk().Must().chunk
        gf.Unlock()
        var slf := cs_fresh.SplitChunk(cf).Must()
        _ = slf.WriteFreshCode(0, &[u8(0x90), 0xC3], 0, 2).Must()
        page := CodePageBytes()
        var fresh_decommit_refused := false
        slf.Decommit(0, page) else err {
            fresh_decommit_refused = match err {
                RangeError { true }
                _ { false }
            }
        }
        Assert(fresh_decommit_refused && slf.FreshFloor() == page)
        slf.Finish()
    }

    // 2. chunk 0, unwind-bearing chunk, and latched write_fault on Commit/Decommit.
    {
        page := CodePageBytes()
        cs := CodeSpace.New(1).Must()
        defer cs.Release()
        var g := cs.Lock()
        c1 := g.NewChunk().Must().chunk
        u1 := WriteMinimalUnwindPayload(mut g, c1).Must()
        g.RegisterUnwind(c1, u1.off, u1.len).Must()
        g.Unlock()
        // Chunk 0 Decommit must fail with RangeError.
        var sl0 := cs.SplitChunk(c1.RegionChunk()).Must()
        var chunk0_refused := false
        sl0.Decommit(0, page) else err {
            chunk0_refused = match err {
                RangeError { true }
                _ { false }
            }
        }
        sl0.Finish()
        Assert(chunk0_refused)
        // Unwind-bearing chunk Decommit must fail with Os(170).
        var sl1 := cs.SplitChunk(c1).Must()
        var unwind_decommit_busy := false
        sl1.Decommit(0, page) else err {
            unwind_decommit_busy = HasOsCode(err, 170)
        }
        Assert(unwind_decommit_busy)
        // Latched write_fault must refuse both Commit and Decommit with that OS error code.
        sl1.write_fault = some(5)
        var commit_faulted := false
        sl1.Commit(0, page) else err {
            commit_faulted = HasOsCode(err, 5)
        }
        var decommit_faulted := false
        sl1.Decommit(0, page) else err {
            decommit_faulted = HasOsCode(err, 5)
        }
        Assert(commit_faulted && decommit_faulted)
        // Clear synthetic fault before Finish so cleanup tests stay clean.
        sl1.write_fault = none
        sl1.Finish()
    }
    Assert(CodeRegionCount() == 0)
}

test "code space: B-3 AddRegion OOM rollback preserves CodeRegionCount without underflow" {
    Assert(CodeRegionCount() == 0)
    // Tiny FixedHeap cannot allocate HeapList[RegionSlot], forcing CodePoolRegionsOp OOM after MakeRegion succeeds.
    var tiny: [128]u8 = [0; 128]
    var fh := mem.FixedHeap.New(mut tiny)
    {
        cs := MakeCodeSpace(raw.Addr(raw.Of(fh.Alloc())), 4, false).Must()
        defer cs.Release()
        var g := cs.Lock()
        var got_oom := false
        _ = g.NewChunk() else err {
            got_oom = match err {
                OutOfMemory { true }
                _ { false }
            }
            (chunk: Chunk(space: 0, region: 0, index: 0, exec: 0), new_region: false)
        }
        Assert(got_oom)
        Assert(g.LiveRegions() == 0)
        Assert(CodeRegionCount() == 0)
        g.Unlock()
    }
    Assert(CodeRegionCount() == 0)
}
