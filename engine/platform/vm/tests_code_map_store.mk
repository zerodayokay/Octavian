// Why: Verifies lock-free `CodeMapLookup` and `SnapshotRing` publication, cancellation, wrap-around, reclamation, and seqlock retry behavior.
// What: Standalone ring helpers and eight `test` blocks covering publication/republication, `Cancel`, ring full/wrap/`Reclaim`, position limit, corrupt counts, and stale-reader detection.
// How: Drives deterministic `SnapshotRing` steps including interleaved reader/writer laps to verify stale reads are rejected.

import native
import std.atomic
import std.raw

// Publishes directly to a standalone test ring.
SnapshotRing.Publish(&self, snap: &CodeMapSnapshot): CodeSpaceError!SnapshotMark {
    prepared := try self.Prepare(snap)
    return prepared.Finish()
}

// Ends a ring of a test's own; the process's ring is never released.
SnapshotRing.Release(self) {
    SnapshotRing(published, base, limit, cap, area) := self
    _ = published
    _ = base
    _ = limit
    _ = cap
    SnapshotArea(res, committed, write_pos, free_pos) := area.Into()
    _ = committed
    _ = write_pos
    _ = free_pos
    if r := res {
        r.Release()
    }
}

SameLookup(ring: &SnapshotRing, pc: u64, want: ?CodeRange): bool {
    got := ring.Lookup(pc)
    if w := want {
        return SameRange(got, w)
    }
    return got.IsNone()
}

// A snapshot of `n` ranges of 16 bytes each, every other 16 bytes from `base`, tagged with `tag`.
FillRanges(rs: mut [64]CodeRange, n: int, base: u64, tag: u32) {
    for i in 0..n {
        s := base + Trunc[u64](i) * 32
        rs[i] = CodeRange(start: s, end: s + 16, code_index: Trunc[u32](i), cluster_id: tag)
    }
}

// Publishes 64 ranges from `base` tagged `tag` into `ring`, or none when the ring refuses.
PublishFilled(ring: &SnapshotRing, rs: mut [64]CodeRange, base: u64, tag: u32): ?SnapshotMark {
    FillRanges(rs, 64, base, tag)
    snap := CodeMapSnapshot.Of(rs[..]) else {
        return none
    }
    m := ring.Publish(&snap) else {
        return none
    }
    return some(m)
}

test "code map: every pc of a published snapshot and one past each end, before and after republication" {
    cs := CodeSpace.New(MaxCodeRegions) else {
        Assert(false)
        return
    }
    // Nothing is published before the first publication.
    Assert(CodeMapLookup(0x1000).IsNone())
    rs := SyntheticRanges()
    snap := CodeMapSnapshot.Of(&rs) else {
        cs.Release()
        Assert(false)
        return
    }
    var ok: bool
    {
        g := cs.Lock()
        defer g.Unlock()
        ok = true
        _ = g.Publish(&snap) else { ok = false }
    }
    Assert(ok)
    for i in 0..5 {
        r := rs[i]
        var pc := r.start
        for pc < r.end {
            Assert(SameRange(CodeMapLookup(pc), r))
            pc += 1
        }
        next := StartingAt(&rs, r.end)
        if next >= 0 {
            Assert(SameRange(CodeMapLookup(r.end), rs[next]))
        } else {
            Assert(CodeMapLookup(r.end).IsNone())
        }
    }
    Assert(CodeMapLookup(0).IsNone() && CodeMapLookup(0x1FFF).IsNone() && CodeMapLookup(0xFFFF_FFFF_FFFF_FFFF).IsNone())

    // A second publication replaces the first whole.
    two := [CodeRange(start: 0x5000, end: 0x5010, code_index: 4, cluster_id: 9)]
    snap2 := CodeMapSnapshot.Of(&two) else {
        cs.Release()
        Assert(false)
        return
    }
    var g2 := cs.Lock()
    h := CodeMap.Head()
    pending := g2.PrepareMap(&snap2) else {
        g2.Unlock()
        cs.Release()
        Assert(false)
        return
    }
    Assert(CodeMap.Head() == h && SameRange(CodeMapLookup(0x1000), rs[0]) && CodeMapLookup(0x5000).IsNone())
    mark := pending.Finish()
    Assert(CodeMap.Head() == mark.pos + 1)
    g2.Unlock()
    Assert(CodeMapLookup(0x1000).IsNone() && SameRange(CodeMapLookup(0x500F), two[0]) && CodeMapLookup(0x5010).IsNone())
    Assert(CodeMapLookup(0x4FFF).IsNone())
    old_head := CodeMap.Head()
    // relaxed; written before the head store read just above
    old_at := CodeMap.base.Load(atomic.Relaxed) + (old_head - 1) % CodeMap.cap
    cs.Release()
    // Releasing the code space clears the published map, and the area stays mapped: a stale reader of the old
    // head still reads committed memory.
    Assert(CodeMapLookup(0x5000).IsNone() && CodeMap.Head() == 0)
    if QuerySupported() {
        q := native.VmQuery(old_at)
        Assert(q.ok && q.is_committed && q.prot == native.ProtReadWrite)
    }
    // A later code space publishes into the same area, after the old snapshots.
    cs2 := CodeSpace.New(MaxCodeRegions) else {
        Assert(false)
        return
    }
    {
        g3 := cs2.Lock()
        defer g3.Unlock()
        _ = g3.Publish(&snap) else { ok = false }
    }
    Assert(ok && CodeMap.Head() > old_head && SameRange(CodeMapLookup(0x1000), rs[0]))
    cs2.Release()
}

test "code map: cancel keeps the current snapshot and returns room to prepare the same position" {
    ring := SnapshotRing.New(65536)
    defer ring.Release()
    var rs: [64]CodeRange = [CodeRange(start: 0, end: 1, code_index: 0, cluster_id: 0); 64]
    // Forty-two snapshots fit without reclaiming. Leave room for exactly one more.
    for _ in 0..41 {
        _ = PublishFilled(&ring, mut rs, 0x1000, 1).Must()
    }
    h := ring.Head()
    FillRanges(mut rs, 64, 0x2000, 2)
    snap := CodeMapSnapshot.Of(&rs).Must()

    pending := ring.Prepare(&snap).Must()
    start := pending.start
    Assert(start == h - 1 + SnapshotHeaderBytes + 64 * RangeBytes)
    Assert(ring.Head() == h && HoldsFilled(&ring, h, 64, 0x1000, 1) && ring.Lookup(0x2000).IsNone())
    pending.Cancel()
    Assert(ring.Head() == h && HoldsFilled(&ring, h, 64, 0x1000, 1) && ring.Lookup(0x2000).IsNone())

    replacement := ring.Prepare(&snap).Must()
    FillRanges(mut rs, 64, 0x3000, 3)
    next := replacement.Finish()
    Assert(next.pos == start && ring.Head() == start + 1 && HoldsFilled(&ring, ring.Head(), 64, 0x2000, 2))
    Assert(ring.Lookup(0x1000).IsNone())
    extra := ring.Prepare(&CodeMapSnapshot.Of(&rs).Must()) else err {
        Assert(IsFull(err) && ring.Head() == start + 1 && HoldsFilled(&ring, ring.Head(), 64, 0x2000, 2))
        return
    }
    extra.Cancel()
    Assert(false)
}

test "code map: the ring refuses a snapshot it has no room for until older ones are handed back, then wraps" {
    // The ring masks positions, so its size is a power of two.
    Assert(CodeMapAreaBytes & (CodeMapAreaBytes - 1) == 0)
    // A 64 KiB ring; a snapshot of 64 ranges takes 8 + 64 * 24 = 1544 bytes, so 42 fit.
    ring := SnapshotRing.New(65536)
    var rs: [64]CodeRange = [CodeRange(start: 0, end: 1, code_index: 0, cluster_id: 0); 64]
    var last := SnapshotMark(pos: 0)
    var published := 0
    for k in 0..100 {
        FillRanges(mut rs, 64, 0x10_0000, Trunc[u32](k))
        snap := CodeMapSnapshot.Of(&rs) else {
            Assert(false)
            break
        }
        m := ring.Publish(&snap) else err {
            Assert(IsFull(err))
            break
        }
        last = m
        published += 1
    }
    Assert(published == 42)
    // The last published snapshot is still the map.
    Assert(SameLookup(&ring, 0x10_0000, some(CodeRange(start: 0x10_0000, end: 0x10_0010, code_index: 0, cluster_id: 41))))
    // Handing back everything before it makes room; the next publications wrap to the ring's start.
    ring.Reclaim(last)
    for k in 0..60 {
        m := PublishFilled(&ring, mut rs, 0x20_0000, Trunc[u32](100 + k)) else {
            Assert(false)
            break
        }
        ring.Reclaim(m)
        // Every pc of the new snapshot, and one past each range's end (a gap), maps right.
        for i in 0..64 {
            s := 0x20_0000 + Trunc[u64](i) * 32
            want := CodeRange(start: s, end: s + 16, code_index: Trunc[u32](i), cluster_id: Trunc[u32](100 + k))
            Assert(SameLookup(&ring, s, some(want)) && SameLookup(&ring, s + 15, some(want)) && SameLookup(&ring, s + 16, none))
        }
        Assert(SameLookup(&ring, 0x10_0000, none))
    }
    // Reclaim never passes the published snapshot: a mark from the future is clamped.
    ring.Reclaim(SnapshotMark(pos: 0xFFFF_FFFF_FFFF))
    {
        var g := ring.area.Lock()
        defer g.Unlock()
        Assert(g.Ref().free_pos == ring.Head() - 1)
    }
    ring.Release()
}

test "code map: a snapshot larger than the ring is CodeSpaceFull, and the map is unchanged" {
    ring := SnapshotRing.New(65536)
    var rs: [64]CodeRange = [CodeRange(start: 0, end: 1, code_index: 0, cluster_id: 0); 64]
    Assert(PublishFilled(&ring, mut rs, 0x1000, 1).IsSome())
    tiny := SnapshotRing.New(1024)
    snap := CodeMapSnapshot.Of(&rs) else {
        tiny.Release()
        ring.Release()
        Assert(false)
        return
    }
    var full := false
    _ = tiny.Publish(&snap) else err {
        full = IsFull(err)
    }
    Assert(full && tiny.Head() == 0)
    Assert(SameLookup(&ring, 0x1000, some(rs[0])))
    tiny.Release()
    ring.Release()
}

// Publishes the first `n` ranges of `rs` and says whether the ring refused them as full.
RefusedAsFull(ring: &SnapshotRing, rs: &[64]CodeRange, n: int): bool {
    snap := CodeMapSnapshot.Of(rs[..n]) else {
        return false
    }
    _ = ring.Publish(&snap) else err {
        return IsFull(err)
    }
    return false
}

// Whether the snapshot at published word `h` is FillRanges' `n` ranges from `base` tagged `tag`, word for word.
HoldsFilled(ring: &SnapshotRing, h: u64, n: int, base: u64, tag: u32): bool {
    snap := ring.SnapshotAt(h)
    if snap.n != n {
        return false
    }
    for i in 0..n {
        r := snap.RangeAt(i)
        s := base + Trunc[u64](i) * 32
        if r.start != s || r.end != s + 16 || r.code_index != Trunc[u32](i) || r.cluster_id != tag {
            return false
        }
    }
    return true
}

test "code map: a full ring with nothing handed back refuses what does not fit and writes over no snapshot (G1)" {
    // Without a caller calling Reclaim, the process's ring only fills: each refusal must be CodeSpaceFull
    // with the map unchanged, never a panic and never a lap over a snapshot a reader may hold.
    ring := SnapshotRing.New(65536)
    var rs: [64]CodeRange = [CodeRange(start: 0, end: 1, code_index: 0, cluster_id: 0); 64]
    var heads: [64]u64 = [0; 64]
    var published := 0
    for k in 0..64 {
        m := PublishFilled(&ring, mut rs, 0x10_0000, Trunc[u32](k)) else {
            break
        }
        heads[k] = m.pos + 1
        published += 1
    }
    // 42 snapshots of 1,544 bytes, then 688 bytes are left before the ring's end, too few for a 43rd.
    Assert(published == 42 && ring.Head() == heads[41])
    Assert(RefusedAsFull(&ring, &rs, 64) && ring.Head() == heads[41])
    // What fits in the tail is taken: an empty snapshot (8 bytes), then 28 ranges (680), which end the ring exactly.
    FillRanges(mut rs, 28, 0x30_0000, 100)
    Assert(!RefusedAsFull(&ring, &rs, 0) && !RefusedAsFull(&ring, &rs, 28))
    last := ring.Head()
    // Now nothing fits, down to an empty snapshot, and the map stays the 28 ranges.
    Assert(RefusedAsFull(&ring, &rs, 0) && RefusedAsFull(&ring, &rs, 1) && RefusedAsFull(&ring, &rs, 28))
    Assert(ring.Head() == last && HoldsFilled(&ring, last, 28, 0x30_0000, 100))
    Assert(SameLookup(&ring, 0x30_0000, some(rs[0])) && SameLookup(&ring, 0x30_0000 + 27 * 32 + 15, some(rs[27])))
    // No snapshot was written over: each still reads whole at its own position.
    for k in 0..42 {
        Assert(HoldsFilled(&ring, heads[k], 64, 0x10_0000, Trunc[u32](k)))
    }
    ring.Release()
}

test "code map: positions stop at 2^63, so the head never wraps: a publication past the limit is CodeSpaceFull" {
    ring := SnapshotRing.New(65536)
    var rs: [64]CodeRange = [CodeRange(start: 0, end: 1, code_index: 0, cluster_id: 0); 64]
    FillRanges(mut rs, 64, 0x10_0000, 1)
    // The ring as it would stand 1,000 bytes before the limit, everything handed back, so only the limit can refuse.
    {
        var g := ring.area.Lock()
        defer g.Unlock()
        a := g.Mut()
        a.write_pos = RingPositionLimit - 1000
        a.free_pos = RingPositionLimit - 1000
    }
    // 64 ranges (1,544 bytes) skip the 1,000-byte tail to the next lap, which starts at the limit: refused.
    Assert(RefusedAsFull(&ring, &rs, 64) && ring.Head() == 0)
    // 40 ranges (968 bytes) end 32 bytes before it.
    small := CodeMapSnapshot.Of(rs[..40]) else {
        ring.Release()
        Assert(false)
        return
    }
    mark := ring.Publish(&small) else {
        ring.Release()
        Assert(false)
        return
    }
    Assert(mark.pos == RingPositionLimit - 1000 && ring.Head() == RingPositionLimit - 999)
    Assert(SameLookup(&ring, 0x10_0000, some(rs[0])) && SameLookup(&ring, 0x10_0000 + 39 * 32, some(rs[39])))
    // Handed back, so the ring has room; the next 40 would start at the limit: refused, the map unchanged.
    ring.Reclaim(mark)
    Assert(RefusedAsFull(&ring, &rs, 40) && ring.Head() == RingPositionLimit - 999)
    ring.Release()
}

test "code map: a reader given any words keeps to the committed area and its search ends" {
    // The reader bounds the count it loads by the committed limit, so whatever the words hold (a reused snapshot's,
    // or here the test's own), its slice stays in committed memory and its binary search, bounded by that count, ends.
    ring := SnapshotRing.New(65536)
    var rs: [64]CodeRange = [CodeRange(start: 0, end: 1, code_index: 0, cluster_id: 0); 64]
    _ = PublishFilled(&ring, mut rs, 0x10_0000, 1) else {
        ring.Release()
        Assert(false)
        return
    }
    h := ring.Head()
    // relaxed; the test's own thread published both
    at := ring.base.Load(atomic.Relaxed) + ((h - 1) & (ring.cap - 1))
    limit := ring.limit.Load(atomic.Relaxed)
    // 4,096 bytes committed: the count and 170 ranges' words fit, 171 do not.
    fits := Trunc[int]((limit - at) >> 3) / 3
    Assert(fits == 170)
    unsafe "invariant: [at, limit) is the committed area of this test's ring, 8-aligned, and only this thread reads or writes it; established by: the publication above" {
        words := raw.Slice(raw.FromAddr[atomic.Atomic[u64]](Trunc[uint](at)), Trunc[int]((limit - at) >> 3))
        // A count past the area, by one or by any amount, is taken as none.
        for count in [u64(171), 0xFFFF_FFFF_FFFF_FFFF, 0x5555_5555_5555_5556, 0x8000_0000_0000_0000] {
            words[0].Store(count, atomic.Relaxed)
            Assert(ring.SnapshotAt(h).n == 0 && ring.Lookup(0x10_0000).IsNone())
        }
        // The largest count that fits is taken, and the search over unsorted starts, the zero words past the
        // snapshot included, ends.
        words[0].Store(170, atomic.Relaxed)
        var x: u64 = 0x9E37_79B9_7F4A_7C15
        for i in 0..64 {
            x = x ^ (x << 13)
            x = x ^ (x >> 7)
            x = x ^ (x << 17)
            words[1 + 3 * i].Store(x, atomic.Relaxed)
        }
    }
    snap := ring.SnapshotAt(h)
    Assert(snap.n == 170)
    for pc in [u64(0), 0x10_0000, 0x7FFF_FFFF_FFFF_FFFF, 0xFFFF_FFFF_FFFF_FFFF] {
        _ = snap.Lookup(pc)
        _ = ring.Lookup(pc)
    }
    ring.Release()
}

test "code map: a stale reader refuses bytes overwritten by a canceled preparation" {
    // The reader's three steps, with the writer's work between them: it loads the head and its snapshot, then the
    // snapshot is replaced, handed back at once and written over by a lap of the ring, and only then does it search.
    ring := SnapshotRing.New(65536)
    var rs: [64]CodeRange = [CodeRange(start: 0, end: 1, code_index: 0, cluster_id: 0); 64]
    first := PublishFilled(&ring, mut rs, 0x10_0000, 1) else {
        ring.Release()
        Assert(false)
        return
    }
    h := ring.Head()
    stale := ring.SnapshotAt(h)
    // Publish and reclaim snapshots until a preparation laps the ring. Cancel that preparation.
    var lapped := false
    for k in 0..100 {
        FillRanges(mut rs, 64, 0x20_0000, Trunc[u32](2 + k))
        current := ring.Head()
        pending := ring.Prepare(&CodeMapSnapshot.Of(&rs).Must()) else {
            break
        }
        if pending.start % 65536 == first.pos % 65536 {
            pending.Cancel()
            Assert(ring.Head() == current)
            lapped = true
            break
        }
        ring.Reclaim(pending.Finish())
    }
    Assert(lapped)
    // The stale search reads the newer bytes, which without the check it would take for the first snapshot's.
    got := ring.Search(h, &stale, 0x10_0000)
    Assert(!got.valid && !SameRange(got.found, CodeRange(start: 0x10_0000, end: 0x10_0010, code_index: 0, cluster_id: 1)))
    // A whole lookup goes round again and answers from the current snapshot.
    Assert(SameLookup(&ring, 0x10_0000, none) && ring.Lookup(0x20_0000).IsSome())
    ring.Release()
}
