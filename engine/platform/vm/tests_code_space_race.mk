// Why: Stress-tests concurrent code-map publication, ring-buffer lapping, and dual-view W^X writes across multiple OS carriers.
// What: Three multi-carrier `test` blocks verifying atomic snapshot visibility, stale-lap rejection without epoch delay, and invariant RX protection on executable pages during concurrent writes.
// How: Runs one writer carrier against multiple reader/observer carriers synchronized via `atomic` flags inside a task scope.

import native
import std.atomic
import std.runtime

const RaceRanges: int = 64
const RaceBase: u64 = 0x10_0000

// Snapshot `which` (0 or 1): the same 64 ranges, told apart by cluster id and code index.
RaceSnapshotRanges(which: u32): [64]CodeRange {
    var rs: [64]CodeRange = [CodeRange(start: 0, end: 1, code_index: 0, cluster_id: 0); 64]
    for i in 0..RaceRanges {
        s := RaceBase + Trunc[u64](i) * 32
        rs[i] = CodeRange(start: s, end: s + 16, code_index: Trunc[u32](i) + which * 1000, cluster_id: which + 1)
    }
    return rs
}

// Whether `got` is range `i` of snapshot 0 or of snapshot 1, whole.
IsRaceRange(got: ?CodeRange, i: int): bool {
    r := got else {
        return false
    }
    s := RaceBase + Trunc[u64](i) * 32
    if r.start != s || r.end != s + 16 {
        return false
    }
    which := r.cluster_id -% 1
    return which <= 1 && r.code_index == Trunc[u32](i) + which * 1000
}

RaceFail(errors: &atomic.Atomic[u32]) {
    // acq_rel; pairs with the acquire load after the scope joins
    _ = errors.FetchAdd(1, atomic.AcqRel)
}

// The shared flags of one race: `first` is 1 once the writer's first publication is made, `ended` once it ends.
struct RaceFlags {
    first: atomic.Atomic[u32]
    ended: atomic.Atomic[u32]
    errors: atomic.Atomic[u32]
}

RaceFlags.New(): RaceFlags {
    return RaceFlags(
        first: atomic.Atomic[u32].New(0),
        ended: atomic.Atomic[u32].New(0),
        errors: atomic.Atomic[u32].New(0),
    )
}

RaceFlags.Published(&self) {
    // release; pairs with the acquire load in RaceFlags.Seen: the head store before it is seen
    self.first.Store(1, atomic.Release)
}

RaceFlags.Seen(&self): bool {
    // acquire; pairs with the release store in RaceFlags.Published
    return self.first.Load(atomic.Acquire) != 0
}

RaceFlags.Done(&self) {
    // release; pairs with the readers' acquire load in RaceFlags.Running
    self.ended.Store(1, atomic.Release)
}

RaceFlags.Running(&self): bool {
    // acquire; pairs with the release store in RaceFlags.Done
    return self.ended.Load(atomic.Acquire) == 0
}

RaceWriterRun(cs: &CodeSpace, f: &RaceFlags) {
    a := RaceSnapshotRanges(0)
    b := RaceSnapshotRanges(1)
    sa := CodeMapSnapshot.Of(&a) else {
        RaceFail(&f.errors)
        f.Done()
        return
    }
    sb := CodeMapSnapshot.Of(&b) else {
        RaceFail(&f.errors)
        f.Done()
        return
    }
    code := [u8(0x90), 0x90, 0xC3]
    for k in 0..2000 {
        var g := cs.Lock()
        snap := if k % 2 == 0 { &sa } else { &sb }
        _ = g.Publish(snap) else {
            RaceFail(&f.errors)
        }
        if k % 20 == 0 {
            got := g.NewChunk() else {
                RaceFail(&f.errors)
                g.Unlock()
                continue
            }
            g.Write(got.chunk, 0, &code) else {
                RaceFail(&f.errors)
            }
        }
        g.Unlock()
        if k == 0 {
            f.Published()
        }
    }
    f.Done()
}

// Xorshift32, the readers' pc source.
NextRandom(x: u32): u32 {
    var y := x ^ (x << 13)
    y = y ^ (y >> 17)
    return y ^ (y << 5)
}

RaceReaderRun(seed: u32, f: &RaceFlags) {
    var x := seed | 1
    for f.Running() {
        x = NextRandom(x)
        i := Cast[int](x % 64)
        pc := RaceBase + Trunc[u64](i) * 32 + Trunc[u64](x >> 8 & 15)
        seen := f.Seen()
        got := CodeMapLookup(pc)
        // Before the first publication the map may be empty; after it, every lookup is one snapshot's range.
        if (seen || got.IsSome()) && !IsRaceRange(got, i) {
            RaceFail(&f.errors)
        }
        // A pc in a gap is in no snapshot.
        if CodeMapLookup(pc - Trunc[u64](x >> 8 & 15) + 16).IsSome() {
            RaceFail(&f.errors)
        }
    }
}

RaceWriterCarrier(d_io: Io, cs: &CodeSpace, f: &RaceFlags) {
    scope s := d_io.Scope() {
        s.go RaceWriterRun(cs, f)
    }
}

RaceReaderCarrier(d_io: Io, seed: u32, f: &RaceFlags) {
    scope s := d_io.Scope() {
        s.go RaceReaderRun(seed, f)
    }
}

test "code space: readers on other carriers see whole snapshots while a task republishes and installs through &" (sys: &System) {
    cs := CodeSpace.New(MaxCodeRegions) else {
        Assert(false)
        return
    }
    f := RaceFlags.New()
    scope sh := sys.io.Scope() {
        sh.go RaceWriterCarrier(runtime.Dedicated(sys.io), &cs, &f)
        for r in 0..3 {
            sh.go RaceReaderCarrier(runtime.Dedicated(sys.io), Trunc[u32](r +% 1) *% 0x2545_F491, &f)
        }
    }
    // acquire; pairs with the tasks' AcqRel FetchAdd
    Assert(f.errors.Load(atomic.Acquire) == 0)
    // The last publication (k = 1999) was snapshot 1, and 100 chunks went to one region.
    got := CodeMapLookup(RaceBase)
    Assert(IsRaceRange(got, 0) && got.IsSome())
    if r := got {
        Assert(r.cluster_id == 2)
    }
    Assert(CodeRegionCount() == 1)
    cs.Release()
}

// The lapping race's snapshots: large, so that three fill the 64 KiB ring (a ring keeps the current snapshot, the
// next and the tail it skips, so it always takes a third of itself), every publication writes over bytes of an
// earlier one of the other shape, and a reader's scan of one takes about as long as a publication. Shape 1: `LapCount` ranges
// [base + 32 i, + 16), code index i. Shape 2: one fewer, [base + 32 i + 8, + 16), code index 100,000 + i. A pc at
// base + 32 i + 8 to + 15 (i below LapCount - 1) lies in range i of both, so it is always found, and a mix of the two
// shapes' bytes (another count, starts 8 apart, other indexes) is not a whole snapshot.
const LapCount: int = 900

FillLap(rs: mut List[CodeRange], shape: u32): OutOfMemory!void {
    n := if shape == 1 { LapCount } else { LapCount - 1 }
    for i in 0..n {
        r := LapRange(shape, i)
        try rs.Push(r)
    }
}

LapRange(shape: u32, i: int): CodeRange {
    shift := if shape == 1 { u64(0) } else { u64(8) }
    index := if shape == 1 { u32(0) } else { u32(100_000) }
    s := RaceBase + Trunc[u64](i) * 32 + shift
    return CodeRange(start: s, end: s + 16, code_index: Trunc[u32](i) + index, cluster_id: shape)
}

// Whether `got` is range `i` of either shape, whole, and holds `pc`.
IsLapRange(got: ?CodeRange, i: int, pc: u64): bool {
    r := got else {
        return false
    }
    if r.cluster_id != 1 && r.cluster_id != 2 {
        return false
    }
    w := LapRange(r.cluster_id, i)
    return r.start == w.start && r.end == w.end && r.code_index == w.code_index && r.start <= pc && pc < r.end
}

// Whether `snap` is one whole snapshot of one shape: its count and every range, read as the reader reads them.
IsWholeLap(snap: &RingSnapshot): bool {
    n := snap.n
    if n == 0 {
        return false
    }
    shape := snap.RangeAt(0).cluster_id
    if !(shape == 1 && n == LapCount) && !(shape == 2 && n == LapCount - 1) {
        return false
    }
    for i in 0..n {
        r := snap.RangeAt(i)
        if r.cluster_id != shape || !IsLapRange(some(r), i, r.start) {
            return false
        }
    }
    return true
}

LapWriterRun(ring: &SnapshotRing, one: &CodeMapSnapshot, two: &CodeMapSnapshot, f: &RaceFlags) {
    for k in 0..10_000 {
        snap := if k % 2 == 0 { one } else { two }
        // Handed back at once, with no epoch: the next publication but one writes over it while readers may read it.
        m := ring.Publish(snap) else {
            RaceFail(&f.errors)
            break
        }
        ring.Reclaim(m)
        if k == 0 {
            f.Published()
        }
    }
    f.Done()
}

// Each round scans a whole snapshot before its search, so the writer has time to lap over it; the search's verdict
// then says whether everything read since `SnapshotAt` was one snapshot. Then the composed lookup, the walkers' and
// the fault filter's path.
LapReaderRun(ring: &SnapshotRing, seed: u32, f: &RaceFlags) {
    var x := seed | 1
    for f.Running() {
        x = NextRandom(x)
        i := Cast[int](x % Trunc[u32](LapCount - 1))
        pc := RaceBase + Trunc[u64](i) * 32 + 8 + Trunc[u64](x >> 8 & 7)
        seen := f.Seen()
        h := ring.Head()
        if h == 0 {
            if seen {
                RaceFail(&f.errors)
            }
            continue
        }
        snap := ring.SnapshotAt(h)
        whole := IsWholeLap(&snap)
        got := ring.Search(h, &snap, pc)
        if got.valid && (!whole || !IsLapRange(got.found, i, pc)) {
            RaceFail(&f.errors)
        }
        if !IsLapRange(ring.Lookup(pc), i, pc) {
            RaceFail(&f.errors)
        }
    }
}

LapWriterCarrier(d_io: Io, ring: &SnapshotRing, one: &CodeMapSnapshot, two: &CodeMapSnapshot, f: &RaceFlags) {
    scope s := d_io.Scope() {
        s.go LapWriterRun(ring, one, two, f)
    }
}

LapReaderCarrier(d_io: Io, ring: &SnapshotRing, seed: u32, f: &RaceFlags) {
    scope s := d_io.Scope() {
        s.go LapReaderRun(ring, seed, f)
    }
}

test "code map: readers on other carriers never take reused bytes for a snapshot while the writer laps a small ring" (sys: &System) {
    var one := List[CodeRange].New(sys.arena)
    var two := List[CodeRange].New(sys.arena)
    FillLap(mut one, 1) else {
        Assert(false)
        return
    }
    FillLap(mut two, 2) else {
        Assert(false)
        return
    }
    s1 := CodeMapSnapshot.Of(one.Items()) else {
        Assert(false)
        return
    }
    s2 := CodeMapSnapshot.Of(two.Items()) else {
        Assert(false)
        return
    }
    // 64 KiB: 21,608 and 21,584 bytes a snapshot, a lap every three publications or so.
    ring := SnapshotRing.New(65536)
    f := RaceFlags.New()
    scope sh := sys.io.Scope() {
        sh.go LapWriterCarrier(runtime.Dedicated(sys.io), &ring, &s1, &s2, &f)
        for r in 0..3 {
            sh.go LapReaderCarrier(runtime.Dedicated(sys.io), &ring, Trunc[u32](r +% 7) *% 0x9E37_79B9, &f)
        }
    }
    // acquire; pairs with the tasks' AcqRel FetchAdd
    Assert(f.errors.Load(atomic.Acquire) == 0)
    ring.Release()
}

// The window race: one task writes the last page of chunk A again and again, while observers on
// other carriers query, through the executable view, A's last page (the one being written), A's first page and chunk
// B's first page. Mk 0.9 keeps the executable view RX and never writable, writing only through the separate RW alias,
// so the observers must never see any of them other than exactly RX; a window that made an executable page writable,
// or a write that toggled the executable view's protection, is caught. One-sided: it can miss, never raise a false alarm.
WindowWriterRun(cs: &CodeSpace, a: Chunk, f: &RaceFlags) {
    code := [u8(0xC3); 16]
    for _ in 0..5000 {
        var g := cs.Lock()
        g.Write(a, CodeChunkBytes - 16, &code) else {
            RaceFail(&f.errors)
        }
        g.Unlock()
    }
    f.Done()
}

WindowObserverRun(xa: u64, xa0: u64, xb: u64, f: &RaceFlags) {
    for f.Running() {
        if !native.VmCodePageMatches(xa, true) || !native.VmCodePageMatches(xa0, true) || !native.VmCodePageMatches(xb, true) {
            RaceFail(&f.errors)
        }
    }
}

WindowWriterCarrier(d_io: Io, cs: &CodeSpace, a: Chunk, f: &RaceFlags) {
    scope s := d_io.Scope() {
        s.go WindowWriterRun(cs, a, f)
    }
}

WindowObserverCarrier(d_io: Io, xa: u64, xa0: u64, xb: u64, f: &RaceFlags) {
    scope s := d_io.Scope() {
        s.go WindowObserverRun(xa, xa0, xb, f)
    }
}

test "code space: while Write runs on one carrier, another never sees an executable page, written or not, other than RX" (sys: &System) {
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
    xa0 := a.chunk.Base()
    xa := xa0 + Trunc[u64](CodeChunkBytes) - Trunc[u64](CodePageBytes())
    xb := b.chunk.Base()
    f := RaceFlags.New()
    scope sh := sys.io.Scope() {
        sh.go WindowWriterCarrier(runtime.Dedicated(sys.io), &cs, a.chunk, &f)
        for _ in 0..2 {
            sh.go WindowObserverCarrier(runtime.Dedicated(sys.io), xa, xa0, xb, &f)
        }
    }
    // acquire; pairs with the tasks' AcqRel FetchAdd
    Assert(f.errors.Load(atomic.Acquire) == 0)
    cs.Release()
}
