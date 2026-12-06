// Why: Publishes `CodeMapSnapshot` updates into an un-unmapped ring reservation so stack walkers and fault filters look up JIT PCs lock-free.
// What: `CodeMapAreaBytes`, `SnapshotMark`, `PreparedCodeMap` (`Finish`, `Cancel`), `CodeSpaceGuard.PrepareMap`, `CodeSpaceGuard.Publish`, `CodeSpaceGuard.Reclaim`, and `CodeMapLookup`.
// How: Stores each snapshot as `atomic.Atomic[u64]` words in a power-of-two ring buffer and pairs a single release head store with a seqlock-style head recheck and acquire/release fences in `SnapshotRing.Search`.

import std.atomic
import std.raw

// Every word of the area is an `atomic.Atomic[u64]`, written by one relaxed store and read by one relaxed load: a
// reader races the next publications by design, and Mk defines a racing access, and orders it by a fence, only for
// atomics (`doc/memory.md:2027@cc2eefa1`, `doc/std/atomic.md:636-640@cc2eefa1`). A plain load there would be the
// compiler's to repeat, so a count could pass its bound and then be loaded again for the search.
// The ring is a process global, not the root task's, because "never unmapped" outlives an engine: a fault filter or a
// host thread may still read a stale snapshot while an engine ends, and a later engine reuses the same area.

/// The snapshot area's size: address space reserved at the process's first preparation, committed as the ring first
/// reaches each page (a target). A snapshot of n ranges takes 8 + 24 n bytes, and the ring holds the current snapshot
/// while the next is written, and skips a tail too short for the next, so it always takes a snapshot of a third of it:
/// some 3.7 million ranges.
export const CodeMapAreaBytes: u64 = 268_435_456

// A snapshot in the ring: its range count, one word, then three words a range: start, end, and the code index in the
// low half and the cluster id in the high half of the third. One width for every word, so no access mixes widths
// (`doc/memory.md:2026@cc2eefa1`).
const SnapshotHeaderBytes: u64 = 8
const RangeWords: int = 3
const RangeBytes: u64 = 24

// Positions stop at 2^63, so neither a snapshot's end nor the head (1 + its position) can wrap. A position grows by
// less than twice the bytes each publication writes (the snapshot and a skipped tail shorter than it), so the limit
// takes 2^62 bytes of copies; a publication that would end past it is `CodeSpaceFull`, never a wrap.
const RingPositionLimit: u64 = 0x8000_0000_0000_0000

// The process-wide published code-map snapshot ring, never released.
var CodeMap: SnapshotRing = SnapshotRing.New(CodeMapAreaBytes)

/// Where a published snapshot starts in the ring: every byte before it belongs to snapshots that snapshot replaced.
/// Plain; its field is private, so it comes only from a finished publication.
export struct SnapshotMark {
    pos: u64
}

// A ring of code-map snapshots in one area of `cap` bytes. Positions are monotonic byte counts, so a position names
// one snapshot for the life of the process; its offset in the area is `pos & (cap - 1)`, `cap` being a power of two
// (and at most 2^28, so no position sum below `RingPositionLimit` wraps). Reads are lock-free; every store to the ring
// is made under `area`'s lock, a leaf, which is taken only under the process code-space lock (`CodeSpaceGuard.PrepareMap`
// and `Reclaim`), by `CodeSpace.Release`, which owns the code space and so excludes every holder of that lock, or in
// the ring's own tests.
linear struct SnapshotRing {
    // 1 + the published snapshot's position, or 0 for none.
    published: atomic.Atomic[u64]
    // The area's address, 0 until the first preparation reserves it; it never changes after.
    base: atomic.Atomic[u64]
    // One past the area's last committed byte, 0 before; it only grows.
    limit: atomic.Atomic[u64]
    // The area's size, a power of two: CodeMapAreaBytes, smaller only in tests of the ring.
    cap: u64
    // lock code-map area lock
    area: atomic.Spin[SnapshotArea]
}

// The ring's placement state, behind its lock.
linear struct SnapshotArea {
    res: ?Reservation
    // Bytes of the area committed, from offset 0; `limit` is its published copy.
    committed: u64
    // The next position to hand out, and the first one not handed back.
    write_pos: u64
    free_pos: u64
}

// The exact ring and position reserved by preparation, held under its area lock until finish or cancellation.
linear view struct PreparedSnapshot {
    head: &atomic.Atomic[u64]
    // lock code-map area lock
    area: atomic.SpinGuard[SnapshotArea]
    start: u64
    end: u64
}

/// A copied code-map snapshot awaiting publication. Holds the snapshot-area leaf lock and exclusively borrows the
/// process code-space guard until `Finish` or `Cancel`. While pending, perform only work that takes no lock and
/// does not suspend.
export linear view struct PreparedCodeMap {
    space: mut CodeSpaceGuard
    snapshot: PreparedSnapshot
}

// A snapshot as a reader holds it: its ranges' words in the ring and their count, bounded by the committed area. Each
// word is read by one relaxed load, since a later publication may write it during the read; only `Search`'s check
// says whether what was read is one snapshot.
view struct RingSnapshot {
    words: []atomic.Atomic[u64]
    n: int
}

SnapshotRing.New(cap: u64): SnapshotRing {
    return SnapshotRing(
        published: atomic.Atomic[u64].New(0),
        base: atomic.Atomic[u64].New(0),
        limit: atomic.Atomic[u64].New(0),
        cap: cap,
        area: atomic.Spin[SnapshotArea].New(SnapshotArea(res: none, committed: 0, write_pos: 0, free_pos: 0)),
    )
}

/// Copies `snap` into its reserved snapshot area without publishing it. Fails with `CodeSpaceFull`
/// when the ring has no room until earlier snapshots are handed back (or the position limit is reached for good),
/// and with the OS's error when the area cannot be reserved or committed, or a write window left protection
/// unverified. `Unsupported` after a region-init hold. Fresh mode also requires every
/// range to lie in pages sealed after a successful write in this space; the installer checks the actual bytes of
/// each item it prepared. A refusal leaves the published map and available ring positions unchanged.
/// O(n); the area is reserved once and committed as needed.
export CodeSpaceGuard.PrepareMap(mut self, snap: &CodeMapSnapshot): CodeSpaceError!PreparedCodeMap from self {
    try self.CheckMap(snap)
    snapshot := try CodeMap.Prepare(snap)
    return PreparedCodeMap(space: mut *self, snapshot: snapshot)
}

/// Publishes `snap` as the code map. Has the validation, failures, and cost of `PrepareMap`.
export CodeSpaceGuard.Publish(&self, snap: &CodeMapSnapshot): CodeSpaceError!SnapshotMark {
    try self.CheckMap(snap)
    prepared := try CodeMap.Prepare(snap)
    return prepared.Finish()
}

// Both publication forms check the same live space before taking the leaf lock.
CodeSpaceGuard.CheckMap(&self, snap: &CodeMapSnapshot): CodeSpaceError!void {
    try self.CheckWritable()
    pool := self.g.Ref()
    if pool.fresh_pages && !pool.HasSealedRanges(snap.ranges) {
        fail RangeError
    }
}

/// Makes the copied map current with one head release store and ends the preparation. O(1), infallible.
export PreparedCodeMap.Finish(self): SnapshotMark {
    PreparedCodeMap(space: _, snapshot) := self
    return snapshot.Finish()
}

/// Ends the preparation and returns its ring capacity without changing the published map. O(1).
export PreparedCodeMap.Cancel(self) {
    PreparedCodeMap(space: _, snapshot) := self
    snapshot.Cancel()
}

/// Hands back every snapshot `mark`'s snapshot replaced: call it once a safepoint epoch has passed since that snapshot's
/// publication, so no agent can still hold an older one. Under the code-space lock. O(1).
export CodeSpaceGuard.Reclaim(&self, mark: SnapshotMark) {
    _ = self
    CodeMap.Reclaim(mark)
}

/// Returns the range of the published code map holding `pc`, or none: lock-free, for stack walkers and the
/// fault filter. O(log n); allocates nothing, takes no lock. The answer is from a snapshot that was current
/// while it was read; an agent's stays valid until it passes a safepoint, and the fault filter may act on a
/// stale one, since a freed range has no running frame.
export CodeMapLookup(pc: u64): ?CodeRange {
    return CodeMap.Lookup(pc)
}

// The lookup: one acquire load of the head, then `Search` over that snapshot alone. It retries when revalidation
// observes a newer publication or retirement.
SnapshotRing.Lookup(&self, pc: u64): ?CodeRange {
    for {
        h := self.Head()
        if h == 0 {
            return none
        }
        snap := self.SnapshotAt(h)
        got := self.Search(h, &snap, pc)
        if got.valid {
            return got.found
        }
    }
}

// The published word: 1 + the current snapshot's position, or 0 for none.
SnapshotRing.Head(&self): u64 {
    // acquire; pairs with the release store in PreparedSnapshot.Finish: the snapshot's words, base and limit are seen
    return self.published.Load(atomic.Acquire)
}

// The search of `snap`, the snapshot at published word `h`, and whether it is valid: `h` is still the published word
// after it. The argument, for a search that read a word some later preparation P wrote: P's bytes lie over `h`'s only
// once `h`'s snapshot was replaced and handed back, and both happen under the area lock before P takes it (`Reclaim`
// clamps to the current snapshot, `Retire` stores 0 first), so a head store after `h`'s happens before P's release
// fence. The relaxed load that read P's word makes that fence synchronize with the acquire fence below (C++20
// [atomics.fences]; `doc/std/atomic.md:636-640@cc2eefa1`), so the load after it sees that head store or a later one,
// and every head stored after `h`'s is 0 or a larger position: never `h`. So `valid` means every word read since
// `SnapshotAt` was `h`'s own.
SnapshotRing.Search(&self, h: u64, snap: &RingSnapshot, pc: u64): (found: ?CodeRange, valid: bool) {
    found := snap.Lookup(pc)
    // acquire fence; pairs with the release fence in SnapshotRing.Prepare through a word that preparation wrote,
    // even if the preparation was later canceled
    atomic.Fence(atomic.Acquire)
    // relaxed; ordered after the search's loads by the fence above
    return (found: found, valid: self.published.Load(atomic.Relaxed) == h)
}

// The snapshot at published word `h` (non-zero), its words bounded by the committed area, so a search of it reads
// only committed memory however stale `h` is.
SnapshotRing.SnapshotAt(&self, h: u64): RingSnapshot {
    // relaxed; stored once, before the first head store, which the caller's acquire load of the head read after
    base := self.base.Load(atomic.Relaxed)
    // relaxed; it only grows, and it covered `h`'s snapshot before the head store the caller read
    limit := self.limit.Load(atomic.Relaxed)
    at := base + ((h - 1) & (self.cap - 1))
    // `h`'s count was committed before its head store and nothing is decommitted, so `at < limit`; checked anyway.
    words := if limit > at { (limit - at) >> 3 } else { 0 }
    unsafe "invariant: [at, at + 8 words) is committed area memory, 8-aligned, and the area is never unmapped, so a slice of its words stays valid however stale h is; established by: SnapshotRing.Prepare's placement and EnsureArea's commit before h's head store, and limit only growing" {
        return RingSnapshot.Over(raw.Slice(raw.FromAddr[atomic.Atomic[u64]](Trunc[uint](at)), Trunc[int](words)))
    }
}

// The snapshot whose count is `area`'s first word: the count is loaded once and bounded by the words after it. A
// current snapshot's count always fits; a reused one's may be any word, whose search `Search` refuses, so a count past
// the area is taken as 0, and the search stays inside the area whatever the words hold.
RingSnapshot.Over(area: []atomic.Atomic[u64]): RingSnapshot from area {
    if area.Len() == 0 {
        return RingSnapshot(words: area, n: 0)
    }
    room := Trunc[u64](area.Len() - 1)
    // relaxed; the count's one load, bounded below before any use
    count := area[0].Load(atomic.Relaxed)
    n := if count <= room && count * 3 <= room { Trunc[int](count) } else { 0 }
    return RingSnapshot(words: area[1..1 + n * RangeWords], n: n)
}

// The range holding `pc`, or none: binary search over the ring's words. It ends on any
// words, since its bounds are its own: on words written over during it, its answer is anything, and `Search` refuses
// it.
RingSnapshot.Lookup(&self, pc: u64): ?CodeRange {
    var lo := 0
    var hi := self.n
    for lo < hi {
        mid := lo + ((hi - lo) >> 1)
        // relaxed; each word once (RingSnapshot)
        if self.words[mid * RangeWords].Load(atomic.Relaxed) <= pc {
            lo = mid + 1
        } else {
            hi = mid
        }
    }
    if lo == 0 {
        return none
    }
    r := self.RangeAt(lo - 1)
    if pc < r.end {
        return some(r)
    }
    return none
}

// Range `i` (below `n`): its three words, each loaded once.
RingSnapshot.RangeAt(&self, i: int): CodeRange {
    w := i * RangeWords
    // relaxed; each word once (RingSnapshot)
    start := self.words[w].Load(atomic.Relaxed)
    // relaxed; as above
    end := self.words[w + 1].Load(atomic.Relaxed)
    // relaxed; as above
    tag := self.words[w + 2].Load(atomic.Relaxed)
    return CodeRange(start: start, end: end, code_index: Trunc[u32](tag), cluster_id: Trunc[u32](tag >> 32))
}

// Prepares a copied snapshot, retaining the area lock so no other preparation or reclamation can change its placement.
SnapshotRing.Prepare(&self, snap: &CodeMapSnapshot): CodeSpaceError!PreparedSnapshot from self {
    var g := self.area.Lock()
    span := self.CopySnapshot(g.Mut(), snap) else err {
        g.Unlock()
        fail err
    }
    return PreparedSnapshot(head: &self.published, area: g, start: span.start, end: span.end)
}

SnapshotRing.CopySnapshot(&self, a: mut SnapshotArea, snap: &CodeMapSnapshot): CodeSpaceError!(start: u64, end: u64) {
    ranges := snap.ranges
    count := Trunc[u64](ranges.Len())
    if self.cap < SnapshotHeaderBytes || count > (self.cap - SnapshotHeaderBytes) / RangeBytes {
        fail CodeSpaceFull
    }
    need := SnapshotHeaderBytes + count * RangeBytes
    start := try a.Place(need, self.cap)
    off := start & (self.cap - 1)
    base := try self.EnsureArea(a, off + need)
    // release fence; pairs with the acquire fence in SnapshotRing.Search: a reader whose relaxed load reads a word
    // written below then sees the head stores made before this fence, so never the head of a snapshot these words
    // replace
    atomic.Fence(atomic.Release)
    WriteSnapshot(base + off, ranges)
    return (start: start, end: start + need)
}

PreparedSnapshot.Finish(self): SnapshotMark {
    PreparedSnapshot(head, area, start, end) := self
    var g := area
    g.Mut().write_pos = end
    // release; pairs with the acquire load in SnapshotRing.Head: the words written above, base and limit
    // Place proved start < end <= RingPositionLimit, so adding one does not wrap.
    head.Store(start +% 1, atomic.Release)
    g.Unlock()
    return SnapshotMark(pos: start)
}

PreparedSnapshot.Cancel(self) {
    PreparedSnapshot(head: _, area, start: _, end: _) := self
    // Neither ring position changed. Unpublished words and any newly committed pages can be reused.
    area.Unlock()
}

// Hands back the bytes before `mark`, never past the published snapshot, which readers may hold.
SnapshotRing.Reclaim(&self, mark: SnapshotMark) {
    var g := self.area.Lock()
    defer g.Unlock()
    a := g.Mut()
    // relaxed; the head is stored only under this lock, which orders it
    h := self.published.Load(atomic.Relaxed)
    current := if h == 0 { a.write_pos } else { h - 1 }
    p := if mark.pos < current { mark.pos } else { current }
    if p > a.free_pos {
        a.free_pos = p
    }
}

// Unpublishes the map at an engine's end (`CodeSpace.Release`) and hands back every snapshot. An overlapping lookup
// can return the old snapshot if it still sees that head and reads its original words. If it reads a reused word,
// the fences in `Prepare` and `Search` make it observe this retirement or a newer publication. The next publication
// starts at or after the write position, and the area remains committed across retirement.
SnapshotRing.Retire(&self) {
    var g := self.area.Lock()
    defer g.Unlock()
    // release; pairs with the acquire load in SnapshotRing.Head: a reader after this finds no map
    self.published.Store(0, atomic.Release)
    a := g.Mut()
    a.free_pos = a.write_pos
}

// The position for a snapshot of `need` bytes: the write position, or the next lap's start when the ring's tail is
// too short, since a snapshot is contiguous. `CodeSpaceFull` when that would reach a byte not handed back, or end past
// `RingPositionLimit`; `write_pos` never passes the limit, so none of these sums wraps.
SnapshotArea.Place(&self, need: u64, cap: u64): CodeSpaceError!u64 {
    if need > cap {
        fail CodeSpaceFull
    }
    var start := self.write_pos
    tail := cap - (start & (cap - 1))
    if need > tail {
        start += tail
    }
    end := start + need
    if end > RingPositionLimit || end - self.free_pos > cap {
        fail CodeSpaceFull
    }
    return start
}

// Reserves the area at the first preparation and commits it up to `end` bytes, publishing `base` and `limit` for the
// head's release store to carry; returns the base.
SnapshotRing.EnsureArea(&self, a: mut SnapshotArea, end: u64): CodeSpaceError!u64 {
    if a.res.IsNone() {
        r := Reservation.ReserveRegion(self.cap) else err {
            fail AsCodeSpaceError(err)
        }
        // relaxed; readers see it through the head's release store in PreparedSnapshot.Finish
        self.base.Store(r.Base(), atomic.Relaxed)
        var fresh: ?Reservation = some(r)
        Swap(mut a.res, mut fresh)
        // The area was none (checked above), so `fresh` now holds none.
        if old := fresh {
            old.Release()
        }
    }
    if r := &a.res {
        if end > a.committed {
            to := (end + PageBytes - 1) & ~(PageBytes - 1)
            r.Commit(a.committed, to - a.committed) else err {
                fail AsCodeSpaceError(err)
            }
            a.committed = to
            // relaxed; readers see it through the head's release store, and since it only grows, a stale reader's
            // bound is never above committed memory
            self.limit.Store(r.Base() + to, atomic.Relaxed)
        }
        return r.Base()
    }
    // Unreachable: the reservation was made above.
    fail RangeError
}

// Writes the snapshot of `ranges` at `at`, not yet published.
WriteSnapshot(at: u64, ranges: []CodeRange) {
    words := 1 + ranges.Len() * RangeWords
    unsafe "invariant: [at, at + 8 words) is committed area memory, 8-aligned, that no snapshot not handed back uses; established by: SnapshotArea.Place, EnsureArea, and every size and position being a multiple of 8" {
        EncodeSnapshot(raw.Slice(raw.FromAddr[atomic.Atomic[u64]](Trunc[uint](at)), words), ranges)
    }
}

// The ring's encoding of `ranges` into `words` (1 + 3 n of them), each word by one relaxed store: ordered after
// `Prepare`'s release fence, which pairs with `Search`'s acquire fence, and before the head's release store.
EncodeSnapshot(words: []atomic.Atomic[u64], ranges: []CodeRange) {
    // relaxed; ordered by the fences named above
    words[0].Store(Trunc[u64](ranges.Len()), atomic.Relaxed)
    var w := 1
    for r in ranges {
        // relaxed; as the count's
        words[w].Store(r.start, atomic.Relaxed)
        // relaxed; as the count's
        words[w + 1].Store(r.end, atomic.Relaxed)
        // relaxed; as the count's
        words[w + 2].Store(u64(r.code_index) | (u64(r.cluster_id) << 32), atomic.Relaxed)
        w += RangeWords
    }
}
