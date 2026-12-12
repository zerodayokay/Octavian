// Why: all GC pauses must scan every root source and rewrite moved references uniformly without holding interface values or duplicating VM stack walks.
// What: RootKind, RootWords, RootSource, ScanScope, ScanSource, TrustedRemembered, ScanPending, ScanVmStack, Forwarding, and root-number helpers.
// How: uses static RootSource/RootWords bounds, packs root locations as (range << 24) | index so dynamic ranges never shift neighbors, maintains TrustedRemembered with per-range scan-all overflow bits, and delegates stack walking to stack.WalkRoots.

import cage
import cx
import stack
import trusted
import word

// Root scanners: one scanner per root kind, each handing every root word it holds to a `RootWords` visitor,
// handing every root word it holds to a `RootWords` visitor, which returns the word to keep (a moving collector returns
// the moved cell's word, CT3.5's rewrite in place). The VM stack, native frames and the temporaries a native or a
// runtime scope frame reserves in its own frame (CT1.1: cell 3 counts them) come through the one stack walk,
// `stack.WalkRoots`, never a second walk. The holders above oct_heap (realm records, the job queue,
// property cells, host-held values, the handle scopes and the `Global` table) are one `RootSource` the agent's setup
// builds over all of them: a bound, so the collector calls it statically without interface values.
// Its root words are numbered by range: `(range << 24) | index`, one kind per range, so a holder
// whose length changes (the job queue grows and drains) never shifts another holder's numbers, and a scanner skips a
// whole range with one call. A trusted record that stores a nursery reference lists its word's number in the trusted
// remembered list, which a nursery collection scans instead of the realm and trusted ranges (RT1); a range the list
// cannot hold (full, out of memory, an index past 24 bits) gets its scan-all bit, and the next nursery collection
// scans it whole. The source's `RewriteIndexes` is RT1's rewrite hook for every holder of cage indexes outside traced
// fields it keeps.

/// Root kinds, one scanner each. `Remembered` is the barrier's (`oct_heap.barrier`
/// `ScanRemembered`, cells rather than words) and is counted by the census beside the word kinds.
export enum RootKind {
    /// VM-stack cells of Lumen frames and of native-kind frames, their reserved temporaries included (CT1.1).
    VmStack
    /// Handle slots of `Roots` scopes.
    Handles
    /// The `Global` table.
    Globals
    /// `cx.pending`.
    Pending
    /// The realm records of the agent's realms (intrinsics, the subspace table).
    Realm
    /// Trusted-space records that hold value words (queues, side records, agent-local shapes' prototypes).
    Trusted
    /// Pinned, immutable shape prototypes. Visited only for marking and full-scope verification.
    MarkingOnly
    /// The remembered set and the cells of dirty blocks (nursery collections only, BR3).
    Remembered
}

/// The census's index of the kind.
export RootKind.Index(self): int {
    return match self {
        .VmStack { 0 }
        .Handles { 1 }
        .Globals { 2 }
        .Pending { 3 }
        .Realm { 4 }
        .Trusted { 5 }
        .MarkingOnly { 5 }
        .Remembered { 6 }
    }
}

/// True for the kinds a nursery collection reaches only through the trusted remembered list (RT1).
export RootKind.IsTrustedRoot(self): bool {
    return self == RootKind.Realm || self == RootKind.Trusted
}

/// A scanner's visitor of root words (RT1): `Word` gets each root word of kind `kind` and returns the word the root
/// keeps, `w` itself unless the visitor moves its cell.
export interface RootWords {
    /// Visits root word `w` of kind `kind`; returns the word to store back.
    Word(mut self, kind: RootKind, w: word.Value): word.Value
}

/// The low bits of a root number that hold the index inside its range.
export const RootIndexBits: u32 = 24
/// The largest index a range can number; a longer range is scanned only up to it, and an index past it is listed by
/// the range's scan-all bit.
export const RootIndexMask: u32 = (u32(1) << RootIndexBits) -% 1
/// The largest range number (8 bits above the index).
export const RootRangeMax: u32 = 0xFF

/// Root number of word `i` of range `r`: `(r << 24) | i`. The caller keeps `r <= RootRangeMax` and
/// `i <= RootIndexMask` (`TrustedRemembered.Add` checks both).
export RootNumber(r: u32, i: u32): u32 {
    return (r << RootIndexBits) | i
}

/// The range of root number `n`.
export RootRange(n: u32): u32 {
    return n >> RootIndexBits
}

/// The index of root number `n` inside its range.
export RootIndex(n: u32): u32 {
    return n & RootIndexMask
}

/// The agent's root holders above `oct_heap` as one bound: root words in ranges 0..RangeCount, each
/// range of one kind and numbered `RootNumber(range, index)` for index 0..RangeLen, and the rewrite hook of the cage
/// indexes they keep outside traced fields. A range's length may change between collections (a queue grows and
/// drains); the numbers of the other ranges never do. A word may be any value word; only references are roots.
export interface RootSource {
    /// The number of ranges (at most `RootRangeMax + 1`), fixed for the source's life.
    RangeCount(&self): u32
    /// Range `r`'s length now (words past `RootIndexMask` are never scanned).
    RangeLen(&self, r: u32): u32
    /// Range `r`'s kind, shared by every word of it.
    RangeKind(&self, r: u32): RootKind
    /// Root word `n` (`RootNumber(r, i)` with `i < RangeLen(r)`).
    LoadRoot(&self, n: u32): word.Value
    /// Rewrites root word `n`.
    StoreRoot(mut self, n: u32, w: word.Value)
    /// RT1's rewrite hook: rewrites every cage index the holders keep outside traced fields through `fw.Resolve`.
    /// Called by a moving collection after every moved cell has its forwarding word, before from-space is freed.
    RewriteIndexes(mut self, fw: &Forwarding)
}

/// Which pause or verification a scan serves. Nursery uses the trusted remembered list in place of
/// the realm and trusted ranges. Full marking and verification include the immutable shape prototypes. Evacuation
/// rewrites moving roots.
export enum ScanScope {
    Nursery
    Full
    Evacuation
}

/// Whether the scanner for `which` directly visits a range of this kind.
export RootKind.InScope(self, which: ScanScope): bool {
    return match which {
        .Nursery { self != RootKind.MarkingOnly && !self.IsTrustedRoot() }
        .Full { true }
        .Evacuation { self != RootKind.MarkingOnly }
    }
}

/// The source's scanner: every root word of `which` scope, with one kind call to skip an excluded range.
/// Immutable marking roots are visited without writing them back. Returns the words visited.
export ScanSource[S: RootSource, V: RootWords](s: mut S, which: ScanScope, v: mut V): u64 {
    nr := s.RangeCount()
    var visited: u64 = 0
    var r: u32 = 0
    for r < nr {
        k := s.RangeKind(r)
        if k.InScope(which) {
            visited = visited +% ScanWholeRange(mut *s, r, k, mut *v)
        }
        r = r +% 1
    }
    return visited
}

/// Every word of range `r` (kind `k`) through the visitor, up to `RootIndexMask`. Returns the words visited.
ScanWholeRange[S: RootSource, V: RootWords](s: mut S, r: u32, k: RootKind, v: mut V): u64 {
    len := RangeLenClamped(&*s, r)
    var i: u32 = 0
    for i < len {
        VisitSourceWord(mut *s, RootNumber(r, i), k, mut *v)
        i = i +% 1
    }
    return u64(len)
}

/// Range `r`'s length, held to the indexes a root number can hold.
RangeLenClamped[S: RootSource](s: &S, r: u32): u32 {
    len := s.RangeLen(r)
    return if len > RootIndexMask { RootIndexMask +% 1 } else { len }
}

/// One root word of the source through the visitor.
VisitSourceWord[S: RootSource, V: RootWords](s: mut S, n: u32, k: RootKind, v: mut V) {
    w := s.LoadRoot(n)
    nw := v.Word(k, w)
    if k != RootKind.MarkingOnly && nw != w {
        s.StoreRoot(n, nw)
    }
}

/// Maximum entries the trusted remembered list holds before a range's further adds set its scan-all bit: 64 KiB
/// of numbers. A target, not measured.
export const TrustedRememberedCap: int = 16_384

/// The trusted remembered list: the numbers of the source's realm and trusted words that may name a
/// nursery cell, added by the runtime path that stores one, and one scan-all bit
/// per range for the ranges it could not list. Registration never fails and never grows past the cap: a full list, an
/// add that cannot allocate, or an index past 24 bits sets the range's bit, and the next nursery collection scans that
/// range whole. A word listed twice is scanned twice, which rewrites it to the same word; a repeat of the last entry
/// (one young value stored again and again into one holder) is not appended.
export linear view struct TrustedRemembered {
    slots: List[u32]
    /// Bit `RangeBit(r)` set: range `r` is scanned whole by the next nursery collection. Ranges from 63 up share bit
    /// 63, which only scans more.
    scan_all: u64
    // Last contiguous range added by AddPrefix. Its entries live in
    // slots like any other store and are valid only until Rebuild.
    prefix_range: u32
    prefix_end: u32
}

/// An empty list in `a`.
export TrustedRemembered.New(a: &Arena): TrustedRemembered from a {
    return TrustedRemembered(slots: List[u32].New(a), scan_all: 0, prefix_range: 0, prefix_end: 0)
}

/// Range `r`'s scan-all bit.
RangeBit(r: u32): u64 {
    return u64(1) << u64(if r > 63 { 63 } else { r })
}

/// Lists word `i` of range `r`; sets the range's scan-all bit where it cannot list it. Never fails.
export TrustedRemembered.Add(mut self, r: u32, i: u32) {
    bit := RangeBit(r)
    if (self.scan_all & bit) != 0 {
        // The whole range is scanned already.
        return
    }
    if r > RootRangeMax || i > RootIndexMask {
        self.scan_all = self.scan_all | bit
        return
    }
    n := RootNumber(r, i)
    k := self.slots.Len()
    if k != 0 && self.slots.Items()[k - 1] == n {
        return
    }
    if k >= TrustedRememberedCap {
        self.scan_all = self.scan_all | bit
        return
    }
    self.slots.Push(n) else {
        self.scan_all = self.scan_all | bit
    }
}

/// Remember every position below end once, even when its contents
/// change repeatedly before the next nursery collection. A rolling
/// queue, for example, may reuse the same short range thousands of
/// times. Switching ranges leaves prior entries in the ordinary list.
export TrustedRemembered.AddPrefix(mut self, r: u32, end: u32) {
    if end == 0 || (self.prefix_range == r && self.prefix_end >= end) || self.ScansWhole(r) {
        return
    }
    if r > RootRangeMax || end > u32(TrustedRememberedCap) {
        self.scan_all = self.scan_all | RangeBit(r)
        return
    }
    if self.prefix_range != r {
        self.prefix_range = r
        self.prefix_end = 0
    }
    for i in self.prefix_end..end {
        self.Add(r, i)
        if self.ScansWhole(r) { return }
    }
    self.prefix_end = end
}

/// The listed words.
export TrustedRemembered.Len(&self): int {
    return self.slots.Len()
}

/// True when the next nursery collection scans range `r` whole.
export TrustedRemembered.ScansWhole(&self, r: u32): bool {
    return (self.scan_all & RangeBit(r)) != 0
}

/// Releases the list.
export TrustedRemembered.Close(self) {
    TrustedRemembered(slots, scan_all, prefix_range: _, prefix_end: _) := self
    _ = scan_all
    _ = slots.Done()
}

/// The trusted remembered list's scanner (RT1, NU2): every word of each realm or trusted range whose scan-all bit is
/// set, then each listed word of the other ranges, by its range's kind. A listed index at or past its range's current
/// length (a queue drained) is skipped. Returns the words visited.
export TrustedRemembered.Scan[S: RootSource, V: RootWords](&self, s: mut S, v: mut V): u64 {
    nr := s.RangeCount()
    var visited: u64 = 0
    if self.scan_all != 0 {
        var r: u32 = 0
        for r < nr {
            k := s.RangeKind(r)
            if self.ScansWhole(r) && k.IsTrustedRoot() {
                visited = visited +% ScanWholeRange(mut *s, r, k, mut *v)
            }
            r = r +% 1
        }
    }
    for n in self.slots.Items() {
        r := RootRange(n)
        if r < nr && !self.ScansWhole(r) {
            k := s.RangeKind(r)
            if k.IsTrustedRoot() && RootIndex(n) < s.RangeLen(r) {
                VisitSourceWord(mut *s, n, k, mut *v)
                visited = visited +% 1
            }
        }
    }
    return visited
}

/// NU4's rebuild of the list after a nursery collection: keeps the listed words that still name a nursery cell (a
/// survivor in a survivor block) and drops the rest; then clears every scan-all bit, listing each word of those ranges
/// that still names a nursery cell (which may set a bit again). Returns how many it holds.
export TrustedRemembered.Rebuild[S: RootSource](mut self, s: &S, bt: &trusted.BlockTable): u32 {
    nr := s.RangeCount()
    whole := self.scan_all
    prefix := self.prefix_range
    end := self.prefix_end
    self.prefix_end = 0
    items := self.slots.ItemsMut()
    var kept := 0
    for j in 0..items.Len() {
        n := items[j]
        r := RootRange(n)
        // Relist a prefix once, including survivors from prior cycles.
        // Otherwise a frequently reused position could accumulate copies.
        if r == prefix && RootIndex(n) < end { continue }
        if r < nr && (whole & RangeBit(r)) == 0 && s.RangeKind(r).IsTrustedRoot() && RootIndex(n) < s.RangeLen(r) && NamesNursery(bt, s.LoadRoot(n)) {
            items[kept] = n
            kept += 1
        }
    }
    self.slots.Truncate(kept)
    self.scan_all = 0
    if whole != 0 {
        self.RelistWhole(s, bt, whole)
    }
    if end != 0 && prefix < nr && (whole & RangeBit(prefix)) == 0 && s.RangeKind(prefix).IsTrustedRoot() {
        len := RangeLenClamped(s, prefix)
        self.RelistWords(s, bt, prefix, if len < end { len } else { end })
    }
    return Trunc[u32](self.slots.Len())
}

/// Lists every word that names a nursery cell in each realm or trusted range whose bit is in `whole`.
TrustedRemembered.RelistWhole[S: RootSource](mut self, s: &S, bt: &trusted.BlockTable, whole: u64) {
    nr := s.RangeCount()
    var r: u32 = 0
    for r < nr {
        if (whole & RangeBit(r)) != 0 && s.RangeKind(r).IsTrustedRoot() {
            self.RelistWords(s, bt, r, RangeLenClamped(s, r))
        }
        r = r +% 1
    }
}

TrustedRemembered.RelistWords[S: RootSource](mut self, s: &S, bt: &trusted.BlockTable, r: u32, len: u32) {
    for i in 0..len {
        if NamesNursery(bt, s.LoadRoot(RootNumber(r, i))) {
            self.Add(r, i)
        }
    }
}

/// True when value word `w` is a reference into a nursery block (one descriptor load, IM2).
export NamesNursery(bt: &trusted.BlockTable, w: word.Value): bool {
    return word.IsReference(w) && IndexInNursery(bt, word.RefIndex(w))
}

/// True when cage index `idx` lies in a nursery block. A block past the committed descriptors is none of ours.
export IndexInNursery(bt: &trusted.BlockTable, idx: u32): bool {
    b := idx >> 12
    return idx != 0 && b < bt.CommittedLen() && bt.LoadStateFlags(b).state == trusted.BlockStateNursery
}

/// `w` with its cage index replaced by `idx`, its tag kept.
export WithIndex(w: word.Value, idx: u32): word.Value {
    return (w & 0xFFFF_FFFF_0000_0000) | u64(idx)
}

/// `cx.pending`'s scanner (RT1).
export ScanPending[V: RootWords](agent_cx: mut cx.Cx, v: mut V): u64 {
    w := agent_cx.pending
    nw := v.Word(RootKind.Pending, w)
    if nw != w {
        agent_cx.pending = nw
    }
    return 1
}

/// The VM stack's scanner (RT1, CT3.4): every traced cell of every Lumen frame and native-kind frame, through the one
/// walk (`stack.WalkRoots`), each cell rewritten in place when the visitor moves its cell. A
/// native's reserved temporaries are in its frame's range (cell 3 counts them), and so are a runtime
/// scope frame's, so neither needs a scanner of its own. Fails when the stacks are inconsistent.
export ScanVmStack[V: RootWords](
    agent_cx: &cx.Cx,
    vs: mut stack.VmStack,
    code_table: &trusted.CodeTable,
    v: mut V,
): stack.WalkError!stack.WalkCounts {
    var adapter := StackWords[V](v: v)
    return try stack.WalkRoots(agent_cx, mut *vs, code_table, mut adapter)
}

/// The adapter from the walk's cell ranges to root words.
view struct StackWords[V: RootWords] {
    v: mut V
}

impl[V: RootWords] stack.RootVisitor for StackWords[V] {
    VmCells(mut self, vs: mut stack.VmStack, lo: u64, hi: u64) {
        var off := lo
        for off < hi {
            w := vs.ReadCell(off)
            nw := self.v.Word(RootKind.VmStack, w)
            if nw != w {
                vs.WriteCell(off, nw)
            }
            off = off +% stack.VmStackCellBytes
        }
    }
}

/// What a moving collection's rewrite hook reads (O6): each moved cell's forwarding word, in from-space, until it is
/// freed.
export view struct Forwarding {
    c: &cage.Cage
    bt: &trusted.BlockTable
}

/// The forwarding view over `c` and `bt`.
export Forwarding.Of(c: &cage.Cage, bt: &trusted.BlockTable): Forwarding from c, bt {
    return Forwarding(c: c, bt: bt)
}

/// Where cell `idx` lives after the collection (O6): its new index when it moved (from the nursery, or from an evacuation
/// candidate in a slice); `idx` when it does not move (elsewhere, or a pinned nursery cell, whose block is promoted in place when it survives); 0 for a nursery cell that
/// died. The hook runs before in-place promotion, while from-space is still nursery.
export Forwarding.Resolve(&self, idx: u32): u32 {
    b := idx >> 12
    if idx == 0 || b >= self.bt.CommittedLen() {
        return idx
    }
    sf := self.bt.LoadStateFlags(b)
    if sf.state == trusted.BlockStateOldPrivate && (sf.flags & trusted.BlockFlagEvacCandidate) != 0 {
        // An evacuation slice (OS10): a moved cell of a candidate block has its forwarding word until the block is
        // freed; a cell that did not move keeps its index.
        gc := self.bt.CellLoadGc(self.c, idx, cage.CellHeaderBytes)
        return if (gc & cage.GcForwarded) != 0 { self.bt.CellLoadShapeId(self.c, idx, cage.CellHeaderBytes) } else { idx }
    }
    if sf.state != trusted.BlockStateNursery {
        return idx
    }
    gc := self.bt.CellLoadGc(self.c, idx, cage.CellHeaderBytes)
    if (gc & cage.GcForwarded) != 0 {
        return self.bt.CellLoadShapeId(self.c, idx, cage.CellHeaderBytes)
    }
    // OCT: a pinned cell is kept by its index; an unreachable pinned cell (only a host or RT2 pins nursery cells, and
    // neither exists before L6) keeps a dead index until its block is swept.
    if (gc & cage.GcPinned) != 0 {
        return idx
    }
    return 0
}
