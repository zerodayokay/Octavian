// Why: the deferred collection request path for Mk callers must trigger collections only at Nursery.RunDue and respect overflow caps and stress flags.
// What: unit tests covering Nursery.Request capacity/overflow behavior, allocation stress clamps, forged-cursor rejection, RunDue flag handling, and marking-only root ranges.
// How: tests attached and unattached nurseries against simulated safepoints and verifies collection triggers, spill-to-old behavior, and integrity flags.

import barrier
import cage
import cx
import oct_platform.vm
import stack
import trusted
import tuning
import word

const TeardownTrustedBytes: u64 = 8_388_608

// Sweeping returns pages for fast reuse. A later agent must not inherit a
// resident cache when a public block prevents this window from being recycled.
test "agent teardown decommits cached blocks exactly once and preserves reacquired blocks" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(sys.arena, mut tbl, 1, TeardownTrustedBytes)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.NewDefault()
    defer bt.Release(&pool)
    var chunks := ChunkPool.New(sys.arena, &c)
    defer chunks.Close()
    a := try chunks.AcquireBlock(&c, &tbl, &pool, mut bt, trusted.BlockStateOldPrivate, 1, 0, none)
    b := try chunks.AcquireBlock(&c, &tbl, &pool, mut bt, trusted.BlockStateOldPrivate, 1, 0, none)
    d := try chunks.AcquireBlock(&c, &tbl, &pool, mut bt, trusted.BlockStateNursery, 1, 0, none)
    Assert(chunks.ReleaseBlock(&c, &tbl, mut bt, d, true, none))
    Assert(chunks.ReleaseBlock(&c, &tbl, mut bt, a, false, none))
    Assert(chunks.ReleaseBlock(&c, &tbl, mut bt, b, false, none))
    again := try chunks.AcquireBlock(&c, &tbl, &pool, mut bt, trusted.BlockStateNursery, 1, 0, none)
    Assert(again == b)
    Assert(chunks.DecommitCachedBlocks(&c, &tbl, &bt) == cage.BlockSize)
    Assert(chunks.DecommitCachedBlocks(&c, &tbl, &bt) == 0)
    Assert(bt.GetDesc(again).state == trusted.BlockStateNursery)
    reused := try chunks.AcquireBlock(&c, &tbl, &pool, mut bt, trusted.BlockStateOldPrivate, 1, 0, none)
    Assert(reused == a)
    Assert(chunks.ReleaseBlock(&c, &tbl, mut bt, reused, false, none))
    Assert(chunks.ReleaseBlock(&c, &tbl, mut bt, again, false, none))
    // Skipping the uncommitted tail to align a whole chunk cannot add charged blocks.
    _ = try chunks.AcquireWholeChunks(&pool, mut bt, 1)
    Assert(chunks.DecommitCachedBlocks(&c, &tbl, &bt) == 2 * cage.BlockSize)
}

// Deferred collection request path tests: under capacity a fresh block and no request; at capacity
// a fresh block and the collection-due flag; past the overflow cap none for a caller that can spill to old space; the
// stress clamps; an unattached nursery; and the frame loop's `RunDue`.

/// The agent pieces the request path takes, and the frame loop's extra pieces for `RunDue`.
view struct Req {
    c: &cage.Cage
    tbl: &vm.ReservationTable
    pool: &trusted.TrustedPool
    bt: mut trusted.BlockTable
    chunks: mut ChunkPool
    agent_cx: mut cx.Cx
    n: mut Nursery
}

/// One allocation reached from Mk code: the fast path's bump, else the request path. `some(0)` stands for a failed
/// request (never a cell: index 0 is the null region's), none for a spill.
Req.Alloc(mut self, size: u64, may_spill: bool): ?u32 {
    if idx := BumpChecked(mut *self.agent_cx, size) {
        return some(idx)
    }
    got := self.n.Request(self.c, self.tbl, self.pool, mut *self.bt, mut *self.chunks, mut *self.agent_cx, size, may_spill) else {
        return some(0)
    }
    return got
}

/// Allocates `count` cells of `size` that never spill; false when one failed or spilled.
Req.Fill(mut self, count: int, size: u64): bool {
    for _ in 0..count {
        got := self.Alloc(size, false) else {
            return false
        }
        if got == 0 {
            return false
        }
    }
    return true
}

test "L-394 request path: under capacity no request, at capacity due, past the overflow cap a spill; unattached is L1's interim" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 8_388_608)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 128)
    defer bt.Release(&pool)
    var chunks := ChunkPool.New(&a, &c)
    defer chunks.Close()
    var agent_cx := cx.NewCx()
    var n := Nursery.New(&a, 3)
    defer {
        _ = n.Release(&c, &tbl, mut bt, mut chunks, mut agent_cx, none)
    }
    n.FixCapacity(8)
    var r := Req(c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, agent_cx: mut agent_cx, n: mut n)
    // A block holds 32 cells of 1 KiB.
    per_block := 32

    // Unattached nursery: strings take blocks past the overflow cap, a spillable cell goes to old space,
    // goes to old space, nothing is ever requested, and the limit stays at the open block's end, so the strings' fast
    // path keeps bumping.
    Assert(!r.n.Attached() && !CollectionDue(&*r.agent_cx))
    Assert(r.Fill(per_block * 17, 1024) && r.n.BlockCount() == 17 && !CollectionDue(&*r.agent_cx))
    Assert(r.Alloc(1024, true).IsNone() && r.n.BlockCount() == 17 && !CollectionDue(&*r.agent_cx))
    Assert(r.Fill(1, 1024) && r.n.BlockCount() == 18 && r.agent_cx.alloc_limit > r.agent_cx.alloc_top)
    Assert(BumpChecked(mut *r.agent_cx, 1024).IsSome() && !CollectionDue(&*r.agent_cx))

    // The next agent nursery starts with no block open.
    agent_cx.alloc_top = 0
    agent_cx.alloc_limit = 0
    var m := Nursery.New(&a, 3)
    defer {
        _ = m.Release(&c, &tbl, mut bt, mut chunks, mut agent_cx, none)
    }
    m.FixCapacity(8)
    var q := Req(c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, agent_cx: mut agent_cx, n: mut m)
    q.n.Attach(&c, mut *q.agent_cx)
    Assert(q.n.Attached() && !CollectionDue(&*q.agent_cx) && q.n.OverflowCapBlocks() == 16)
    // Under the capacity: each full block takes a fresh one, and nothing is due.
    Assert(q.Fill(per_block * 8, 1024) && q.n.BlockCount() == 8 && !CollectionDue(&*q.agent_cx))
    // At the capacity: the next block is still taken, and the collection is due.
    Assert(q.Fill(1, 1024) && q.n.BlockCount() == 9 && CollectionDue(&*q.agent_cx))
    // Up to the overflow cap, blocks are taken; past it a caller that can spill is told to use old space, and one that
    // cannot (a string) still gets a fresh block.
    Assert(q.Fill(per_block * 8 - 1, 1024) && q.n.BlockCount() == 16)
    spilled := q.Alloc(1024, true)
    Assert(spilled.IsNone() && q.n.BlockCount() == 16)
    Assert(q.Fill(1, 1024) && q.n.BlockCount() == 17 && CollectionDue(&*q.agent_cx))
}

test "L-394 request path: gc-every-alloc and gc-every-n request through the clamp, the fast path unchanged" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 8_388_608)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 128)
    defer bt.Release(&pool)
    var chunks := ChunkPool.New(&a, &c)
    defer chunks.Close()
    var agent_cx := cx.NewCx()

    // gc-every-alloc: attaching clamps the limit at the cursor, so every allocation's bump fails and the request path
    // runs; each sets the flag, and each cell still lands in the one open block.
    agent_cx.stress = StressGcEveryAlloc
    var n := Nursery.New(&a, 3)
    defer {
        _ = n.Release(&c, &tbl, mut bt, mut chunks, mut agent_cx, none)
    }
    var r := Req(c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, agent_cx: mut agent_cx, n: mut n)
    r.n.Attach(&c, mut *r.agent_cx)
    first := r.Alloc(32, true) else {
        Assert(false)
        return
    }
    Assert(first != 0 && CollectionDue(&*r.agent_cx) && r.agent_cx.alloc_limit == r.agent_cx.alloc_top)
    Assert(BumpChecked(mut *r.agent_cx, 32).IsNone())
    second := r.Alloc(32, true) else {
        Assert(false)
        return
    }
    Assert(second == first +% 4 && r.n.BlockCount() == 1 && r.agent_cx.alloc_limit == r.agent_cx.alloc_top)

    // gc-every-n: every allocation takes the slow path, and every GcEveryNAllocations-th one sets the flag.
    agent_cx.stress = StressGcEveryN
    // The next agent nursery starts with no block open.
    agent_cx.alloc_top = 0
    agent_cx.alloc_limit = 0
    var m := Nursery.New(&a, 3)
    defer {
        _ = m.Release(&c, &tbl, mut bt, mut chunks, mut agent_cx, none)
    }
    var q := Req(c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, agent_cx: mut agent_cx, n: mut m)
    q.n.Attach(&c, mut *q.agent_cx)
    Assert(q.Fill(Cast[int](tuning.GcEveryNAllocations) - 1, 32) && !CollectionDue(&*q.agent_cx))
    Assert(q.Fill(1, 32) && CollectionDue(&*q.agent_cx) && q.n.BlockCount() == 1)

    // Switching off must reopen the current block without losing the request.
    q.n.SetStress(&c, mut *q.agent_cx, 0)
    Assert(CollectionDue(&*q.agent_cx) && q.agent_cx.alloc_top < q.agent_cx.alloc_limit)
    q.agent_cx.collect_due = 0
    Assert(q.Fill(1, 32) && !CollectionDue(&*q.agent_cx))
    limit := q.agent_cx.alloc_limit
    // Switch modes with ample remaining capacity. A raw stress word change
    // would let the next N allocations bypass the request path altogether.
    q.n.SetStress(&c, mut *q.agent_cx, StressGcEveryN)
    Assert(q.agent_cx.alloc_top == q.agent_cx.alloc_limit)
    Assert(q.Fill(Cast[int](tuning.GcEveryNAllocations) - 1, 32) && !CollectionDue(&*q.agent_cx))
    Assert(q.Fill(1, 32) && CollectionDue(&*q.agent_cx) && q.n.BlockCount() == 1)
    q.n.SetStress(&c, mut *q.agent_cx, 0)
    Assert(q.agent_cx.alloc_limit == limit)
    q.agent_cx.collect_due = 0
    q.n.SetStress(&c, mut *q.agent_cx, StressNurseryEverySafepoint)
    Assert(CollectionDue(&*q.agent_cx))
}

test "L-394 request path: with no block open the cursors are overwritten unread; then forged cursors are refused, writing nothing (L1-tail P1)" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 8_388_608)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 128)
    defer bt.Release(&pool)
    var chunks := ChunkPool.New(&a, &c)
    defer chunks.Close()
    var agent_cx := cx.NewCx()

    // Cursors into a block no nursery holds (opened by hand, three cells bumped): a nursery with no block open never
    // reads them, so that block's tail gets no filler; it opens a fresh block of its owner's.
    b0 := try chunks.AcquireBlock(&c, &tbl, &pool, mut bt, trusted.BlockStateNursery, 3, 0, none)
    OpenCursorBlock(&c, mut agent_cx, b0)
    first0 := try BumpAlloc(mut agent_cx, 32)
    _ = try BumpAlloc(mut agent_cx, 32)
    _ = try BumpAlloc(mut agent_cx, 32)
    tail0 := first0 +% 12
    b0_top := u64(agent_cx.alloc_top)
    base := c.ObjBase()
    var n := Nursery.New(&a, 3)
    defer {
        _ = n.Release(&c, &tbl, mut bt, mut chunks, mut agent_cx, none)
    }
    try n.TakeBlock(&c, &tbl, &pool, mut bt, mut chunks, mut agent_cx)
    open := n.OpenBlock()
    start := base +% u64(open) *% cage.BlockSize
    end := start +% cage.BlockSize
    Assert(n.BlockCount() == 1 && open != b0 && bt.GetDesc(open).owner == 3 && u64(agent_cx.alloc_top) == start)
    Assert(c.ReadObjectByte((u64(tail0) << 3) +% cage.OffAux8) == 0)

    // Three cells in the open block; then cursors that are not that block's are refused before any write: another
    // cage base, a limit that is not its end (one across the boundary into the next block among them), a top outside
    // it, and the hand-opened block's own cursors.
    first := try BumpAlloc(mut agent_cx, 32)
    _ = try BumpAlloc(mut agent_cx, 32)
    _ = try BumpAlloc(mut agent_cx, 32)
    tail := first +% 12
    top := u64(agent_cx.alloc_top)
    forged: [8][3]u64 = [
        [base +% cage.BlockSize, top, end],
        [0, top, end],
        [base, top, end -% 8],
        [base, end -% 16, end +% 16],
        [base, end +% 8, end],
        [base, start -% 16, end],
        [base, end -% 16, end +% cage.BlockSize],
        [base, b0_top, base +% (u64(b0) +% 1) *% cage.BlockSize],
    ]
    for f in forged {
        agent_cx.cage_base = f[0]
        agent_cx.alloc_top = Trunc[uint](f[1])
        agent_cx.alloc_limit = Trunc[uint](f[2])
        // TakeBlock is the request path's step once its bump failed, as it does for each of these.
        var refused := false
        n.TakeBlock(&c, &tbl, &pool, mut bt, mut chunks, mut agent_cx) else {
            refused = true
        }
        Assert(refused && n.BlockCount() == 1 && agent_cx.alloc_top == Trunc[uint](f[1]) && agent_cx.alloc_limit == Trunc[uint](f[2]))
    }
    Assert(c.ReadObjectByte((u64(tail) << 3) +% cage.OffAux8) == 0 && c.ReadObjectByte((u64(tail0) << 3) +% cage.OffAux8) == 0)

    // The real cursors: the block is closed with a filler over exactly its unused granules (AL2, IM4), and a fresh
    // block of the same owner opened, where the cell lands.
    agent_cx.cage_base = base
    agent_cx.alloc_top = Trunc[uint](top)
    agent_cx.alloc_limit = Trunc[uint](end)
    try n.TakeBlock(&c, &tbl, &pool, mut bt, mut chunks, mut agent_cx)
    got := try BumpAlloc(mut agent_cx, 32)
    Assert(n.BlockCount() == 2 && n.OpenBlock() != open && n.OpenBlock() != b0)
    Assert(c.ReadObjectByte((u64(tail) << 3) +% cage.OffAux8) == InternalLayoutFillerVar)
    Assert(bt.CellLoadRef32(&c, tail, 16, cage.OffElements) == trusted.GranulesPerBlock -% 12)
    Assert(got == (n.OpenBlock() *% trusted.GranulesPerBlock) && bt.GetDesc(n.OpenBlock()).owner == 3)
}

/// A root source with no words (the agent's holders above oct_heap are oct_exec.runtime's).
struct EmptySource {}

impl RootSource for EmptySource {
    RangeCount(&self): u32 {
        return 0
    }

    RangeLen(&self, r: u32): u32 {
        _ = r
        return 0
    }

    RangeKind(&self, r: u32): RootKind {
        _ = r
        return RootKind.Realm
    }

    LoadRoot(&self, n: u32): word.Value {
        _ = n
        return word.Undefined
    }

    StoreRoot(mut self, n: u32, w: word.Value) {
        _ = n
        _ = w
    }

    RewriteIndexes(mut self, fw: &Forwarding) {
        _ = fw
    }
}

/// Makes a chain exactly one block long, then scavenges it into the last cage block.
CheckLastSurvivorBlock(a: &Arena, n: mut Nursery, p: mut NurseryParts, r: mut NurseryRoots[EmptySource]): AllocError!bool {
    p.agent_cx.stress = 0
    n.Attach(p.c, mut *p.agent_cx)
    elements_layout := u32(TBoundsFirst +% 2)
    // Use four cells of exactly one quarter-block so there is no tail.
    cell_bytes := cage.BlockSize / 4
    // INVARIANT halo-four-cells: each cell must use the nursery, otherwise the test cannot fill a nursery block.
    Assert(cell_bytes <= MediumMaxBytes)
    slots := Trunc[u32]((cell_bytes -% 16) >> 3)
    var first: u32 = 0
    var prev: u32 = 0
    for _ in 0..Cast[int](cage.BlockSize / cell_bytes) {
        idx := try n.AllocCell(p.c, p.tbl, p.pool, mut *p.bt, mut *p.chunks, mut *p.agent_cx, cell_bytes, elements_layout, 0, 0, none)
        if !p.bt.CellInitWord1(p.c, idx, cell_bytes, slots, 0) {
            return false
        }
        for i in 0..slots {
            if !p.bt.CellInitValue(p.c, idx, cell_bytes, 16 +% (u64(i) << 3), word.Undefined) {
                return false
            }
        }
        if prev == 0 {
            first = idx
        } else if !p.bt.CellStoreValue(p.c, prev, cell_bytes, 16, word.EncodeObjectUnchecked(idx)) {
            return false
        }
        prev = idx
    }
    p.bt.EnsureChunkMeta(p.pool, cage.TotalUsableChunks -% 1) else {
        fail OutOfMemory
    }
    last := trusted.DefaultMaxBlocks -% 1
    try p.chunks.free_blocks.Push(FreeBlock(index: last, committed: false))
    p.agent_cx.pending = word.EncodeObjectUnchecked(first)
    p.agent_cx.collect_due = 1
    stats := n.RunDue(a, p, r) else {
        return false
    }
    native_end := Trunc[uint](p.c.ObjBase() +% cage.UsableCageSize)
    return !Flagged(&*p.agent_cx) && u64(stats.copied) == cage.BlockSize / cell_bytes && stats.to_blocks == 1 &&
        n.OpenBlock() == last && n.OpenTop(&*p.agent_cx) == 0 && word.RefIndex(p.agent_cx.pending) == last *% GranulesPerBlock &&
        p.agent_cx.alloc_top == native_end && p.agent_cx.alloc_limit == native_end
}

test "L-394 RunDue: collects only when due and clears the flag; nursery-every-safepoint keeps it set" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 8_388_608)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.NewDefault()
    defer bt.Release(&pool)
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    _ = try RegisterBoundsTypes(&shapes, mut types)
    var chunks := ChunkPool.New(&a, &c)
    defer chunks.Close()
    var old := OldAllocator.New(&a, 3, 1)
    defer old.Close()
    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 3
    var bctx := try barrier.BarrierContext.New(&a, &pool, mut agent_cx)
    defer bctx.Release()
    var ct := try trusted.CodeTable.New(256, 16)
    defer ct.Release()
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var trem := TrustedRemembered.New(&a)
    defer trem.Close()
    var src := EmptySource()
    // The agent's one old-space cycle and private large allocator (H5's NurseryParts; no cycle starts here).
    var cyc := try OldCycle.New(&a, &pool, 3, old.SweepEpoch(), 1024)
    defer cyc.Release()
    var large := LargeAllocator.New(&a, 3, old.SweepEpoch())
    defer large.Close()
    var n := Nursery.New(&a, 3)
    defer {
        _ = n.Release(&c, &tbl, mut bt, mut chunks, mut agent_cx, none)
    }
    n.FixCapacity(8)
    n.Attach(&c, mut agent_cx)
    layouts := Layouts(shapes: &shapes, types: &types)

    // Nothing due: the safepoint does nothing.
    var p := NurseryParts(c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old, bctx: mut bctx, agent_cx: mut agent_cx, layouts: layouts, state: none, cycle: mut cyc, large: mut large)
    var r := NurseryRoots[EmptySource](vs: mut vs, code_table: &ct, source: mut src, trusted_rem: mut trem)
    Assert(n.RunDue(&a, mut p, mut r).IsNone() && n.CollectionCount() == 0)
    // Nine blocks of dead 1 KiB cells make the collection due; the safepoint collects, frees them and clears the flag.
    for _ in 0..(32 * 9) {
        if BumpChecked(mut *p.agent_cx, 1024).IsNone() {
            _ = try n.Request(p.c, p.tbl, p.pool, mut *p.bt, mut *p.chunks, mut *p.agent_cx, 1024, false)
        }
    }
    Assert(CollectionDue(&*p.agent_cx) && n.BlockCount() == 9)
    stats := n.RunDue(&a, mut p, mut r) else {
        Assert(false)
        return
    }
    Assert(stats.from_blocks == 9 && stats.copied == 0 && n.CollectionCount() == 1 && !CollectionDue(&*p.agent_cx) && n.BlockCount() == 0)
    Assert(n.RunDue(&a, mut p, mut r).IsNone() && n.CollectionCount() == 1)

    // nursery-every-safepoint: attaching sets the flag, and every safepoint collects and sets it again.
    p.agent_cx.stress = StressNurseryEverySafepoint
    n.Attach(&c, mut *p.agent_cx)
    Assert(CollectionDue(&*p.agent_cx))
    for _ in 0..3 {
        Assert(n.RunDue(&a, mut p, mut r).IsSome() && CollectionDue(&*p.agent_cx))
    }
    Assert(n.CollectionCount() == 4)
    Assert(try CheckLastSurvivorBlock(&a, mut n, mut p, mut r))

    // Marking-only entries are skipped even if a caller accidentally lists one or saturates the range.
    probe := MarkingSource(len_reads: Cell[u32].New(0), reads: Cell[u32].New(0), stores: 0)
    trem.Add(0, 0)
    Assert(trem.Rebuild(&probe, &*p.bt) == 0)
    trem.Add(0, RootIndexMask +% 1)
    Assert(trem.Rebuild(&probe, &*p.bt) == 0)
    Assert(probe.len_reads.Load() == 0 && probe.reads.Load() == 0)
}

/// A source whose only range should reach marking and the full census. Count length and word reads separately to
/// catch a moving scanner that visits the range but leaves the word unchanged.
struct MarkingSource {
    len_reads: Cell[u32]
    reads: Cell[u32]
    stores: u32
}

impl RootSource for MarkingSource {
    RangeCount(&self): u32 {
        return 1
    }

    RangeLen(&self, r: u32): u32 {
        _ = r
        self.len_reads.Store(self.len_reads.Load() +% 1)
        return 1
    }

    RangeKind(&self, r: u32): RootKind {
        _ = r
        return RootKind.MarkingOnly
    }

    LoadRoot(&self, n: u32): word.Value {
        _ = n
        self.reads.Store(self.reads.Load() +% 1)
        return word.True
    }

    StoreRoot(mut self, n: u32, w: word.Value) {
        _ = n
        _ = w
        self.stores = self.stores +% 1
    }

    RewriteIndexes(mut self, fw: &Forwarding) {
        _ = fw
    }
}

struct MarkingWords {
    visited: u32
}

impl RootWords for MarkingWords {
    Word(mut self, k: RootKind, w: word.Value): word.Value {
        _ = k
        _ = w
        self.visited = self.visited +% 1
        return word.False
    }
}

test "L-412: marking-only source ranges are read only for full scans and never rewritten" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var fl := TrustedRemembered.New(&a)
    defer fl.Close()
    var src := MarkingSource(len_reads: Cell[u32].New(0), reads: Cell[u32].New(0), stores: 0)
    var v := MarkingWords(visited: 0)
    Assert(ScanSource(mut src, ScanScope.Nursery, mut v) == 0)
    Assert(ScanSource(mut src, ScanScope.Evacuation, mut v) == 0)
    fl.Add(0, 0)
    Assert(fl.Scan(mut src, mut v) == 0)
    fl.Add(0, RootIndexMask +% 1)
    Assert(fl.Scan(mut src, mut v) == 0)
    Assert(src.len_reads.Load() == 0 && src.reads.Load() == 0 && v.visited == 0)
    Assert(ScanSource(mut src, ScanScope.Full, mut v) == 1)
    Assert(src.len_reads.Load() == 1 && src.reads.Load() == 1 && v.visited == 1 && src.stores == 0)
}
