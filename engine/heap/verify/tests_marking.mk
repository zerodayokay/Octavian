// Why: verifies old-space concurrent/incremental marking, SATB rescan fallbacks, assist pacing, and range barriers under stress modes.
// What: tests for `marking-always` with `nursery-every-safepoint`, `tiny-reserve` rescan fallbacks, `OS1`/`OS13` assist charging, and `BarrierRangeValue`/`BarrierRangeRef32`.
// How: runs synthetic object graphs through old-space cycles and checks `CheckMarked`, `walk`, and `CheckRemembered` after every cycle.

import barrier
import cage
import cx
import halo
import oct_platform.vm
import stack
import trusted
import word

/// The old-space cycle's steps through the test agent's parts (tests_nursery.mk's `Gc`).
Gc.Drive(mut self): bool {
    var p := halo.NurseryParts(c: self.c, tbl: self.tbl, pool: self.pool, bt: mut *self.bt, chunks: mut *self.chunks, old: mut *self.old, bctx: mut *self.bctx, agent_cx: mut *self.agent_cx, layouts: self.layouts, state: none, cycle: mut *self.cycle, large: mut *self.large)
    var r := halo.NurseryRoots[TestSource](vs: mut *self.vs, code_table: self.ct, source: mut *self.src, trusted_rem: mut *self.trem)
    return self.n.DriveOldSpace(self.a, mut p, mut r)
}

/// OS2 step 1.
Gc.StartOld(mut self): bool {
    var p := halo.NurseryParts(c: self.c, tbl: self.tbl, pool: self.pool, bt: mut *self.bt, chunks: mut *self.chunks, old: mut *self.old, bctx: mut *self.bctx, agent_cx: mut *self.agent_cx, layouts: self.layouts, state: none, cycle: mut *self.cycle, large: mut *self.large)
    var r := halo.NurseryRoots[TestSource](vs: mut *self.vs, code_table: self.ct, source: mut *self.src, trusted_rem: mut *self.trem)
    return self.n.StartMarking(self.a, mut p, mut r)
}

/// OS2 step 2 with a budget of cells: true when the worklist is empty.
Gc.MarkSome(mut self, budget: u64): bool {
    var p := halo.NurseryParts(c: self.c, tbl: self.tbl, pool: self.pool, bt: mut *self.bt, chunks: mut *self.chunks, old: mut *self.old, bctx: mut *self.bctx, agent_cx: mut *self.agent_cx, layouts: self.layouts, state: none, cycle: mut *self.cycle, large: mut *self.large)
    return halo.MarkStep(mut p, budget)
}

/// OS2 step 3.
Gc.FinishOld(mut self): bool {
    var p := halo.NurseryParts(c: self.c, tbl: self.tbl, pool: self.pool, bt: mut *self.bt, chunks: mut *self.chunks, old: mut *self.old, bctx: mut *self.bctx, agent_cx: mut *self.agent_cx, layouts: self.layouts, state: none, cycle: mut *self.cycle, large: mut *self.large)
    return halo.FinishMarking(mut p)
}

/// Completes old-space evacuation and sweep steps for the current cycle.
Gc.SweepAll(mut self) {
    var p := halo.NurseryParts(c: self.c, tbl: self.tbl, pool: self.pool, bt: mut *self.bt, chunks: mut *self.chunks, old: mut *self.old, bctx: mut *self.bctx, agent_cx: mut *self.agent_cx, layouts: self.layouts, state: none, cycle: mut *self.cycle, large: mut *self.large)
    var r := halo.NurseryRoots[TestSource](vs: mut *self.vs, code_table: self.ct, source: mut *self.src, trusted_rem: mut *self.trem)
    self.n.FinishCycle(self.a, mut p, mut r)
}

/// A whole cycle (OS11's shape): start, mark, final pause, sweep.
Gc.OldCycle(mut self): bool {
    var p := halo.NurseryParts(c: self.c, tbl: self.tbl, pool: self.pool, bt: mut *self.bt, chunks: mut *self.chunks, old: mut *self.old, bctx: mut *self.bctx, agent_cx: mut *self.agent_cx, layouts: self.layouts, state: none, cycle: mut *self.cycle, large: mut *self.large)
    var r := halo.NurseryRoots[TestSource](vs: mut *self.vs, code_table: self.ct, source: mut *self.src, trusted_rem: mut *self.trem)
    return self.n.RunOldCycle(self.a, mut p, mut r)
}

/// HV1's reachability oracle for the latest marking.
Gc.Oracle(mut self): MarkReport {
    var oi := OracleInput[TestSource](c: self.c, bt: &*self.bt, layouts: self.layouts, agent_cx: mut *self.agent_cx, vs: mut *self.vs, code_table: self.ct, source: mut *self.src)
    rep := CheckMarked(self.a, mut oi, self.cycle.Epoch()) else {
        self.failed = true
        return MarkReport(reachable_old: 0, reachable_young: 0, failures: 1, first: 0, why: Unmarked.None)
    }
    return rep
}

/// An old object of `bytes` with every slot `undefined`, placed by the old allocator (AL4; black while marking, OS7).
Gc.OldObj(mut self, bytes: u64, shape: u32): u32 {
    idx := self.old.AllocOld(self.c, self.tbl, self.pool, mut *self.bt, mut *self.chunks, &*self.agent_cx, bytes, shape, 0, none) else {
        self.failed = true
        return 0
    }
    var off: u64 = 16
    for off < bytes {
        if !self.bt.CellStoreValue(self.c, idx, bytes, off, word.Undefined) {
            self.failed = true
        }
        off = off +% 8
    }
    return idx
}

/// Slot `k` of object `o` of `bytes` through the write barrier (BR1: SATB-logged while marking).
Gc.Put(mut self, o: u32, bytes: u64, k: u64, w: word.Value) {
    if !barrier.WriteBarrierValue(self.c, mut *self.bt, mut *self.bctx, mut *self.agent_cx, o, bytes, 16 +% 8 *% k, w) {
        self.failed = true
    }
}

/// Slot `k` of object `o` of `bytes`.
Gc.Get(&self, o: u32, bytes: u64, k: u64): word.Value {
    return self.bt.CellLoadValue(self.c, o, bytes, 16 +% 8 *% k)
}

/// The cage index root word `i` of the source names.
Gc.RootAt(&self, i: int): u32 {
    return word.RefIndex(self.src.words[i])
}

/// A number word (a small positive double) for test patterns.
Num(i: int): word.Value {
    return Cast[u64](i +% 1) << 20
}

/// What the cycle tests watch between steps: markings seen, oracle failures, walks made.
struct Watch {
    markings: u32
    checked: u32
    walked: u32
    walked_at: u32
    failures: u32
}

/// After each step of the mutator: a marking that just finished gets the oracle (its marks hold until the next start
/// pause, and no old cell has been placed unmarked since), and a finished sweep gets HV1's walk and generational check.
Gc.Watch(mut self, w: mut Watch) {
    m := self.cycle.Markings()
    if m != w.markings {
        w.markings = m
        w.checked = w.checked +% 1
        if !self.Oracle().Ok() {
            w.failures = w.failures +% 1
        }
    }
    if self.cycle.Phase() == halo.PhaseIdle && m != w.walked_at {
        w.walked_at = m
        w.walked = w.walked +% 1
        if !self.HeapOk() {
            w.failures = w.failures +% 1
        }
    }
}

test "L2-05 NU6 and HV1: marking-always with nursery-every-safepoint over object graphs, the oracle after every cycle" (sys: &System) {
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
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    kit := try NewKit(&shapes, mut types)
    try RegisterGcTypes(mut types)
    var chunks := halo.ChunkPool.New(&a, &c)
    defer chunks.Close()
    var old := halo.OldAllocator.New(&a, 1, 1)
    defer old.Close()
    var cyc := try halo.OldCycle.New(&a, &pool, 1, 1, trusted.DefaultMarkWorklistEntries)
    defer cyc.Release()
    var lg := halo.LargeAllocator.New(&a, 1, 1)
    defer lg.Close()
    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    agent_cx.stress = halo.StressMarkingAlways | halo.StressNurseryEverySafepoint
    var bctx := try barrier.BarrierContext.New(&a, &pool, mut agent_cx)
    defer bctx.Release()
    var ct := try trusted.CodeTable.New(256, 16)
    defer ct.Release()
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var trem := halo.TrustedRemembered.New(&a)
    defer trem.Close()
    var n := halo.Nursery.New(&a, 1)
    defer {
        _ = n.Release(&c, &tbl, mut bt, mut chunks, mut agent_cx, none)
    }
    var src := TestSource(words: [word.Undefined; 12], rewrites: 0)
    shape := kit.ShapeFor(ObjBytes)
    var g := Gc(a: &a, c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old, bctx: mut bctx, agent_cx: mut agent_cx, layouts: halo.Layouts(shapes: &shapes, types: &types), vs: mut vs, ct: &ct, src: mut src, trem: mut trem, n: mut n, cycle: mut cyc, large: mut lg, shapes: &shapes, types: &types, failed: false)

    // Four keepers rooted by handles. Each new cell (one in seven placed old, so black while marking, OS7) becomes its
    // keeper's slot 0 through the barrier, the overwritten head SATB-logged (BR1); two in three new cells keep the old
    // head in their slot 1, so short chains live and the cut ones die.
    for j in 0..4 {
        first := g.Obj(shape, 0)
        g.src.words[j] = Obj(first)
    }
    var w := Watch(markings: 0, checked: 0, walked: 0, walked_at: 0, failures: 0)
    for i in 0..30_000 {
        x := if i % 7 == 0 { g.OldObj(ObjBytes, shape) } else { g.Obj(shape, 0) }
        g.Watch(mut w)
        keeper := g.RootAt(i & 3)
        if i % 3 != 0 {
            prev := g.Get(keeper, ObjBytes, 0)
            g.Put(x, ObjBytes, 1, prev)
        }
        g.Put(keeper, ObjBytes, 0, Obj(x))
        if i % 500 == 0 {
            // A pinned young cell, rooted by a `Global`: the next collection promotes its block in place (NU3), so
            // one placed while marking must come out black (OS7).
            pin := g.Obj(shape, cage.GcPinned)
            g.Watch(mut w)
            g.src.words[4 + ((i / 500) & 1)] = Obj(pin)
        }
        if i % 16 == 15 {
            _ = g.Safepoint()
            g.Watch(mut w)
        }
    }
    st := g.cycle.Stats()
    Assert(w.failures == 0 && !g.failed && (g.agent_cx.flags & cx.FlagIntegrity) == 0)
    Assert(w.checked >= 3 && w.walked >= 2 && g.n.CollectionCount() > 1000)
    Assert(st.unsized == 0 && st.traced > 0 && g.bctx.SatbTotalLogged() > 0 && st.freed_blocks +% st.recycled_blocks > 0)
    // The keepers' chains survived every cycle: each head is a cell of this agent's heap.
    for j in 0..4 {
        head := word.RefIndex(g.Get(g.RootAt(j), ObjBytes, 0))
        Assert(head != 0 && g.bt.LoadState(head >> 12) != trusted.BlockStateFree)
    }
}

test "L2-05 BR3: marking-always with tiny-reserve takes the rescan fallback and loses no cell; the oracle's seeded faults" (sys: &System) {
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
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    kit := try NewKit(&shapes, mut types)
    try RegisterGcTypes(mut types)
    var chunks := halo.ChunkPool.New(&a, &c)
    defer chunks.Close()
    var old := halo.OldAllocator.New(&a, 1, 1)
    defer old.Close()
    // A 2-entry worklist, so the marker's own pushes are refused too (BR3's fallback from the marker's side).
    var cyc := try halo.OldCycle.New(&a, &pool, 1, 1, 2)
    defer cyc.Release()
    var lg := halo.LargeAllocator.New(&a, 1, 1)
    defer lg.Close()
    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    agent_cx.stress = halo.StressMarkingAlways | barrier.StressTinyReserve
    // tiny-reserve: one SATB buffer and 1-entry remembered and evacuation sets (CT6.3).
    var bctx := try barrier.BarrierContext.New(&a, &pool, mut agent_cx)
    defer bctx.Release()
    var ct := try trusted.CodeTable.New(256, 16)
    defer ct.Release()
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var trem := halo.TrustedRemembered.New(&a)
    defer trem.Close()
    var n := halo.Nursery.New(&a, 1)
    defer {
        _ = n.Release(&c, &tbl, mut bt, mut chunks, mut agent_cx, none)
    }
    var src := TestSource(words: [word.Undefined; 12], rewrites: 0)
    shape := kit.ShapeFor(ObjBytes)
    fan_bytes: u64 = 64
    fan_shape := kit.ShapeFor(fan_bytes)
    var g := Gc(a: &a, c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old, bctx: mut bctx, agent_cx: mut agent_cx, layouts: halo.Layouts(shapes: &shapes, types: &types), vs: mut vs, ct: &ct, src: mut src, trem: mut trem, n: mut n, cycle: mut cyc, large: mut lg, shapes: &shapes, types: &types, failed: false)

    // Old cells: A and B are roots; A names the fan F (six leaves); B alone names C, and C alone names D; Z is junk.
    xa := g.OldObj(ObjBytes, shape)
    xb := g.OldObj(ObjBytes, shape)
    xc := g.OldObj(ObjBytes, shape)
    xd := g.OldObj(ObjBytes, shape)
    xz := g.OldObj(ObjBytes, shape)
    fan := g.OldObj(fan_bytes, fan_shape)
    for k in 0..6 {
        leaf := g.OldObj(ObjBytes, shape)
        g.Put(fan, fan_bytes, Cast[u64](k), Obj(leaf))
    }
    g.Put(xa, ObjBytes, 0, Obj(fan))
    g.Put(xb, ObjBytes, 0, Obj(xc))
    g.Put(xc, ObjBytes, 0, Obj(xd))
    // B is pushed first and A last, so A is traced first (the worklist is a stack).
    g.src.words[0] = Obj(xb)
    g.src.words[1] = Obj(xa)
    Assert(g.StartOld() && g.cycle.Phase() == halo.PhaseMarking)
    // A is traced (black); then the mutator moves C from B to A: the snapshot's edge B -> C is deleted and logged.
    _ = g.MarkSome(1)
    Assert(g.bt.HasMarkBit(xa) && !g.bt.HasMarkBit(xc))
    g.Put(xa, ObjBytes, 1, Obj(xc))
    g.Put(xb, ObjBytes, 0, word.Undefined)
    // More than a buffer of logged overwrites: with one buffer the flush takes BR3's rescan fallback, C's entry with it.
    for i in 0..2_200 {
        g.Put(fan, fan_bytes, 5, if (i & 1) == 0 { Obj(xz) } else { word.Undefined })
    }
    Assert(g.bctx.SatbRescanFallbackCount() > 0)
    _ = g.MarkSome(0xFFFF_FFFF_FFFF_FFFF)
    Assert(g.FinishOld())
    st := g.cycle.Stats()
    // Both fallbacks were taken and the final pause rescanned their blocks; C and D, reached only through the logged
    // edge and the rescan, are marked: no cell is lost.
    Assert(st.refused > 0 && st.rescanned > 0 && st.unsized == 0)
    Assert(g.bt.HasMarkBit(xc) && g.bt.HasMarkBit(xd))
    rep := g.Oracle()
    Assert(rep.Ok() && rep.reachable_old >= 10)
    g.SweepAll()
    Assert(g.bt.HasStartBit(xd) && g.bt.LoadState(xd >> 12) == trusted.BlockStateOldPrivate)
    Assert(g.HeapOk() && g.Oracle().Ok() && !g.failed)

    // The oracle's seeded faults: a reachable cell's line mark outdated, then its block's mark bits cleared, are each
    // reported.
    line := (xd & (trusted.GranulesPerBlock -% 1)) >> 5
    _ = g.bt.SetLineMark(xd >> 12, line, g.cycle.Epoch() +% 1)
    stale := g.Oracle()
    Assert(stale.failures > 0 && stale.why == Unmarked.LineStale)
    _ = g.bt.SetLineMark(xd >> 12, line, g.cycle.Epoch())
    Assert(g.Oracle().Ok())
    _ = g.bt.ClearMarkBitmap(xd >> 12)
    bad := g.Oracle()
    Assert(bad.failures > 0 && bad.why == Unmarked.MarkClear)
}

/// Initializes the body of a fixed-layout object in a nursery block that may have been reused.
Gc.InitAssistObject(mut self, idx: u32, bytes: u64): bool {
    if !self.bt.CellInitWord1(self.c, idx, bytes, 0, 0) {
        return false
    }
    var off: u64 = 16
    for off < bytes {
        if !self.bt.CellStoreValue(self.c, idx, bytes, off, word.Undefined) {
            return false
        }
        off = off +% 8
    }
    return true
}

test "OS1 and OS13: attached assists charge private placements with bounded progress" (sys: &System) {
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
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    kit := try NewKit(&shapes, mut types)
    try RegisterGcTypes(mut types)
    var chunks := halo.ChunkPool.New(&a, &c)
    defer chunks.Close()
    var old := halo.OldAllocator.New(&a, 1, 1)
    defer old.Close()
    var cyc := try halo.OldCycle.New(&a, &pool, 1, 1, trusted.DefaultMarkWorklistEntries)
    defer cyc.Release()
    var lg := halo.LargeAllocator.New(&a, 1, 1)
    defer lg.Close()
    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    var bctx := try barrier.BarrierContext.New(&a, &pool, mut agent_cx)
    defer bctx.Release()
    var ct := try trusted.CodeTable.New(256, 16)
    defer ct.Release()
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var trem := halo.TrustedRemembered.New(&a)
    defer trem.Close()
    var n := halo.Nursery.New(&a, 1)
    defer {
        _ = n.Release(&c, &tbl, mut bt, mut chunks, mut agent_cx, none)
    }
    var src := TestSource(words: [word.Undefined; 12], rewrites: 0)
    big: u64 = 2056
    big_shape := kit.ShapeFor(big)
    var g := Gc(a: &a, c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old, bctx: mut bctx, agent_cx: mut agent_cx, layouts: halo.Layouts(shapes: &shapes, types: &types), vs: mut vs, ct: &ct, src: mut src, trem: mut trem, n: mut n, cycle: mut cyc, large: mut lg, shapes: &shapes, types: &types, failed: false)
    var pinned_symbols := halo.PinnedSymbolAllocator.New(&a, 1, 1)
    defer pinned_symbols.Close()
    symbol_bytes: u64 = 24
    symbol_shape := kit.ShapeFor(symbol_bytes)
    symbol_count := 8

    // The floor first: an agent with no live old bytes is not due below `OldTriggerMinBytes`.
    for _ in 0..400 {
        _ = g.OldObj(big, big_shape)
    }
    Assert(g.old.AllocatedBytes() < halo.OldTriggerMinBytes && !g.cycle.Due(&*g.old, 0))
    // The rooted chain has enough marking work to observe each assist's exact budget.
    chain_cells := 5000
    var head := g.OldObj(big, big_shape)
    g.src.words[0] = Obj(head)
    for _ in 1..chain_cells {
        nx := g.OldObj(big, big_shape)
        g.Put(nx, big, 0, Obj(head))
        head = nx
        g.src.words[0] = Obj(head)
    }
    Assert(g.OldCycle() && g.cycle.Phase() == halo.PhaseIdle)
    live := g.cycle.LiveAfter()
    Assert(live >= Cast[u64](chain_cells) * big && live < Cast[u64](chain_cells + 100) * big && !g.cycle.Due(&*g.old, 0))
    g.n.Attach(g.c, mut *g.agent_cx)
    // Nursery-only placement above both OS1 thresholds leaves OS1 idle.
    young_cells := (live >> 1) / halo.MediumMaxBytes + 1
    for _ in 0..young_cells {
        young := try g.n.AllocCell(g.c, g.tbl, g.pool, mut *g.bt, mut *g.chunks, mut *g.agent_cx, halo.MediumMaxBytes, kit.ShapeFor(halo.MediumMaxBytes), 0, 0, none)
        Assert(Finish(g.c, &*g.bt, young, halo.MediumMaxBytes))
    }
    Assert(young_cells * halo.MediumMaxBytes > halo.OldTriggerMinBytes && !g.Drive() && g.cycle.Phase() == halo.PhaseIdle)
    // Large placements above both thresholds also leave OS1 idle.
    large_before_bytes := cage.ChunkSize + cage.ChunkSize / 2 + 8
    large_before := try g.large.AllocLarge(g.c, g.tbl, g.pool, mut *g.bt, mut *g.chunks, &*g.agent_cx, large_before_bytes, kit.ShapeFor(large_before_bytes), 0, false, none)
    Assert(Finish(g.c, &*g.bt, large_before, large_before_bytes))
    Assert(large_before_bytes > (live >> 1) && large_before_bytes > halo.OldTriggerMinBytes && !g.cycle.Due(&*g.old, 0))
    Assert(!g.Drive() && g.cycle.Phase() == halo.PhaseIdle)
    // Dedicated private symbol blocks contribute to OS13 only. The start pause snapshots prior placements.
    before_pinned := g.old.AllocatedBytes()
    for _ in 0..symbol_count {
        sym := try pinned_symbols.AllocPinned(g.c, g.tbl, g.pool, mut *g.bt, mut *g.chunks, mut g.old.pinned_credit, &*g.agent_cx, symbol_bytes, symbol_shape, 0, none)
        Assert(g.InitAssistObject(sym, symbol_bytes))
    }
    Assert(g.old.AllocatedBytes() == before_pinned && !g.Drive() && g.cycle.Phase() == halo.PhaseIdle)
    // Unrooted old bytes up to half the live bytes: not due; one cell more: due, and the next slow path starts marking.
    base := g.old.AllocatedBytes()
    for g.old.AllocatedBytes() -% base +% big <= (live >> 1) {
        _ = g.OldObj(big, big_shape)
    }
    Assert(!g.cycle.Due(&*g.old, 0))
    _ = g.OldObj(big, big_shape)
    Assert(g.cycle.Due(&*g.old, 0))
    _ = g.Drive()
    Assert(g.cycle.Phase() == halo.PhaseMarking && (g.agent_cx.barrier_state & barrier.BarrierStatePrivateMark) != 0)
    // marking-always is always due.
    Assert(g.cycle.Due(&*g.old, halo.StressMarkingAlways))

    // A cycle starts with no credit from before its start pause, which reclaimed the nursery.
    trace_base := g.cycle.Stats().traced
    _ = g.Drive()
    Assert(g.cycle.Stats().traced -% trace_base == 32 && g.n.BlockCount() == 0)

    small: u64 = 256
    small_shape := kit.ShapeFor(small)
    small_base := g.old.AllocatedBytes()
    _ = g.OldObj(small, small_shape)
    Assert(g.old.AllocatedBytes() -% small_base == small && g.cycle.Stats().traced -% trace_base == 32)
    _ = g.Drive()
    Assert(g.cycle.Stats().traced -% trace_base == 32 + small / 4)

    // A new block via Request and a fast bump both earn credit after the ordinary header write.
    young_trace := g.cycle.Stats().traced
    old_before_young := g.old.AllocatedBytes()
    requested := try g.n.Request(g.c, g.tbl, g.pool, mut *g.bt, mut *g.chunks, mut *g.agent_cx, small, true)
    first := requested else {
        Assert(false)
        return
    }
    Assert(g.n.InitPlacement(g.c, &*g.bt, first, small, small_shape, 0, 0, 0) && g.InitAssistObject(first, small))
    g.src.words[1] = Obj(first)
    second := try halo.BumpAlloc(mut *g.agent_cx, small)
    Assert(g.n.InitPlacement(g.c, &*g.bt, second, small, small_shape, 0, 0, 0) && g.InitAssistObject(second, small))
    g.src.words[2] = Obj(second)
    pinned := try g.n.AllocCell(g.c, g.tbl, g.pool, mut *g.bt, mut *g.chunks, mut *g.agent_cx, small, small_shape, 0, cage.GcPinned, none)
    Assert(g.InitAssistObject(pinned, small))
    g.src.words[3] = Obj(pinned)
    fourth := g.Alloc(small, small_shape, 0)
    Assert(g.InitAssistObject(fourth, small))
    invalid := g.n.AllocCell(g.c, g.tbl, g.pool, mut *g.bt, mut *g.chunks, mut *g.agent_cx, small + 4, small_shape, 0, 0, none) else {
        0
    }
    Assert(invalid == 0)
    _ = g.Drive()
    Assert(g.cycle.Stats().traced -% young_trace == 4 * small / 4 && g.old.AllocatedBytes() == old_before_young)

    // Survivor copies, pinned promotion and copied promotion add no further assist credit.
    g.agent_cx.collect_due = 1
    survivors := g.RunDue() else {
        Assert(false)
        return
    }
    Assert(survivors.unsized == 0 && survivors.copied == 2 && survivors.pinned == 1 && survivors.promoted == 0)
    Assert(g.src.words[3] == Obj(pinned) && g.old.AllocatedBytes() == old_before_young)
    _ = g.Drive()
    Assert(g.cycle.Stats().traced -% young_trace == 4 * small / 4 + 32)
    g.agent_cx.collect_due = 1
    promotions := g.RunDue() else {
        Assert(false)
        return
    }
    Assert(promotions.unsized == 0 && promotions.promoted == 2 && g.old.AllocatedBytes() -% old_before_young == 2 * small)
    _ = g.Drive()
    Assert(g.cycle.Stats().traced -% young_trace == 4 * small / 4 + 64)

    // A larger burst leaves credit after two capped assists. Refusing collection preserves all of that credit.
    charged := g.cycle.Stats().traced
    _ = g.OldObj(big, big_shape)
    _ = g.OldObj(big, big_shape)
    _ = g.OldObj(small, small_shape)
    g.agent_cx.flags = g.agent_cx.flags | cx.FlagNoCollect
    _ = g.Drive()
    Assert(g.cycle.Stats().traced == charged)
    g.agent_cx.flags = g.agent_cx.flags & (0xFFFF_FFFF ^ cx.FlagNoCollect)
    for i in 1..3 {
        _ = g.Drive()
        Assert(g.cycle.Stats().traced -% charged == Cast[u64](i) * halo.AssistCells)
    }
    burst_cells := (2 * big + small) / 4
    _ = g.Drive()
    Assert(g.cycle.Stats().traced -% charged == burst_cells)
    _ = g.Drive()
    Assert(g.cycle.Stats().traced -% charged == burst_cells + 32 && g.cycle.Phase() == halo.PhaseMarking)

    // With only a new large cell the same path pays down credit from logical bytes, including a partial final batch.
    large_trace := g.cycle.Stats().traced
    old_before_large := g.old.AllocatedBytes()
    large_bytes := halo.MediumMaxBytes + cage.CellHeaderBytes
    large_only := try g.large.AllocLarge(g.c, g.tbl, g.pool, mut *g.bt, mut *g.chunks, &*g.agent_cx, large_bytes, kit.ShapeFor(large_bytes), 0, false, none)
    Assert(Finish(g.c, &*g.bt, large_only, large_bytes))
    full_assists := Cast[int](large_bytes / 4 / halo.AssistCells)
    Assert((large_bytes / 4) % halo.AssistCells != 0)
    for i in 1..(full_assists + 1) {
        _ = g.Drive()
        Assert(g.cycle.Stats().traced -% large_trace == Cast[u64](i) * halo.AssistCells)
    }
    _ = g.Drive()
    Assert(g.cycle.Stats().traced -% large_trace == large_bytes / 4 && g.old.AllocatedBytes() == old_before_large)

    pinned_trace := g.cycle.Stats().traced
    var last_symbol: u32 = 0
    for _ in 0..symbol_count {
        sym := try pinned_symbols.AllocPinned(g.c, g.tbl, g.pool, mut *g.bt, mut *g.chunks, mut g.old.pinned_credit, &*g.agent_cx, symbol_bytes, symbol_shape, 0, none)
        Assert(g.InitAssistObject(sym, symbol_bytes) && g.bt.HasMarkBit(sym))
        last_symbol = sym
    }
    _ = g.Drive()
    Assert(g.cycle.Stats().traced -% pinned_trace == Cast[u64](symbol_count) * symbol_bytes / 4)
    _ = g.Drive()
    Assert(g.cycle.Stats().traced -% pinned_trace == Cast[u64](symbol_count) * symbol_bytes / 4 + 32)
    Assert(g.old.AllocatedBytes() == old_before_large)

    finish_base := g.old.AllocatedBytes()
    for _ in 0..128 {
        if g.cycle.Phase() == halo.PhaseIdle {
            break
        }
        _ = g.Drive()
    }
    Assert(g.cycle.Markings() == 2 && g.cycle.Phase() == halo.PhaseIdle && g.old.AllocatedBytes() == finish_base)
    Assert(g.cycle.FinalRetries() <= halo.MaxFinalRetries)
    Assert(g.bt.HasStartBit(last_symbol) && (g.bt.CellLoadGc(g.c, last_symbol, symbol_bytes) & cage.GcPinned) != 0)
    Assert(g.Oracle().Ok())
    Assert(g.HeapOk() && !g.failed)
}

test "L2-05 BR8: the range barriers under marking-always over arrays of references, HV1 after each cycle" (sys: &System) {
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
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    kit := try NewKit(&shapes, mut types)
    try RegisterGcTypes(mut types)
    var chunks := halo.ChunkPool.New(&a, &c)
    defer chunks.Close()
    var old := halo.OldAllocator.New(&a, 1, 1)
    defer old.Close()
    var cyc := try halo.OldCycle.New(&a, &pool, 1, 1, trusted.DefaultMarkWorklistEntries)
    defer cyc.Release()
    var lg := halo.LargeAllocator.New(&a, 1, 1)
    defer lg.Close()
    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    agent_cx.stress = halo.StressMarkingAlways
    var bctx := try barrier.BarrierContext.New(&a, &pool, mut agent_cx)
    defer bctx.Release()
    var ct := try trusted.CodeTable.New(256, 16)
    defer ct.Release()
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var trem := halo.TrustedRemembered.New(&a)
    defer trem.Close()
    var n := halo.Nursery.New(&a, 1)
    defer {
        _ = n.Release(&c, &tbl, mut bt, mut chunks, mut agent_cx, none)
    }
    var src := TestSource(words: [word.Undefined; 12], rewrites: 0)
    shape := kit.ShapeFor(ObjBytes)
    arr: u64 = 16 + 64 * 8
    arr_shape := kit.ShapeFor(arr)
    var g := Gc(a: &a, c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old, bctx: mut bctx, agent_cx: mut agent_cx, layouts: halo.Layouts(shapes: &shapes, types: &types), vs: mut vs, ct: &ct, src: mut src, trem: mut trem, n: mut n, cycle: mut cyc, large: mut lg, shapes: &shapes, types: &types, failed: false)

    // An old array of 64 slots, each naming its own old cell (the only reference to it), rooted by a handle.
    holder := g.OldObj(arr, arr_shape)
    g.src.words[0] = Obj(holder)
    for k in 0..64 {
        leaf := g.OldObj(ObjBytes, shape)
        g.Put(holder, arr, Cast[u64](k), Obj(leaf))
    }
    for _ in 0..6 {
        // The cycle's start pause; the holder is pushed, not traced.
        Assert(g.StartOld())
        h := g.RootAt(0)
        overwritten := word.RefIndex(g.Get(h, arr, 0))
        // copyWithin(0, 32): slots 0..31 are overwritten by 32..63, the overwritten references logged (BR8 step 1);
        // then an unshift-like move the other way, overlapping (step 2's direction).
        Assert(barrier.BarrierRangeValue(g.c, mut *g.bt, mut *g.bctx, mut *g.agent_cx, h, arr, 16 + 32 * 8, 16, 32))
        Assert(barrier.BarrierRangeValue(g.c, mut *g.bt, mut *g.bctx, mut *g.agent_cx, h, arr, 16, 16 + 8, 40))
        _ = g.MarkSome(0xFFFF_FFFF_FFFF_FFFF)
        Assert(g.FinishOld())
        // The cell the move overwrote was in the snapshot, so it is marked (floating garbage, BR5), and every reachable
        // cell is marked (HV1's oracle); after the sweep HV1's walk and generational check are clean.
        Assert(g.bt.HasMarkBit(overwritten))
        Assert(g.Oracle().Ok())
        g.SweepAll()
        Assert(g.HeapOk() && g.Oracle().Ok())
        // Refill the array's slots with fresh old cells for the next round.
        h3 := g.RootAt(0)
        for k in 0..64 {
            leaf := g.OldObj(ObjBytes, shape)
            g.Put(h3, arr, Cast[u64](k), Obj(leaf))
        }
    }
    Assert(g.cycle.Markings() == 6 && g.cycle.Stats().unsized == 0 && !g.failed)
}
