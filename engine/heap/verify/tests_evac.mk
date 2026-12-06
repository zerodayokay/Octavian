// Why: verifies old-space evacuation, full-heap compaction, budgeted incremental evacuation slices, hash preservation, and remembered-set forwarding.
// What: tests for `StressEvacuateAll`, `CollectFull`, budgeted incremental evacuation with mutator stores, `GcAged`/hash preservation, large cells, and `RT` rewrite hooks.
// How: drives synthetic object graphs through `halo` collection cycles and verifies `walk` + `CheckRemembered` + graph integrity after every cycle.

import barrier
import cage
import cx
import halo
import oct_platform.vm
import stack
import std.math
import trusted
import word

/// A chain node: slot 0 its number, slot 1 the next node (placed before it), slot 2 a young cell or `undefined`, slot 3
/// the node placed after it, so references run both ways between blocks.
const NodeBytes: u64 = 48
/// Dead old cells placed after each node, so a block is about a third live (under OS9's half).
const DeadPerNode: int = 2
/// A registry the mutator writes between slices: 16 slots.
const RegBytes: u64 = 144

/// Drives evacuation and full collections through the test agent's parts at the safepoint.
Gc.SafepointOld(mut self): bool {
    var p := halo.NurseryParts(c: self.c, tbl: self.tbl, pool: self.pool, bt: mut *self.bt, chunks: mut *self.chunks, old: mut *self.old, bctx: mut *self.bctx, agent_cx: mut *self.agent_cx, layouts: self.layouts, state: none, cycle: mut *self.cycle, large: mut *self.large)
    var r := halo.NurseryRoots[TestSource](vs: mut *self.vs, code_table: self.ct, source: mut *self.src, trusted_rem: mut *self.trem)
    return self.n.OldSpaceAtSafepoint(self.a, mut p, mut r)
}

/// Builds `chains` chains of `per` old nodes, rooted by source words 0 to `chains - 1`, each node followed by
/// `DeadPerNode` dead old cells. Node `k` of chain `j` holds `Num(j * per + k)`.
Gc.Fragmented(mut self, chains: int, per: int, shape: u32) {
    for j in 0..chains {
        var prev: word.Value = word.Undefined
        for k in 0..per {
            node := self.OldObj(NodeBytes, shape)
            self.Put(node, NodeBytes, 0, Num(j * per + k))
            self.Put(node, NodeBytes, 1, prev)
            if word.IsReference(prev) {
                self.Put(word.RefIndex(prev), NodeBytes, 3, Obj(node))
            }
            prev = Obj(node)
            for _ in 0..DeadPerNode {
                _ = self.OldObj(NodeBytes, shape)
            }
        }
        self.src.words[j] = prev
    }
}

/// Chain `j`'s nodes and the sum of their numbers.
Gc.ChainSum(&self, j: int): (count: int, sum: u64) {
    var n := 0
    var sum: u64 = 0
    var cur := self.src.words[j]
    for word.IsReference(cur) && n < 1_000_000 {
        idx := word.RefIndex(cur)
        sum = sum +% self.Get(idx, NodeBytes, 0)
        cur = self.Get(idx, NodeBytes, 1)
        n += 1
    }
    return (count: n, sum: sum)
}

/// Places a 32-byte young cell into the nursery (bump or fresh block, never evacuating).
/// a collection, so the indexes the caller holds stay valid; both slots `undefined`.
Gc.YoungNoCollect(mut self, shape: u32): u32 {
    idx := self.n.AllocCell(self.c, self.tbl, self.pool, mut *self.bt, mut *self.chunks, mut *self.agent_cx, ObjBytes, shape, 0, 0, none) else {
        self.failed = true
        return 0
    }
    if !self.bt.CellInitWord1(self.c, idx, ObjBytes, 0, 0) || !self.bt.CellStoreValue(self.c, idx, ObjBytes, 16, word.Undefined) || !self.bt.CellStoreValue(self.c, idx, ObjBytes, 24, word.Undefined) {
        self.failed = true
    }
    return idx
}

/// Every node of chain `j` gets a fresh young cell in slot 2 through the barrier, so every old block holding a node
/// holds a remembered cell (BR2 (c)); the young cell's slot 0 repeats the node's number. Nothing collects meanwhile.
Gc.YoungInEach(mut self, j: int, shape: u32) {
    var cur := self.src.words[j]
    for word.IsReference(cur) {
        node := word.RefIndex(cur)
        young := self.YoungNoCollect(shape)
        self.SetSlot(young, 0, self.Get(node, NodeBytes, 0))
        self.Put(node, NodeBytes, 2, Obj(young))
        cur = self.Get(node, NodeBytes, 1)
    }
}

/// The nodes of chain `j` whose young cell (slot 2) no longer holds the node's number.
Gc.YoungBroken(&self, j: int): int {
    var bad := 0
    var cur := self.src.words[j]
    for word.IsReference(cur) {
        node := word.RefIndex(cur)
        y := self.Get(node, NodeBytes, 2)
        if word.IsReference(y) && self.Slot(word.RefIndex(y), 0) != self.Get(node, NodeBytes, 0) {
            bad += 1
        }
        cur = self.Get(node, NodeBytes, 1)
    }
    return bad
}

/// The nodes of chain `j` whose next node's back link (slot 3) does not name them.
Gc.LinksBroken(&self, j: int): int {
    var bad := 0
    var cur := self.src.words[j]
    for word.IsReference(cur) {
        node := word.RefIndex(cur)
        next := self.Get(node, NodeBytes, 1)
        if word.IsReference(next) && word.RefIndex(self.Get(word.RefIndex(next), NodeBytes, 3)) != node {
            bad += 1
        }
        cur = next
    }
    return bad
}

/// Node `k` of chain `j`, counted from its head.
Gc.Nth(&self, j: int, k: int): u32 {
    var cur := self.src.words[j]
    for _ in 0..k {
        cur = self.Get(word.RefIndex(cur), NodeBytes, 1)
    }
    return word.RefIndex(cur)
}

/// The agent's old-private blocks.
Gc.OldBlocks(&self): int {
    var n := 0
    blocks := self.bt.CommittedLen()
    var b: u32 = 0
    for b < blocks {
        if self.bt.LoadState(b) == trusted.BlockStateOldPrivate {
            n += 1
        }
        b = b +% 1
    }
    return n
}

/// One checksum of chains `0..k` (each chain's count and sum, weighted by its position), compared before and after.
Gc.Sums(&self, k: int): u64 {
    var s: u64 = 0
    for j in 0..k {
        cs := self.ChainSum(j)
        s = s *% 31 +% cs.sum +% Cast[u64](cs.count)
    }
    return s
}

test "L2-07 OS10 and 17 7.1: evacuate-all moves every movable old cell, remembered cells in every candidate, HV1 after every cycle" (sys: &System) {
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
    agent_cx.stress = halo.StressEvacuateAll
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
    node_shape := kit.ShapeFor(NodeBytes)
    young_shape := kit.ShapeFor(ObjBytes)
    // A Ray frame with two arguments and a large store, filled once the nodes exist (PlaceExtras).
    ray := try ct.AllocRayFunction(0, 0)
    no_args: [4]word.Value = [word.Undefined, word.Undefined, word.Undefined, word.Undefined]
    fp := PushFrame(mut vs, mut agent_cx, ray, 2, false, no_args[..])
    lstore := NewLargeStore(mut lg, &c, &tbl, &pool, mut bt, mut chunks, &agent_cx)
    Assert(lstore != 0)
    src.words[7] = Obj(lstore)
    var g := Gc(a: &a, c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old, bctx: mut bctx, agent_cx: mut agent_cx, layouts: halo.Layouts(shapes: &shapes, types: &types), vs: mut vs, ct: &ct, src: mut src, trem: mut trem, n: mut n, cycle: mut cyc, large: mut lg, shapes: &shapes, types: &types, failed: false)

    g.Fragmented(4, 400, node_shape)
    g.PlaceExtras(fp, 1)
    want := g.Sums(4)
    var moved_heads := 0
    for round in 0..5 {
        heads: [4]u32 = [g.RootAt(0), g.RootAt(1), g.RootAt(2), g.RootAt(3)]
        // OS2 steps 1 to 3: every movable block is a candidate (evacuate-all); the oracle holds after the marking.
        Assert(g.StartOld())
        Assert(g.cycle.CandidateCount() > 0)
        _ = g.MarkSome(0xFFFF_FFFF_FFFF_FFFF)
        Assert(g.FinishOld() && g.cycle.Phase() == halo.PhaseEvacuating)
        Assert(g.Oracle().Ok())
        // The mutator runs before the slice: every node's block gets remembered cells (BR2 (c)).
        for j in 0..4 {
            g.YoungInEach(j, young_shape)
        }
        Assert(g.bctx.RememberedLen() > 0)
        h := g.RootAt(0)
        Assert((g.bt.LoadStateFlags(h >> 12).flags & trusted.BlockFlagEvacCandidate) != 0)
        // Old-space evacuation step at the safepoint, then the rest of the cycle and the sweep.
        Assert(g.SafepointOld())
        Assert(g.cycle.EvacStats().slices > 0)
        g.SweepAll()
        Assert(g.cycle.Phase() == halo.PhaseIdle && g.HeapOk() && g.CensusOk())
        Assert(g.Sums(4) == want && g.ChainSum(0).count == 400 && g.ExtrasBroken(fp, 1, 400) == 0)
        for j in 0..4 {
            Assert(g.YoungBroken(j) == 0 && g.LinksBroken(j) == 0)
            if g.RootAt(j) != heads[j] {
                moved_heads += 1
            }
        }
        _ = round
    }
    st := g.cycle.EvacStats()
    Assert(st.slices >= 5 && st.evacuated > 0 && st.moved >= 1600 && st.unforwarded == 0 && st.rewritten > 0)
    // RT1's rewrite hook ran in every slice.
    Assert(g.src.rewrites >= st.slices)
    Assert(moved_heads >= 4 && g.cycle.Stats().unsized == 0 && !g.failed && (g.agent_cx.flags & cx.FlagIntegrity) == 0)
}

test "L2-07 OS11: a requested full collection runs at the safepoint, evacuates every block under half live, and leaves HV1 clean" (sys: &System) {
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
    node_shape := kit.ShapeFor(NodeBytes)
    young_shape := kit.ShapeFor(ObjBytes)
    var g := Gc(a: &a, c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old, bctx: mut bctx, agent_cx: mut agent_cx, layouts: halo.Layouts(shapes: &shapes, types: &types), vs: mut vs, ct: &ct, src: mut src, trem: mut trem, n: mut n, cycle: mut cyc, large: mut lg, shapes: &shapes, types: &types, failed: false)

    g.Fragmented(4, 1500, node_shape)
    // Young cells too, so the full collection's nursery collection has survivors to promote (NU6).
    g.YoungInEach(1, young_shape)
    want := g.Sums(4)
    before := g.OldBlocks()
    // Nothing asked: the safepoint moves nothing.
    Assert(!g.SafepointOld() && g.cycle.Markings() == 0)
    // The host's request (06 section 2) only sets the word; the next safepoint runs OS11 and takes it.
    g.cycle.RequestFull()
    Assert(g.cycle.FullRequested())
    Assert(g.SafepointOld())
    Assert(!g.cycle.FullRequested() && g.cycle.Markings() == 1 && g.cycle.Phase() == halo.PhaseIdle)
    Assert(!g.SafepointOld() && g.cycle.Markings() == 1)
    st := g.cycle.EvacStats()
    // Nearly every node moved: the start pause's promotions may fill the last node block's tail past half live.
    Assert(st.evacuated > 0 && st.moved >= 5000 && st.unforwarded == 0)
    // The heap is compacted: a third live, so about a third of the blocks remain after sweeping.
    after := g.OldBlocks()
    Assert(after * 2 < before)
    // Every reachable cell is marked and its lines carry the epoch (no mutator ran since); HV1 is clean.
    Assert(g.Oracle().Ok() && g.HeapOk())
    Assert(g.Sums(4) == want && g.YoungBroken(1) == 0 && g.LinksBroken(2) == 0 && g.n.BlockCount() == 0)
    Assert(g.cycle.Stats().unsized == 0 && !g.failed && (g.agent_cx.flags & cx.FlagIntegrity) == 0)
}

test "L2-07 OS9 and OS10: a budgeted cycle evacuates in slices while the mutator stores between them; records stay sound" (sys: &System) {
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
    node_shape := kit.ShapeFor(NodeBytes)
    young_shape := kit.ShapeFor(ObjBytes)
    reg_shape := kit.ShapeFor(RegBytes)
    ray := try ct.AllocRayFunction(0, 0)
    no_args: [4]word.Value = [word.Undefined, word.Undefined, word.Undefined, word.Undefined]
    fp := PushFrame(mut vs, mut agent_cx, ray, 2, false, no_args[..])
    lstore := NewLargeStore(mut lg, &c, &tbl, &pool, mut bt, mut chunks, &agent_cx)
    Assert(lstore != 0)
    src.words[7] = Obj(lstore)
    var g := Gc(a: &a, c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old, bctx: mut bctx, agent_cx: mut agent_cx, layouts: halo.Layouts(shapes: &shapes, types: &types), vs: mut vs, ct: &ct, src: mut src, trem: mut trem, n: mut n, cycle: mut cyc, large: mut lg, shapes: &shapes, types: &types, failed: false)

    // About 1.7 MiB live in 4 chains a third live, more than one slice's budget (OS10).
    g.Fragmented(4, 11_000, node_shape)
    reg := g.OldObj(RegBytes, reg_shape)
    g.src.words[5] = Obj(reg)
    // A second registry that only ever holds old references keeps `barrier`, so its slots reach the barrier's set.
    reg2 := g.OldObj(RegBytes, reg_shape)
    g.src.words[6] = Obj(reg2)
    want := g.Sums(4)
    g.PlaceExtras(fp, 0)
    // An already pinned block is omitted at selection (OS9).
    pinned := g.Nth(0, 500)
    _ = g.bt.CellFetchOrGc(g.c, pinned, cage.CellHeaderBytes, cage.GcPinned)
    Assert(g.bt.IncPinned(pinned >> 12))
    // The first cycle measures the blocks' live bytes (IM7); placements counted them full until then, so it picks at
    // most the allocator's last, partly filled blocks.
    Assert(g.OldCycle())
    first := g.cycle.EvacStats().evacuated
    // The second cycle's start pause picks them (OS9), the marker records the chains' slots into them.
    Assert(g.StartOld() && g.cycle.CandidateCount() > 0)
    _ = g.MarkSome(0xFFFF_FFFF_FFFF_FFFF)
    Assert(g.FinishOld() && g.cycle.Phase() == halo.PhaseEvacuating)
    // Between slices the mutator stores old references into the registry (the barrier records them, BR2 (b)) and young
    // cells naming nodes (the next slice's nursery collection promotes them and records their slots, OS9); each step's
    // slow path runs a slice of the budget.
    var step := 0
    var stored: [8]u64 = [0; 8]
    var late: u32 = 0
    for g.cycle.Phase() == halo.PhaseEvacuating && step < 64 {
        if step == 1 {
            late = g.Nth(0, 10_900)
            Assert((g.bt.LoadStateFlags(late >> 12).flags & trusted.BlockFlagEvacCandidate) != 0)
            _ = g.bt.CellFetchOrGc(g.c, late, cage.CellHeaderBytes, cage.GcPinned)
            Assert(g.bt.IncPinned(late >> 12))
        }
        k := step % 8
        y := g.Obj(young_shape, 0)
        // A node of chain 0 near its tail, in the blocks the last slices take, reached from its head after the
        // allocation (which may run a slice).
        cur := Obj(g.Nth(0, 10_900 - step * 97))
        g.SetSlot(y, 0, Num(step))
        g.SetSlot(y, 1, cur)
        r := word.RefIndex(g.src.words[5])
        g.Put(r, RegBytes, Cast[u64](k), cur)
        g.Put(r, RegBytes, Cast[u64](8 + k), Obj(y))
        g.Put(g.RootAt(6), RegBytes, Cast[u64](k), cur)
        stored[k] = g.Get(word.RefIndex(cur), NodeBytes, 0)
        _ = g.Drive()
        Assert(g.HeapOk())
        step += 1
    }
    st := g.cycle.EvacStats()
    Assert(g.cycle.Phase() != halo.PhaseEvacuating && st.slices >= 3 && st.evacuated > first +% 20)
    Assert(st.unforwarded == 0)
    g.SweepAll()
    Assert(g.cycle.Phase() == halo.PhaseIdle && g.HeapOk() && g.CensusOk())
    Assert(g.Sums(4) == want && g.ExtrasBroken(fp, 0, 11_000) == 0)
    for j in 0..4 {
        Assert(g.LinksBroken(j) == 0)
    }
    // Every registry slot names the node it was given, and so does the young cell beside it.
    r := word.RefIndex(g.src.words[5])
    // Each step runs two slices: its allocation's (the nursery was emptied) and its slow path's.
    Assert(step >= 2)
    for k in 0..math.Min(step, 8) {
        w := g.Get(r, RegBytes, Cast[u64](k))
        Assert(word.IsReference(w) && g.Get(word.RefIndex(w), NodeBytes, 0) == stored[k])
        y := g.Get(r, RegBytes, Cast[u64](8 + k))
        Assert(word.IsReference(y) && g.Slot(word.RefIndex(y), 1) == w && g.Get(g.RootAt(6), RegBytes, Cast[u64](k)) == w)
    }
    // The early pin was excluded at selection. The pin between slices dropped a candidate and left it sweepable.
    Assert(g.Nth(0, 500) == pinned && g.Nth(0, 10_900) == late && late != 0)
    Assert(st.prototype_pinned > 1 && st.dropped > 0)
    Assert((g.bt.LoadStateFlags(late >> 12).flags & trusted.BlockFlagEvacCandidate) == 0)
    Assert(g.cycle.Stats().unsized == 0 && !g.failed && (g.agent_cx.flags & cx.FlagIntegrity) == 0)
}

/// O5's test objects: `n` young objects chained by slot 0 from source word 0, each with its `hash16` in the header's
/// aux16 and its full hash in the first element of an overflow store its word 1 names (01 O5's private object).
Gc.Hashed(mut self, n: int, shape: u32) {
    var prev: word.Value = word.Undefined
    for i in 0..n {
        ov := self.Alloc(OvBytes, u32(TElems), 0)
        if !self.bt.CellStoreRef32(self.c, ov, OvBytes, 8, 1) || !self.bt.CellStoreValue(self.c, ov, OvBytes, 16, Num(Cast[int](Hash(i)))) {
            self.failed = true
        }
        // The overflow store is held by a root while the object is placed (the allocation may collect).
        self.src.words[1] = Obj(ov)
        x := self.Obj(shape, 0)
        ov2 := self.RootAt(1)
        if !self.bt.CellInitWord0(self.c, x, ObjBytes, shape, 0, 0, Trunc[u16](Hash(i))) || !self.bt.CellInitWord1(self.c, x, ObjBytes, 0, ov2) {
            self.failed = true
        }
        self.SetSlot(x, 0, prev)
        self.src.words[0] = Obj(x)
        prev = Obj(x)
    }
    self.src.words[1] = word.Undefined
}

/// The objects of `Hashed` whose `hash16` or full hash changed; `n` objects expected.
Gc.HashesBroken(&self, n: int): int {
    var bad := 0
    var cur := self.src.words[0]
    var i := n - 1
    for word.IsReference(cur) {
        x := word.RefIndex(cur)
        ov := self.bt.CellLoadRef32(self.c, x, ObjBytes, cage.OffOverflow)
        h16 := self.bt.CellLoadAux16(self.c, x, cage.CellHeaderBytes)
        if i < 0 || ov == 0 || h16 != Trunc[u16](Hash(i)) || self.bt.CellLoadValue(self.c, ov, OvBytes, 16) != Num(Cast[int](Hash(i))) {
            bad += 1
        }
        cur = self.Slot(x, 0)
        i -= 1
    }
    return if i == -1 { bad } else { bad + 1 }
}

/// Object `i`'s identity hash, never 0 in its low 16 bits (O5: bit 0 set when they are 0).
Hash(i: int): u32 {
    h := Trunc[u32](Cast[u64](i +% 1) *% 2_654_435_761) & 0x3FFF_FFFF
    return if (h & 0xFFFF) == 0 { h | 1 } else { h }
}

/// An overflow store of one element: its header, its count word and the element.
const OvBytes: u64 = 24

test "L2-07 O5: hashed private objects keep their hashes through nursery, evacuating and full collections" (sys: &System) {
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
    shape := kit.ShapeFor(ObjBytes)
    var g := Gc(a: &a, c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old, bctx: mut bctx, agent_cx: mut agent_cx, layouts: halo.Layouts(shapes: &shapes, types: &types), vs: mut vs, ct: &ct, src: mut src, trem: mut trem, n: mut n, cycle: mut cyc, large: mut lg, shapes: &shapes, types: &types, failed: false)

    g.Hashed(200, shape)
    Assert(!g.failed && g.HashesBroken(200) == 0)
    // A nursery collection copies them to survivor blocks; the next promotes them (NU3).
    h0 := g.RootAt(0)
    _ = g.Collect()
    h1 := g.RootAt(0)
    Assert(h1 != h0 && halo.IndexInNursery(&*g.bt, h1) && g.HashesBroken(200) == 0)
    _ = g.Collect()
    h2 := g.RootAt(0)
    Assert(h2 != h1 && !halo.IndexInNursery(&*g.bt, h2) && g.HashesBroken(200) == 0)
    // An evacuating cycle moves every movable old cell (evacuate-all).
    g.agent_cx.stress = halo.StressEvacuateAll
    Assert(g.OldCycle())
    h3 := g.RootAt(0)
    Assert(h3 != h2 && g.HashesBroken(200) == 0 && g.HeapOk())
    g.agent_cx.stress = 0
    // A full collection (OS11), asked for and run at the safepoint.
    g.cycle.RequestFull()
    Assert(g.SafepointOld() && g.HashesBroken(200) == 0 && g.HeapOk())
    Assert(g.cycle.EvacStats().moved >= 400 && !g.failed && (g.agent_cx.flags & cx.FlagIntegrity) == 0)
}
/// The large store at source word 7: an elements store of `LargeSlots` value words (AL6: placed pinned, without
/// `barrier`, so its stores reach no barrier).
const LargeBytes: u64 = 12_288
const LargeSlots: int = 1534
/// The large store's elements the tests point at nodes.
const LargeUsed: int = 64

/// Places the large store (before the agent's parts are borrowed by a `Gc`): every element `undefined`.
NewLargeStore(lg: mut halo.LargeAllocator, c: &cage.Cage, tbl: &vm.ReservationTable, pool: &trusted.TrustedPool, bt: mut trusted.BlockTable, chunks: mut halo.ChunkPool, agent_cx: &cx.Cx): u32 {
    l := lg.AllocLarge(c, tbl, pool, mut *bt, mut *chunks, agent_cx, LargeBytes, u32(TElems), 0, false, none) else {
        return 0
    }
    if !bt.CellStoreRef32(c, l, LargeBytes, 8, Cast[u32](LargeSlots)) {
        return 0
    }
    for e in 0..LargeSlots {
        _ = bt.CellStoreValue(c, l, LargeBytes, 16 +% 8 *% Cast[u64](e), word.Undefined)
    }
    return l
}

/// The number node `k` of chain `j` (counted from its head) was built with, `per` nodes a chain.
NodeNum(j: int, per: int, k: int): word.Value {
    return Num(j * per + per - 1 - k)
}

/// Roots and holders beyond the source's words, all naming nodes of chain `j`: the two arguments of the VM-stack frame
/// at `fp` (nodes 3 and 7), `cx.pending` (node 11), and the large store's first `LargeUsed` elements (nodes 13 on).
Gc.PlaceExtras(mut self, fp: u64, j: int) {
    self.vs.WriteFrameCell(fp, stack.CellArgsBase, Obj(self.Nth(j, 3)))
    self.vs.WriteFrameCell(fp, stack.CellArgsBase +% 1, Obj(self.Nth(j, 7)))
    self.agent_cx.pending = Obj(self.Nth(j, 11))
    l := self.RootAt(7)
    for e in 0..LargeUsed {
        _ = self.bt.CellStoreValue(self.c, l, LargeBytes, 16 +% 8 *% Cast[u64](e), Obj(self.Nth(j, 13 + e)))
    }
}

/// The extras of `PlaceExtras` that no longer name their node.
Gc.ExtrasBroken(&self, fp: u64, j: int, per: int): int {
    var bad := 0
    if self.Get(word.RefIndex(self.vs.ReadFrameCell(fp, stack.CellArgsBase)), NodeBytes, 0) != NodeNum(j, per, 3) {
        bad += 1
    }
    if self.Get(word.RefIndex(self.vs.ReadFrameCell(fp, stack.CellArgsBase +% 1)), NodeBytes, 0) != NodeNum(j, per, 7) {
        bad += 1
    }
    if self.Get(word.RefIndex(self.agent_cx.pending), NodeBytes, 0) != NodeNum(j, per, 11) {
        bad += 1
    }
    l := self.RootAt(7)
    for e in 0..LargeUsed {
        w := self.bt.CellLoadValue(self.c, l, LargeBytes, 16 +% 8 *% Cast[u64](e))
        if !word.IsReference(w) || self.Get(word.RefIndex(w), NodeBytes, 0) != NodeNum(j, per, 13 + e) {
            bad += 1
        }
    }
    return bad
}

/// HV1's root census over every root kind (RT1's full scope): no root names a dead or freed cell.
Gc.CensusOk(mut self): bool {
    var ci := CensusInput[TestSource](c: self.c, bt: &*self.bt, agent_cx: mut *self.agent_cx, vs: mut *self.vs, code_table: self.ct, source: mut *self.src, trusted_rem: &*self.trem, remembered: self.bctx.RememberedLen())
    cs := TakeCensus(mut ci, halo.ScanScope.Full) else {
        return false
    }
    return cs.dangling == 0
}

test "L2-07 RT1: the rewrite hook's forwarding resolves a moved cell of a candidate block and keeps every other index" (sys: &System) {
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
    var chunks := halo.ChunkPool.New(&a, &c)
    defer chunks.Close()
    var old := halo.OldAllocator.New(&a, 1, 1)
    defer old.Close()
    agent_cx := cx.NewCx()
    x := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 32, trusted.InvalidShapeId, 0, none)
    y := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 32, trusted.InvalidShapeId, 0, none)
    to: u32 = 0x0004_0000
    fw := halo.Forwarding.Of(&c, &bt)
    // Outside a candidate block every index resolves to itself, forwarded bit or not.
    Assert(fw.Resolve(x) == x && fw.Resolve(0) == 0)
    Assert(bt.FetchOrFlags(x >> 12, trusted.BlockFlagEvacCandidate))
    Assert(fw.Resolve(x) == x)
    // A slice forwards x (O6); y, not moved, keeps its index.
    Assert(bt.CellStoreShapeId(&c, x, 32, to))
    _ = bt.CellFetchOrGc(&c, x, 32, cage.GcForwarded)
    Assert(fw.Resolve(x) == to && fw.Resolve(y) == y)
}
