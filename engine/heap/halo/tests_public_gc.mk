// Why: public GC coordination, mixed-block reclamation, cross-collector ephemerons, sparse bitmaps, block recycling, and protocol races must behave deterministically.
// What: unit tests covering mixed-block collection ordering, cross-collector weak maps, public sweeping, extra-slot scaling, PublicMixedMap, PublicRequestQueue, PublicBlockPool ABA safety, and large-sweep claims.
// How: combines single-agent and multi-task fixtures over PublicGC, PublicProtocol, and PublicBlockPool to verify memory reclamation and atomic barrier invariants.

import barrier
import cage
import cx
import oct_base.sync
import oct_platform.vm
import roots
import stack
import trusted
import word

// Public GC integration tests: public/mixed block collection, cross-collector ephemerons,
// reclamation, public large sweeping, and PC7 triggers.

view struct PgRoots {
    items: List[word.Value]
}

impl RootSource for PgRoots {
    RangeCount(&self): u32 { return 1 }
    RangeLen(&self, r: u32): u32 { return if r == 0 { Trunc[u32](Cast[u64](self.items.Len())) } else { 0 } }
    RangeKind(&self, r: u32): RootKind {
        _ = r
        return RootKind.Trusted
    }
    LoadRoot(&self, n: u32): word.Value {
        i := Cast[int](RootIndex(n))
        return if i < self.items.Len() { self.items.Items()[i] } else { word.Undefined }
    }
    StoreRoot(mut self, n: u32, v: word.Value) {
        i := Cast[int](RootIndex(n))
        if i < self.items.Len() {
            self.items.ItemsMut()[i] = v
        }
    }
    RewriteIndexes(mut self, fw: &Forwarding) {
        _ = fw
    }
}

PgSetupTypes(shapes: mut trusted.ShapeTable, types: mut trusted.InstanceTypeTable): ?u32 {
    raw_k := trusted.FieldKindRaw
    types.Register(trusted.InstanceTypeDesc(
        instance_type: 1,
        fixed_internal_words: 0,
        flags: 0,
        var_count_offset: 0,
        has_word1_refs: 1,
        var_unit: 0,
        var_kind: trusted.VarNone,
        field_kinds: [0; 8],
    )) else { return none }
    // WeakMap (24): 1 internal word (OffElements + OffOverflow in word1, plus 1 raw slot).
    types.Register(trusted.InstanceTypeDesc(
        instance_type: WeakMapType,
        fixed_internal_words: 1,
        flags: 0,
        var_count_offset: 0,
        has_word1_refs: 1,
        var_unit: 0,
        var_kind: trusted.VarNone,
        field_kinds: [raw_k, 0, 0, 0, 0, 0, 0, 0],
    )) else { return none }
    // LayoutAnyStore (254) for WeakMap backing table
    types.Register(trusted.InstanceTypeDesc(
        instance_type: Trunc[u16](AnyStoreLayout),
        fixed_internal_words: 2,
        flags: trusted.InstFlagInternalLayout | trusted.InstFlagNoWord1,
        var_count_offset: Trunc[u8](OffStoreCapacity),
        has_word1_refs: 0,
        var_unit: 8,
        var_kind: trusted.VarElements,
        field_kinds: [raw_k, raw_k, 0, 0, 0, 0, 0, 0],
    )) else { return none }

    var rec := trusted.InvalidShapeRecord
    rec.instance_type = 1
    rec.inline_cap = 2
    rec.prototype = word.Null
    obj_sid := shapes.AllocShape(rec) else { return none }
    return some(obj_sid)
}

PgAllocWeakMapShape(shapes: mut trusted.ShapeTable): ?u32 {
    var rec := trusted.InvalidShapeRecord
    rec.instance_type = WeakMapType
    rec.internal_words = 1
    rec.inline_cap = 0
    rec.prototype = word.Null
    id := shapes.AllocShape(rec) else {
        return none
    }
    return some(id)
}

PgBoxObj(idx: u32): word.Value {
    return word.EncodeObjectUnchecked(idx)
}

PgRunLocalPublicCycle(
    pub_gc: &PublicGC,
    tbl: &vm.ReservationTable,
    n: mut Nursery,
    p: mut NurseryParts,
    r: mut NurseryRoots[PgRoots],
    a: &Arena,
) {
    var s := sync.EngineSync.New()
    c_num := pub_gc.BeginPublicCycle(p.c, &*p.bt, p.layouts)
    // INVARIANT HV3: BeginPublicCycle returns a non-zero cycle number.
    Assert(c_num != 0)
    // PC1: Agent notices flag & runs local mark report.
    SyncPublicCycle(mut *p, mut *r)
    if p.cycle.phases.Current() == PhaseIdle {
        _ = n.StartMarking(a, mut *p, mut *r)
    }
    if p.cycle.phases.Current() == PhaseMarking {
        _ = MarkStep(mut *p, Unbounded)
        _ = FinishMarking(mut *p)
    }
    // INVARIANT HV3: single agent reported PC1 cycle completion.
    Assert(pub_gc.proto.AllReported(mut s, c_num))
    // PC3: Drain public worklist + rescan.
    _ = pub_gc.DrainWorklistStep(p.c, &*p.bt, p.layouts, Unbounded)
    _ = pub_gc.RescanPublicBlocks(p.c, &*p.bt, p.layouts)
    // PC4: SATB drain round until no new work.
    for {
        seq_b := pub_gc.proto.WorkSeq(mut s)
        rnd := pub_gc.proto.StartDrainRound(mut s)
        SyncPublicCycle(mut *p, mut *r)
        // INVARIANT HV3: single agent acknowledged PC4 drain round.
        Assert(pub_gc.proto.AllAcked(mut s, c_num, rnd))
        if pub_gc.proto.WorkSeq(mut s) == seq_b && pub_gc.work.Len() == 0 && !pub_gc.HasPublicRescan(&*p.bt) {
            break
        }
        pub_gc.proto.ResumeMarking(mut s)
        _ = pub_gc.DrainWorklistStep(p.c, &*p.bt, p.layouts, Unbounded)
        _ = pub_gc.RescanPublicBlocks(p.c, &*p.bt, p.layouts)
    }
    // WK7 wake fixpoint.
    for {
        seq_b := pub_gc.proto.WorkSeq(mut s)
        mseq_b := pub_gc.proto.PubMarkSeq(mut s)
        wrnd := pub_gc.proto.EnterWeakWait(mut s)
        SyncPublicCycle(mut *p, mut *r)
        // INVARIANT HV3: single agent acknowledged WK7 wake round.
        Assert(pub_gc.proto.AllWeakWakeAcked(mut s, c_num, wrnd))
        if pub_gc.proto.WorkSeq(mut s) == seq_b && pub_gc.proto.PubMarkSeq(mut s) == mseq_b && pub_gc.work.Len() == 0 {
            break
        }
        pub_gc.proto.ResumeMarking(mut s)
        _ = pub_gc.DrainWorklistStep(p.c, &*p.bt, p.layouts, Unbounded)
        _ = pub_gc.RescanPublicBlocks(p.c, &*p.bt, p.layouts)
    }
    // WK7 final weak clear.
    pub_gc.proto.EnterWeakClear(mut s)
    SyncPublicCycle(mut *p, mut *r)
    // INVARIANT HV3: single agent completed WK7 weak clearing.
    Assert(pub_gc.proto.AllWeakCleared(mut s, c_num))
    // PC6: sweep public blocks + mixed pub_starts.
    pub_gc.proto.EnterSweep(mut s)
    SyncPublicCycle(mut *p, mut *r)
    _ = pub_gc.SweepPublicSpace(p.c, tbl, mut *p.bt, mut *p.chunks, p.layouts)
    pub_gc.proto.FinishCycle(mut s)
    SyncPublicCycle(mut *p, mut *r)
    // Finish any pending local sweep / evac if agent was waiting in PhaseWk7Wait.
    if p.cycle.phases.Current() != PhaseIdle {
        n.FinishCycle(a, mut *p, mut *r)
    }
}

test "L6-01 H8 both-orders: mixed block half published, dropped, both collectors run in both orders, every line reused once" (sys: &System) {
    // Run Order A (Private first, then Public, then Private) and Order B (Public first, then Private).
    for order in 0..2 {
        var a := try Arena.New(sys.heap)
        defer a.Free()
        var tbl := vm.ReservationTable.New(&a)
        defer tbl.Close()
        var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
        defer c.Release(mut tbl)
        var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 8_388_608)
        defer { _ = ts.Teardown(mut tbl) }
        var pool := trusted.TrustedPool.New(mut ts, &tbl)
        defer pool.Close()
        var bt := try trusted.BlockTable.New(1024, 256)
        defer bt.Release(&pool)
        var shapes := try trusted.ShapeTable.New(4096, 1024)
        defer shapes.Release()
        var types := try trusted.InstanceTypeTable.New(256, 256)
        defer types.Release()
        obj_sid := PgSetupTypes(mut shapes, mut types).Must()
        layouts := Layouts(shapes: &shapes, types: &types)

        var chunks := ChunkPool.New(&a, &c)
        defer chunks.Close()
        var old := OldAllocator.New(&a, 1, 1)
        defer old.Close()
        var large := LargeAllocator.New(&a, 1, 1)
        defer large.Close()
        var pub_pool := try PublicBlockPool.New()
        defer pub_pool.Release()
        var pub_gc := try PublicGC.New(&pub_pool, 1024)
        defer pub_gc.Release()

        var agent_cx := cx.NewCx()
        agent_cx.cage_base = c.ObjBase()
        agent_cx.agent_id = 1
        var bctx := try barrier.BarrierContext.New(&a, &pool, mut agent_cx)
        defer bctx.Release()
        var cycle := try OldCycle.New(&a, &pool, 1, 1, 1024)
        defer cycle.Release()
        cycle.AttachPublicGC(&pub_gc, 1)
        var s := sync.EngineSync.New()
        _ = pub_gc.proto.Join(mut s, 1)

        var nursery := Nursery.New(&a, 1)
        defer nursery.Forget()
        var vs := try stack.VmStack.New(65_536, 65_536)
        defer vs.Release()
        var code_tbl := try trusted.CodeTable.New(64, 64)
        defer code_tbl.Release()
        var trem := TrustedRemembered.New(&a)
        defer trem.Close()
        var pg_roots := PgRoots(items: List[word.Value].New(&a))
        defer {
            PgRoots(items: r_items) := pg_roots
            _ = r_items.Done()
        }

        // Allocate 16 cells (256 B each = 1 line each!) in one OldPrivate block so lines 0..7 are private and 8..15 are published.
        var blk: u32 = 0
        var priv_cells: [8]u32 = [0; 8]
        var pub_cells: [8]u32 = [0; 8]
        for i in 0..8 {
            cell := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 256, obj_sid, 0, none)
            if i == 0 { blk = cell >> 12 }
            Assert(cell >> 12 == blk)
            priv_cells[i] = cell
        }
        var entries: [8]PublishEntry = [PublishEntry(idx: 0, size_bytes: 0, is_string: false, is_slice: false, slice_parent: 0); 8]
        for i in 0..8 {
            cell := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 256, obj_sid, 0, none)
            Assert(cell >> 12 == blk)
            pub_cells[i] = cell
            entries[i] = PublishEntry(idx: cell, size_bytes: 256, is_string: false, is_slice: false, slice_parent: 0)
        }
        // Keep `priv_cells[0..8]` and `pub_cells[0..8]` unreferenced (both dropped!).
        var ag_blk := trusted.AgentBlock.NewUnpublished().Must()
        defer {
            _ = ag_blk.Free()
        }
        var ag := ag_blk.Split()
        var hp := roots.Heap.Of(mut ag)
        committed := CommitPublishBitsInCycle(&hp, &c, mut bt, mut cycle.pub_starts, entries[..], false, some(&pub_gc), 0)
        Assert(committed == 8 && bt.LoadState(blk) == trusted.BlockStateMixed)
        // Check all 8 pub_starts lines (lines 8..15) are marked live in pub_starts.
        for i in 0..8 {
            Assert(cycle.pub_starts.Has(pub_cells[i]))
            Assert(cycle.pub_starts.HasLine(blk, Trunc[u32](8 + i)))
        }

        var p := NurseryParts(c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old, bctx: mut bctx, agent_cx: mut agent_cx, layouts: layouts, state: none, cycle: mut cycle, large: mut large)
        var r := NurseryRoots[PgRoots](vs: mut vs, code_table: &code_tbl, source: mut pg_roots, trusted_rem: mut trem)

        if order == 0 {
            // Order A: Private first -> reclaims private lines 0..7 (half block), keeps public lines 8..15!
            Assert(nursery.RunOldCycle(&a, mut p, mut r))
            for i in 0..8 {
                Assert(!p.bt.HasStartBit(priv_cells[i]))
                Assert(p.bt.HasStartBit(pub_cells[i]) && p.cycle.pub_starts.HasLine(blk, Trunc[u32](8 + i)))
            }
            // Now Public runs -> clears dead pub_starts 8..15 without freeing lines itself.
            PgRunLocalPublicCycle(&pub_gc, &tbl, mut nursery, mut p, mut r, &a)
            for i in 0..8 {
                Assert(!p.cycle.pub_starts.Has(pub_cells[i]))
                Assert(!p.cycle.pub_starts.HasLine(blk, Trunc[u32](8 + i)))
                Assert(!p.bt.HasStartBit(pub_cells[i]))
            }
            // Next Private runs -> frees lines 8..15 (free_lines == 128 across whole block).
            Assert(nursery.RunOldCycle(&a, mut p, mut r))
            Assert(p.bt.GetDesc(blk).free_lines == 128)
        } else {
            // Order B: Public sweep runs FIRST (before private sweep), clearing dead pub_starts 8..15 without freeing
            // lines or touching private cells 0..7!
            c_num := pub_gc.BeginPublicCycle(p.c, &*p.bt, p.layouts)
            Assert(c_num != 0)
            _ = pub_gc.DrainWorklistStep(p.c, &*p.bt, p.layouts, Unbounded)
            pub_gc.proto.EnterSweep(mut s)
            _ = SweepMixedPublicCells(p.c, mut *p.bt, p.layouts, mut p.cycle.pub_starts, &pub_gc, p.cycle.owner)
            _ = pub_gc.SweepPublicSpace(p.c, &tbl, mut *p.bt, mut *p.chunks, p.layouts)
            pub_gc.proto.FinishCycle(mut s)
            for i in 0..8 {
                Assert(!p.cycle.pub_starts.Has(pub_cells[i]))
                Assert(!p.bt.HasStartBit(pub_cells[i]))
                Assert(p.bt.HasStartBit(priv_cells[i]))
            }
            // Private second -> sweeps both private lines 0..7 AND public-vacated lines 8..15 at once!
            Assert(nursery.RunOldCycle(&a, mut p, mut r))
            for i in 0..8 {
                Assert(!p.bt.HasStartBit(priv_cells[i]))
            }
            Assert(p.bt.GetDesc(blk).free_lines == 128)
        }

        // Verify every line of `blk` can be reused ONCE (`old` allocates 16 fresh 256 B cells into recycled `blk`).
        p.old.RetireCursors(p.c, mut *p.bt)
        var seen_lines: [16]bool = [false; 16]
        var reused_in_blk := 0
        for _ in 0..16 {
            nc := try p.old.AllocOld(p.c, p.tbl, p.pool, mut *p.bt, mut *p.chunks, &*p.agent_cx, 256, obj_sid, 0, none)
            if nc >> 12 == blk {
                line := Cast[int]((nc & 4095) >> 5)
                if line < 16 {
                    Assert(!seen_lines[line])
                    seen_lines[line] = true
                    reused_in_blk += 1
                }
            }
        }
        Assert(reused_in_blk == 16)
    }
}

test "L6-01 WK7: public-key -> private-value cycle collected when dead, kept alive when public key survives" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 8_388_608)
    defer { _ = ts.Teardown(mut tbl) }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(1024, 256)
    defer bt.Release(&pool)
    var shapes := try trusted.ShapeTable.New(4096, 1024)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.New(256, 256)
    defer types.Release()
    obj_sid := PgSetupTypes(mut shapes, mut types).Must()
    wm_sid := PgAllocWeakMapShape(mut shapes).Must()
    layouts := Layouts(shapes: &shapes, types: &types)

    var chunks := ChunkPool.New(&a, &c)
    defer chunks.Close()
    var old := OldAllocator.New(&a, 1, 1)
    defer old.Close()
    var large := LargeAllocator.New(&a, 1, 1)
    defer large.Close()
    var pub_pool := try PublicBlockPool.New()
    defer pub_pool.Release()
    var pub_alloc := PublicBlockAllocator.NewWithPool(&a, 1, &pub_pool)
    defer pub_alloc.Close()
    var pub_gc := try PublicGC.New(&pub_pool, 1024)
    defer pub_gc.Release()

    var agent_cx := cx.NewCx()
    agent_cx.cage_base = c.ObjBase()
    agent_cx.agent_id = 1
    var bctx := try barrier.BarrierContext.New(&a, &pool, mut agent_cx)
    defer bctx.Release()
    var cycle := try OldCycle.New(&a, &pool, 1, 1, 1024)
    defer cycle.Release()
    cycle.AttachPublicGC(&pub_gc, 1)
    var s := sync.EngineSync.New()
    _ = pub_gc.proto.Join(mut s, 1)

    var nursery := Nursery.New(&a, 1)
    defer nursery.Forget()
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var code_tbl := try trusted.CodeTable.New(64, 64)
    defer code_tbl.Release()
    var trem := TrustedRemembered.New(&a)
    defer trem.Close()
    var pg_roots := PgRoots(items: List[word.Value].New(&a))
    defer {
        PgRoots(items: r_items) := pg_roots
        _ = r_items.Done()
    }

    // 1. Dead cycle: private WeakMap `wm_dead` (rooted) maps `k_dead` (public) -> `v_dead` (private), and `v_dead.slot0 = k_dead`.
    k_dead := try pub_alloc.AllocPublic(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 32, obj_sid, 0, false, none)
    v_dead := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 32, obj_sid, 0, none)
    Assert(bt.CellStoreValue(&c, v_dead, 32, 16, PgBoxObj(k_dead)))
    wm_dead := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 32, wm_sid, 0, none)
    tbl_dead := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, StoreHeaderBytes +% (12 << 3), AnyStoreLayout, WeakTableKindMap, none)
    // WeakMap table with ecap = 2 -> slots = 12 (buckets[0..3]=0..3, used=4, live=5, entries at 6..11).
    Assert(bt.CellStoreRef32(&c, wm_dead, 32, cage.OffElements, tbl_dead))
    _ = bt.CellStoreRef32(&c, tbl_dead, StoreHeaderBytes +% (12 << 3), OffStoreCapacity, 12)
    _ = bt.CellStoreRef32(&c, tbl_dead, StoreHeaderBytes +% (12 << 3), OffTableOwner, wm_dead)
    for bi in 0..4 {
        _ = bt.CellStoreValue(&c, tbl_dead, StoreHeaderBytes +% (12 << 3), WeakSlotOff(WSlotBuckets +% Trunc[u32](bi)), word.BoxInt32(-1))
    }
    _ = bt.CellStoreValue(&c, tbl_dead, StoreHeaderBytes +% (12 << 3), WeakSlotOff(WSlotBuckets), word.BoxInt32(0))
    _ = bt.CellStoreValue(&c, tbl_dead, StoreHeaderBytes +% (12 << 3), WeakSlotOff(WSlotUsed), word.BoxInt32(1))
    _ = bt.CellStoreValue(&c, tbl_dead, StoreHeaderBytes +% (12 << 3), WeakSlotOff(WSlotLive), word.BoxInt32(1))
    _ = bt.CellStoreValue(&c, tbl_dead, StoreHeaderBytes +% (12 << 3), WeakSlotOff(6), PgBoxObj(k_dead))
    _ = bt.CellStoreValue(&c, tbl_dead, StoreHeaderBytes +% (12 << 3), WeakSlotOff(7), PgBoxObj(v_dead))
    _ = bt.CellStoreValue(&c, tbl_dead, StoreHeaderBytes +% (12 << 3), WeakSlotOff(8), word.BoxInt32(1))

    // 2. Live ephemeron chain: `root_pub` (rooted via another private root) -> `k_live` (public); `wm_live` maps `k_live -> v_live` (private), and `v_live -> k2_live` (public).
    k2_live := try pub_alloc.AllocPublic(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 32, obj_sid, 0, false, none)
    k_live := try pub_alloc.AllocPublic(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 32, obj_sid, 0, false, none)
    root_pub := try pub_alloc.AllocPublic(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 32, obj_sid, 0, false, none)
    Assert(bt.CellStoreValue(&c, root_pub, 32, 16, PgBoxObj(k_live)))
    v_live := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 32, obj_sid, 0, none)
    Assert(bt.CellStoreValue(&c, v_live, 32, 16, PgBoxObj(k2_live)))

    wm_live := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 32, wm_sid, 0, none)
    tbl_live := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, StoreHeaderBytes +% (12 << 3), AnyStoreLayout, WeakTableKindMap, none)
    Assert(bt.CellStoreRef32(&c, wm_live, 32, cage.OffElements, tbl_live))
    _ = bt.CellStoreRef32(&c, tbl_live, StoreHeaderBytes +% (12 << 3), OffStoreCapacity, 12)
    _ = bt.CellStoreRef32(&c, tbl_live, StoreHeaderBytes +% (12 << 3), OffTableOwner, wm_live)
    for bi in 0..4 {
        _ = bt.CellStoreValue(&c, tbl_live, StoreHeaderBytes +% (12 << 3), WeakSlotOff(WSlotBuckets +% Trunc[u32](bi)), word.BoxInt32(-1))
    }
    _ = bt.CellStoreValue(&c, tbl_live, StoreHeaderBytes +% (12 << 3), WeakSlotOff(WSlotBuckets), word.BoxInt32(0))
    _ = bt.CellStoreValue(&c, tbl_live, StoreHeaderBytes +% (12 << 3), WeakSlotOff(WSlotUsed), word.BoxInt32(1))
    _ = bt.CellStoreValue(&c, tbl_live, StoreHeaderBytes +% (12 << 3), WeakSlotOff(WSlotLive), word.BoxInt32(1))
    _ = bt.CellStoreValue(&c, tbl_live, StoreHeaderBytes +% (12 << 3), WeakSlotOff(6), PgBoxObj(k_live))
    _ = bt.CellStoreValue(&c, tbl_live, StoreHeaderBytes +% (12 << 3), WeakSlotOff(7), PgBoxObj(v_live))
    _ = bt.CellStoreValue(&c, tbl_live, StoreHeaderBytes +% (12 << 3), WeakSlotOff(8), word.BoxInt32(1))

    pub_alloc.FlushBuffer(&c, mut bt)
    try pg_roots.items.Push(PgBoxObj(wm_dead))
    try pg_roots.items.Push(PgBoxObj(wm_live))
    try pg_roots.items.Push(PgBoxObj(root_pub))

    var p := NurseryParts(c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old, bctx: mut bctx, agent_cx: mut agent_cx, layouts: layouts, state: none, cycle: mut cycle, large: mut large)
    var r := NurseryRoots[PgRoots](vs: mut vs, code_table: &code_tbl, source: mut pg_roots, trusted_rem: mut trem)

    PgRunLocalPublicCycle(&pub_gc, &tbl, mut nursery, mut p, mut r, &a)

    // Dead cycle reclaimed: k_dead & v_dead lose start bits, wm_dead cleared!
    Assert(!p.bt.HasStartBit(k_dead))
    Assert(!p.bt.HasStartBit(v_dead))
    cur_wm_dead := word.RefIndex(r.source.items.Items()[0])
    cur_tbl_dead := p.bt.CellLoadRef32(p.c, cur_wm_dead, 32, cage.OffElements)
    Assert(p.bt.CellLoadValue(p.c, cur_tbl_dead, StoreHeaderBytes +% (12 << 3), WeakSlotOff(WSlotLive)) == word.BoxInt32(0))
    // Live WK7 chain survived: k_live, v_live, and k2_live all keep start bits & mark bits!
    cur_wm_live := word.RefIndex(r.source.items.Items()[1])
    cur_tbl_live := p.bt.CellLoadRef32(p.c, cur_wm_live, 32, cage.OffElements)
    cur_v_live := word.RefIndex(p.bt.CellLoadValue(p.c, cur_tbl_live, StoreHeaderBytes +% (12 << 3), WeakSlotOff(7)))
    Assert(p.bt.HasStartBit(k_live) && p.bt.HasStartBit(cur_v_live) && p.bt.HasStartBit(k2_live))
    Assert(p.bt.HasMarkBit(k2_live) && p.bt.HasMarkBit(cur_v_live))
    st := pub_gc.Stats()
    Assert(st.cycles == 1 && st.wk7_woken >= 1 && st.wk7_cleared >= 1)
}

test "L6-01 PC6 & PC7: public block & large sweep frees unreachable cells, PC7 trigger threshold and StressPublishAll" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 8_388_608)
    defer { _ = ts.Teardown(mut tbl) }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(1024, 256)
    defer bt.Release(&pool)
    var shapes := try trusted.ShapeTable.New(4096, 1024)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.New(256, 256)
    defer types.Release()
    obj_sid := PgSetupTypes(mut shapes, mut types).Must()
    layouts := Layouts(shapes: &shapes, types: &types)

    var chunks := ChunkPool.New(&a, &c)
    defer chunks.Close()
    var old := OldAllocator.New(&a, 1, 1)
    defer old.Close()
    var large := LargeAllocator.New(&a, 1, 1)
    defer large.Close()
    var pub_pool := try PublicBlockPool.New()
    defer pub_pool.Release()
    var pub_alloc := PublicBlockAllocator.NewWithPool(&a, 1, &pub_pool)
    defer pub_alloc.Close()
    var pub_gc := try PublicGC.New(&pub_pool, 1024)
    defer pub_gc.Release()

    // PC7 trigger check: small alloc doesn't fire, exceeding PublicTriggerMinBytes + half live fires, StressPublishAll always fires.
    Assert(!pub_gc.Due(0))
    Assert(pub_gc.Due(StressPublishAll))

    var agent_cx := cx.NewCx()
    agent_cx.cage_base = c.ObjBase()
    agent_cx.agent_id = 1
    var bctx := try barrier.BarrierContext.New(&a, &pool, mut agent_cx)
    defer bctx.Release()
    var cycle := try OldCycle.New(&a, &pool, 1, 1, 1024)
    defer cycle.Release()
    cycle.AttachPublicGC(&pub_gc, 1)
    var s := sync.EngineSync.New()
    _ = pub_gc.proto.Join(mut s, 1)

    var nursery := Nursery.New(&a, 1)
    defer nursery.Forget()
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var code_tbl := try trusted.CodeTable.New(64, 64)
    defer code_tbl.Release()
    var trem := TrustedRemembered.New(&a)
    defer trem.Close()
    var pg_roots := PgRoots(items: List[word.Value].New(&a))
    defer {
        PgRoots(items: r_items) := pg_roots
        _ = r_items.Done()
    }

    live_pub := try pub_alloc.AllocPublic(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 32, obj_sid, 0, true, none)
    dead_pub := try pub_alloc.AllocPublic(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 32, obj_sid, 0, true, none)
    dead_lg := try pub_alloc.AllocPublic(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 32 * 1024, obj_sid, 0, true, none)
    Assert(pub_gc.Due(0))
    pub_alloc.FlushBuffer(&c, mut bt)
    try pg_roots.items.Push(PgBoxObj(live_pub))

    var p := NurseryParts(c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old, bctx: mut bctx, agent_cx: mut agent_cx, layouts: layouts, state: none, cycle: mut cycle, large: mut large)
    var r := NurseryRoots[PgRoots](vs: mut vs, code_table: &code_tbl, source: mut pg_roots, trusted_rem: mut trem)

    PgRunLocalPublicCycle(&pub_gc, &tbl, mut nursery, mut p, mut r, &a)
    freed_lg := pub_alloc.large.SweepUnmarkedPublic(p.c, p.tbl, mut *p.bt)
    Assert(freed_lg == 1)
    Assert(p.bt.HasStartBit(live_pub) && !p.bt.HasStartBit(dead_pub))
    Assert(p.bt.LoadState(dead_lg >> 12) == trusted.BlockStateFree)
    Assert(!pub_gc.Due(0))
}

view struct PgHandleRoots {
    items: List[word.Value]
}

impl RootSource for PgHandleRoots {
    RangeCount(&self): u32 { return 1 }
    RangeLen(&self, r: u32): u32 { return if r == 0 { Trunc[u32](Cast[u64](self.items.Len())) } else { 0 } }
    RangeKind(&self, r: u32): RootKind {
        _ = r
        return RootKind.Globals
    }
    LoadRoot(&self, n: u32): word.Value {
        i := Cast[int](RootIndex(n))
        return if i < self.items.Len() { self.items.Items()[i] } else { word.Undefined }
    }
    StoreRoot(mut self, n: u32, v: word.Value) {
        i := Cast[int](RootIndex(n))
        if i < self.items.Len() {
            self.items.ItemsMut()[i] = v
        }
    }
    RewriteIndexes(mut self, fw: &Forwarding) {
        _ = fw
    }
}

PgAllocWeakRefShape(shapes: mut trusted.ShapeTable, types: mut trusted.InstanceTypeTable): ?u32 {
    val_k := trusted.FieldKindValue
    types.Register(trusted.InstanceTypeDesc(
        instance_type: WeakRefType,
        fixed_internal_words: 1,
        flags: 0,
        var_count_offset: 0,
        has_word1_refs: 1,
        var_unit: 0,
        var_kind: trusted.VarNone,
        field_kinds: [val_k, 0, 0, 0, 0, 0, 0, 0],
    )) else { return none }
    var rec := trusted.InvalidShapeRecord
    rec.instance_type = WeakRefType
    rec.internal_words = 1
    rec.inline_cap = 0
    rec.prototype = word.Null
    id := shapes.AllocShape(rec) else {
        return none
    }
    return some(id)
}

test "L6-01 review: WK7 PhaseWk7Wait marking_hold, nursery evacuation of weak holders, and immediate catch-up" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 8_388_608)
    defer { _ = ts.Teardown(mut tbl) }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(1024, 256)
    defer bt.Release(&pool)
    var shapes := try trusted.ShapeTable.New(4096, 1024)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.New(256, 256)
    defer types.Release()
    obj_sid := PgSetupTypes(mut shapes, mut types).Must()
    wm_sid := PgAllocWeakMapShape(mut shapes).Must()
    wr_sid := PgAllocWeakRefShape(mut shapes, mut types).Must()
    layouts := Layouts(shapes: &shapes, types: &types)

    var chunks := ChunkPool.New(&a, &c)
    defer chunks.Close()
    var old := OldAllocator.New(&a, 1, 1)
    defer old.Close()
    var large := LargeAllocator.New(&a, 1, 1)
    defer large.Close()
    var pub_pool := try PublicBlockPool.New()
    defer pub_pool.Release()
    var pub_alloc := PublicBlockAllocator.NewWithPool(&a, 1, &pub_pool)
    defer pub_alloc.Close()
    var pub_gc := try PublicGC.New(&pub_pool, 1024)
    defer pub_gc.Release()

    var agent_cx := cx.NewCx()
    agent_cx.cage_base = c.ObjBase()
    agent_cx.agent_id = 1
    var bctx := try barrier.BarrierContext.New(&a, &pool, mut agent_cx)
    defer bctx.Release()
    var cycle := try OldCycle.New(&a, &pool, 1, 1, 1024)
    defer cycle.Release()
    cycle.AttachPublicGC(&pub_gc, 1)
    var s := sync.EngineSync.New()
    _ = pub_gc.SlotJoin(mut s, 1)

    var nursery := Nursery.New(&a, 1)
    defer nursery.Forget()
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var code_tbl := try trusted.CodeTable.New(64, 64)
    defer code_tbl.Release()
    var trem := TrustedRemembered.New(&a)
    defer trem.Close()
    var pg_roots := PgHandleRoots(items: List[word.Value].New(&a))
    defer {
        PgHandleRoots(items: r_items) := pg_roots
        _ = r_items.Done()
    }

    // Old WeakMap holding unmarked public key `k_dead`, plus a nursery WeakRef holding `k_dead`.
    k_dead := try pub_alloc.AllocPublic(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 32, obj_sid, 0, false, none)
    priv_unrooted := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 32, obj_sid, 0, none)
    v_dead := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 32, obj_sid, 0, none)
    Assert(bt.CellStoreValue(&c, v_dead, 32, 16, PgBoxObj(k_dead)))
    wm_old := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 32, wm_sid, 0, none)
    tbl_old := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, StoreHeaderBytes +% (12 << 3), AnyStoreLayout, WeakTableKindMap, none)
    Assert(bt.CellStoreRef32(&c, wm_old, 32, cage.OffElements, tbl_old))
    _ = bt.CellStoreRef32(&c, tbl_old, StoreHeaderBytes +% (12 << 3), OffStoreCapacity, 12)
    _ = bt.CellStoreRef32(&c, tbl_old, StoreHeaderBytes +% (12 << 3), OffTableOwner, wm_old)
    for bi in 0..4 {
        _ = bt.CellStoreValue(&c, tbl_old, StoreHeaderBytes +% (12 << 3), WeakSlotOff(WSlotBuckets +% Trunc[u32](bi)), word.BoxInt32(-1))
    }
    _ = bt.CellStoreValue(&c, tbl_old, StoreHeaderBytes +% (12 << 3), WeakSlotOff(WSlotBuckets), word.BoxInt32(0))
    _ = bt.CellStoreValue(&c, tbl_old, StoreHeaderBytes +% (12 << 3), WeakSlotOff(WSlotUsed), word.BoxInt32(1))
    _ = bt.CellStoreValue(&c, tbl_old, StoreHeaderBytes +% (12 << 3), WeakSlotOff(WSlotLive), word.BoxInt32(1))
    _ = bt.CellStoreValue(&c, tbl_old, StoreHeaderBytes +% (12 << 3), WeakSlotOff(6), PgBoxObj(k_dead))
    _ = bt.CellStoreValue(&c, tbl_old, StoreHeaderBytes +% (12 << 3), WeakSlotOff(7), PgBoxObj(v_dead))
    _ = bt.CellStoreValue(&c, tbl_old, StoreHeaderBytes +% (12 << 3), WeakSlotOff(8), word.BoxInt32(1))

    try pg_roots.items.Push(PgBoxObj(wm_old))
    pub_alloc.FlushBuffer(&c, mut bt)

    var p := NurseryParts(c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old, bctx: mut bctx, agent_cx: mut agent_cx, layouts: layouts, state: none, cycle: mut cycle, large: mut large)
    var r := NurseryRoots[PgHandleRoots](vs: mut vs, code_table: &code_tbl, source: mut pg_roots, trusted_rem: mut trem)

    // Begin public cycle and run local marking until FinishMarking holds in PhaseWk7Wait.
    c1 := pub_gc.BeginPublicCycle(p.c, &*p.bt, p.layouts)
    Assert(c1 != 0)
    SyncPublicCycle(mut p, mut r)
    Assert(nursery.StartMarking(&a, mut p, mut r))
    Assert(MarkStep(mut p, Unbounded))
    Assert(FinishMarking(mut p))
    Assert(p.cycle.phases.Current() == PhaseWk7Wait)
    Assert((p.agent_cx.barrier_state & barrier.BarrierStatePrivateMark) == 0)

    // With PrivateMark cleared during PhaseWk7Wait, marking_hold keeps new old/large allocations black.
    priv_hold := try p.old.AllocOld(p.c, p.tbl, p.pool, mut *p.bt, mut *p.chunks, &*p.agent_cx, 32, obj_sid, 0, none)
    lg_hold := try p.large.AllocLarge(p.c, p.tbl, p.pool, mut *p.bt, mut *p.chunks, &*p.agent_cx, 32 * 1024, obj_sid, 0, false, none)
    Assert(p.bt.HasMarkBit(priv_hold) && p.bt.HasMarkBit(lg_hold))

    // Allocate a WeakRef in nursery during PhaseWk7Wait and collect nursery: it moves and retains its target until PubPhaseWeakClear!
    wr_nur := try nursery.AllocCell(p.c, p.tbl, p.pool, mut *p.bt, mut *p.chunks, mut *p.agent_cx, WeakRefMinBytes, wr_sid, 0, 0, none)
    Assert(p.bt.CellStoreValue(p.c, wr_nur, WeakRefMinBytes, OffWeakRefTarget, PgBoxObj(k_dead)))
    try r.source.items.Push(PgBoxObj(wr_nur))
    _ = try nursery.Collect(&a, mut p, mut r)
    moved_wr := word.RefIndex(r.source.items.Items()[1])
    Assert(moved_wr != wr_nur)
    Assert(p.bt.CellLoadValue(p.c, moved_wr, WeakRefMinBytes, OffWeakRefTarget) == PgBoxObj(k_dead))

    // Drive public cycle to EnterWeakClear -> SweepPublicSpace -> FinishCycle.
    _ = pub_gc.DrainWorklistStep(p.c, &*p.bt, p.layouts, Unbounded)
    _ = pub_gc.RescanPublicBlocks(p.c, &*p.bt, p.layouts)
    rnd := pub_gc.proto.StartDrainRound(mut s)
    SyncPublicCycle(mut p, mut r)
    Assert(pub_gc.AllActiveAcked(mut s, c1, rnd))
    wrnd := pub_gc.proto.EnterWeakWait(mut s)
    SyncPublicCycle(mut p, mut r)
    Assert(pub_gc.AllActiveWeakWakeAcked(mut s, c1, wrnd))
    pub_gc.proto.EnterWeakClear(mut s)
    SyncPublicCycle(mut p, mut r)
    Assert(pub_gc.AllActiveWeakCleared(mut s, c1))
    pub_gc.proto.EnterSweep(mut s)
    SyncPublicCycle(mut p, mut r)
    _ = pub_gc.SweepPublicSpace(p.c, p.tbl, mut *p.bt, mut *p.chunks, p.layouts)
    Assert(!p.bt.HasStartBit(k_dead))
    Assert(p.bt.LoadState(k_dead >> 12) == trusted.BlockStateFree)
    pub_gc.proto.FinishCycle(mut s)
    SyncPublicCycle(mut p, mut r)
    if p.cycle.phases.Current() != PhaseIdle {
        nursery.FinishCycle(&a, mut p, mut r)
    }

    final_wr := word.RefIndex(r.source.items.Items()[1])
    Assert(p.bt.CellLoadValue(p.c, final_wr, WeakRefMinBytes, OffWeakRefTarget) == word.Undefined)
    Assert(p.bt.HasStartBit(priv_hold) && p.bt.HasStartBit(lg_hold))
    Assert(!p.bt.HasStartBit(priv_unrooted))

    // Immediate FinishMarking catch-up when PubPhaseWeakClear arrives before FinishMarking completes.
    k_dead2 := try pub_alloc.AllocPublic(p.c, p.tbl, p.pool, mut *p.bt, mut *p.chunks, &*p.agent_cx, 32, obj_sid, 0, false, none)
    v_dead2 := try p.old.AllocOld(p.c, p.tbl, p.pool, mut *p.bt, mut *p.chunks, &*p.agent_cx, 32, obj_sid, 0, none)
    wm2 := try p.old.AllocOld(p.c, p.tbl, p.pool, mut *p.bt, mut *p.chunks, &*p.agent_cx, 32, wm_sid, 0, none)
    tbl2 := try p.old.AllocOld(p.c, p.tbl, p.pool, mut *p.bt, mut *p.chunks, &*p.agent_cx, StoreHeaderBytes +% (12 << 3), AnyStoreLayout, WeakTableKindMap, none)
    Assert(p.bt.CellStoreRef32(p.c, wm2, 32, cage.OffElements, tbl2))
    _ = p.bt.CellStoreRef32(p.c, tbl2, StoreHeaderBytes +% (12 << 3), OffStoreCapacity, 12)
    _ = p.bt.CellStoreRef32(p.c, tbl2, StoreHeaderBytes +% (12 << 3), OffTableOwner, wm2)
    for bi in 0..4 {
        _ = p.bt.CellStoreValue(p.c, tbl2, StoreHeaderBytes +% (12 << 3), WeakSlotOff(WSlotBuckets +% Trunc[u32](bi)), word.BoxInt32(-1))
    }
    _ = p.bt.CellStoreValue(p.c, tbl2, StoreHeaderBytes +% (12 << 3), WeakSlotOff(WSlotBuckets), word.BoxInt32(0))
    _ = p.bt.CellStoreValue(p.c, tbl2, StoreHeaderBytes +% (12 << 3), WeakSlotOff(WSlotUsed), word.BoxInt32(1))
    _ = p.bt.CellStoreValue(p.c, tbl2, StoreHeaderBytes +% (12 << 3), WeakSlotOff(WSlotLive), word.BoxInt32(1))
    _ = p.bt.CellStoreValue(p.c, tbl2, StoreHeaderBytes +% (12 << 3), WeakSlotOff(6), PgBoxObj(k_dead2))
    _ = p.bt.CellStoreValue(p.c, tbl2, StoreHeaderBytes +% (12 << 3), WeakSlotOff(7), PgBoxObj(v_dead2))
    _ = p.bt.CellStoreValue(p.c, tbl2, StoreHeaderBytes +% (12 << 3), WeakSlotOff(8), word.BoxInt32(1))
    try r.source.items.Push(PgBoxObj(wm2))
    pub_alloc.FlushBuffer(p.c, mut *p.bt)

    c2 := pub_gc.BeginPublicCycle(p.c, &*p.bt, p.layouts)
    Assert(c2 != 0)
    SyncPublicCycle(mut p, mut r)
    Assert(nursery.StartMarking(&a, mut p, mut r))
    Assert(MarkStep(mut p, Unbounded))
    // Public coordinator enters WeakClear before FinishMarking executes.
    _ = pub_gc.proto.StartDrainRound(mut s)
    _ = pub_gc.proto.EnterWeakWait(mut s)
    pub_gc.proto.EnterWeakClear(mut s)
    Assert(FinishMarking(mut p))
    ph_after := p.cycle.phases.Current()
    Assert(ph_after == PhaseEvacuating || ph_after == PhaseSweeping)
    nursery.FinishCycle(&a, mut p, mut r)
    pub_gc.proto.EnterSweep(mut s)
    _ = pub_gc.SweepPublicSpace(p.c, p.tbl, mut *p.bt, mut *p.chunks, p.layouts)
    pub_gc.proto.FinishCycle(mut s)
    pub_gc.SlotLeave(mut s, 1)
}

test "L6-01 review: HandOffMixedBlocksWithGC coordinates in-flight PublicGC marks & PubPhaseSweeping without open_bits leak" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 8_388_608)
    defer { _ = ts.Teardown(mut tbl) }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(1024, 256)
    defer bt.Release(&pool)
    var shapes := try trusted.ShapeTable.New(4096, 1024)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.New(256, 256)
    defer types.Release()
    obj_sid := PgSetupTypes(mut shapes, mut types).Must()
    layouts := Layouts(shapes: &shapes, types: &types)

    var chunks := ChunkPool.New(&a, &c)
    defer chunks.Close()
    var old := OldAllocator.New(&a, 1, 1)
    defer old.Close()
    var pub_pool := try PublicBlockPool.New()
    defer pub_pool.Release()
    var pub_gc := try PublicGC.New(&pub_pool, 1024)
    defer pub_gc.Release()
    var pub_starts := PublicStarts.New(&a)
    defer pub_starts.Done()

    var agent_cx := cx.NewCx()
    agent_cx.cage_base = c.ObjBase()
    agent_cx.agent_id = 1
    var ag_blk := trusted.AgentBlock.NewUnpublished().Must()
    defer { _ = ag_blk.Free() }
    var ag := ag_blk.Split()
    var hp := roots.Heap.Of(mut ag)

    // Block 1: mid-cycle PubPhaseMarking handoff preserves pgc.mixed marks, drops dead private cells, and registers closed.
    priv_dead := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 256, obj_sid, 0, none)
    pub_live := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 256, obj_sid, 0, none)
    pub_dead := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 256, obj_sid, 0, none)
    blk1 := pub_live >> 12
    Assert(priv_dead >> 12 == blk1 && pub_dead >> 12 == blk1)
    var ents1: [2]PublishEntry = [
        PublishEntry(idx: pub_live, size_bytes: 256, is_string: false, is_slice: false, slice_parent: 0),
        PublishEntry(idx: pub_dead, size_bytes: 256, is_string: false, is_slice: false, slice_parent: 0),
    ]
    Assert(CommitPublishBitsInCycle(&hp, &c, mut bt, mut pub_starts, ents1[..], false, some(&pub_gc), 0) == 2)
    Assert(bt.LoadState(blk1) == trusted.BlockStateMixed)

    c1 := pub_gc.BeginPublicCycle(&c, &bt, layouts)
    Assert(c1 != 0)
    Assert(pub_gc.MarkPublicRef(&c, &bt, pub_live, c1))
    Assert(!bt.HasMarkBit(pub_live))
    Assert(HandOffMixedBlocksWithGC(&c, mut bt, &old, mut pub_starts, some(&pub_pool), some(&pub_gc), layouts, 1) == 1)
    Assert(bt.LoadState(blk1) == trusted.BlockStatePublic)
    Assert(!pub_pool.IsOpenBlock(blk1))
    Assert(bt.HasMarkBit(pub_live) && !bt.HasMarkBit(pub_dead))
    Assert(!bt.HasStartBit(priv_dead))

    var s := sync.EngineSync.New()
    _ = pub_gc.DrainWorklistStep(&c, &bt, layouts, Unbounded)
    _ = pub_gc.proto.StartDrainRound(mut s)
    _ = pub_gc.proto.EnterWeakWait(mut s)
    pub_gc.proto.EnterWeakClear(mut s)
    pub_gc.proto.EnterSweep(mut s)
    _ = pub_gc.SweepPublicSpace(&c, &tbl, mut bt, mut chunks, layouts)
    pub_gc.proto.FinishCycle(mut s)
    Assert(bt.HasStartBit(pub_live) && !bt.HasStartBit(pub_dead))

    // Block 2: PubPhaseSweeping handoff from a second exiting agent clears unmarked public cells immediately and registers closed.
    var old2 := OldAllocator.New(&a, 2, 1)
    defer old2.Close()
    priv2 := try old2.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 256, obj_sid, 0, none)
    _ = priv2
    pub2_dead := try old2.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 256, obj_sid, 0, none)
    blk2 := pub2_dead >> 12
    Assert(blk2 != blk1)
    var ents2: [1]PublishEntry = [
        PublishEntry(idx: pub2_dead, size_bytes: 256, is_string: false, is_slice: false, slice_parent: 0),
    ]
    Assert(CommitPublishBitsInCycle(&hp, &c, mut bt, mut pub_starts, ents2[..], false, some(&pub_gc), 0) == 1)
    c2 := pub_gc.BeginPublicCycle(&c, &bt, layouts)
    Assert(c2 != 0)
    pub_gc.proto.EnterSweep(mut s)
    Assert(HandOffMixedBlocksWithGC(&c, mut bt, &old2, mut pub_starts, some(&pub_pool), some(&pub_gc), layouts, 2) == 1)
    Assert(bt.LoadState(blk2) == trusted.BlockStatePublic)
    Assert(!pub_pool.IsOpenBlock(blk2))
    Assert(!bt.HasStartBit(pub2_dead))
    _ = pub_gc.SweepPublicSpace(&c, &tbl, mut bt, mut chunks, layouts)
    pub_gc.proto.FinishCycle(mut s)
}

test "L6-01 review: PublicGC extra_slots (>64), PublicBlockPool open_bits (>64 & >=65536), Mixed/Shape growth, and orphan_large" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 8_388_608)
    defer { _ = ts.Teardown(mut tbl) }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(1024, 256)
    defer bt.Release(&pool)
    var shapes := try trusted.ShapeTable.New(4096, 1024)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.New(256, 256)
    defer types.Release()
    obj_sid := PgSetupTypes(mut shapes, mut types).Must()
    layouts := Layouts(shapes: &shapes, types: &types)

    var chunks := ChunkPool.New(&a, &c)
    defer chunks.Close()
    var pub_pool := try PublicBlockPool.New()
    defer pub_pool.Release()
    var pub_gc := try PublicGC.New(&pub_pool, 1024)
    defer pub_gc.Release()
    var s := sync.EngineSync.New()

    // 1. Extra slot coordination beyond 64 slots.
    _ = pub_gc.SlotJoin(mut s, 70)
    Assert(pub_gc.AllActiveReported(mut s, 0))
    _ = pub_gc.proto.StoreCycle(mut s, 1)
    Assert(!pub_gc.AllActiveReported(mut s, 1))
    pub_gc.SlotMarkReported(mut s, 70, 1)
    Assert(pub_gc.AllActiveReported(mut s, 1))
    Assert(!pub_gc.AllActiveAcked(mut s, 1, 1))
    pub_gc.SlotAckDrainRound(mut s, 70, 1, 1)
    Assert(pub_gc.AllActiveAcked(mut s, 1, 1))
    Assert(!pub_gc.AllActiveWeakWakeAcked(mut s, 1, 1))
    pub_gc.SlotAckWeakWakeRound(mut s, 70, 1, 1)
    Assert(pub_gc.AllActiveWeakWakeAcked(mut s, 1, 1))
    Assert(!pub_gc.AllActiveWeakCleared(mut s, 1))
    pub_gc.SlotAckWeakClear(mut s, 70, 1)
    Assert(pub_gc.AllActiveWeakCleared(mut s, 1))
    Assert(!pub_gc.AllActiveMixedSwept(mut s, 1))
    pub_gc.SlotAckMixedSweep(mut s, 70, 1)
    Assert(pub_gc.AllActiveMixedSwept(mut s, 1))
    pub_gc.SlotLeave(mut s, 70)
    _ = pub_gc.proto.StoreCycle(mut s, 0)

    // 2. PublicBlockPool >64 low open blocks and >= 65536 high open blocks without collisions.
    for b in 10..80 {
        blk := Trunc[u32](b)
        Assert(pub_pool.MarkBlockOpen(blk))
        Assert(pub_pool.IsOpenBlock(blk))
    }
    Assert(pub_pool.MarkBlockOpen(70_000))
    Assert(pub_pool.MarkBlockOpen(70_064))
    Assert(pub_pool.IsOpenBlock(70_000) && pub_pool.IsOpenBlock(70_064))
    pub_pool.UnmarkOpenBlock(70_000)
    Assert(!pub_pool.IsOpenBlock(70_000) && pub_pool.IsOpenBlock(70_064))
    pub_pool.UnmarkOpenBlock(70_064)
    for b in 10..80 {
        pub_pool.UnmarkOpenBlock(Trunc[u32](b))
        Assert(!pub_pool.IsOpenBlock(Trunc[u32](b)))
    }

    // 3. PublicMixedMap & ShapeMarkState stale-cycle guards and growth past initial capacity.
    var mmap := try PublicMixedMap.New()
    defer mmap.Release()
    mmap.SetActiveCycle(1)
    m1 := mmap.Mark(4200 << 12, 1)
    Assert(m1.ok && m1.newly_marked && mmap.IsMarked(4200 << 12, 1))
    mmap.SetActiveCycle(2)
    m_stale := mmap.Mark((4200 << 12) +% 8, 1)
    Assert(m_stale.ok && !m_stale.newly_marked && !mmap.IsMarked((4200 << 12) +% 8, 1))
    m2 := mmap.Mark(4200 << 12, 2)
    Assert(m2.ok && m2.newly_marked && mmap.IsMarked(4200 << 12, 2))

    var sm := try ShapeMarkState.New()
    defer sm.Release()
    sm.SetActiveCycle(2)
    Assert(!sm.Mark(5000, 1))
    Assert(sm.Mark(5000, 2) && sm.IsMarked(5000, 2) && !sm.IsMarked(5000, 1))

    // 4. Orphaned public large sweep retains marked large cells and frees unmarked ones.
    var old := OldAllocator.New(&a, 1, 1)
    defer old.Close()
    var large := LargeAllocator.New(&a, 1, 1)
    defer large.Close()
    var pub_alloc := PublicBlockAllocator.NewWithPool(&a, 1, &pub_pool)
    defer pub_alloc.Close()
    var agent_cx := cx.NewCx()
    agent_cx.cage_base = c.ObjBase()
    agent_cx.agent_id = 1
    var bctx := try barrier.BarrierContext.New(&a, &pool, mut agent_cx)
    defer bctx.Release()
    var cycle := try OldCycle.New(&a, &pool, 1, 1, 1024)
    defer cycle.Release()
    cycle.AttachPublicGC(&pub_gc, 1)
    _ = pub_gc.SlotJoin(mut s, 1)

    live_lg := try pub_alloc.AllocPublic(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 32 * 1024, obj_sid, 0, true, none)
    dead_lg := try pub_alloc.AllocPublic(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 32 * 1024, obj_sid, 0, true, none)
    pub_alloc.FlushBuffer(&c, mut bt)
    // Simulate exiting agent handing off surviving public large records before PublicBlockAllocator closes.
    pub_gc.HandOffPublicLarge(mut pub_alloc)
    pub_gc.SlotLeave(mut s, 1)

    _ = pub_gc.SlotJoin(mut s, 2)
    cycle.AttachPublicGC(&pub_gc, 2)
    var nursery := Nursery.New(&a, 1)
    defer nursery.Forget()
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var code_tbl := try trusted.CodeTable.New(64, 64)
    defer code_tbl.Release()
    var trem := TrustedRemembered.New(&a)
    defer trem.Close()
    var pg_roots := PgRoots(items: List[word.Value].New(&a))
    defer {
        PgRoots(items: r_items) := pg_roots
        _ = r_items.Done()
    }
    try pg_roots.items.Push(PgBoxObj(live_lg))
    var p := NurseryParts(c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old, bctx: mut bctx, agent_cx: mut agent_cx, layouts: layouts, state: none, cycle: mut cycle, large: mut large)
    var r := NurseryRoots[PgRoots](vs: mut vs, code_table: &code_tbl, source: mut pg_roots, trusted_rem: mut trem)
    PgRunLocalPublicCycle(&pub_gc, &tbl, mut nursery, mut p, mut r, &a)
    Assert(p.bt.HasStartBit(live_lg) && p.bt.LoadState(live_lg >> 12) == trusted.BlockStatePublic && (p.bt.LoadStateFlags(live_lg >> 12).flags & trusted.BlockFlagLarge) != 0)
    Assert(p.bt.LoadState(dead_lg >> 12) == trusted.BlockStateFree)
    pub_gc.SlotLeave(mut s, 2)
}

test "O03: PublicMixedMap commits 0 bytes on New() and allocates sparsely on demand" (sys: &System) {
    _ = sys
    var mmap := try PublicMixedMap.New()
    defer mmap.Release()
    Assert(!mmap.IsAllocated())
    Assert(mmap.CommittedBytes() == 0)
    // Stale/absent lookup stays zero-allocation.
    Assert(!mmap.IsMarked(500_000 << 12, 1))
    Assert(!mmap.IsAllocated() && mmap.CommittedBytes() == 0)

    mmap.SetActiveCycle(1)
    // Mark a high block index (500,000) without eagerly committing 520 MiB.
    hi_idx: u32 = (u32(500_000) << 12) +% 16
    r1 := mmap.Mark(hi_idx, 1)
    Assert(r1.ok && r1.newly_marked)
    Assert(mmap.IsAllocated())
    Assert(mmap.CommittedBytes() > 0 && mmap.CommittedBytes() <= 128 * 1024)
    Assert(mmap.IsMarked(hi_idx, 1))
    r1_dup := mmap.Mark(hi_idx, 1)
    Assert(r1_dup.ok && !r1_dup.newly_marked)

    // Cycle advance invalidates previous-cycle marks and rejects stale cycle.
    mmap.SetActiveCycle(2)
    Assert(!mmap.IsMarked(hi_idx, 2))
    r_stale := mmap.Mark(hi_idx +% 8, 1)
    Assert(r_stale.ok && !r_stale.newly_marked && !mmap.IsMarked(hi_idx +% 8, 1))
    r2 := mmap.Mark(hi_idx, 2)
    Assert(r2.ok && r2.newly_marked && mmap.IsMarked(hi_idx, 2))
}

test "O03: PublicRequestQueue drains all concurrent waiters in FIFO batches without dropping req_ids" (sys: &System) {
    var q := try PublicRequestQueue.New()
    defer q.Release()
    Assert(q.Len() == 0 && !q.HasPending())
    for i in 1..33 {
        Assert(q.Enqueue(Cast[u64](i)))
    }
    Assert(q.Len() == 32 && q.HasPending())
    var drained := List[u64].New(sys.arena)
    defer { _ = drained.Done() }
    n1 := q.DrainInto(mut drained)
    Assert(n1 == 32 && drained.Len() == 32 && q.Len() == 0 && !q.HasPending())
    for i in 0..32 {
        Assert(drained.Items()[i] == Cast[u64](i + 1))
    }
    drained.Clear()
    Assert(q.DrainInto(mut drained) == 0 && drained.Len() == 0)
}

test "O03: PublicBlockPool recycles holey public blocks cleanly without overwriting live cells" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 8_388_608)
    defer { _ = ts.Teardown(mut tbl) }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(1024, 256)
    defer bt.Release(&pool)
    var shapes := try trusted.ShapeTable.New(4096, 1024)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.New(256, 256)
    defer types.Release()
    obj_sid := PgSetupTypes(mut shapes, mut types).Must()
    layouts := Layouts(shapes: &shapes, types: &types)

    var chunks := ChunkPool.New(&a, &c)
    defer chunks.Close()
    var pub_pool := try PublicBlockPool.New()
    defer pub_pool.Release()
    var pub_gc := try PublicGC.New(&pub_pool, 1024)
    defer pub_gc.Release()
    var pub_alloc := PublicBlockAllocator.NewWithPool(&a, 1, &pub_pool)
    defer pub_alloc.Close()
    var agent_cx := cx.NewCx()
    agent_cx.cage_base = c.ObjBase()
    agent_cx.agent_id = 1

    // Allocate one surviving cell on line 0 and 16 dead 256B cells across lines 1..16 in the same block, then close it.
    live_cell := try pub_alloc.AllocPublic(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 256, obj_sid, 0, false, none)
    blk := live_cell >> 12
    for _ in 0..16 {
        dead_c := try pub_alloc.AllocPublic(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 256, obj_sid, 0, false, none)
        Assert((dead_c >> 12) == blk)
    }
    pub_alloc.FlushBuffer(&c, mut bt)
    Assert(!pub_pool.IsOpenBlock(blk))

    // Sweep with ONLY live_cell marked -> blk becomes BlockSweep.Recyclable and is pushed to pub_pool.
    var s := sync.EngineSync.New()
    c1 := pub_gc.BeginPublicCycle(&c, &bt, layouts)
    Assert(c1 != 0)
    Assert(pub_gc.MarkPublicRef(&c, &bt, live_cell, c1))
    _ = pub_gc.DrainWorklistStep(&c, &bt, layouts, Unbounded)
    pub_gc.proto.EnterSweep(mut s)
    sw := pub_gc.SweepPublicSpace(&c, &tbl, mut bt, mut chunks, layouts)
    pub_gc.proto.FinishCycle(mut s)
    Assert(sw.recycled_blocks >= 1 && pub_pool.RecycledCount() >= 1)

    // Next AllocPublic must reuse the exact recycled block `blk` without touching `live_cell`.
    reused_cell := try pub_alloc.AllocPublic(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 256, obj_sid, 0, false, none)
    Assert((reused_cell >> 12) == blk)
    Assert(reused_cell != live_cell)
    Assert(pub_pool.RecycledReusedCount() >= 1)
    Assert(bt.HasStartBit(live_cell) && bt.HasStartBit(reused_cell))
    pub_alloc.FlushBuffer(&c, mut bt)
}

test "O03: OrphanLargeTable grows dynamically past old 2048 ceiling" (sys: &System) {
    _ = sys
    var ot := try OrphanLargeTable.New()
    defer ot.Release()
    var n: u32 = 0
    for i in 0..2500 {
        u := Trunc[u32](i)
        Assert(ot.Push(mut n, u64(u) +% 100, (u64(u) << 16) | 7))
    }
    Assert(n == 2500)
    Assert(ot.GetW0(0) == 100 && ot.GetW1(0) == 7)
    Assert(ot.GetW0(2499) == 2599 && ot.GetW1(2499) == ((u64(2499) << 16) | 7))
}

test "O03: PublicProtocol StartCycle exclusivity and SlotJoinAt across WeakClear/EnterSweep/Sweeping" (sys: &System) {
    _ = sys
    var proto := PublicProtocol.New()
    var s := sync.EngineSync.New()
    c1 := proto.StartCycle(mut s)
    Assert(c1 == 1)
    // Concurrent/duplicate StartCycle must fail cleanly without advancing cycle.
    Assert(proto.StartCycle(mut s) == 0 && proto.Cycle(mut s) == 1)

    // Joining during PubPhaseWeakClear auto-acks reported, drain, weak_wake, and weak_clear.
    _ = proto.StartDrainRound(mut s)
    _ = proto.EnterWeakWait(mut s)
    proto.EnterWeakClear(mut s)
    bits_wc := proto.Join(mut s, 3)
    Assert(bits_wc == barrier.BarrierStatePublicMark)
    Assert(!proto.NeedsReport(mut s, 3, c1))
    Assert(!proto.NeedsWeakClear(mut s, 3, c1))
    Assert(proto.NeedsMixedSweep(mut s, 3, c1))

    // Joining during EnterSweep (narrow window where flag_word bit 0 lowered before phase=Sweeping)
    // and during PubPhaseSweeping must auto-ack weak_clear and mixed_sweep so sweep never stalls.
    proto.StoreFlagWordSeqCst(mut s, c1 << 1)
    bits_edge := proto.Join(mut s, 4)
    Assert(bits_edge == 0)
    Assert(!proto.NeedsWeakClear(mut s, 4, c1) && !proto.NeedsMixedSweep(mut s, 4, c1))

    proto.EnterSweep(mut s)
    bits_sw := proto.Join(mut s, 5)
    Assert(bits_sw == 0)
    Assert(!proto.NeedsMixedSweep(mut s, 5, c1))

    proto.Leave(mut s, 3)
    proto.Leave(mut s, 4)
    proto.Leave(mut s, 5)
    proto.FinishCycle(mut s)
}

test "O03 [B-1]: TryClaimLargeSweep Dekker busy_large_sweepers balance on failure and success" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 8_388_608)
    defer { _ = ts.Teardown(mut tbl) }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(1024, 256)
    defer bt.Release(&pool)
    var shapes := try trusted.ShapeTable.New(4096, 1024)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.New(256, 256)
    defer types.Release()
    _ = PgSetupTypes(mut shapes, mut types).Must()
    layouts := Layouts(shapes: &shapes, types: &types)

    var pub_pool := try PublicBlockPool.New()
    defer pub_pool.Release()
    var pub_gc := try PublicGC.New(&pub_pool, 1024)
    defer pub_gc.Release()
    var s := sync.EngineSync.New()

    _ = pub_gc.SlotJoin(mut s, 1)
    // Outside PubPhaseSweeping: claim must fail and balance BusyLargeSweepers back to 0.
    Assert(pub_gc.TryClaimLargeSweep(mut s, 1) == 0)
    Assert(pub_gc.proto.BusyLargeSweepers(mut s) == 0)

    c1 := pub_gc.BeginPublicCycle(&c, &bt, layouts)
    Assert(c1 != 0)
    Assert(pub_gc.TryClaimLargeSweep(mut s, 1) == 0)
    Assert(pub_gc.proto.BusyLargeSweepers(mut s) == 0)

    pub_gc.proto.EnterSweep(mut s)
    Assert(pub_gc.TryClaimLargeSweep(mut s, 1) == c1)
    Assert(pub_gc.proto.BusyLargeSweepers(mut s) == 1)
    // Duplicate claim in same cycle must fail without leaking an extra busy_large_sweepers increment.
    Assert(pub_gc.TryClaimLargeSweep(mut s, 1) == 0)
    Assert(pub_gc.proto.BusyLargeSweepers(mut s) == 1)

    pub_gc.FinishLargeSweep(mut s)
    Assert(pub_gc.proto.BusyLargeSweepers(mut s) == 0)
    pub_gc.proto.FinishCycle(mut s)
    pub_gc.SlotLeave(mut s, 1)
}

test "O03 [B-2]: fresh SizeClass.Large public allocation during PubPhaseSweeping is born marked and survives sweeps" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 8_388_608)
    defer { _ = ts.Teardown(mut tbl) }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(1024, 256)
    defer bt.Release(&pool)
    var shapes := try trusted.ShapeTable.New(4096, 1024)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.New(256, 256)
    defer types.Release()
    obj_sid := PgSetupTypes(mut shapes, mut types).Must()
    layouts := Layouts(shapes: &shapes, types: &types)

    var chunks := ChunkPool.New(&a, &c)
    defer chunks.Close()
    var pub_pool := try PublicBlockPool.New()
    defer pub_pool.Release()
    var pub_gc := try PublicGC.New(&pub_pool, 1024)
    defer pub_gc.Release()
    var pub_alloc := PublicBlockAllocator.NewWithPool(&a, 1, &pub_pool)
    defer pub_alloc.Close()
    var exit_alloc := PublicBlockAllocator.NewWithPool(&a, 2, &pub_pool)
    defer exit_alloc.Close()
    var agent_cx := cx.NewCx()
    agent_cx.cage_base = c.ObjBase()
    agent_cx.agent_id = 1
    var s := sync.EngineSync.New()

    // Old dead large cell allocated BEFORE cycle 1.
    dead_lg := try exit_alloc.AllocPublic(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 32 * 1024, obj_sid, 0, true, none)

    c1 := pub_gc.BeginPublicCycle(&c, &bt, layouts)
    Assert(c1 != 0)
    Assert(!bt.HasMarkBit(dead_lg))
    pub_gc.proto.EnterSweep(mut s)
    Assert(pub_pool.MarkingEpoch() != 0)

    // Even if marking_epoch has already been cleared (0) while another agent is still in PubPhaseSweeping,
    // fresh SizeClass.Large public allocations must be born marked so neither SweepOrphanLarge nor
    // SweepUnmarkedPublic frees them in the in-flight cycle.
    pub_pool.SetMarkingEpoch(0)
    fresh_agent_lg := try pub_alloc.AllocPublic(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 32 * 1024, obj_sid, 0, true, none)
    fresh_orphan_lg := try exit_alloc.AllocPublic(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 32 * 1024, obj_sid, 0, true, none)
    Assert(bt.HasMarkBit(fresh_agent_lg) && bt.HasMarkBit(fresh_orphan_lg))

    pub_gc.HandOffPublicLarge(mut exit_alloc)
    _ = pub_gc.SweepPublicSpace(&c, &tbl, mut bt, mut chunks, layouts)
    Assert(pub_pool.MarkingEpoch() == 0)
    _ = pub_alloc.SweepUnmarkedPublic(&c, &tbl, mut bt)
    pub_gc.proto.FinishCycle(mut s)

    Assert(bt.LoadState(dead_lg >> 12) == trusted.BlockStateFree)
    Assert(bt.LoadState(fresh_agent_lg >> 12) == trusted.BlockStatePublic && bt.HasStartBit(fresh_agent_lg))
    Assert(bt.LoadState(fresh_orphan_lg >> 12) == trusted.BlockStatePublic && bt.HasStartBit(fresh_orphan_lg))

    // On the NEXT cycle, once PreparePublicBlockStates clears marks and nothing marks them, both are reclaimed.
    c2 := pub_gc.BeginPublicCycle(&c, &bt, layouts)
    Assert(c2 == c1 +% 1)
    Assert(!bt.HasMarkBit(fresh_agent_lg) && !bt.HasMarkBit(fresh_orphan_lg))
    pub_gc.proto.EnterSweep(mut s)
    _ = pub_gc.SweepPublicSpace(&c, &tbl, mut bt, mut chunks, layouts)
    _ = pub_alloc.SweepUnmarkedPublic(&c, &tbl, mut bt)
    pub_gc.proto.FinishCycle(mut s)

    Assert(bt.LoadState(fresh_agent_lg >> 12) == trusted.BlockStateFree)
    Assert(bt.LoadState(fresh_orphan_lg >> 12) == trusted.BlockStateFree)
}

test "O03 [B-3]: ReturnSkippedRecycledBlock drops stale-generation ABA claims and AcquireBlock resets sweep_epoch" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 8_388_608)
    defer { _ = ts.Teardown(mut tbl) }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(1024, 256)
    defer bt.Release(&pool)
    var shapes := try trusted.ShapeTable.New(4096, 1024)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.New(256, 256)
    defer types.Release()
    obj_sid := PgSetupTypes(mut shapes, mut types).Must()
    layouts := Layouts(shapes: &shapes, types: &types)

    var chunks := ChunkPool.New(&a, &c)
    defer chunks.Close()
    var pub_pool := try PublicBlockPool.New()
    defer pub_pool.Release()
    var pub_gc := try PublicGC.New(&pub_pool, 1024)
    defer pub_gc.Release()
    var pub_alloc := PublicBlockAllocator.NewWithPool(&a, 1, &pub_pool)
    defer pub_alloc.Close()
    var agent_cx := cx.NewCx()
    agent_cx.cage_base = c.ObjBase()
    agent_cx.agent_id = 1

    live_cell := try pub_alloc.AllocPublic(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 256, obj_sid, 0, false, none)
    blk := live_cell >> 12
    for _ in 0..16 {
        _ = try pub_alloc.AllocPublic(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 256, obj_sid, 0, false, none)
    }
    pub_alloc.FlushBuffer(&c, mut bt)

    var s := sync.EngineSync.New()
    c1 := pub_gc.BeginPublicCycle(&c, &bt, layouts)
    Assert(c1 != 0)
    Assert(pub_gc.MarkPublicRef(&c, &bt, live_cell, c1))
    _ = pub_gc.DrainWorklistStep(&c, &bt, layouts, Unbounded)
    pub_gc.proto.EnterSweep(mut s)
    _ = pub_gc.SweepPublicSpace(&c, &tbl, mut bt, mut chunks, layouts)
    pub_gc.proto.FinishCycle(mut s)
    Assert(pub_pool.RecycledCount() == 1)

    // Same-generation skip return succeeds and unmarks open atomically.
    claim1 := pub_pool.PopRecycledBlock(&bt).Must()
    Assert(claim1.block_idx == blk && pub_pool.IsOpenBlock(blk) && pub_pool.RecycledCount() == 0)
    Assert(pub_pool.ReturnSkippedRecycledBlock(claim1.block_idx, claim1.recycle_gen))
    Assert(!pub_pool.IsOpenBlock(blk) && pub_pool.RecycledCount() == 1)

    // Intervening GC cycle (DisableAndDrainRecycled -> EnableRecycled) bumps recycle_gen:
    // returning a stale-gen claim MUST unmark open and DROP the block instead of re-pushing it (ABA fix).
    claim2 := pub_pool.PopRecycledBlock(&bt).Must()
    Assert(claim2.block_idx == blk && claim2.recycle_gen == claim1.recycle_gen && pub_pool.IsOpenBlock(blk))
    pub_pool.DisableAndDrainRecycled()
    pub_pool.EnableRecycled()
    Assert(!pub_pool.ReturnSkippedRecycledBlock(claim2.block_idx, claim2.recycle_gen))
    Assert(!pub_pool.IsOpenBlock(blk) && pub_pool.RecycledCount() == 0)

    // AcquireBlockWithOpenHook resets sweep_epoch to 0 on freshly acquired/re-acquired blocks.
    b_new := try chunks.AcquireBlockWithOpenHook(&c, &tbl, &pool, mut bt, trusted.BlockStatePublic, 0, 0, some(&pub_pool), none)
    _ = bt.SetSweepEpoch(b_new, 77)
    Assert(bt.GetDesc(b_new).sweep_epoch == 77)
    pub_pool.UnmarkOpenBlock(b_new)
    Assert(chunks.ReleaseBlock(&c, &tbl, mut bt, b_new, false, none))
    b_re := try chunks.AcquireBlockWithOpenHook(&c, &tbl, &pool, mut bt, trusted.BlockStatePublic, 0, 0, some(&pub_pool), none)
    Assert(bt.GetDesc(b_re).sweep_epoch == 0)
    pub_pool.UnmarkOpenBlock(b_re)
    Assert(chunks.ReleaseBlock(&c, &tbl, mut bt, b_re, false, none))
}
