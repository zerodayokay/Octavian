// Why: attached string nursery spills and collections must trace rope children, slice parents, thin targets, and breadcrumb cells accurately.
// What: SpillRoots, FillStringNursery, StringSpillBody, CollectStringSpill, and test for attached string spill retention across GC.
// How: fills the nursery capacity, allocates ropes, slices, thins, and breadcrumbs in the spill, runs halo.CollectMinor/Full, and verifies live contents.

import oct_heap.barrier
import oct_heap.cx
import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
import oct_heap.verify
import oct_heap.word

struct SpillRoots {}

impl halo.RootSource for SpillRoots {
    RangeCount(&self): u32 {
        return 0
    }

    RangeLen(&self, r: u32): u32 {
        _ = r
        return 0
    }

    RangeKind(&self, r: u32): halo.RootKind {
        _ = r
        return halo.RootKind.Handles
    }

    LoadRoot(&self, n: u32): word.Value {
        _ = n
        return word.Undefined
    }

    StoreRoot(mut self, n: u32, w: word.Value) {
        _ = n
        _ = w
    }

    RewriteIndexes(mut self, fw: &halo.Forwarding) {
        _ = fw
    }
}

/// Fills the cap without attempting a placement that would itself spill.
FillStringNursery(h: mut StrHeap): HeapError!void {
    var fill: [8168]u8 = [0; 8168]
    cap := Cast[int](h.nursery.OverflowCapBlocks())
    for h.nursery.BlockCount() < cap {
        _ = try h.NewFlat(fill[..])
    }
    for h.agent_cx.alloc_limit -% h.agent_cx.alloc_top >= Trunc[uint](FixedCellBytes) {
        _ = try h.NewFlat(fill[0..0])
    }
}

StringSpillBody(input: []u8, a: &Arena, h: mut StrHeap, env: &HeapEnv, ck: mut Checks): HeapError!void {
    _ = input
    h.agent_cx.agent_id = 1
    h.nursery.FixCapacity(8)
    h.nursery.Attach(h.c, mut *h.agent_cx)
    var left_text: [96]u8 = [0x61; 96]
    var right_text: [96]u8 = [0x62; 96]
    left := try h.NewFlat(left_text[..])
    right := try h.NewFlat(right_text[..])
    try FillStringNursery(mut *h)
    top := h.agent_cx.alloc_top
    live_blocks := h.nursery.BlockCount()
    ck.That(h.bt.LoadState(left >> 12) == trusted.BlockStateNursery && h.bt.LoadState(right >> 12) == trusted.BlockStateNursery)
    ck.That(live_blocks == Cast[int](h.nursery.OverflowCapBlocks()) && halo.CollectionDue(&*h.agent_cx))

    // Allocation black while marking. Initializing refs do not SATB-log stale hole contents.
    h.agent_cx.barrier_state = barrier.BarrierStatePrivateMark
    rope := try h.Concat(left, right)
    slice := try h.NewSlice(left, 5, 5, 80, 80, FlagAscii | FlagUtf8)
    ck.That(h.bt.HasMarkBit(rope) && h.bt.HasMarkBit(slice))
    ck.That(h.bctx.SatbTotalLogged() == 0)
    h.agent_cx.barrier_state = barrier.BarrierStateIdle

    var wtf8: [160]u8 = [0; 160]
    for i in 0..80 {
        wtf8[i * 2] = 0xC3
        wtf8[i * 2 + 1] = 0xA9
    }
    indexed := try h.NewFlat(wtf8[..])
    old_crumbs := h.Crumbs(indexed)
    ck.That(old_crumbs != 0 && h.bt.LoadState(old_crumbs >> 12) == trusted.BlockStateOldPrivate)
    // Leave this flat's index unwritten until after collection.
    long := try h.NewFlat(wtf8[..])
    cl := h.Cells()
    ck.That(cl.Form(rope) == FormRope && cl.Depth(rope) == 1 && cl.Ref(rope) == left && cl.Word3(rope) == right)
    ck.That(cl.Form(slice) == FormSlice && cl.Ref(slice) == left && cl.Word3(slice) == 5 && cl.Word3Hi(slice) == 5)
    ck.That(cl.Form(long) == FormFlat && cl.Ref(long) == 0 && cl.WantsCrumbs(long))
    ck.That(h.bt.LoadState(rope >> 12) == trusted.BlockStateOldPrivate && h.bt.LoadState(slice >> 12) == trusted.BlockStateOldPrivate)
    ck.That(h.bctx.RememberedLen() == 2 && h.nursery.BlockCount() == live_blocks && h.agent_cx.alloc_top == top && h.nursery.CollectionCount() == 0)

    var types := try StringTypes()
    defer types.Release()
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    layouts := halo.Layouts(shapes: &shapes, types: &types)
    var cycle := try halo.OldCycle.New(a, env.pool, 1, h.old.SweepEpoch(), 1024)
    defer cycle.Release()
    var stack := try stack.VmStack.New(65_536, 65_536)
    defer stack.Release()
    var ct := try trusted.CodeTable.New(256, 16)
    defer ct.Release()
    var trem := halo.TrustedRemembered.New(a)
    defer trem.Close()
    var source := SpillRoots()
    ck.That((try verify.CheckRemembered(a, h.c, &*h.bt, layouts, &*h.bctx)).Ok())
    var roots := halo.NurseryRoots[SpillRoots](vs: mut stack, code_table: &ct, source: mut source, trusted_rem: mut trem)
    if !CollectStringSpill(a, mut *h, layouts, mut cycle, mut roots) {
        ck.That(false)
        return
    }
    cl2 := h.Cells()
    ck.That(cl2.Ref(rope) != left && cl2.Word3(rope) != right && cl2.Ref(rope) == cl2.Ref(slice))
    ck.That(try HoldsBytes(mut *h, h.Cells().Ref(rope), left_text[..]))
    ck.That(try HoldsBytes(mut *h, h.Cells().Word3(rope), right_text[..]))
    ck.That(try HoldsBytes(mut *h, slice, left_text[5..85]))

    // The in-place old-to-thin rewrite and lazy breadcrumb publication both install new young edges.
    h.agent_cx.barrier_state = barrier.BarrierStatePrivateMark
    target := try h.Flatten(rope)
    ck.That(h.bctx.SatbTotalLogged() == 2)
    h.agent_cx.barrier_state = barrier.BarrierStateIdle
    crumbs := h.Crumbs(long)
    ck.That(h.Cells().Form(rope) == FormThin && h.Cells().Ref(rope) == target && h.Cells().Word3(rope) == Trunc[u32](FixedCellBytes))
    ck.That(crumbs != 0 && h.Cells().Ref(long) == crumbs && h.bt.LoadState(crumbs >> 12) == trusted.BlockStateNursery)
    ck.That(h.bt.LoadState(target >> 12) == trusted.BlockStateNursery)
    ck.That((try verify.CheckRemembered(a, h.c, &*h.bt, layouts, &*h.bctx)).Ok())
    if !CollectStringSpill(a, mut *h, layouts, mut cycle, mut roots) {
        ck.That(false)
        return
    }
    ck.That(h.Cells().Ref(rope) != target && h.Cells().Ref(long) != crumbs)
    ck.That(UnitIs(try h.CharCodeAt(long, 79), 0x00E9))
    ck.That((try verify.CheckRemembered(a, h.c, &*h.bt, layouts, &*h.bctx)).Ok())
    ck.That((try WalkStrings(a, &*h, &types)).Ok())
}

CollectStringSpill(a: &Arena, h: mut StrHeap, layouts: halo.Layouts, cycle: mut halo.OldCycle, roots: mut halo.NurseryRoots[SpillRoots]): bool {
    var p := halo.NurseryParts(c: h.c, tbl: h.tbl, pool: h.pool, bt: mut *h.bt, chunks: mut *h.chunks, old: mut *h.old, bctx: mut *h.bctx, agent_cx: mut *h.agent_cx, layouts: layouts, state: some(h.state), cycle: cycle, large: mut *h.large)
    stats := h.nursery.Collect(a, mut p, roots) else {
        return false
    }
    return stats.unsized == 0 && (h.agent_cx.flags & cx.FlagIntegrity) == 0
}

test "GR5: attached string spills remember both rope children, slices, thin targets and breadcrumbs" (sys: &System) {
    Assert(try WithHeap(sys, TestSecret, StringSpillBody))
}
