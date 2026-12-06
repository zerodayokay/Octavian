// Why: WindowProxy exotic objects must retain ExoticGet flags, update [[Window]] targets in place, enforce bounds guards, and emit write barriers.
// What: tests covering WindowProxy allocation, target swap on live references, OOB/NullRegion error handling, and old-to-nursery write-barrier/SATB behavior.
// How: allocates WindowProxy and Window cells across nursery and old space, swaps targets, and verifies SATB logging and clean heap walks.

import cell
import closure
import elements
import oct_heap.barrier
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.trusted
import oct_heap.word
import oct_platform.vm
import shape

const NoAttrsWp: [0]u8 = []

/// EX9: WindowProxy layout, exotic-get flag, creation, target swap updating held references, and G1 guards.
WindowProxyBody(env: mut Env, ck: mut Checks) {
    // 1. InstanceTypeTable entry for InstanceWindowProxy agrees with EX9 layout constants.
    desc := env.types.Get(InstanceWindowProxy)
    ck.That(desc.IsValid())
    ck.That(desc.fixed_internal_words == 1)
    ck.That((desc.flags & trusted.InstFlagExoticGet) != 0)
    ck.That(desc.FieldKindAt(0) == trusted.FieldKindValue)
    ck.That(desc.CellSize(0) == WindowProxyCellSize && WindowProxyCellSize == 24 && OffWindowProxyTarget == 16)

    // 2. Root shape carries ShapeFlagExoticGet, 0 inline slots, 1 internal word.
    wp_sid := env.ss.GetOrCreateRootShape(none, WindowProxyShapeKey(word.Null, 0, 0)) else {
        ck.That(false)
        return
    }
    wp_rec := env.ss.GetShape(wp_sid)
    ck.That(wp_rec.instance_type == InstanceWindowProxy)
    ck.That((wp_rec.flags & shape.ShapeFlagExoticGet) != 0)
    ck.That(wp_rec.internal_words == 1 && wp_rec.inline_cap == 0)

    // 3. Create two distinct Window target objects in different subspaces (e.g. initial vs navigated realm).
    win_sid1 := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, word.Null, 2, 0, 0, 0)) else {
        ck.That(false)
        return
    }
    win_rec1 := env.ss.GetShape(win_sid1)
    win1_cell := closure.NewObjectCell(mut *env.h, win_sid1, &win_rec1, elements.KindNone, closure.NoSlots[..]) else {
        ck.That(false)
        return
    }
    win1 := word.EncodeObjectUnchecked(win1_cell.idx)

    win_sid2 := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, word.Null, 2, 0, 1, 0)) else {
        ck.That(false)
        return
    }
    win_rec2 := env.ss.GetShape(win_sid2)
    win2_cell := closure.NewObjectCell(mut *env.h, win_sid2, &win_rec2, elements.KindNone, closure.NoSlots[..]) else {
        ck.That(false)
        return
    }
    win2 := word.EncodeObjectUnchecked(win2_cell.idx)

    // 4. Allocate WindowProxy, install win1 target; hold two separate Value references to the same WindowProxy.
    wp_idx := WindowProxyAlloc(mut *env.h, wp_sid, &wp_rec) else {
        ck.That(false)
        return
    }
    ck.That(WindowProxyTargetChecked(&*env.h, env.ss, wp_idx).IsNone())
    WindowProxySwapTarget(mut *env.h, env.ss, wp_idx, win1) else {
        ck.That(false)
        return
    }
    ref_a := word.EncodeObjectUnchecked(wp_idx)
    ref_b := word.EncodeObjectUnchecked(wp_idx)
    ck.That(ref_a == ref_b)
    ck.That(WindowProxyTarget(&*env.h, wp_idx) == win1)
    if got_a := WindowProxyTargetChecked(&*env.h, env.ss, word.RefIndex(ref_a)) {
        ck.That(got_a == win1)
    } else {
        ck.That(false)
    }
    if got_b := WindowProxyTargetChecked(&*env.h, env.ss, word.RefIndex(ref_b)) {
        ck.That(got_b == win1)
    } else {
        ck.That(false)
    }

    // 5. Navigation swaps the target to win2; all held references see the new Window without changing WindowProxy identity.
    WindowProxySwapTarget(mut *env.h, env.ss, wp_idx, win2) else {
        ck.That(false)
        return
    }
    ck.That(WindowProxyTarget(&*env.h, wp_idx) == win2)
    if got_a2 := WindowProxyTargetChecked(&*env.h, env.ss, word.RefIndex(ref_a)) {
        ck.That(got_a2 == win2)
    } else {
        ck.That(false)
    }
    if got_b2 := WindowProxyTargetChecked(&*env.h, env.ss, word.RefIndex(ref_b)) {
        ck.That(got_b2 == win2)
    } else {
        ck.That(false)
    }
    ck.That(ref_a == word.EncodeObjectUnchecked(wp_idx) && ref_b == word.EncodeObjectUnchecked(wp_idx))

    // 6. Negative / G1 checks: non-WindowProxy shape, non-object target, self-swap to WindowProxy fail cleanly.
    bad_alloc_shape := match WindowProxyAlloc(mut *env.h, win_sid1, &win_rec1) {
        ok(_) { false }
        err(vm.RangeError) { true }
        err(_) { false }
    }
    ck.That(bad_alloc_shape)

    bad_swap_prim := match WindowProxySwapTarget(mut *env.h, env.ss, wp_idx, word.Null) {
        ok(_) { false }
        err(vm.RangeError) { true }
        err(_) { false }
    }
    ck.That(bad_swap_prim)

    wp2_idx := WindowProxyAlloc(mut *env.h, wp_sid, &wp_rec) else {
        ck.That(false)
        return
    }
    bad_swap_proxy := match WindowProxySwapTarget(mut *env.h, env.ss, wp_idx, word.EncodeObjectUnchecked(wp2_idx)) {
        ok(_) { false }
        err(vm.RangeError) { true }
        err(_) { false }
    }
    ck.That(bad_swap_proxy)
    ck.That(WindowProxyTarget(&*env.h, wp_idx) == win2)
    ck.That(WindowProxyTargetChecked(&*env.h, env.ss, win1_cell.idx).IsNone())
    ck.That(WindowProxyTargetChecked(&*env.h, env.ss, 0).IsNone())

    // Unused helper constant silence check.
    _ = NoAttrsWp.Len()
}

test "L8-27 EX9: WindowProxy layout, exotic-get flag, target swap on held references, and G1 checks" (sys: &System) {
    ck := WithEnv(sys, WindowProxyBody)
    Assert(ck.failed == 0 && ck.seen >= 15)
}

WindowProxyG1Body(env: mut Env, ck: mut Checks) {
    wp_sid := env.ss.GetOrCreateRootShape(none, WindowProxyShapeKey(word.Null, 0, 0)) else {
        ck.That(false)
        return
    }
    wp_rec := env.ss.GetShape(wp_sid)
    wp_idx := WindowProxyAlloc(mut *env.h, wp_sid, &wp_rec) else {
        ck.That(false)
        return
    }
    ck.That(env.h.Blocks().LoadState(wp_idx >> 12) == trusted.BlockStateOldPrivate)

    // G1: NullRegion / unaligned / OOB / EncodeObjectUnchecked(0) / invalid index fail without HV4 assert panic.
    ck.That(WindowProxyTargetChecked(&*env.h, env.ss, 1).IsNone())
    ck.That(WindowProxyTargetChecked(&*env.h, env.ss, 0x7FFF_FFFF).IsNone())
    bad_g1_1 := match WindowProxySwapTarget(mut *env.h, env.ss, 1, word.EncodeObjectUnchecked(wp_idx)) {
        ok(_) { false }
        err(vm.RangeError) { true }
        err(_) { false }
    }
    ck.That(bad_g1_1)
    bad_g1_2 := match WindowProxySwapTarget(mut *env.h, env.ss, wp_idx, word.Value(u64(word.HiObject) << 32)) {
        ok(_) { false }
        err(vm.RangeError) { true }
        err(_) { false }
    }
    ck.That(bad_g1_2)
    bad_g1_3 := match WindowProxySwapTarget(mut *env.h, env.ss, wp_idx, word.EncodeObjectUnchecked(1)) {
        ok(_) { false }
        err(vm.RangeError) { true }
        err(_) { false }
    }
    ck.That(bad_g1_3)
    bad_g1_4 := match WindowProxySwapTarget(mut *env.h, env.ss, 0x7FFF_FFFF, word.EncodeObjectUnchecked(wp_idx)) {
        ok(_) { false }
        err(vm.RangeError) { true }
        err(_) { false }
    }
    ck.That(bad_g1_4)
}

test "L8-27 review EX9: WindowProxy G1 NullRegion/OOB guards" (sys: &System) {
    ck := WithEnv(sys, WindowProxyG1Body)
    Assert(ck.failed == 0 && ck.seen >= 7)
}

AllocWpInOld(
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    chunks: mut halo.ChunkPool,
    old: mut halo.OldAllocator,
    nursery: mut halo.Nursery,
    large: mut halo.LargeAllocator,
    bctx: mut barrier.BarrierContext,
    agent_cx: mut cx.Cx,
    wp_sid: u32,
    wp_rec: &trusted.ShapeRecord,
): vm.Error!u32 {
    var h := elements.ObjectHeap.New(c, tbl, pool, bt, chunks, old, nursery, large, bctx, agent_cx, TestSecret)
    return try WindowProxyAlloc(mut h, wp_sid, wp_rec)
}

AllocTwoWinsInNursery(
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    chunks: mut halo.ChunkPool,
    old: mut halo.OldAllocator,
    nursery: mut halo.Nursery,
    large: mut halo.LargeAllocator,
    bctx: mut barrier.BarrierContext,
    agent_cx: mut cx.Cx,
    win_sid: u32,
    win_rec: &trusted.ShapeRecord,
): vm.Error!(w1: u32, w2: u32) {
    var h := elements.ObjectHeap.New(c, tbl, pool, bt, chunks, old, nursery, large, bctx, agent_cx, TestSecret)
    w1 := try closure.NewObjectCell(mut h, win_sid, win_rec, elements.KindNone, closure.NoSlots[..])
    w2 := try closure.NewObjectCell(mut h, win_sid, win_rec, elements.KindNone, closure.NoSlots[..])
    return (w1: w1.idx, w2: w2.idx)
}

SwapWpTargetAndRead(
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    chunks: mut halo.ChunkPool,
    old: mut halo.OldAllocator,
    nursery: mut halo.Nursery,
    large: mut halo.LargeAllocator,
    bctx: mut barrier.BarrierContext,
    agent_cx: mut cx.Cx,
    ss: &shape.ShapeSpace,
    wp_idx: u32,
    target: word.Value,
): vm.Error!word.Value {
    var h := elements.ObjectHeap.New(c, tbl, pool, bt, chunks, old, nursery, large, bctx, agent_cx, TestSecret)
    try WindowProxySwapTarget(mut h, ss, wp_idx, target)
    return WindowProxyTargetChecked(&h, ss, wp_idx) else { word.Null }
}

test "L8-27 review EX9: WindowProxySwapTarget old->nursery write barrier and SATB logging" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 67_108_864)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.NewDefault()
    defer bt.Release(&pool)
    var chunks := halo.ChunkPool.New(&a, &c)
    defer chunks.Close()
    var old := halo.OldAllocator.New(&a, 1, 7)
    defer old.Close()
    var large := halo.LargeAllocator.New(&a, 1, 3)
    defer large.Close()
    var nursery := halo.Nursery.New(&a, 1)
    defer nursery.Forget()
    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    var bctx := try barrier.BarrierContext.NewWithCaps(&a, &pool, 4, 1024, 1024, mut agent_cx)
    defer bctx.Release()
    var ss_store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try shape.ShapeSpace.New(&pool, &ss_store, 4096, 64, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    wp_sid := try ss.GetOrCreateRootShape(none, WindowProxyShapeKey(word.Null, 0, 0))
    wp_rec := ss.GetShape(wp_sid)
    wp_idx := try AllocWpInOld(&c, &tbl, &pool, mut bt, mut chunks, mut old, mut nursery, mut large, mut bctx, mut agent_cx, wp_sid, &wp_rec)
    Assert(bt.LoadState(wp_idx >> 12) == trusted.BlockStateOldPrivate)

    nursery.FixCapacity(1)
    nursery.Attach(&c, mut agent_cx)

    win_sid := try ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, word.Null, 2, 0, 0, 0))
    win_rec := ss.GetShape(win_sid)
    wins := try AllocTwoWinsInNursery(&c, &tbl, &pool, mut bt, mut chunks, mut old, mut nursery, mut large, mut bctx, mut agent_cx, win_sid, &win_rec)
    Assert(halo.IndexInNursery(&bt, wins.w1) && halo.IndexInNursery(&bt, wins.w2))

    win1 := word.EncodeObjectUnchecked(wins.w1)
    win2 := word.EncodeObjectUnchecked(wins.w2)
    Assert(try SwapWpTargetAndRead(&c, &tbl, &pool, mut bt, mut chunks, mut old, mut nursery, mut large, mut bctx, mut agent_cx, &ss, wp_idx, win1) == win1)
    Assert(bctx.RememberedLen() >= 1)

    agent_cx.barrier_state = barrier.BarrierStatePrivateMark
    got2 := try SwapWpTargetAndRead(&c, &tbl, &pool, mut bt, mut chunks, mut old, mut nursery, mut large, mut bctx, mut agent_cx, &ss, wp_idx, win2)
    agent_cx.barrier_state = barrier.BarrierStateIdle
    Assert(got2 == win2 && bctx.SatbTotalLogged() >= 1)
}
