// Why: publishing private objects to public blocks, thin-string shortcutting, two-pass bit commitment, and mixed-block sweeps/handoffs must preserve invariants.
// What: unit tests covering PublicBlockAllocator counters, PublishStep3 and CommitPublishBits, mixed-block sweep and handoff, and PinnedSymbolAllocator/LargeAllocator separation.
// How: constructs nursery and old graphs, runs publish steps and mixed-block sweeps, and verifies line marks, start bits, and dirty flags.

import barrier
import cage
import cx
import oct_platform.vm
import roots
import stack
import trusted
import word

// Publish integration tests: public block buffers/pool, PublishStep3, CommitPublishBits,
// and H8 mixed blocks (`SweepBlock`, `ClearDeadStarts`, `ClearMixedPublicCell`, `HandOffMixedBlocks`).

const PubStrFlatType: u16 = 133
const PubStrSliceType: u16 = 134
const PubStrThinType: u16 = 135

RegisterPublishHaloTypes(shapes: mut trusted.ShapeTable, types: mut trusted.InstanceTypeTable): ?(obj_sid: u32, flat_sid: u32, slice_sid: u32) {
    // Ordinary object with 1 inline slot (24 bytes): instance_type = 1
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
    // String flat (133): 32-byte variable raw payload after word 2
    raw := trusted.FieldKindRaw
    ref_hi := trusted.FieldKindRef32Hi
    types.Register(trusted.InstanceTypeDesc(
        instance_type: PubStrFlatType,
        fixed_internal_words: 2,
        flags: trusted.InstFlagVarMinWord,
        var_count_offset: 16,
        has_word1_refs: 0,
        var_unit: 1,
        var_kind: trusted.VarRaw,
        field_kinds: [raw, ref_hi, 0, 0, 0, 0, 0, 0],
    )) else { return none }
    // String slice (134): 32 bytes, word 2 high ref32 = parent
    types.Register(trusted.InstanceTypeDesc(
        instance_type: PubStrSliceType,
        fixed_internal_words: 2,
        flags: 0,
        var_count_offset: 0,
        has_word1_refs: 0,
        var_unit: 0,
        var_kind: trusted.VarNone,
        field_kinds: [raw, ref_hi, 0, 0, 0, 0, 0, 0],
    )) else { return none }
    // String thin (135): size at offset 24
    types.Register(trusted.InstanceTypeDesc(
        instance_type: PubStrThinType,
        fixed_internal_words: 3,
        flags: 0,
        var_count_offset: 24,
        has_word1_refs: 0,
        var_unit: 1,
        var_kind: trusted.VarSizeBytes,
        field_kinds: [raw, ref_hi, raw, 0, 0, 0, 0, 0],
    )) else { return none }

    var rec := trusted.InvalidShapeRecord
    rec.instance_type = 1
    rec.inline_cap = 1
    rec.prototype = word.Null
    obj_sid := shapes.AllocShape(rec) else { return none }
    return some((obj_sid: obj_sid, flat_sid: u32(PubStrFlatType), slice_sid: u32(PubStrSliceType)))
}

test "L6-05 PC2: PublicBlockAllocator buffer counters, full-block return, and BarrierStatePublicMark separation" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(sys.arena, mut tbl, 1, 8_388_608)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 256)
    defer bt.Release(&pool)
    var chunks := ChunkPool.New(sys.arena, &c)
    defer chunks.Close()
    var pub_pool := try PublicBlockPool.New()
    defer pub_pool.Release()

    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    var old := OldAllocator.New(sys.arena, 1, 1)
    defer old.Close()
    var pub := PublicBlockAllocator.NewWithPool(sys.arena, 1, &pub_pool)
    defer pub.Close()

    // 1. BarrierStatePrivateMark marks private old allocations black, NOT PC2 public allocations.
    agent_cx.barrier_state = barrier.BarrierStatePrivateMark
    priv1 := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 32, 1, 0, none)
    pub1 := try pub.AllocPublic(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 32, 133, 0, true, none)
    Assert(bt.HasMarkBit(priv1))
    Assert(!bt.HasMarkBit(pub1))

    // 2. BarrierStatePublicMark marks PC2 public allocations black, NOT private old allocations.
    agent_cx.barrier_state = barrier.BarrierStatePublicMark
    priv2 := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 32, 1, 0, none)
    pub2 := try pub.AllocPublic(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 32, 133, 0, true, none)
    Assert(!bt.HasMarkBit(priv2))
    Assert(bt.HasMarkBit(pub2))
    Assert(pub.Pc2AllocCount() == 2 && pub.Pc2AllocBytes() == 64)
    Assert(pub_pool.AllocCount() == 2 && pub_pool.AllocBytes() == 64 && pub.Pc2BlocksAcquired() == 1)

    // 3. Filling a 32 KiB PC2 block returns the full block to PublicBlockPool and acquires a second block.
    agent_cx.barrier_state = 0
    for _ in 0..150 {
        _ = try pub.AllocPublic(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 256, 133, 0, true, none)
    }
    Assert(pub.Pc2BlocksAcquired() >= 2)
    Assert(pub.Pc2BlocksReturned() >= 1)
    Assert(pub_pool.FullBlockCount() >= 1)
    Assert(pub.Pc2AllocCount() == 152)
    pub.FlushBuffer(&c, mut bt)
    Assert(pub.Pc2BlocksReturned() == pub.Pc2BlocksAcquired())
}

RunPublishStep3Helper(
    a: &Arena,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    chunks: mut ChunkPool,
    old: mut OldAllocator,
    bctx: mut barrier.BarrierContext,
    agent_cx: mut cx.Cx,
    layouts: Layouts,
    cycle: mut OldCycle,
    large: mut LargeAllocator,
    vs: mut stack.VmStack,
    ct: &trusted.CodeTable,
    src: mut WeakHaloSource,
    trem: mut TrustedRemembered,
    n: mut Nursery,
    pub_alloc: mut PublicBlockAllocator,
    entries: mut List[PublishEntry],
    slots: []PublishRefSlot,
): CannotCollect!PublishOutcome {
    var parts := NurseryParts(c: c, tbl: tbl, pool: pool, bt: mut *bt, chunks: mut *chunks, old: mut *old, bctx: mut *bctx, agent_cx: mut *agent_cx, layouts: layouts, state: none, cycle: mut *cycle, large: mut *large)
    var roots_arg := NurseryRoots(vs: mut *vs, code_table: ct, source: mut *src, trusted_rem: mut *trem)
    return try PublishStep3(a, mut *n, mut parts, mut roots_arg, mut *pub_alloc, mut *entries, slots)
}

RunSweepBlockHelper(
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    chunks: mut ChunkPool,
    old: mut OldAllocator,
    bctx: mut barrier.BarrierContext,
    agent_cx: mut cx.Cx,
    layouts: Layouts,
    cycle: mut OldCycle,
    large: mut LargeAllocator,
    blk: u32,
) {
    var parts := NurseryParts(c: c, tbl: tbl, pool: pool, bt: mut *bt, chunks: mut *chunks, old: mut *old, bctx: mut *bctx, agent_cx: mut *agent_cx, layouts: layouts, state: none, cycle: mut *cycle, large: mut *large)
    SweepBlock(mut parts, blk)
}

test "L6-05 H7 Step 3 & 4: String shortcut (0 GC) and general PublishStep3 + CommitPublishBits" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(sys.arena, mut tbl, 1, 16_777_216)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 512)
    defer bt.Release(&pool)
    var chunks := ChunkPool.New(sys.arena, &c)
    defer chunks.Close()
    var pub_pool := try PublicBlockPool.New()
    defer pub_pool.Release()

    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    var bctx := try barrier.BarrierContext.New(sys.arena, &pool, mut agent_cx)
    defer bctx.Release()
    var ag_blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = ag_blk.Free()
    }
    var ag := ag_blk.Split()

    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    sids := RegisterPublishHaloTypes(mut shapes, mut types).Must()
    layouts := Layouts(shapes: &shapes, types: &types)

    var old := OldAllocator.New(sys.arena, 1, 1)
    defer old.Close()
    var large := LargeAllocator.New(sys.arena, 1, 1)
    defer large.Close()
    var cycle := try OldCycle.New(sys.arena, &pool, 1, 1, 1024)
    defer cycle.Release()
    var n := Nursery.New(sys.arena, 1)
    defer {
        _ = n.Release(&c, &tbl, mut bt, mut chunks, mut agent_cx, none)
    }
    var pub_alloc := PublicBlockAllocator.NewWithPool(sys.arena, 1, &pub_pool)
    defer pub_alloc.Close()

    var ct := try trusted.CodeTable.New(64, 16)
    defer ct.Release()
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var trem := TrustedRemembered.New(sys.arena)
    defer trem.Close()
    var src := WeakHaloSource(roots: List[word.Value].New(sys.arena))

    // Case A: String shortcut when every nursery entry is a string (0 nursery collections).
    // Holder lives in OldPrivate; points to a nursery flat string and nursery slice whose parent is that flat string.
    holder_old := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 24, sids.obj_sid, 0, none)
    flat_nur := try n.AllocCell(&c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, 32, sids.flat_sid, 0x07, 0, none)
    _ = bt.CellStoreRef32(&c, flat_nur, 32, 16, 4) // byte_len = 4 (size = 32)
    sl_nur := try n.AllocCell(&c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, 32, sids.slice_sid, 0x03, 0, none)
    _ = bt.CellStoreRef32(&c, sl_nur, 32, 20, flat_nur)
    _ = barrier.WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, holder_old, 24, cage.ObjectHeaderBytes, word.EncodeStringUnchecked(sl_nur))

    var entries1 := List[PublishEntry].New(sys.arena)
    defer {
        _ = entries1.Done()
    }
    try entries1.Push(PublishEntry(idx: holder_old, size_bytes: 24, is_string: false, is_slice: false, slice_parent: 0))
    try entries1.Push(PublishEntry(idx: sl_nur, size_bytes: 32, is_string: true, is_slice: true, slice_parent: flat_nur))
    try entries1.Push(PublishEntry(idx: flat_nur, size_bytes: 32, is_string: true, is_slice: false, slice_parent: 0))

    var slots1 := List[PublishRefSlot].New(sys.arena)
    defer {
        _ = slots1.Done()
    }
    try slots1.Push(PublishRefSlot(holder: holder_old, holder_bytes: 24, offset: cage.ObjectHeaderBytes, is_ref32: false, is_bigint: false, target: sl_nur))

    cols_before := n.collections
    out1 := try RunPublishStep3Helper(sys.arena, &c, &tbl, &pool, mut bt, mut chunks, mut old, mut bctx, mut agent_cx, layouts, mut cycle, mut large, mut vs, &ct, mut src, mut trem, mut n, mut pub_alloc, mut entries1, slots1.Items())
    Assert(out1.collections == 0 && n.collections == cols_before)
    Assert(out1.copied_to_public == 2 && out1.thin_created == 2)
    Assert(bt.CellLoadShapeId(&c, flat_nur, 32) == ThinStringLayout)
    Assert(bt.CellLoadShapeId(&c, sl_nur, 32) == ThinStringLayout)
    new_sl := entries1.Items()[1].idx
    new_flat := entries1.Items()[2].idx
    Assert(bt.LoadState(new_sl >> 12) == trusted.BlockStatePublic && bt.LoadState(new_flat >> 12) == trusted.BlockStatePublic)
    Assert(bt.CellLoadRef32(&c, new_sl, 32, 20) == new_flat)
    Assert(bt.CellLoadValue(&c, holder_old, 24, cage.ObjectHeaderBytes) == word.EncodeStringUnchecked(new_sl))

    // Commit Step 4 on entries1 using &roots.Heap: turns holder_old's block Mixed and marks all public+pinned.
    var hp := roots.Heap.Of(mut ag)
    committed1 := CommitPublishBits(&hp, &c, mut bt, mut cycle.pub_starts, entries1.Items())
    Assert(committed1 == 3)
    Assert(bt.LoadState(holder_old >> 12) == trusted.BlockStateMixed)
    Assert(cycle.pub_starts.Has(holder_old))
    Assert((bt.CellLoadGc(&c, holder_old, 24) & (cage.GcPublic | cage.GcPinned | cage.GcRemembered)) == (cage.GcPublic | cage.GcPinned))

    // Case B: General PublishStep3 when publish list contains a nursery non-string object -> runs 1 collection.
    nur_obj := try n.AllocCell(&c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, 24, sids.obj_sid, 0, 0, none)
    _ = bt.CellStoreValue(&c, nur_obj, 24, cage.ObjectHeaderBytes, word.EncodeStringUnchecked(new_sl))
    try src.roots.Push(word.EncodeObjectUnchecked(nur_obj))

    var entries2 := List[PublishEntry].New(sys.arena)
    defer {
        _ = entries2.Done()
    }
    try entries2.Push(PublishEntry(idx: nur_obj, size_bytes: 24, is_string: false, is_slice: false, slice_parent: 0))
    var empty_slots := List[PublishRefSlot].New(sys.arena)
    defer {
        _ = empty_slots.Done()
    }
    out2 := try RunPublishStep3Helper(sys.arena, &c, &tbl, &pool, mut bt, mut chunks, mut old, mut bctx, mut agent_cx, layouts, mut cycle, mut large, mut vs, &ct, mut src, mut trem, mut n, mut pub_alloc, mut entries2, empty_slots.Items())
    Assert(out2.collections == 1 && n.collections == cols_before +% 1)
    Assert(out2.copied_to_public == 1 && out2.thin_created == 0)
    pub_obj := entries2.Items()[0].idx
    Assert(pub_obj != nur_obj && bt.LoadState(pub_obj >> 12) == trusted.BlockStatePublic)
    Assert((bt.CellLoadGc(&c, pub_obj, 24) & (cage.GcPublic | cage.GcPinned)) == (cage.GcPublic | cage.GcPinned))
    Assert(src.roots.Items()[0] == word.EncodeObjectUnchecked(pub_obj))
}

test "L6-05 H8: Mixed block sweep preserves public starts/lines, clears dead private cells, and HandOffMixedBlocks returns to Public" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(sys.arena, mut tbl, 1, 8_388_608)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 256)
    defer bt.Release(&pool)
    var chunks := ChunkPool.New(sys.arena, &c)
    defer chunks.Close()
    var pub_pool := try PublicBlockPool.New()
    defer pub_pool.Release()

    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    var bctx := try barrier.BarrierContext.New(sys.arena, &pool, mut agent_cx)
    defer bctx.Release()
    var ag_blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = ag_blk.Free()
    }
    var ag := ag_blk.Split()

    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    sids := RegisterPublishHaloTypes(mut shapes, mut types).Must()
    layouts := Layouts(shapes: &shapes, types: &types)

    var old := OldAllocator.New(sys.arena, 1, 1)
    defer old.Close()
    var large := LargeAllocator.New(sys.arena, 1, 1)
    defer large.Close()
    var cycle := try OldCycle.New(sys.arena, &pool, 1, 1, 1024)
    defer cycle.Release()

    // Place a soon-to-be-public cell on line 0, and two private cells on lines 0 and 5 (line 5 unmarked = dead!).
    pub_cell := try old.AllocAtLineOffset(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 0, 24, sids.obj_sid, 0, none)
    blk := pub_cell >> 12
    dead_line0 := try old.AllocAtLineOffset(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 4, 24, sids.obj_sid, 0, none)
    // Put dead_line5 in line 5 of the same block.
    dead_line5 := (blk *% trusted.GranulesPerBlock) +% (5 *% GranulesPerLine)
    Assert(bt.SetStartBit(dead_line5) && bt.CellInitWord0(&c, dead_line5, 24, sids.obj_sid, 0, cage.GcBarrier, 0))
    Assert(dead_line5 >> 12 == blk)

    var entries := [PublishEntry(idx: pub_cell, size_bytes: 24, is_string: false, is_slice: false, slice_parent: 0)]
    var hp := roots.Heap.Of(mut ag)
    _ = CommitPublishBits(&hp, &c, mut bt, mut cycle.pub_starts, entries[..])
    Assert(bt.LoadState(blk) == trusted.BlockStateMixed)
    Assert(bt.GetDesc(blk).pinned_count == 1)

    // Private sweep: epoch 1, line 0 not marked by private GC (only pub_starts keeps it live!), line 5 dead.
    RunSweepBlockHelper(&c, &tbl, &pool, mut bt, mut chunks, mut old, mut bctx, mut agent_cx, layouts, mut cycle, mut large, blk)
    Assert(bt.LoadState(blk) == trusted.BlockStateMixed)
    Assert(bt.HasStartBit(pub_cell))
    Assert(!bt.HasStartBit(dead_line0))
    Assert(!bt.HasStartBit(dead_line5))
    Assert(bt.GetLineMark(blk, 0) == 1)

    // Public sweep removing a second public cell decrements pinned_count and clears its public-start bit.
    pub_cell2 := (blk *% trusted.GranulesPerBlock) +% (2 *% GranulesPerLine)
    Assert(bt.SetStartBit(pub_cell2) && bt.CellInitWord0(&c, pub_cell2, 24, sids.obj_sid, 0, cage.GcBarrier, 0))
    var entries2 := [PublishEntry(idx: pub_cell2, size_bytes: 24, is_string: false, is_slice: false, slice_parent: 0)]
    _ = CommitPublishBits(&hp, &c, mut bt, mut cycle.pub_starts, entries2[..])
    Assert(bt.GetDesc(blk).pinned_count == 2 && cycle.pub_starts.Has(pub_cell2))
    Assert(ClearMixedPublicCell(&c, mut bt, mut cycle.pub_starts, layouts, pub_cell2))
    Assert(bt.GetDesc(blk).pinned_count == 1 && !cycle.pub_starts.Has(pub_cell2) && !bt.HasStartBit(pub_cell2))
    Assert(cycle.pub_starts.Has(pub_cell) && bt.HasStartBit(pub_cell))

    // Agent teardown handoff: Mixed -> Public (owner = 0, dead private starts cleared, role flags cleared).
    dead_priv := (blk *% trusted.GranulesPerBlock) +% (4 *% GranulesPerLine)
    Assert(bt.SetStartBit(dead_priv) && bt.CellInitWord0(&c, dead_priv, 24, sids.obj_sid, 0, cage.GcBarrier, 0))
    handed := HandOffMixedBlocks(&c, mut bt, &old, mut cycle.pub_starts, some(&pub_pool), 1)
    Assert(handed == 1)
    Assert(bt.LoadState(blk) == trusted.BlockStatePublic && bt.GetDesc(blk).owner == 0)
    Assert(bt.HasStartBit(pub_cell) && !bt.HasStartBit(dead_priv))
    Assert(cycle.pub_starts.IsBlockEmpty(blk))
    Assert(pub_pool.BlockCount() >= 1)
}

test "L6-05 review: PinnedSymbolAllocator handoff, Dirty flag preservation, LargeAllocator mark separation, and GcLarge relocation" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(sys.arena, mut tbl, 1, 16_777_216)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 512)
    defer bt.Release(&pool)
    var chunks := ChunkPool.New(sys.arena, &c)
    defer chunks.Close()
    var pub_pool := try PublicBlockPool.New()
    defer pub_pool.Release()

    // PublicBlockPool guardrails & ordered publication.
    Assert(!pub_pool.RegisterBlock(0xFFFF_FFFF))
    Assert(pub_pool.BlockCount() == 0 && pub_pool.BlockAt(0) == 0 && pub_pool.BlockAt(99_999) == 0)

    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    var bctx := try barrier.BarrierContext.New(sys.arena, &pool, mut agent_cx)
    defer bctx.Release()
    var ag_blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = ag_blk.Free()
    }
    var ag := ag_blk.Split()

    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    sids := RegisterPublishHaloTypes(mut shapes, mut types).Must()
    layouts := Layouts(shapes: &shapes, types: &types)

    var old := OldAllocator.New(sys.arena, 1, 1)
    defer old.Close()
    var pin := PinnedSymbolAllocator.New(sys.arena, 1, 1)
    defer pin.Close()
    var large := LargeAllocator.New(sys.arena, 1, 1)
    defer large.Close()
    var cycle := try OldCycle.New(sys.arena, &pool, 1, 1, 1024)
    defer cycle.Release()
    var n := Nursery.New(sys.arena, 1)
    defer {
        _ = n.Release(&c, &tbl, mut bt, mut chunks, mut agent_cx, none)
    }
    var pub_alloc := PublicBlockAllocator.NewWithPool(sys.arena, 1, &pub_pool)
    defer pub_alloc.Close()

    var ct := try trusted.CodeTable.New(64, 16)
    defer ct.Release()
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var trem := TrustedRemembered.New(sys.arena)
    defer trem.Close()
    var src := WeakHaloSource(roots: List[word.Value].New(sys.arena))

    // 1. LargeAllocator mark phase separation (OS7 / PC2).
    agent_cx.barrier_state = barrier.BarrierStatePrivateMark
    priv_lg := try large.AllocLarge(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 16_384, sids.flat_sid, 0, false, none)
    _ = bt.CellStoreRef32(&c, priv_lg, 16_384, 16, 16_360)
    pub_lg := try large.AllocLarge(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 16_384, sids.flat_sid, 0, true, none)
    _ = bt.CellStoreRef32(&c, pub_lg, 16_384, 16, 16_360)
    Assert(bt.HasMarkBit(priv_lg) && !bt.HasMarkBit(pub_lg))

    agent_cx.barrier_state = barrier.BarrierStatePublicMark
    priv_lg2 := try large.AllocLarge(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 16_384, sids.flat_sid, 0, false, none)
    _ = bt.CellStoreRef32(&c, priv_lg2, 16_384, 16, 16_360)
    pub_lg2 := try large.AllocLarge(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 16_384, sids.flat_sid, 0, true, none)
    _ = bt.CellStoreRef32(&c, pub_lg2, 16_384, 16, 16_360)
    Assert(!bt.HasMarkBit(priv_lg2) && bt.HasMarkBit(pub_lg2))
    agent_cx.barrier_state = 0

    // 2. OldPrivate Dirty flag + PinnedSymbolAllocator BlockFlagPinnedOnly preserved on OldPrivate -> Mixed
    //    and HandOffMixedBlocks hands off BOTH old and pinned-symbol mixed blocks.
    dirty_old := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 24, sids.obj_sid, 0, none)
    dirty_blk := dirty_old >> 12
    Assert(bt.FetchOrFlags(dirty_blk, trusted.BlockFlagDirty))
    sym_pin := try pin.AllocPinned(&c, &tbl, &pool, mut bt, mut chunks, mut old.pinned_credit, &agent_cx, 24, sids.obj_sid, 0, none)
    pin_blk := sym_pin >> 12
    Assert((bt.LoadStateFlags(pin_blk).flags & trusted.BlockFlagPinnedOnly) != 0)

    // 3. Private GcLarge cell held by dirty_old relocates to BlockStatePublic | BlockFlagLarge in PublishStep3 (0 GC).
    _ = barrier.WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, dirty_old, 24, cage.ObjectHeaderBytes, word.EncodeStringUnchecked(priv_lg2))
    var entries := List[PublishEntry].New(sys.arena)
    defer {
        _ = entries.Done()
    }
    try entries.Push(PublishEntry(idx: dirty_old, size_bytes: 24, is_string: false, is_slice: false, slice_parent: 0))
    try entries.Push(PublishEntry(idx: sym_pin, size_bytes: 24, is_string: false, is_slice: false, slice_parent: 0))
    try entries.Push(PublishEntry(idx: priv_lg2, size_bytes: 16_384, is_string: true, is_slice: false, slice_parent: 0))
    var rslots := List[PublishRefSlot].New(sys.arena)
    defer {
        _ = rslots.Done()
    }
    try rslots.Push(PublishRefSlot(holder: dirty_old, holder_bytes: 24, offset: cage.ObjectHeaderBytes, is_ref32: false, is_bigint: false, target: priv_lg2))

    out := try RunPublishStep3Helper(sys.arena, &c, &tbl, &pool, mut bt, mut chunks, mut old, mut bctx, mut agent_cx, layouts, mut cycle, mut large, mut vs, &ct, mut src, mut trem, mut n, mut pub_alloc, mut entries, rslots.Items())
    Assert(out.collections == 0 && out.copied_to_public == 1)
    reloc_lg := entries.Items()[2].idx
    Assert(reloc_lg != priv_lg2 && bt.LoadState(reloc_lg >> 12) == trusted.BlockStatePublic)
    Assert((bt.LoadStateFlags(reloc_lg >> 12).flags & trusted.BlockFlagLarge) != 0)
    Assert(bt.CellLoadValue(&c, dirty_old, 24, cage.ObjectHeaderBytes) == word.EncodeStringUnchecked(reloc_lg))

    var hp := roots.Heap.Of(mut ag)
    _ = CommitPublishBits(&hp, &c, mut bt, mut cycle.pub_starts, entries.Items())
    Assert(bt.LoadState(dirty_blk) == trusted.BlockStateMixed && (bt.LoadStateFlags(dirty_blk).flags & trusted.BlockFlagDirty) != 0)
    Assert(bt.LoadState(pin_blk) == trusted.BlockStateMixed && (bt.LoadStateFlags(pin_blk).flags & trusted.BlockFlagPinnedOnly) != 0)

    handed := HandOffMixedBlocks(&c, mut bt, &old, mut cycle.pub_starts, some(&pub_pool), 1)
    Assert(handed == 2)
    Assert(bt.LoadState(dirty_blk) == trusted.BlockStatePublic && bt.GetDesc(dirty_blk).owner == 0)
    Assert(bt.LoadState(pin_blk) == trusted.BlockStatePublic && bt.GetDesc(pin_blk).owner == 0)
    Assert(pub_pool.BlockCount() >= 2)
}
