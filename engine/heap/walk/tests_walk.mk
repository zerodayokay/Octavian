// Why: verifies `walk.Walk` across clean layouts and every planted corruption fault (headers, shapes, start bits, block flags, values, refs, and accessor pairs).
// What: tests for wrapped last-block bounds, clean multi-layout heaps, single-fault injection per `Fault` variant, variable-size layouts, `SharedArray`, and accessor-pair rules.
// How: constructs clean synthetic heaps and mutates individual words, descriptors, or start bits to verify exact `Fault` codes and locations.

import cage
import cx
import halo
import oct_platform.vm
import trusted
import word

// Test instance types: an object with word 1 and no internal words; a function with three internal words
// and captures counted at byte 24; and internal layouts without word 1: an 8-byte cell, a cell of k value words
// counted at byte 8, a one-value closure cell, a cell of two ref32s; and, for variable kinds, each
// counted at byte 8: an `Any` store's elements, a `Ref32` store's slots, and a string's bytes.
const TObj: u16 = 1
const TFn: u16 = 3
const TCell8: u16 = 200
const TVar: u16 = 201
const TBox: u16 = 202
const TRefs: u16 = 203
const TElems: u16 = 204
const TRef32s: u16 = 205
const TBytes: u16 = 206

TypeDesc(t: u16, fixed: u8, flags: u8, word1: u8, kinds: [8]u8): trusted.InstanceTypeDesc {
    return trusted.InstanceTypeDesc(
        instance_type: t,
        fixed_internal_words: fixed,
        flags: flags,
        var_count_offset: 0,
        has_word1_refs: word1,
        var_unit: 0,
        var_kind: trusted.VarNone,
        field_kinds: kinds,
    )
}

/// `d` with a variable part of `kind` units of `unit` bytes counted at byte `off` (QR6).
VarDesc(d: trusted.InstanceTypeDesc, off: u8, unit: u8, kind: u8): trusted.InstanceTypeDesc {
    var v := d
    v.var_count_offset = off
    v.var_unit = unit
    v.var_kind = kind
    return v
}

RegisterTestTypes(types: mut trusted.InstanceTypeTable): vm.Error!void {
    raw_k := trusted.FieldKindRaw
    val := trusted.FieldKindValue
    internal := trusted.InstFlagInternalLayout | trusted.InstFlagNoWord1
    counted: [8]u8 = [raw_k, 0, 0, 0, 0, 0, 0, 0]
    try types.Register(TypeDesc(TObj, 0, 0, 1, [0; 8]))
    try types.Register(VarDesc(TypeDesc(TFn, 3, 0, 1, [raw_k, raw_k, val, 0, 0, 0, 0, 0]), 24, 8, trusted.VarCaptures))
    try types.Register(TypeDesc(TCell8, 0, internal, 0, [0; 8]))
    try types.Register(VarDesc(TypeDesc(TVar, 1, internal, 0, counted), 8, 8, trusted.VarCaptures))
    try types.Register(TypeDesc(TBox, 1, internal, 0, [val, 0, 0, 0, 0, 0, 0, 0]))
    try types.Register(TypeDesc(TRefs, 1, internal, 0, [trusted.FieldKindRef32Pair, 0, 0, 0, 0, 0, 0, 0]))
    try types.Register(VarDesc(TypeDesc(TElems, 1, internal, 0, counted), 8, 8, trusted.VarElements))
    try types.Register(VarDesc(TypeDesc(TRef32s, 1, internal, 0, counted), 8, 4, trusted.VarRef32))
    try types.Register(VarDesc(TypeDesc(TBytes, 1, internal, 0, counted), 8, 1, trusted.VarRaw))
}

ShapeOf(shapes: &trusted.ShapeTable, t: u16, internal_words: u8, cap: u8): vm.Error!u32 {
    var rec := trusted.InvalidShapeRecord
    rec.instance_type = t
    rec.internal_words = internal_words
    rec.inline_cap = cap
    rec.prototype = word.Null
    return try shapes.AllocShape(rec)
}

/// Places a cell by hand: its start bit outside the nursery, word 0, and a zeroed word 1.
PlaceCell(c: &cage.Cage, bt: &trusted.BlockTable, idx: u32, bytes: u64, sid: u32, gc: u8, nursery: bool): bool {
    if !nursery && !bt.SetStartBit(idx) {
        return false
    }
    return bt.CellInitWord0(c, idx, bytes, sid, 0, gc, 0) && (bytes < cage.ObjectHeaderBytes || bt.CellInitWord1(c, idx, bytes, 0, 0))
}

Run(
    a: &Arena,
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    shapes: &trusted.ShapeTable,
    types: &trusted.InstanceTypeTable,
    open_top: u32,
    hooks: &cx.VerifyHooks,
): OutOfMemory!Report {
    v := HeapView(c: c, bt: bt, shapes: shapes, types: types, open_top: open_top, open_block: open_top >> 12)
    return try Walk(a, &v, hooks)
}

/// The object-side hook of the tests: fails the cell whose index is the context word with O4's code.
FailCellAtCtx(ctx: uint, idx: u32): u32 {
    if uint(idx) == ctx {
        return cx.InvariantCode(0x4F, 4)
    }
    return cx.CheckPassed
}

test "HV1 walks and indexes the last cage block through its wrapped end" (sys: &System) {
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
    try RegisterTestTypes(mut types)

    b := trusted.DefaultMaxBlocks -% 1
    base := b *% trusted.GranulesPerBlock
    last_cell: u32 = 0xFFFF_FFFE
    try bt.EnsureChunkMeta(&pool, cage.TotalUsableChunks -% 1)
    try c.CommitObjectRange(&tbl, cage.UsableCageSize -% cage.BlockSize, cage.BlockSize)
    Assert(bt.TryTransitionState(b, trusted.BlockStateNursery, 1, 0))
    Assert(halo.WriteFillerCell(&c, mut bt, base, cage.BlockSize -% 16, false))
    Assert(PlaceCell(&c, &bt, last_cell, 16, u32(TRefs), 0, true))
    Assert(bt.CellStoreRef32(&c, last_cell, 16, 8, last_cell))

    var v := HeapView(c: &c, bt: &bt, shapes: &shapes, types: &types, open_top: last_cell, open_block: b)
    hooks := cx.NoVerifyHooks
    partial := try Walk(&a, &v, &hooks)
    Assert(partial.Ok() && partial.cells == 1)
    v.open_top = 0
    full := try Walk(&a, &v, &hooks)
    Assert(full.Ok() && full.cells == 2)
    v.open_block = 0
    closed := try Walk(&a, &v, &hooks)
    Assert(closed.Ok() && closed.cells == 2)
    // The cell's second granule is readable, but it is absent from the nursery's start index.
    Assert(bt.CellStoreRef32(&c, last_cell, 16, 8, last_cell +% 1))
    bad_ref := try Walk(&a, &v, &hooks)
    Assert(bad_ref.fault == Fault.DanglingRef && bad_ref.at == last_cell)
}

test "HV1 walk: a clean heap of every layout and block kind, then one seeded corruption per checked fact" (sys: &System) {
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
    var bt := try trusted.BlockTable.New(8192, 128)
    defer bt.Release(&pool)
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    try RegisterTestTypes(mut types)
    var chunks := halo.ChunkPool.New(&a, &c)
    defer chunks.Close()
    var large := halo.LargeAllocator.New(&a, 1, 3)
    defer large.Close()
    agent_cx := cx.NewCx()
    hooks := cx.NoVerifyHooks

    obj_shape := try ShapeOf(&shapes, TObj, 0, 2)
    mid_shape := try ShapeOf(&shapes, TObj, 0, 62)
    fn_shape := try ShapeOf(&shapes, TFn, 4, 1)
    mismatched := try ShapeOf(&shapes, TObj, 1, 1)

    blk_a := try chunks.AcquireBlock(&c, &tbl, &pool, mut bt, trusted.BlockStateOldPrivate, 1, 0, none)
    blk_o := try chunks.AcquireBlock(&c, &tbl, &pool, mut bt, trusted.BlockStateOldPrivate, 1, trusted.BlockFlagOverflow, none)
    blk_p := try chunks.AcquireBlock(&c, &tbl, &pool, mut bt, trusted.BlockStateOldPrivate, 1, trusted.BlockFlagPinnedOnly, none)
    blk_u := try chunks.AcquireBlock(&c, &tbl, &pool, mut bt, trusted.BlockStatePublic, 0, 0, none)
    blk_n := try chunks.AcquireBlock(&c, &tbl, &pool, mut bt, trusted.BlockStateNursery, 1, 0, none)

    // The nursery block: one object, then a filler to the block's end (IM4: parseable by sizes alone).
    nobj := blk_n *% trusted.GranulesPerBlock
    Assert(PlaceCell(&c, &bt, nobj, 32, obj_shape, 0, true))
    Assert(halo.WriteFillerCell(&c, mut bt, nobj +% 4, cage.BlockSize -% 32, false))

    // Block A: an object, a box, a function with one capture, a ref32 pair and a variable cell of two words.
    base := blk_a *% trusted.GranulesPerBlock
    obj := base
    box := base +% 4
    fun := base +% 6
    refs := base +% 13
    var_cell := base +% 15
    Assert(PlaceCell(&c, &bt, obj, 32, obj_shape, cage.GcBarrier, false))
    Assert(PlaceCell(&c, &bt, box, 16, u32(TBox), cage.GcBarrier, false))
    Assert(PlaceCell(&c, &bt, fun, 56, fn_shape, cage.GcBarrier, false))
    Assert(PlaceCell(&c, &bt, refs, 16, u32(TRefs), cage.GcBarrier, false))
    Assert(PlaceCell(&c, &bt, var_cell, 32, u32(TVar), cage.GcBarrier, false))
    Assert(bt.CellStoreRef32(&c, var_cell, 32, 8, 2))
    Assert(bt.CellStoreRef32(&c, fun, 56, 24, 1))
    slot0 := cage.ObjectHeaderBytes
    slot1 := slot0 +% 8
    Assert(bt.CellStoreValue(&c, obj, 32, slot0, word.EncodeObject(nobj).Must()))
    Assert(bt.CellStoreValue(&c, obj, 32, slot1, word.BoxInt32(7)))
    Assert(bt.CellStoreRef32(&c, obj, 32, cage.OffElements, var_cell))
    Assert(bt.CellStoreValue(&c, box, 16, 8, word.Uninitialized))
    Assert(bt.CellStoreValue(&c, fun, 56, 32, word.Undefined))
    Assert(bt.CellStoreValue(&c, fun, 56, 40, word.EncodeObject(box).Must()))
    Assert(bt.CellStoreValue(&c, fun, 56, 48, word.Null))
    Assert(bt.CellStoreRef32(&c, refs, 16, 8, obj))

    // A medium cell in the overflow block, a pinned cell in the pinned-only block, a public cell in the public block.
    medium := blk_o *% trusted.GranulesPerBlock
    Assert(PlaceCell(&c, &bt, medium, 512, mid_shape, cage.GcBarrier, false))
    pinned := blk_p *% trusted.GranulesPerBlock
    Assert(PlaceCell(&c, &bt, pinned, 32, obj_shape, cage.GcPinned | cage.GcBarrier, false))
    public := blk_u *% trusted.GranulesPerBlock
    Assert(PlaceCell(&c, &bt, public, 32, obj_shape, cage.GcPublic, false))

    // A 40 KiB large cell spans two blocks of a large chunk (AL6).
    big_bytes: u64 = 40_960
    big := try large.AllocLarge(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, big_bytes, u32(TVar), 0, false, none)
    Assert(bt.CellStoreRef32(&c, big, big_bytes, 8, Trunc[u32]((big_bytes -% 16) >> 3)))
    big_blk2 := (big >> 12) +% 1

    clean := (try Run(&a, &c, &bt, &shapes, &types, 0, &hooks))
    Assert(clean.Ok() && clean.cells == 11)

    // IM2: an old-private block without an owner; a free block with one.
    d := bt.GetDesc(blk_a)
    var bad := d
    bad.owner = 0
    Assert(bt.SetDesc(blk_a, bad))
    r1 := (try Run(&a, &c, &bt, &shapes, &types, 0, &hooks))
    Assert(r1.fault == Fault.BlockState && r1.at == blk_a)
    Assert(bt.SetDesc(blk_a, d))
    free_blk := blk_n +% 1
    fd := bt.GetDesc(free_blk)
    var bad_free := fd
    bad_free.owner = 4
    Assert(bt.SetDesc(free_blk, bad_free))
    Assert((try Run(&a, &c, &bt, &shapes, &types, 0, &hooks)).fault == Fault.BlockState)
    Assert(bt.SetDesc(free_blk, fd))
    // IM3: a role flag on a free block.
    Assert(bt.FetchOrFlags(free_blk, trusted.BlockFlagLarge))
    r_free_flags := try Run(&a, &c, &bt, &shapes, &types, 0, &hooks)
    Assert(r_free_flags.fault == Fault.BlockFlags && r_free_flags.at == free_blk)
    Assert(bt.SetDesc(free_blk, fd))

    // IM3: an overflow flag on a public block.
    ud := bt.GetDesc(blk_u)
    Assert(bt.FetchOrFlags(blk_u, trusted.BlockFlagOverflow))
    r2 := (try Run(&a, &c, &bt, &shapes, &types, 0, &hooks))
    Assert(r2.fault == Fault.BlockFlags && r2.at == blk_u)
    Assert(bt.SetDesc(blk_u, ud))

    // IM4: a start bit in a nursery block.
    Assert(bt.SetStartBit(nobj))
    r3 := (try Run(&a, &c, &bt, &shapes, &types, 0, &hooks))
    Assert(r3.fault == Fault.NurseryStart && r3.at == blk_n)
    Assert(bt.ClearStartBit(nobj))

    // IM1: a 32-byte cell at the block's last granule runs into the next block.
    tail := base +% trusted.GranulesPerBlock -% 1
    Assert(PlaceCell(&c, &bt, tail, 8, obj_shape, cage.GcBarrier, false))
    r4 := (try Run(&a, &c, &bt, &shapes, &types, 0, &hooks))
    Assert(r4.fault == Fault.CrossesBlock && r4.at == tail)
    Assert(bt.ClearStartBit(tail))

    // O6: `forwarded` outside a collection.
    _ = bt.CellFetchOrGc(&c, obj, 32, cage.GcForwarded)
    r5 := (try Run(&a, &c, &bt, &shapes, &types, 0, &hooks))
    Assert(r5.fault == Fault.Forwarded && r5.at == obj)
    _ = bt.CellFetchAndGc(&c, obj, 32, ~cage.GcForwarded)

    // Internal id naming an object instance type, an id that names no live shape, and a shape whose
    // internal words disagree with its instance type's.
    for wrong in [u32(TObj), 3000] {
        Assert(bt.CellStoreShapeId(&c, obj, 32, wrong))
        r6 := (try Run(&a, &c, &bt, &shapes, &types, 0, &hooks))
        Assert(r6.fault == Fault.BadShape && r6.at == obj)
    }
    Assert(bt.CellStoreShapeId(&c, obj, 32, mismatched))
    Assert((try Run(&a, &c, &bt, &shapes, &types, 0, &hooks)).fault == Fault.SizeMismatch)
    Assert(bt.CellStoreShapeId(&c, obj, 32, obj_shape))

    // O1 against IM4: a start bit inside the object.
    Assert(bt.SetStartBit(obj +% 1))
    r7 := (try Run(&a, &c, &bt, &shapes, &types, 0, &hooks))
    Assert(r7.fault == Fault.StartInsideCell && r7.at == obj +% 1)
    Assert(bt.ClearStartBit(obj +% 1))

    // AL2: `large` on a 32-byte cell; an oversized cell without it, in an ordinary block.
    _ = bt.CellFetchOrGc(&c, obj, 32, cage.GcLarge)
    Assert((try Run(&a, &c, &bt, &shapes, &types, 0, &hooks)).fault == Fault.SizeClass)
    _ = bt.CellFetchAndGc(&c, obj, 32, ~cage.GcLarge)
    Assert(bt.CellStoreRef32(&c, var_cell, 32, 8, 2000))
    r_al2 := try Run(&a, &c, &bt, &shapes, &types, 0, &hooks)
    Assert(r_al2.fault == Fault.SizeClass && r_al2.at == var_cell)
    // O1: a count sizing the cell to the whole usable cage, whose granule count no u32 holds, is no layout.
    Assert(bt.CellStoreRef32(&c, var_cell, 32, 8, 0xFFFF_FFFE))
    r_huge := try Run(&a, &c, &bt, &shapes, &types, 0, &hooks)
    Assert(r_huge.fault == Fault.BadShape && r_huge.at == var_cell)
    Assert(bt.CellStoreRef32(&c, var_cell, 32, 8, 2))

    // AL4: a small cell in the overflow block; a pinned-only block's cell without `pinned`.
    Assert(bt.CellStoreShapeId(&c, medium, 512, obj_shape))
    r8 := (try Run(&a, &c, &bt, &shapes, &types, 0, &hooks))
    Assert(r8.fault == Fault.OverflowBlock && r8.at == medium)
    Assert(bt.CellStoreShapeId(&c, medium, 512, mid_shape))
    _ = bt.CellFetchAndGc(&c, pinned, 32, ~cage.GcPinned)
    r9 := (try Run(&a, &c, &bt, &shapes, &types, 0, &hooks))
    Assert(r9.fault == Fault.PinnedBlock && r9.at == pinned)
    _ = bt.CellFetchOrGc(&c, pinned, 32, cage.GcPinned)

    // AL6: the large cell's second block names another owner.
    ld := bt.GetDesc(big_blk2)
    var bad_large := ld
    bad_large.owner = 2
    Assert(bt.SetDesc(big_blk2, bad_large))
    r10 := (try Run(&a, &c, &bt, &shapes, &types, 0, &hooks))
    Assert(r10.fault == Fault.LargeCell && r10.at == big)
    Assert(bt.SetDesc(big_blk2, ld))
    // AL6: a public large cell in the agent's private large block.
    _ = bt.CellFetchOrGc(&c, big, big_bytes, cage.GcPublic)
    r_pub := try Run(&a, &c, &bt, &shapes, &types, 0, &hooks)
    Assert(r_pub.fault == Fault.LargeCell && r_pub.at == big)
    _ = bt.CellFetchAndGc(&c, big, big_bytes, ~cage.GcPublic)

    // Large run against committed memory: the cell's run is 10 pages, so its second block is committed only to
    // page 9. A start bit on page 12, and a reference to it, are reported without a read (each faulted before the
    // descriptor recorded runs); so is a count that sizes the cell past its run.
    Assert(bt.GetDesc(big >> 12).LargeRunPages(big) == 10)
    stray := big +% (12 *% trusted.GranulesPerPage)
    Assert(bt.SetStartBit(stray))
    r_stray := try Run(&a, &c, &bt, &shapes, &types, 0, &hooks)
    Assert(r_stray.fault == Fault.LargeCell && r_stray.at == stray && r_stray.failures == 1)
    Assert(bt.CellStoreValue(&c, obj, 32, slot0, word.EncodeObjectUnchecked(stray)))
    r_stray_ref := try Run(&a, &c, &bt, &shapes, &types, 0, &hooks)
    Assert(r_stray_ref.fault == Fault.DanglingRef && r_stray_ref.at == obj && r_stray_ref.failures == 2)
    Assert(bt.CellStoreValue(&c, obj, 32, slot0, word.EncodeObject(nobj).Must()))
    Assert(bt.ClearStartBit(stray))
    big_count := Trunc[u32]((big_bytes -% 16) >> 3)
    Assert(bt.CellStoreRef32(&c, big, big_bytes, 8, big_count +% 600))
    r_run := try Run(&a, &c, &bt, &shapes, &types, 0, &hooks)
    Assert(r_run.fault == Fault.LargeCell && r_run.at == big && r_run.failures == 1)
    Assert(bt.CellStoreRef32(&c, big, big_bytes, 8, big_count))

    // HV1's gc-byte rule: a private cell in a public block; a public cell in an old-private block.
    _ = bt.CellFetchAndGc(&c, public, 32, ~cage.GcPublic)
    Assert((try Run(&a, &c, &bt, &shapes, &types, 0, &hooks)).fault == Fault.GcBlock)
    _ = bt.CellFetchOrGc(&c, public, 32, cage.GcPublic)
    _ = bt.CellFetchOrGc(&c, obj, 32, cage.GcPublic)
    Assert((try Run(&a, &c, &bt, &shapes, &types, 0, &hooks)).fault == Fault.GcBlock)
    _ = bt.CellFetchAndGc(&c, obj, 32, ~cage.GcPublic)

    // V1, V7: a non-canonical NaN, a special past 7 and a sentinel are no value; a hole is no property value, but
    // an internal field may hold any special (the box holds `uninitialized`).
    bad_words: [4]word.Value = [0x7FF0_0000_0000_0001, 0xFFFA_0000_0000_0009, word.Exc, 0xFFFF_0000_0000_0001]
    for w in bad_words {
        Assert(bt.CellStoreValue(&c, obj, 32, slot1, w))
        r11 := (try Run(&a, &c, &bt, &shapes, &types, 0, &hooks))
        Assert(r11.fault == Fault.BadValue && r11.at == obj)
    }
    Assert(bt.CellStoreValue(&c, obj, 32, slot1, word.Hole))
    Assert((try Run(&a, &c, &bt, &shapes, &types, 0, &hooks)).fault == Fault.InternalSpecial)
    Assert(bt.CellStoreValue(&c, obj, 32, slot1, word.BoxInt32(7)))
    Assert(bt.CellStoreValue(&c, box, 16, 8, word.Hole))
    Assert((try Run(&a, &c, &bt, &shapes, &types, 0, &hooks)).Ok())
    Assert(bt.CellStoreValue(&c, box, 16, 8, word.Uninitialized))

    // Interior references: a reference into a nursery cell's interior, a ref32 into a cell's interior, a reference into a
    // free block; and with the bump cursor at the nursery block's start, the nursery object is no cell yet.
    for w in [word.EncodeObjectUnchecked(nobj +% 1), word.EncodeStringUnchecked((free_blk *% trusted.GranulesPerBlock) +% 8)] {
        Assert(bt.CellStoreValue(&c, obj, 32, slot0, w))
        r12 := (try Run(&a, &c, &bt, &shapes, &types, 0, &hooks))
        Assert(r12.fault == Fault.DanglingRef && r12.at == obj)
    }
    Assert(bt.CellStoreValue(&c, obj, 32, slot0, word.EncodeObject(nobj).Must()))
    Assert(bt.CellStoreRef32(&c, refs, 16, 12, var_cell +% 1))
    Assert((try Run(&a, &c, &bt, &shapes, &types, 0, &hooks)).fault == Fault.DanglingRef)
    Assert(bt.CellStoreRef32(&c, refs, 16, 12, 0))
    // Word 1's overflow half naming a cell's interior.
    Assert(bt.CellStoreRef32(&c, obj, 32, cage.OffOverflow, var_cell +% 1))
    r_w1 := try Run(&a, &c, &bt, &shapes, &types, 0, &hooks)
    Assert(r_w1.fault == Fault.DanglingRef && r_w1.at == obj)
    Assert(bt.CellStoreRef32(&c, obj, 32, cage.OffOverflow, 0))
    open := (try Run(&a, &c, &bt, &shapes, &types, nobj, &hooks))
    Assert(open.fault == Fault.DanglingRef && open.at == obj && open.cells == 9)
    // A cursor past its block is held to it: the walk never reads the free block after it as nursery.
    past := HeapView(c: &c, bt: &bt, shapes: &shapes, types: &types, open_top: free_blk *% trusted.GranulesPerBlock +% 64, open_block: blk_n)
    Assert((try Walk(&a, &past, &hooks)).Ok())

    // V7: an Object-tagged word naming the box (a closure cell) in a property slot; the function's capture of it
    // stays clean.
    Assert(bt.CellStoreValue(&c, obj, 32, slot0, word.EncodeObject(box).Must()))
    r13 := (try Run(&a, &c, &bt, &shapes, &types, 0, &hooks))
    Assert(r13.fault == Fault.NonObjectRef && r13.at == obj && r13.failures == 1)
    Assert(bt.CellStoreValue(&c, obj, 32, slot0, word.EncodeObject(nobj).Must()))

    // The object-side hook runs on every cell that is not a filler, and its code is reported.
    failing := cx.VerifyHooks(ctx: uint(fun), shape_checksum: none, check_object: some(FailCellAtCtx), check_shape: none)
    r14 := (try Run(&a, &c, &bt, &shapes, &types, 0, &failing))
    Assert(r14.fault == Fault.ObjectCheck && r14.at == fun && r14.detail == cx.InvariantCode(0x4F, 4) && r14.failures == 1)

    Assert((try Run(&a, &c, &bt, &shapes, &types, 0, &hooks)).Ok())
    Assert(large.FreeLarge(&c, &tbl, mut bt, big, none))
    Assert(bt.GetDesc(big >> 12).LargeRunPages(big) == 0)
}

test "QR6: each variable kind sizes its cell by (count offset, unit, kind) and is checked by its kind" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 4_194_304)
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
    try RegisterTestTypes(mut types)
    var chunks := halo.ChunkPool.New(&a, &c)
    defer chunks.Close()
    hooks := cx.NoVerifyHooks
    obj_shape := try ShapeOf(&shapes, TObj, 0, 1)

    // Register refuses a malformed rule: a value kind of 4-byte units, a count outside the fixed part, a count inside a
    // traced word (a value word, or word 1 holding `ref32`s); a count in a `ref32` word's raw half is accepted.
    internal := trusted.InstFlagInternalLayout | trusted.InstFlagNoWord1
    val: [8]u8 = [trusted.FieldKindValue, 0, 0, 0, 0, 0, 0, 0]
    bad_unit := VarDesc(TypeDesc(210, 1, internal, 0, [0; 8]), 8, 4, trusted.VarSlots)
    bad_off := VarDesc(TypeDesc(211, 1, internal, 0, [0; 8]), 16, 1, trusted.VarRaw)
    in_value := VarDesc(TypeDesc(212, 1, internal, 0, val), 8, 8, trusted.VarSlots)
    in_word1 := VarDesc(TypeDesc(213, 1, 0, 1, [0; 8]), 12, 8, trusted.VarSlots)
    var refused: u32 = 0
    for d in [bad_unit, bad_off, in_value, in_word1] {
        types.Register(d) else {
            refused = refused +% 1
        }
    }
    Assert(refused == 4 && !types.Get(210).IsValid() && !types.Get(212).IsValid() && !types.Get(213).IsValid())
    lo: [8]u8 = [trusted.FieldKindRef32Lo, 0, 0, 0, 0, 0, 0, 0]
    try types.Register(VarDesc(TypeDesc(214, 1, internal, 0, lo), 12, 4, trusted.VarRef32))
    Assert(types.Get(214).IsValid())
    // The rule fits in the descriptor's former padding: it stays 16 bytes (O9).
    Assert(SizeOf[trusted.InstanceTypeDesc]() == 16)

    // One block: an object, then a string of 13 bytes (16 + 13, padded to 32 bytes), a `Ref32` store of 3 slots
    // (16 + 12, padded to 32 bytes), an 8-byte filler (whose word 0 reads as a null `ref32`) and an `Any` store of 3
    // elements (16 + 24 bytes), each sized by its count alone.
    blk := try chunks.AcquireBlock(&c, &tbl, &pool, mut bt, trusted.BlockStateOldPrivate, 1, 0, none)
    obj := blk *% trusted.GranulesPerBlock
    bytes := obj +% 3
    refs := bytes +% 4
    elems := refs +% 5
    Assert(PlaceCell(&c, &bt, obj, 24, obj_shape, 0, false))
    Assert(PlaceCell(&c, &bt, bytes, 32, u32(TBytes), 0, false) && bt.CellStoreRef32(&c, bytes, 32, 8, 13))
    Assert(PlaceCell(&c, &bt, refs, 32, u32(TRef32s), 0, false) && bt.CellStoreRef32(&c, refs, 32, 8, 3))
    Assert(halo.WriteFillerCell(&c, mut bt, refs +% 4, 8, false))
    Assert(PlaceCell(&c, &bt, elems, 40, u32(TElems), 0, false) && bt.CellStoreRef32(&c, elems, 40, 8, 3))
    // The string's bytes are raw: any pattern, a reserved tag among them, is never read as a value.
    Assert(bt.CellStoreValue(&c, bytes, 32, 16, 0xFFFF_FFFF_FFFF_FFFF) && bt.CellStoreValue(&c, bytes, 32, 24, 0xFFFE_0000_0000_0001))
    Assert(bt.CellStoreRef32(&c, refs, 32, 16, obj) && bt.CellStoreRef32(&c, refs, 32, 24, elems))
    Assert(bt.CellStoreValue(&c, elems, 40, 16, word.Hole))
    Assert(bt.CellStoreValue(&c, elems, 40, 24, word.EncodeObject(obj).Must()))
    clean := try Run(&a, &c, &bt, &shapes, &types, 0, &hooks)
    Assert(clean.Ok() && clean.cells == 5)

    // Units pad to whole words: 16 string bytes or 4 `Ref32` slots still fit 32 bytes, one more unit covers the next
    // cell's start (O1's second sizing).
    for cell in [bytes, refs] {
        full := if cell == bytes { u32(16) } else { u32(4) }
        Assert(bt.CellStoreRef32(&c, cell, 32, 8, full))
        Assert((try Run(&a, &c, &bt, &shapes, &types, 0, &hooks)).Ok())
        Assert(bt.CellStoreRef32(&c, cell, 32, 8, full +% 1))
        grown := try Run(&a, &c, &bt, &shapes, &types, 0, &hooks)
        Assert(grown.fault == Fault.StartInsideCell && grown.at == cell +% 4)
        Assert(bt.CellStoreRef32(&c, cell, 32, 8, if cell == bytes { u32(13) } else { u32(3) }))
    }

    // An element may hold the hole but no other internal special, and no Object-tagged internal layout (V7).
    for bad in [word.Uninitialized, word.EncodeObjectUnchecked(refs)] {
        Assert(bt.CellStoreValue(&c, elems, 40, 32, bad))
        r := try Run(&a, &c, &bt, &shapes, &types, 0, &hooks)
        want := if bad == word.Uninitialized { Fault.InternalSpecial } else { Fault.NonObjectRef }
        Assert(r.fault == want && r.at == elems && r.failures == 1)
    }
    Assert(bt.CellStoreValue(&c, elems, 40, 32, word.Undefined))
    // A `Ref32` slot naming no cell start is dangling.
    Assert(bt.CellStoreRef32(&c, refs, 32, 20, obj +% 1))
    dangling := try Run(&a, &c, &bt, &shapes, &types, 0, &hooks)
    Assert(dangling.fault == Fault.DanglingRef && dangling.at == refs && dangling.failures == 1)
}

test "halo-followups Q3: a minimum word, a presence bitmap and a size word size their cells; a public large cell walks clean" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 4_194_304)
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
    try RegisterTestTypes(mut types)
    var chunks := halo.ChunkPool.New(&a, &c)
    defer chunks.Close()
    var public := halo.PublicBlockAllocator.New(&a, 3)
    defer public.Close()
    agent_cx := cx.NewCx()
    hooks := cx.NoVerifyHooks
    obj_shape := try ShapeOf(&shapes, TObj, 0, 1)

    // The rows the strings and elements layouts need (01 6.1, E3), planted here: a flat string (2 fixed words, its
    // byte count at 16, at least one word of bytes), a thin string (3 fixed words, its cell's size at 24) and a holey
    // Int32 store (2 fixed words, its capacity at 12, 4-byte slots and the presence bitmap after them).
    raw2: [8]u8 = [trusted.FieldKindRaw, trusted.FieldKindRef32Hi, 0, 0, 0, 0, 0, 0]
    raw3: [8]u8 = [trusted.FieldKindRaw, trusted.FieldKindRef32Hi, trusted.FieldKindRaw, 0, 0, 0, 0, 0]
    internal := trusted.InstFlagInternalLayout | trusted.InstFlagNoWord1
    flat := VarDesc(TypeDesc(215, 2, internal | trusted.InstFlagVarMinWord, 0, raw2), 16, 1, trusted.VarRaw)
    thin := VarDesc(TypeDesc(216, 3, internal, 0, raw3), 24, 1, trusted.VarSizeBytes)
    holey := VarDesc(TypeDesc(217, 2, internal | trusted.InstFlagVarPresence, 0, [trusted.FieldKindRaw, trusted.FieldKindRaw, 0, 0, 0, 0, 0, 0]), 12, 4, trusted.VarRaw)
    try types.Register(flat)
    try types.Register(thin)
    try types.Register(holey)
    // The rule alone: 32 bytes for 0 to 8 string bytes; the store's size is `LatticeStoreBytes`' (E3); a size word
    // must be a whole cell of at least the fixed size.
    Assert(flat.VarBytes(0).Must() == 8 && flat.VarBytes(8).Must() == 8 && flat.VarBytes(9).Must() == 16)
    Assert(holey.VarBytes(3).Must() == 16 && holey.VarBytes(33).Must() == 144 && holey.VarBytes(32).Must() == 136)
    Assert(thin.VarBytes(48).Must() == 16 && thin.VarBytes(32).Must() == 0 && thin.VarBytes(20).IsNone() && thin.VarBytes(36).IsNone())
    // A size word is bytes, so its unit is 1, and it sizes the whole cell, so it takes neither flag; nor does a fixed
    // layout.
    var refused: u32 = 0
    for d in [
        VarDesc(TypeDesc(218, 3, internal, 0, raw3), 24, 8, trusted.VarSizeBytes),
        TypeDesc(219, 0, internal | trusted.InstFlagVarMinWord, 0, [0; 8]),
        VarDesc(TypeDesc(220, 3, internal | trusted.InstFlagVarMinWord, 0, raw3), 24, 1, trusted.VarSizeBytes),
        VarDesc(TypeDesc(221, 3, internal | trusted.InstFlagVarPresence, 0, raw3), 24, 1, trusted.VarSizeBytes),
    ] {
        types.Register(d) else {
            refused = refused +% 1
        }
    }
    Assert(refused == 4)

    // One block: an empty and a 9-byte flat string (32 and 40 bytes), a thin string that kept a 48-byte cell, a holey
    // store of 33 slots (24 + 132 + 8, 168 bytes) and an object.
    blk := try chunks.AcquireBlock(&c, &tbl, &pool, mut bt, trusted.BlockStateOldPrivate, 1, 0, none)
    f0 := blk *% trusted.GranulesPerBlock
    f9 := f0 +% 4
    th := f9 +% 5
    ho := th +% 6
    ob := ho +% 21
    Assert(PlaceCell(&c, &bt, f0, 32, 215, 0, false) && bt.CellStoreRef32(&c, f0, 32, 16, 0))
    Assert(PlaceCell(&c, &bt, f9, 40, 215, 0, false) && bt.CellStoreRef32(&c, f9, 40, 16, 9))
    Assert(PlaceCell(&c, &bt, th, 48, 216, 0, false) && bt.CellStoreRef32(&c, th, 48, 24, 48))
    Assert(PlaceCell(&c, &bt, ho, 168, 217, 0, false) && bt.CellStoreRef32(&c, ho, 168, 12, 33))
    Assert(PlaceCell(&c, &bt, ob, 24, obj_shape, 0, false))
    clean := try Run(&a, &c, &bt, &shapes, &types, 0, &hooks)
    Assert(clean.Ok() && clean.cells == 5)

    // Each rule is what sizes its cell: one unit more covers the next cell's start; a size word that is no cell faults.
    Assert(bt.CellStoreRef32(&c, f0, 32, 16, 8) && (try Run(&a, &c, &bt, &shapes, &types, 0, &hooks)).Ok())
    Assert(bt.CellStoreRef32(&c, f0, 32, 16, 9))
    grown := try Run(&a, &c, &bt, &shapes, &types, 0, &hooks)
    Assert(grown.fault == Fault.StartInsideCell && grown.at == f9)
    Assert(bt.CellStoreRef32(&c, f0, 32, 16, 0))
    Assert(bt.CellStoreRef32(&c, ho, 168, 12, 35))
    wide := try Run(&a, &c, &bt, &shapes, &types, 0, &hooks)
    Assert(wide.fault == Fault.StartInsideCell && wide.at == ob)
    Assert(bt.CellStoreRef32(&c, ho, 168, 12, 33))
    for bad in [u32(20), u32(56)] {
        Assert(bt.CellStoreRef32(&c, th, 48, 24, bad))
        r := try Run(&a, &c, &bt, &shapes, &types, 0, &hooks)
        want := if bad == 20 { Fault.BadShape } else { Fault.StartInsideCell }
        at := if bad == 20 { th } else { ho }
        Assert(r.failures == 1 && r.fault == want && r.at == at)
    }
    Assert(bt.CellStoreRef32(&c, th, 48, 24, 48))

    // strings Q6: a public cell above the medium limit goes to a public large chunk (AL6), pinned, and the heap still walks clean.
    big_bytes: u64 = 16_384
    big := try public.AllocPublic(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, big_bytes, u32(TBytes), 0, true, none)
    Assert(bt.CellStoreRef32(&c, big, big_bytes, 8, Trunc[u32](big_bytes -% 16)))
    gc := bt.CellLoadGc(&c, big, big_bytes)
    Assert(gc == (cage.GcPublic | cage.GcLarge | cage.GcPinned))
    bd := bt.GetDescForIndex(big)
    Assert(bd.state == trusted.BlockStatePublic && bd.owner == 0 && (bd.flags & trusted.BlockFlagLarge) != 0)
    Assert(bt.LoadLargeRun(big) == 4 && bt.CellBytes(&c, big, big_bytes, 16, big_bytes -% 16).IsSome())
    with_big := try Run(&a, &c, &bt, &shapes, &types, 0, &hooks)
    Assert(with_big.Ok() && with_big.cells == 6)
}

/// The accessor pair's test layout: 131, word 0 and two value words (PR2), as `oct_object.cell` registers it.
const TPair: u16 = 131

/// An S13 descriptor of key `key`, attributes `attrs` and slot `slot`, packed as `oct_object.shape.PackDescriptor`.
Desc(key: u32, attrs: u8, slot: u32): u64 {
    return u64(key) | (u64(attrs) << 32) | (u64(slot) << 40)
}

test "L1-19 PR2 and V7: an accessor's inline slot may name its pair; a pair in a data or slack slot and another cell in an accessor slot fail" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 4_194_304)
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
    try RegisterTestTypes(mut types)
    internal := trusted.InstFlagInternalLayout | trusted.InstFlagNoWord1
    val := trusted.FieldKindValue
    try types.Register(TypeDesc(TPair, 2, internal, 0, [val, val, 0, 0, 0, 0, 0, 0]))
    var store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = store.Release()
    }
    shape_store := trusted.ShapeStore.New(&store)
    var chunks := halo.ChunkPool.New(&a, &c)
    defer chunks.Close()
    hooks := cx.NoVerifyHooks

    // A shape of two properties in three inline slots: slot 0 an accessor (S13's attribute bit 3), slot 1 a data
    // property, slot 2 slack that no descriptor names (O7).
    descs := try trusted.DescArray.NewCopy(&shape_store, 2, trusted.NoDescArray, 0)
    Assert(descs.TryAppend(0, Desc(1000, 0x0E, 0)) && descs.TryAppend(1, Desc(1001, 0x07, 1)))
    var rec := trusted.InvalidShapeRecord
    rec.instance_type = TObj
    rec.inline_cap = 3
    rec.prop_count = 2
    rec.prototype = word.Null
    rec.descriptors = descs
    obj_shape := try shapes.AllocShape(rec)

    // One block: the object, its accessor pair, and a box (a closure cell, CL3), another internal layout.
    blk := try chunks.AcquireBlock(&c, &tbl, &pool, mut bt, trusted.BlockStateOldPrivate, 1, 0, none)
    obj := blk *% trusted.GranulesPerBlock
    pair := obj +% 5
    box := pair +% 3
    Assert(PlaceCell(&c, &bt, obj, 40, obj_shape, 0, false))
    Assert(PlaceCell(&c, &bt, pair, 24, u32(TPair), 0, false))
    Assert(PlaceCell(&c, &bt, box, 16, u32(TBox), 0, false))
    Assert(bt.CellStoreValue(&c, pair, 24, 8, word.Undefined) && bt.CellStoreValue(&c, pair, 24, 16, word.Undefined))
    Assert(bt.CellStoreValue(&c, box, 16, 8, word.Undefined))
    slot0 := cage.ObjectHeaderBytes
    slot1 := slot0 +% 8
    slot2 := slot1 +% 8
    pair_word := word.EncodeObject(pair).Must()
    Assert(bt.CellStoreValue(&c, obj, 40, slot0, pair_word))
    Assert(bt.CellStoreValue(&c, obj, 40, slot1, word.BoxInt32(1)) && bt.CellStoreValue(&c, obj, 40, slot2, word.Undefined))
    clean := try Run(&a, &c, &bt, &shapes, &types, 0, &hooks)
    Assert(clean.Ok() && clean.cells == 3)

    // The pair's word planted in the data slot, or in the slack slot no descriptor names: V7's fault, though the
    // accessor slot beside it holds the same word.
    for planted in [slot1, slot2] {
        keep := if planted == slot1 { word.BoxInt32(1) } else { word.Undefined }
        Assert(bt.CellStoreValue(&c, obj, 40, planted, pair_word))
        r := try Run(&a, &c, &bt, &shapes, &types, 0, &hooks)
        Assert(r.fault == Fault.NonObjectRef && r.at == obj && r.failures == 1)
        Assert(bt.CellStoreValue(&c, obj, 40, planted, keep))
    }

    // An internal cell other than a pair in the accessor slot: V7's fault.
    Assert(bt.CellStoreValue(&c, obj, 40, slot0, word.EncodeObject(box).Must()))
    not_pair := try Run(&a, &c, &bt, &shapes, &types, 0, &hooks)
    Assert(not_pair.fault == Fault.NonObjectRef && not_pair.at == obj && not_pair.failures == 1)
    Assert(bt.CellStoreValue(&c, obj, 40, slot0, pair_word))
    Assert((try Run(&a, &c, &bt, &shapes, &types, 0, &hooks)).Ok())
}

test "HV1 walk: SharedArray layout (L-548) empty, non-empty VarElements, large span, and corruption faults" (sys: &System) {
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
    try RegisterTestTypes(mut types)
    raw_k := trusted.FieldKindRaw
    try types.Register(VarDesc(TypeDesc(50, 3, 0, 1, [raw_k, raw_k, raw_k, 0, 0, 0, 0, 0]), 24, 8, trusted.VarElements))

    var chunks := halo.ChunkPool.New(&a, &c)
    defer chunks.Close()
    var large := halo.LargeAllocator.New(&a, 1, 3)
    defer large.Close()
    agent_cx := cx.NewCx()
    hooks := cx.NoVerifyHooks

    sa_shape := try ShapeOf(&shapes, 50, 3, 0)
    obj_shape := try ShapeOf(&shapes, TObj, 0, 0)
    blk_pub := try chunks.AcquireBlock(&c, &tbl, &pool, mut bt, trusted.BlockStatePublic, 0, 0, none)
    base := blk_pub *% trusted.GranulesPerBlock

    // Public object + empty SharedArray (len=0, 40B) + non-empty SharedArray (len=4, 72B).
    target := base
    Assert(PlaceCell(&c, &bt, target, 16, obj_shape, cage.GcPublic, false))
    target_w := word.EncodeObject(target).Must()

    sa_empty := base +% 2
    Assert(PlaceCell(&c, &bt, sa_empty, 40, sa_shape, cage.GcPublic, false))
    Assert(bt.CellStoreValue(&c, sa_empty, 40, 16, 0) && bt.CellStoreValue(&c, sa_empty, 40, 24, 0) && bt.CellStoreValue(&c, sa_empty, 40, 32, 0))

    sa_nonempty := base +% 7
    Assert(PlaceCell(&c, &bt, sa_nonempty, 72, sa_shape, cage.GcPublic, false))
    Assert(bt.CellStoreValue(&c, sa_nonempty, 72, 16, 0) && bt.CellStoreValue(&c, sa_nonempty, 72, 24, 4) && bt.CellStoreValue(&c, sa_nonempty, 72, 32, 0))
    Assert(bt.CellStoreValue(&c, sa_nonempty, 72, 40, word.BoxInt32(7)))
    Assert(bt.CellStoreValue(&c, sa_nonempty, 72, 48, target_w))
    Assert(bt.CellStoreValue(&c, sa_nonempty, 72, 56, word.Undefined))
    Assert(bt.CellStoreValue(&c, sa_nonempty, 72, 64, word.Null))

    // Large SharedArray (1500 elements = 40 + 12000 = 12040 bytes) in a public large span.
    sa_large_bytes: u64 = 40 +% (1500 *% 8)
    sa_large := try large.AllocLarge(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, sa_large_bytes, sa_shape, cage.GcPublic, true, none)
    Assert(bt.CellStoreValue(&c, sa_large, sa_large_bytes, 16, 0) && bt.CellStoreValue(&c, sa_large, sa_large_bytes, 24, 1500) && bt.CellStoreValue(&c, sa_large, sa_large_bytes, 32, 0))
    var i: u64 = 0
    for i < 1500 {
        Assert(bt.CellStoreValue(&c, sa_large, sa_large_bytes, 40 +% (i *% 8), word.Undefined))
        i = i +% 1
    }
    Assert(bt.CellStoreValue(&c, sa_large, sa_large_bytes, 40, target_w))

    clean := try Run(&a, &c, &bt, &shapes, &types, 0, &hooks)
    Assert(clean.Ok() && clean.cells == 4)

    // Seeded SizeMismatch if shape internal_words disagrees with 3.
    bad_shape := try ShapeOf(&shapes, 50, 4, 0)
    Assert(bt.CellStoreShapeId(&c, sa_empty, 40, bad_shape))
    Assert((try Run(&a, &c, &bt, &shapes, &types, 0, &hooks)).fault == Fault.SizeMismatch)
    Assert(bt.CellStoreShapeId(&c, sa_empty, 40, sa_shape))

    // Seeded DanglingRef inside SharedArray VarElements slot 2.
    Assert(bt.CellStoreValue(&c, sa_nonempty, 72, 56, word.EncodeObject(sa_nonempty +% 1).Must()))
    bad_elem := try Run(&a, &c, &bt, &shapes, &types, 0, &hooks)
    Assert(bad_elem.fault == Fault.DanglingRef && bad_elem.at == sa_nonempty)
    Assert(bt.CellStoreValue(&c, sa_nonempty, 72, 56, word.Undefined))
    Assert((try Run(&a, &c, &bt, &shapes, &types, 0, &hooks)).Ok())
}
