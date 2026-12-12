// Why: checked CellBytes spans, in-place descriptor field RMWs, VerifyContext decoding, and TrustedRecord O(1) accessors must enforce bounds and avoid data races.
// What: unit tests covering BlockTable.CellBytes/CellWriteBytes, concurrent descriptor flag/pin updates, VerifyCheckCell/VerifyContextShapes, and TrustedRecord load/store bounds.
// How: tests valid and out-of-range cell spans, spawns concurrent workers racing on descriptor bits and pin counts, and validates TrustedRecord lifetime and bounds.

import cage
import cx
import oct_platform.vm
import std.runtime

test "CellBytes spans a cell's body after one HV4 check, refuses word 0 and anything past the cell, and its write form copies in place" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var c := try cage.Cage.Reserve(mut res_tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut res_tbl)
    var ts := try TrustedSpace.New(&a, mut res_tbl, 1, 2_097_152)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    var pool := TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var bt := try BlockTable.New(1024, 128)
    defer bt.Release(&pool)
    try bt.EnsureChunkMeta(&pool, 1)
    try c.CommitObjectRange(&res_tbl, cage.NullRegionSize, cage.BlockSize)
    Assert(bt.TryTransitionState(128, BlockStateOldPrivate, 1, 0))

    // A 48-byte cell: word 0, then five words holding the bytes 8..47.
    idx: u32 = 524_288
    size: u64 = 48
    Assert(bt.SetStartBit(idx) && bt.CellInitWord0(&c, idx, size, 135, 0x21, 0, 7))
    for w in 1..6 {
        off := Cast[u64](w) << 3
        Assert(bt.CellInitValue(&c, idx, size, off, 0x0706_0504_0302_0100 +% (off *% 0x0101_0101_0101_0101)))
    }
    // Byte i of the cell is i (little-endian words), so a span reads its own offsets.
    s := bt.CellBytes(&c, idx, size, 13, 30).Must()
    Assert(s.Len() == 30 && s[0] == 13 && s[29] == 42)
    Assert(bt.CellBytes(&c, idx, size, 8, 40).Must()[39] == 47 && bt.CellBytes(&c, idx, size, 48, 0).Must().Len() == 0)
    // Word 0, a range past the cell, a wrapping length, a missing start bit, index 0 and a cell claimed larger than the
    // usable cage give no span: `CellSpanAddr` is the check both forms make before touching a byte, and each asserts
    // HV4 on a refusal in non-Release builds, as the field accessors do.
    Assert(bt.CellSpanAddr(&c, idx, size, 4, 8).IsNone() && bt.CellSpanAddr(&c, idx, size, 40, 9).IsNone())
    Assert(bt.CellSpanAddr(&c, idx, size, 16, 0xFFFF_FFFF_FFFF_FFF8).IsNone() && bt.CellSpanAddr(&c, idx, size, 49, 0).IsNone())
    Assert(bt.CellSpanAddr(&c, idx +% 1, size, 8, 8).IsNone() && bt.CellSpanAddr(&c, 0, size, 8, 8).IsNone())
    Assert(bt.CellSpanAddr(&c, idx, cage.UsableCageSize, 8, 8).IsNone())
    // An accepted span starts at the cell's own byte `off`.
    Assert(bt.CellSpanAddr(&c, idx, size, 13, 30).Must() == Trunc[uint](c.DecodeOffset(idx, 13)))

    // The write form copies bytes in at any offset, leaving the rest of their words as they were, up to the cell's last
    // byte and no further; an empty write at the cell's end is a no-op.
    patch: [3]u8 = [0xAA, 0xBB, 0xCC]
    Assert(bt.CellWriteBytes(&c, idx, size, 17, patch[0..3]))
    Assert(bt.CellLoadValue(&c, idx, size, 16) == 0x1716_1514_CCBB_AA10)
    Assert(bt.CellWriteBytes(&c, idx, size, 46, patch[0..2]) && bt.CellLoadValue(&c, idx, size, 40) == 0xBBAA_2D2C_2B2A_2928)
    Assert(bt.CellSpanAddr(&c, idx, size, 46, 3).IsNone())
    Assert(bt.CellWriteBytes(&c, idx, size, 48, patch[0..0]) && bt.CellLoadShapeId(&c, idx, size) == 135)

    // Evacuation reuses the layout reader. Invalid destinations, a different
    // source or overlapping cells must fail before changing either header.
    header := bt.ReadCell(&c, idx, cage.CellHeaderBytes).Must()
    dest := idx +% 6
    Assert(!bt.CopyEvacuated(&c, idx, dest, &header, size, cage.GcAged))
    Assert(bt.SetStartBit(dest))
    Assert(!bt.CopyEvacuated(&c, dest, idx, &header, size, cage.GcAged))
    Assert(!bt.CopyEvacuated(&c, idx, idx, &header, size, cage.GcAged))
    Assert(!bt.CopyEvacuated(&c, idx, dest, &header, size +% 1, cage.GcAged))
    Assert(bt.CopyEvacuated(&c, idx, dest, &header, size, cage.GcAged))
    copied := bt.ReadCell(&c, dest, size).Must()
    Assert(copied.U32(cage.OffShapeId) == 135 && copied.U8(cage.OffAux8) == 0x21)
    Assert(copied.U8(cage.OffGc) == cage.GcAged && bt.CellLoadAux16(&c, dest, size) == 7)
    Assert(copied.Value(16) == 0x1716_1514_CCBB_AA10 && copied.Value(40) == 0xBBAA_2D2C_2B2A_2928)
    Assert(!NoCellReader.PublishForward(idx) && !copied.PublishForward(0))
    Assert(copied.PublishForward(idx) && copied.U32(cage.OffShapeId) == idx)
    Assert(copied.U8(cage.OffGc) == (cage.GcAged | cage.GcForwarded))

    // Validate both endpoints before moving any bytes. A move may overlap in either direction.
    Assert(!bt.MoveBufferBytes(&c, idx, size, 40, idx, size, 32, 9))
    Assert(!bt.MoveBufferBytes(&c, idx, size, 32, idx, size, 40, 9))
    Assert(!bt.MoveBufferBytes(&c, idx, size, 32, idx, size, 0, 8))
    Assert(!bt.MoveBufferBytes(&c, idx, size, 0, idx, size, 32, 8))
    Assert(bt.MoveBufferBytes(&c, idx, size, 48, idx, size, 48, 0))
    Assert(bt.CellLoadValue(&c, idx, size, 32) == 0x2726_2524_2322_2120)
    Assert(bt.MoveBufferBytes(&c, idx, size, 33, idx, size, 32, 8))
    Assert(bt.CellLoadValue(&c, idx, size, 32) == 0x2625_2423_2221_2020)
    Assert(bt.MoveBufferBytes(&c, idx, size, 32, idx, size, 33, 8))
    Assert(bt.CellLoadValue(&c, idx, size, 32) == 0x2726_2524_2322_2120)

    Assert(!bt.WriteBufferBytes(&c, idx, size, 47, patch[0..2]))
    Assert(!bt.WriteBufferBytes(&c, idx, size, 0, patch[0..2]))
    // The earlier rightward move left the original byte 39 at offset 40.
    Assert(bt.CellLoadValue(&c, idx, size, 40) == 0xBBAA_2D2C_2B2A_2927)
    Assert(bt.WriteBufferBytes(&c, idx, size, 32, patch[0..2]))
    Assert(bt.CellLoadValue(&c, idx, size, 32) == 0x2726_2524_2322_BBAA)

    // A raw-slot fill must reject a misaligned or partial range without changing its prefix.
    Assert(!bt.FillRawSlots(&c, idx, size, 31, 1, 7))
    Assert(!bt.FillRawSlots(&c, idx, size, 32, 3, 7))
    Assert(bt.CellLoadValue(&c, idx, size, 32) == 0x2726_2524_2322_BBAA)
    Assert(bt.FillRawSlots(&c, idx, size, 32, 2, 7))
    Assert(bt.CellLoadValue(&c, idx, size, 32) == 7 && bt.CellLoadValue(&c, idx, size, 40) == 7)
    Assert(bt.CellLoadValue(&c, idx, size, 24) == 0x1F1E_1D1C_1B1A_1918)

    // A bad final field must not change the first one.
    edits := [u64(5), u64(9)]
    Assert(!bt.StoreRawFields(&c, idx, size, &[u64(32)], &edits))
    Assert(!bt.StoreRawFields(&c, idx, size, &[u64(32), 48], &edits))
    Assert(!bt.StoreRawFields(&c, idx, size, &[u64(32), 39], &edits))
    Assert(!bt.StoreRawFields(&c, idx, size, &[u64(32), 0], &edits))
    Assert(bt.CellLoadValue(&c, idx, size, 32) == 7)
    Assert(bt.StoreRawFields(&c, idx, size, &[u64(40), 32], &edits))
    Assert(bt.CellLoadValue(&c, idx, size, 32) == 9 && bt.CellLoadValue(&c, idx, size, 40) == 5)
    Assert(bt.FillRawSlots(&c, idx, size, 32, 2, 7))

    Assert(!bt.FillRaw32Slots(&c, idx, size, 37, 1, 42))
    Assert(!bt.FillRaw32Slots(&c, idx, size, 36, 4, 42))
    Assert(!bt.FillRaw32Slots(&c, idx, size, 4, 1, 42))
    Assert(bt.CellLoadValue(&c, idx, size, 32) == 7 && bt.CellLoadValue(&c, idx, size, 40) == 7)
    Assert(bt.FillRaw32Slots(&c, idx, size, 36, 2, 42))
    Assert(bt.CellLoadValue(&c, idx, size, 32) == 0x0000_002A_0000_0007)
    Assert(bt.CellLoadValue(&c, idx, size, 40) == 42)

    Assert(!bt.CellInitWords(&c, idx, size, 36, &[u64(42)]))
    Assert(!bt.CellInitWords(&c, idx, size, 40, &[u64(9), u64(11)]))
    Assert(bt.CellLoadValue(&c, idx, size, 40) == 42)
    Assert(bt.CellInitWords(&c, idx, size, 32, &[u64(9), u64(11)]))
    Assert(bt.CellLoadValue(&c, idx, size, 32) == 9 && bt.CellLoadValue(&c, idx, size, 40) == 11)

    // Word 0's aux8 and aux16 at their own widths in an old block (strings Q3): a fetch-or keeps the old bits.
    Assert(bt.CellLoadAux8(&c, idx, size) == 0x21 && bt.CellLoadAux16(&c, idx, size) == 7)
    Assert(bt.CellFetchOrAux8(&c, idx, size, 0x0C) == 0x21 && bt.CellLoadAux8(&c, idx, size) == 0x2D)
    Assert(bt.CellStoreAux8(&c, idx, size, 0x40) && bt.CellLoadAux8(&c, idx, size) == 0x40)
    // The neighbours of aux8 are untouched: the shape id, the gc byte and aux16.
    Assert(bt.CellLoadShapeId(&c, idx, size) == 135 && bt.CellLoadGc(&c, idx, size) == 0 && bt.CellLoadAux16(&c, idx, size) == 7)
}

/// One task's share of the descriptor-field race: its own flag bit, `rounds` live-byte adds and pinned increments.
FieldRaceRun(bt: &BlockTable, bit: u8, rounds: u32) {
    for _ in 0..rounds {
        _ = bt.FetchOrFlags(128, bit)
        _ = bt.AddLiveBytes(128, 3)
        _ = bt.IncPinned(128)
    }
}

FieldRaceWorker(d_io: Io, bt: &BlockTable, bit: u8, rounds: u32) {
    scope s := d_io.Scope() {
        s.go FieldRaceRun(bt, bit, rounds)
    }
}

test "QR8: descriptor fields are read-modify-written in place, so racing tasks lose no flag, byte or pin" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try TrustedSpace.New(&a, mut res_tbl, 1, 2_097_152)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    var pool := TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var bt := try BlockTable.New(1024, 128)
    defer bt.Release(&pool)
    try bt.EnsureChunkMeta(&pool, 1)
    Assert(bt.TryTransitionState(128, BlockStateOldPrivate, 1, 0))

    // Eight tasks on separate carriers, each with its own bit: a whole-descriptor read-modify-write would drop bits
    // and counts written between its read and its write.
    rounds: u32 = 2000
    scope sh := sys.io.Scope() {
        for w in 0..8 {
            d := runtime.Dedicated(sys.io)
            sh.go FieldRaceWorker(d, &bt, u8(1) << Trunc[u8](w), rounds)
        }
    }
    d := bt.GetDesc(128)
    Assert(d.flags == 0xFF && bt.LoadStateFlags(128).flags == 0xFF)
    Assert(d.live_bytes == 8 *% 3 *% rounds)
    Assert(d.pinned_count == Trunc[u16](8 *% rounds))
    // The other fields are untouched.
    Assert(d.state == BlockStateOldPrivate && d.owner == 1 && d.free_lines == 128)

    // Fetch-and keeps only the given bits; the pinned count saturates and stops at 0; live bytes store and wrap.
    Assert(bt.FetchAndFlags(128, ~BlockFlagDirty) && bt.LoadStateFlags(128).flags == (0xFF & ~BlockFlagDirty))
    for _ in 0..(0x1_0000 - Cast[int](8 *% rounds) + 3) {
        _ = bt.IncPinned(128)
    }
    Assert(bt.GetDesc(128).pinned_count == 0xFFFF)
    Assert(bt.StoreLiveBytes(128, 0xFFFF_FFFF) && bt.AddLiveBytes(128, 2) && bt.GetDesc(128).live_bytes == 1)
    var dec: u32 = 0
    for dec < 0x1_0001 {
        _ = bt.DecPinned(128)
        dec = dec +% 1
    }
    Assert(bt.GetDesc(128).pinned_count == 0)

    // AL6's run fields at their own widths, and every accessor refuses a block past the committed descriptors.
    page2: u32 = 524_288 +% (2 *% GranulesPerPage)
    Assert(bt.StoreLargeRun(page2, 5) && bt.LoadLargeRun(page2) == 5 && bt.GetDesc(128).LargeRunPages(page2) == 5)
    Assert(!bt.StoreLargeRun(page2 +% 8, 1) && bt.LoadLargeRun(page2 +% 8) == 0)
    past := bt.CommittedLen()
    Assert(!bt.FetchOrFlags(past, 1) && !bt.FetchAndFlags(past, 0) && !bt.AddLiveBytes(past, 1) && !bt.IncPinned(past))
    Assert(!bt.StoreLargeRun(past << 12, 1) && bt.LoadStateFlags(past).flags == 0)
}

/// An object-side check as `check_object` composes them (dict Q6): it reads the cell's shape id through the cage and
/// block table the context decodes to.
ShapeIdCheck(c: &cage.Cage, bt: &BlockTable, cell: u32): u32 {
    return bt.CellLoadShapeId(c, cell, 16)
}

test "strings Q2, dict Q6: a VerifyHooks context word decodes back to the cage, the block table and the shape table" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var c := try cage.Cage.Reserve(mut res_tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut res_tbl)
    var ts := try TrustedSpace.New(&a, mut res_tbl, 1, 2_097_152)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    var pool := TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var bt := try BlockTable.New(1024, 128)
    defer bt.Release(&pool)
    var shapes := try ShapeTable.New(4096, 16)
    defer shapes.Release()
    try bt.EnsureChunkMeta(&pool, 1)
    try c.CommitObjectRange(&res_tbl, cage.NullRegionSize, cage.BlockSize)
    Assert(bt.TryTransitionState(128, BlockStateOldPrivate, 1, 0))
    idx: u32 = 524_288 +% 64
    Assert(bt.SetStartBit(idx) && bt.CellInitWord0(&c, idx, 16, 0x1234, 0, 0, 0))
    var rec := InvalidShapeRecord
    rec.instance_type = 7
    rec.prop_count = 3
    id := try shapes.AllocShape(rec)

    v := VerifyContext.New(&c, &bt, &shapes)
    ctx := v.Ctx()
    // The check sees the cell through the decoded cage and table; the shape hooks get their own context word back.
    Assert(VerifyCheckCell(ctx, idx, ShapeIdCheck) == 0x1234)
    Assert(VerifyContextShapes(ctx) == shapes.VerifyCtx() && VerifyReadShape(VerifyContextShapes(ctx), id).prop_count == 3)
    // No context installed: nothing runs and the check passes; the shape hooks read the invalid shape.
    Assert(VerifyCheckCell(0, idx, ShapeIdCheck) == cx.CheckPassed && VerifyContextShapes(0) == 0)
    Assert(!VerifyReadShape(VerifyContextShapes(0), id).IsValid())
}

test "P8: a trusted record's words are read and written in O(1), bounded by its size, and freed back to its allocator" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try TrustedSpace.New(&a, mut res_tbl, 1, 2_097_152)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    var pool := TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var alloc := AgentTrustedAlloc.New(&pool, 262_144)
    defer {
        _ = alloc.Release()
    }
    // A record past the 2 KiB size classes (a large run, as the 5,152-byte object-state record) and a small one.
    for bytes in [u64(5152), u64(48)] {
        r := alloc.AllocRecord(bytes).Must()
        // Fresh records read zero; a word written reads back, and agrees with the allocator's validated access.
        Assert(r.Load(0) == 0 && r.Load(bytes -% 8) == 0)
        Assert(r.Store(bytes -% 8, 0xABCD) && r.Load(bytes -% 8) == 0xABCD && alloc.ReadU64(r.Addr(), bytes -% 8) == 0xABCD)
        Assert(alloc.WriteU64(r.Addr(), 8, 5) && r.Load(8) == 5)
        // Past the end or misaligned: refused, never read.
        Assert(!r.Store(bytes, 1) && r.Load(bytes) == 0 && !r.Store(4, 1) && r.Load(12) == 0)
        Assert(alloc.FreeRecord(r))
    }
    Assert(alloc.LiveBlocks() == 0)
}
