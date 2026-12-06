// Why: verifies nursery bounds checks, header field offsets/bit masks, and value-slot safety invariants on cell headers.
// What: tests for `CheckHv4` wrapped-end bounds, seeded invalid index/offset/alignment rejection, word 0 GC bits, word 1 `ref32` fields, and 8-byte header guards.
// How: exercises boundary indices near `0xFFFF_FFFF` and checks that 8-byte value accessors refuse word 0.

import oct_platform.vm

test "HV4 bounds accept the last cage block's wrapped exclusive end" {
    start: u32 = 0xFFFF_F000
    last: u32 = 0xFFFF_FFFF
    full := NurseryBounds(start_index: start, top_index: 0, limit_index: 0)
    Assert(CheckHv4(full, last, OffShapeId, 4, CellHeaderBytes) == Hv4Status.Ok)
    Assert(CheckHv4(full, last -% 1, OffOverflow, 4, ObjectHeaderBytes) == Hv4Status.Ok)
    Assert(CheckHv4(full, last, OffShapeId, 4, ObjectHeaderBytes) == Hv4Status.BadIndex)
    Assert(CheckHv4(full, start -% 1, OffShapeId, 4, CellHeaderBytes) == Hv4Status.BadIndex)
    Assert(CheckHv4(full, 0, OffShapeId, 4, CellHeaderBytes) == Hv4Status.BadIndex)
    partial := NurseryBounds(start_index: start, top_index: last, limit_index: 0)
    Assert(CheckHv4(partial, last -% 1, OffShapeId, 4, CellHeaderBytes) == Hv4Status.Ok)
    Assert(CheckHv4(partial, last, OffShapeId, 4, CellHeaderBytes) == Hv4Status.BadIndex)
    malformed := NurseryBounds(start_index: start -% 4096, top_index: start, limit_index: 0)
    Assert(CheckHv4(malformed, start -% 1, OffShapeId, 4, CellHeaderBytes) == Hv4Status.BadIndex)
}
import word

test "HV4 CheckHv4 rejects seeded bad index, bad offset, and bad alignment" {
    bounds := NurseryBounds(start_index: 524_288, top_index: 524_296, limit_index: 528_384)

    // Valid accesses inside an 8-granule (64-byte) allocated region, cell of 32 bytes at start_index.
    Assert(CheckHv4(bounds, 524_288, OffShapeId, 4, 32) == Hv4Status.Ok)
    Assert(CheckHv4(bounds, 524_288, OffAux8, 1, 32) == Hv4Status.Ok)
    Assert(CheckHv4(bounds, 524_288, OffGc, 1, 32) == Hv4Status.Ok)
    Assert(CheckHv4(bounds, 524_288, OffAux16, 2, 32) == Hv4Status.Ok)
    Assert(CheckHv4(bounds, 524_288, OffElements, 4, 32) == Hv4Status.Ok)
    Assert(CheckHv4(bounds, 524_288, OffOverflow, 4, 32) == Hv4Status.Ok)
    Assert(CheckHv4(bounds, 524_288, 16, 8, 32) == Hv4Status.Ok)
    Assert(CheckHv4(bounds, 524_288, 24, 8, 32) == Hv4Status.Ok)

    // Seeded bad indexes (V2 index 0, below start, at/above top, cell spilling past top, unaligned cell_size).
    Assert(CheckHv4(bounds, 0, OffShapeId, 4, 32) == Hv4Status.BadIndex)
    Assert(CheckHv4(bounds, 524_287, OffShapeId, 4, 32) == Hv4Status.BadIndex)
    Assert(CheckHv4(bounds, 524_296, OffShapeId, 4, 32) == Hv4Status.BadIndex)
    Assert(CheckHv4(bounds, 524_294, OffShapeId, 4, 32) == Hv4Status.BadIndex)
    Assert(CheckHv4(bounds, 524_288, OffShapeId, 4, 12) == Hv4Status.BadIndex)
    Assert(CheckHv4(bounds, 524_288, OffShapeId, 4, 0) == Hv4Status.BadIndex)

    // Seeded bad offsets (at/past cell_size, span overflowing cell_size, invalid/non-power-of-two access widths).
    Assert(CheckHv4(bounds, 524_288, 32, 4, 32) == Hv4Status.BadOffset)
    Assert(CheckHv4(bounds, 524_288, 30, 4, 32) == Hv4Status.BadOffset)
    Assert(CheckHv4(bounds, 524_288, 28, 8, 32) == Hv4Status.BadOffset)
    Assert(CheckHv4(bounds, 524_288, 0, 0, 32) == Hv4Status.BadOffset)
    Assert(CheckHv4(bounds, 524_288, 0, 3, 32) == Hv4Status.BadOffset)
    Assert(CheckHv4(bounds, 524_288, 0, 16, 32) == Hv4Status.BadOffset)
    Assert(CheckHv4(bounds, 524_288, 0xFFFF_FFFF_FFFF_FFF8, 8, 32) == Hv4Status.BadOffset)

    // Seeded bad nursery bounds (null region, misaligned block start, oversized block limit).
    null_bounds := NurseryBounds(start_index: 4096, top_index: 4100, limit_index: 8192)
    Assert(CheckHv4(null_bounds, 4096, OffShapeId, 4, 32) == Hv4Status.BadIndex)
    misaligned_bounds := NurseryBounds(start_index: 524_289, top_index: 524_296, limit_index: 528_385)
    Assert(CheckHv4(misaligned_bounds, 524_289, OffShapeId, 4, 32) == Hv4Status.BadIndex)
    oversize_bounds := NurseryBounds(start_index: 524_288, top_index: 524_296, limit_index: 528_385)
    Assert(CheckHv4(oversize_bounds, 524_288, OffShapeId, 4, 32) == Hv4Status.BadIndex)

    // Seeded bad alignments (unaligned 2B, 4B, 8B field offsets).
    Assert(CheckHv4(bounds, 524_288, 5, 2, 32) == Hv4Status.BadAlignment)
    Assert(CheckHv4(bounds, 524_288, 2, 4, 32) == Hv4Status.BadAlignment)
    Assert(CheckHv4(bounds, 524_288, 12, 8, 32) == Hv4Status.BadAlignment)

    // AssertHv4 passes cleanly for every valid field width.
    AssertHv4(bounds, 524_288, OffShapeId, 4, 32)
    AssertHv4(bounds, 524_288, OffAux8, 1, 32)
    AssertHv4(bounds, 524_288, OffGc, 1, 32)
    AssertHv4(bounds, 524_288, OffAux16, 2, 32)
    AssertHv4(bounds, 524_288, 16, 8, 32)
}

test "cage word 0 field widths, O3 gc bits, word 1 ref32, and V5 value slots reject 8B header access" (sys: &System) {
    // GC byte bit layout: all 8 bits distinct and cover 0xFF.
    Assert(GcBarrier == 0x01)
    Assert(GcPublic == 0x02)
    Assert(GcPinned == 0x04)
    Assert(GcForwarded == 0x08)
    Assert(GcLarge == 0x10)
    Assert(GcFinalize == 0x20)
    Assert(GcAged == 0x40)
    Assert(GcRemembered == 0x80)
    Assert((GcBarrier | GcPublic | GcPinned | GcForwarded | GcLarge | GcFinalize | GcAged | GcRemembered) == 0xFF)

    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    c := Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0) else {
        Assert(false)
        return
    }
    defer c.Release(mut tbl)

    block_off := NullRegionSize
    c.CommitObjectRange(&tbl, block_off, BlockSize) else {
        Assert(false)
        return
    }
    defer {
        c.DecommitObjectRange(&tbl, block_off, BlockSize) else {}
    }

    idx := Trunc[u32](block_off >> 3)
    bounds := NurseryBounds(start_index: idx, top_index: idx +% 4, limit_index: idx +% 4096)

    // Initialize word 0 (4B + 1B + 1B + 2B) and word 1 (4B + 4B).
    Assert(c.InitWord0(bounds, idx, 32, 0x0001_0001, 0x12, GcBarrier | GcAged, 0x0000))
    Assert(c.InitWord1(bounds, idx, 32, 0x0010_0020, 0x0030_0040))

    // Each field reads back at its own width without disturbing neighbors.
    Assert(c.LoadShapeId(bounds, idx, 32) == 0x0001_0001)
    Assert(c.LoadShapeIdAcquire(bounds, idx, 32) == 0x0001_0001)
    Assert(c.LoadAux8(bounds, idx, 32) == 0x12)
    Assert(c.LoadGc(bounds, idx, 32) == (GcBarrier | GcAged))
    Assert(c.LoadAux16(bounds, idx, 32) == 0)
    Assert(c.LoadRef32(bounds, idx, 32, OffElements) == 0x0010_0020)
    Assert(c.LoadRef32(bounds, idx, 32, OffOverflow) == 0x0030_0040)

    // 1-byte aux8 fetch-or (string flags) & store.
    old_aux := c.FetchOrAux8(bounds, idx, 32, 0x40)
    Assert(old_aux == 0x12)
    Assert(c.LoadAux8(bounds, idx, 32) == 0x52)

    // 1-byte gc fetch-or (relaxed + release) and fetch-and.
    _ = c.FetchOrGc(bounds, idx, 32, GcFinalize | GcLarge)
    _ = c.FetchOrGcRelease(bounds, idx, 32, GcRemembered)
    _ = c.FetchAndGc(bounds, idx, 32, ~GcBarrier)
    Assert(c.LoadGc(bounds, idx, 32) == (GcAged | GcFinalize | GcLarge | GcRemembered))

    // 2-byte hash16 CAS.
    r1 := c.CasAux16(bounds, idx, 32, 0, 0xBEEF)
    Assert(r1.ok && r1.value == 0)
    r2 := c.CasAux16(bounds, idx, 32, 0, 0x1111)
    Assert(!r2.ok && r2.value == 0xBEEF)
    Assert(c.LoadAux16(bounds, idx, 32) == 0xBEEF)

    // 4-byte shape_id release store leaves aux8, gc, hash16 intact.
    Assert(c.StoreShapeId(bounds, idx, 32, 0x0002_0003))
    Assert(c.LoadShapeIdAcquire(bounds, idx, 32) == 0x0002_0003)
    Assert(c.LoadAux8(bounds, idx, 32) == 0x52)
    Assert(c.LoadGc(bounds, idx, 32) == (GcAged | GcFinalize | GcLarge | GcRemembered))
    Assert(c.LoadAux16(bounds, idx, 32) == 0xBEEF)

    // 8-byte Value accessors refuse word 0 (offsets below 8).
    Assert(!c.InitValueSlot(bounds, idx, 32, 0, word.BoxInt32(1)))
    Assert(!c.InitValueSlot(bounds, idx, 32, 4, word.BoxInt32(1)))
    Assert(!c.StoreValueSlot(bounds, idx, 32, 0, word.BoxInt32(1)))
    Assert(c.LoadValueSlot(bounds, idx, 32, 0) == word.Undefined)
    // 4-byte ref32 accessors refuse word 0 offsets (< 8).
    Assert(!c.StoreRef32(bounds, idx, 32, 0, 7))
    Assert(!c.StoreRef32(bounds, idx, 32, 4, 7))
    Assert(c.LoadRef32(bounds, idx, 32, 0) == 0)

    // Valid 8-byte Value slots at offsets 16 and 24.
    Assert(c.InitValueSlot(bounds, idx, 32, 16, word.Box(3.25)))
    Assert(c.InitValueSlot(bounds, idx, 32, 24, word.True))
    Assert(c.LoadValueSlot(bounds, idx, 32, 16) == word.Box(3.25))
    Assert(c.LoadValueSlot(bounds, idx, 32, 24) == word.True)
    Assert(c.StoreValueSlot(bounds, idx, 32, 24, word.BoxInt32(99)))
    Assert(c.LoadValueSlot(bounds, idx, 32, 24) == word.BoxInt32(99))
    // Offset 8 is a no-word-1 layout's first internal word (closure cell): one 8-byte init, store and load.
    Assert(c.InitValueSlot(bounds, idx, 32, 8, word.True))
    Assert(c.LoadValueSlot(bounds, idx, 32, 8) == word.True)
    Assert(c.StoreValueSlot(bounds, idx, 32, 8, word.BoxInt32(5)))
    Assert(c.LoadValueSlot(bounds, idx, 32, 8) == word.BoxInt32(5))

    // O6 forwarding refuses V2 null index 0 without setting GcForwarded or clobbering shape_id.
    Assert(c.ForwardCell(bounds, idx, 32, 0) == 0)
    Assert((c.LoadGc(bounds, idx, 32) & GcForwarded) == 0)
    Assert(c.LoadShapeId(bounds, idx, 32) == 0x0002_0003)

    // O6 forwarding sequence writes new index + release GcForwarded without clobbering neighbors.
    old_fwd := c.ForwardCell(bounds, idx, 32, idx +% 8)
    Assert((old_fwd & GcForwarded) == 0)
    Assert((c.LoadGc(bounds, idx, 32) & GcForwarded) != 0)
    Assert(c.LoadShapeId(bounds, idx, 32) == idx +% 8)
    Assert(c.LoadAux8(bounds, idx, 32) == 0x52)
    Assert(c.LoadAux16(bounds, idx, 32) == 0xBEEF)

    // A12 & seq-cst aligned 8-byte word accessors (offsets >= ObjectHeaderBytes = 16).
    Assert(!c.StoreAlignedWordRelaxed(idx, 32, 8, word.BoxInt32(1)))
    Assert(!c.LoadAlignedWordRelaxed(idx, 32, 8).ok)
    Assert(!c.StoreAlignedWordRelaxed(idx, 32, 20, word.BoxInt32(1)))
    Assert(!c.StoreAlignedWordRelaxed(idx, 32, 32, word.BoxInt32(1)))
    Assert(!c.LoadAlignedWordSeqCst(idx, 32, 20).ok)
    Assert(!c.StoreAlignedWordSeqCst(idx, 34, 16, word.BoxInt32(1)))
    Assert(!c.ExchangeAlignedWordSeqCst(idx, 32, 32, word.BoxInt32(1)).ok)
    Assert(!c.CompareExchangeAlignedWordSeqCst(idx, 32, 0xFFFF_FFFF_FFFF_FFF8, word.Undefined, word.Null).ok)
    // Pre-addition wraparound & null-region/past-usable-cage checks in CellFieldAddr and CheckAlignedWordRange.
    wrap_idx: u32 = 0x1000_0000
    wrap_off: u64 = 0xFFFF_FFFF_8001_0000
    Assert(CellFieldAddr(&c, wrap_idx, wrap_off, 8).IsNone())
    Assert(!c.LoadAlignedWordRelaxed(wrap_idx, UsableCageSize, wrap_off).ok)
    Assert(!c.StoreAlignedWordSeqCst(idx, UsableCageSize +% 8, 16, word.Undefined))
    Assert(CellFieldAddr(&c, 1, 16, 8).IsNone())
    Assert(CellFieldAddr(&c, idx, 16, 0).IsNone())
    Assert(CellFieldAddr(&c, idx, 16, 3).IsNone())
    Assert(CellFieldAddr(&c, idx +% 1, 0, 16).IsNone())

    Assert(c.StoreAlignedWordRelaxed(idx, 48, 32, word.BoxInt32(42)))
    r_rel := c.LoadAlignedWordRelaxed(idx, 48, 32)
    Assert(r_rel.ok && r_rel.val == word.BoxInt32(42))

    Assert(c.StoreAlignedWordSeqCst(idx, 48, 32, word.BoxInt32(77)))
    r_seq := c.LoadAlignedWordSeqCst(idx, 48, 32)
    Assert(r_seq.ok && r_seq.val == word.BoxInt32(77))
    r_ex := c.ExchangeAlignedWordSeqCst(idx, 48, 32, word.BoxInt32(88))
    Assert(r_ex.ok && r_ex.prev == word.BoxInt32(77))
    r_cas_miss := c.CompareExchangeAlignedWordSeqCst(idx, 48, 32, word.BoxInt32(77), word.BoxInt32(99))
    Assert(r_cas_miss.ok && !r_cas_miss.swapped && r_cas_miss.prev == word.BoxInt32(88))
    r_cas_hit := c.CompareExchangeAlignedWordSeqCst(idx, 48, 32, word.BoxInt32(88), word.BoxInt32(99))
    Assert(r_cas_hit.ok && r_cas_hit.swapped && r_cas_hit.prev == word.BoxInt32(88))
    r_after := c.LoadAlignedWordSeqCst(idx, 48, 32)
    Assert(r_after.ok && r_after.val == word.BoxInt32(99))
}
