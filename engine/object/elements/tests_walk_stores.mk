// Why: the heap walker must accurately size and trace every lattice and dictionary store layout using registered instance-type rows.
// What: tests walking heaps containing all six store layouts and checking index/accessor value tracing.
// How: populates InstanceTypeTable via RegisterStoreTypes and verifies clean full-heap walks without mis-sized cells.

import cell
import oct_heap.cage
import oct_heap.cx
import oct_heap.trusted
import oct_heap.walk
import oct_heap.word
import shape

// Heap walk over real stores of every layout: the rows `RegisterStoreTypes` registers
// size each store, whereas `oct_object.cell`'s rows alone cannot.

/// Walks `h`'s old space with `types`, the objects' shapes in `shapes` (no nursery block is open).
WalkHeap(sys: &System, h: &ObjectHeap, shapes: &trusted.ShapeTable, types: &trusted.InstanceTypeTable, ck: mut Checks): walk.Report {
    var a := Arena.New(sys.heap) else {
        ck.That(false)
        return walk.CleanReport
    }
    defer a.Free()
    v := walk.HeapView(c: h.Cage(), bt: h.Blocks(), shapes: shapes, types: types, open_top: 0, open_block: 0)
    hooks := cx.NoVerifyHooks
    return walk.Walk(&a, &v, &hooks) else {
        ck.That(false)
        return walk.CleanReport
    }
}

/// An ordinary object with no slots, of shape `sid`, kind PackedInt32 and no store.
NewPlain(h: mut ObjectHeap, ck: mut Checks, sid: u32): u32 {
    obj := h.Alloc(cell.ObjectCellSize(0, 0), sid, KindPackedInt32) else {
        ck.That(false)
        return 0
    }
    return obj
}

StoresWalkBody(h: mut ObjectHeap, ck: mut Checks, sys: &System) {
    var shapes := trusted.ShapeTable.New(4096, 16) else {
        ck.That(false)
        return
    }
    defer shapes.Release()
    var rec := trusted.InvalidShapeRecord
    rec.instance_type = cell.InstanceOrdinary
    rec.prototype = word.Null
    sid := shapes.AllocShape(rec) else {
        ck.That(false)
        return
    }
    target := word.EncodeObjectUnchecked(NewPlain(h, ck, sid))
    // One store of each layout: packed Int32, holey Int32 over 33 slots (two bitmap words), Double, Ref32, Any, and a
    // Dictionary store past E9's gap.
    ints := NewPlain(h, ck, sid)
    Put(h, ck, ints, 0, word.BoxInt32(1))
    holey := NewPlain(h, ck, sid)
    Put(h, ck, holey, 32, word.BoxInt32(2))
    dbl := NewPlain(h, ck, sid)
    Put(h, ck, dbl, 0, word.Box(1.5))
    refs := NewPlain(h, ck, sid)
    Put(h, ck, refs, 0, target)
    any := NewPlain(h, ck, sid)
    Put(h, ck, any, 0, target)
    Put(h, ck, any, 1, word.BoxInt32(3))
    sparse := NewPlain(h, ck, sid)
    Put(h, ck, sparse, 100_000, word.BoxInt32(4))
    ck.That(ReadStore(&*h, ints).kind == KindPackedInt32 && ReadStore(&*h, holey).kind == KindHoleyInt32)
    ck.That(ReadStore(&*h, dbl).kind == KindPackedDouble && ReadStore(&*h, refs).kind == KindPackedRef32)
    ck.That(ReadStore(&*h, any).kind == KindPackedAny && ReadStore(&*h, sparse).kind == KindDictionary)

    var types := trusted.InstanceTypeTable.NewDefault() else {
        ck.That(false)
        return
    }
    defer types.Release()
    cell.PopulateInstanceTypeTable(mut types) else {
        ck.That(false)
    }
    // With the cell table alone a store's layout is unknown, so the walk cannot size it (O1).
    ck.That(!WalkHeap(sys, &*h, &shapes, &types, ck).Ok())
    RegisterStoreTypes(mut types) else {
        ck.That(false)
    }
    clean := WalkHeap(sys, &*h, &shapes, &types, ck)
    ck.That(clean.Ok() && clean.cells >= 13)

    IndexedAccessorWalk(h, ck, sys, &shapes, &types, sparse)
}

test "heap-access: HV1's walk sizes and traces a store of every layout by the elements rows (O1, E3, E9)" (sys: &System) {
    var ck := NoChecks
    WithHeap(sys, TestSecret, StoresWalkBody, mut ck)
    Assert(ck.failed == 0 && ck.seen > 0)
}

IndexedAccessorWalk(h: mut ObjectHeap, ck: mut Checks, sys: &System, shapes: &trusted.ShapeTable, types: &trusted.InstanceTypeTable, obj: u32) {
    // A separate block lets the test vary the pair's owner without changing the table's owner.
    pair_block := h.chunks.AcquireBlock(h.c, h.tbl, h.pool, mut *h.bt, trusted.BlockStateOldPrivate, 1, 0, none) else {
        ck.That(false)
        return
    }
    pair := pair_block *% trusted.GranulesPerBlock
    pair_bytes := cage.CellHeaderBytes +% 16
    ck.That(h.bt.SetStartBit(pair) && h.bt.CellInitWord0(h.c, pair, pair_bytes, u32(cell.InstanceInternalAccessorPair), 0, 0, 0))
    ck.That(h.InitValue(pair, pair_bytes, 8, word.Undefined) && h.InitValue(pair, pair_bytes, 16, word.Undefined))
    val := word.EncodeObjectUnchecked(pair)
    attrs := shape.AttrAccessor | shape.AttrEnumerable | shape.AttrConfigurable | shape.AttrWatched
    DefineElement(h, obj, 100_000, val, attrs) else {
        ck.That(false)
        return
    }
    ck.That(WalkHeap(sys, &*h, shapes, types, ck).Ok())
    t := ViewTable(&*h, ReadStore(&*h, obj).idx)
    first := EntrySlot(t.cap, 0)
    meta := t.Slot(&*h, first +% 2)
    // Even a real pair is invalid in a data, dead or malformed entry.
    for bad in [meta ^ (u64(shape.AttrAccessor) << 32), meta ^ TLiveBit, meta | (TLiveBit << 1),
        meta | (u64(shape.AttrWritable) << 32), meta | (u64(shape.AttrPrivate) << 32), meta | (u64(64) << 32)] {
        ck.That(t.SetRaw(&*h, first +% 2, bad))
        report := WalkHeap(sys, &*h, shapes, types, ck)
        ck.That(report.fault == walk.Fault.NonObjectRef && report.at == t.idx && report.failures == 1)
    }
    ck.That(t.SetRaw(&*h, first +% 2, meta))
    for hdr in [TSlotLive, TSlotUsed, first] {
        original := t.Slot(&*h, hdr)
        bad := if hdr == first { u64(TableAux(&*h, &t)) } else { 0 }
        for corrupt in [bad, u64(t.cap) +% u64(1) +% bad] {
            ck.That(t.SetRaw(&*h, hdr, corrupt))
            ck.That(WalkHeap(sys, &*h, shapes, types, ck).fault == walk.Fault.NonObjectRef)
        }
        ck.That(t.SetRaw(&*h, hdr, original))
    }
    for slot in [TSlotVersion, TSlotBuckets] {
        original := t.Slot(&*h, slot)
        ck.That(t.SetRaw(&*h, slot, val))
        ck.That(WalkHeap(sys, &*h, shapes, types, ck).fault == walk.Fault.NonObjectRef)
        ck.That(t.SetRaw(&*h, slot, original))
    }
    // A row past the used count cannot claim its pair even if its own key and metadata look live.
    unused := EntrySlot(t.cap, 1)
    ck.That(t.SetRaw(&*h, unused, 0) && t.SetRaw(&*h, unused +% 1, val) && t.SetRaw(&*h, unused +% 2, meta))
    ck.That(WalkHeap(sys, &*h, shapes, types, ck).fault == walk.Fault.NonObjectRef)
    ck.That(t.SetRaw(&*h, unused, word.Undefined) && t.SetRaw(&*h, unused +% 1, word.Undefined) && t.SetRaw(&*h, unused +% 2, word.Undefined))
    ck.That(h.SetShapeId(t.idx, cell.InternalShapeOverflowStore))
    ck.That(WalkHeap(sys, &*h, shapes, types, ck).fault == walk.Fault.NonObjectRef)
    ck.That(h.SetShapeId(t.idx, LayoutDictionaryStore))
    for target in [t.idx, pair +% 1] {
        ck.That(t.SetRaw(&*h, first +% 1, word.EncodeObjectUnchecked(target)))
        want := if target == t.idx { walk.Fault.NonObjectRef } else { walk.Fault.DanglingRef }
        ck.That(WalkHeap(sys, &*h, shapes, types, ck).fault == want)
    }
    ck.That(t.SetRaw(&*h, first +% 1, val))

    original := h.bt.GetDesc(pair_block)
    var other := original
    other.owner = original.owner +% 1
    ck.That(h.bt.SetDesc(pair_block, other))
    ck.That(WalkHeap(sys, &*h, shapes, types, ck).fault == walk.Fault.NonObjectRef)
    other.state = trusted.BlockStateMixed
    ck.That(h.bt.SetDesc(pair_block, other))
    _ = h.bt.CellFetchOrGc(h.c, pair, pair_bytes, cage.GcPublic)
    ck.That(WalkHeap(sys, &*h, shapes, types, ck).Ok())
    _ = h.bt.CellFetchAndGc(h.c, pair, pair_bytes, ~cage.GcPublic)
    ck.That(h.bt.SetDesc(pair_block, original))

    table_block := t.idx >> 12
    table_desc := h.bt.GetDesc(table_block)
    var mixed := table_desc
    mixed.state = trusted.BlockStateMixed
    ck.That(h.bt.SetDesc(table_block, mixed))
    _ = h.bt.CellFetchOrGc(h.c, t.idx, t.size, cage.GcPublic)
    ck.That(WalkHeap(sys, &*h, shapes, types, ck).fault == walk.Fault.NonObjectRef)
    _ = h.bt.CellFetchAndGc(h.c, t.idx, t.size, ~cage.GcPublic)
    ck.That(h.bt.SetDesc(table_block, table_desc))
    ck.That(WalkHeap(sys, &*h, shapes, types, ck).Ok())
}
