// Why: element allocation policies, kind transitions, widening copies, and store layout registrations must uphold heap and GC invariants.
// What: Checks, WithHeap test fixture, and tests for ObjectHeap nursery/old/large allocation, kind joins, packed/holey widenings, store layout sizing, and initial store creation.
// How: drives Element stores through WithHeap and verifies every mutation with CheckElementsCell and heap walks.

import cell
import oct_base.hash
import oct_heap.barrier
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.trusted
import oct_heap.word
import oct_platform.vm
import shape

const TestSecret: hash.Secret = hash.Secret(k0: 0x0123_4567_89AB_CDEF, k1: 0xFEDC_BA98_7654_3210)

/// A shape id standing for an ordinary object's dynamic shape (HV1-lite tells objects from stores by it).
const TestShape: u32 = trusted.FirstDynamicShapeId +% 7

/// The shape flags of a plain extensible object, neither sealed nor frozen (S10).
const Extensible: u16 = shape.ShapeFlagExtensible

/// Counts the failed checks of a test body: a body is a helper, not a test block, so it holds no panic site (CS12);
/// its test block asserts that none failed. `first` numbers the first failed check, for a debugger.
struct Checks {
    failed: u32
    first: u32
    seen: u32
}

/// Records one check.
Checks.That(mut self, ok: bool) {
    self.seen = self.seen +% 1
    if !ok {
        if self.failed == 0 {
            self.first = self.seen
        }
        self.failed = self.failed +% 1
    }
}

const NoChecks: Checks = Checks(failed: 0, first: 0, seen: 0)

/// Runs `body` over a fresh agent heap of one cluster: a cage, trusted space, block table, the old and large
/// allocators, and a barrier context.
WithHeap(sys: &System, secret: hash.Secret, body: fn(heap: mut ObjectHeap, ck: mut Checks, sys: &System): void, ck: mut Checks) {
    var a := Arena.New(sys.heap) else {
        ck.That(false)
        return
    }
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0) else {
        ck.That(false)
        return
    }
    defer c.Release(mut tbl)
    var ts := trusted.TrustedSpace.New(&a, mut tbl, 1, 67_108_864) else {
        ck.That(false)
        return
    }
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := trusted.BlockTable.NewDefault() else {
        ck.That(false)
        return
    }
    defer bt.Release(&pool)
    var chunks := halo.ChunkPool.New(&a, &c)
    defer chunks.Close()
    var old := halo.OldAllocator.New(&a, 1, 7)
    defer old.Close()
    var large := halo.LargeAllocator.New(&a, 1, 3)
    defer large.Close()
    // The agent's nursery, unattached: these heaps' objects are old (ObjectHeap.Alloc).
    var nursery := halo.Nursery.New(&a, 1)
    defer nursery.Forget()
    var agent_cx := cx.NewCx()
    var bctx := barrier.BarrierContext.NewWithCaps(&a, &pool, 4, 1024, 1024, mut agent_cx) else {
        ck.That(false)
        return
    }
    defer bctx.Release()
    var h := ObjectHeap.New(&c, &tbl, &pool, mut bt, mut chunks, mut old, mut nursery, mut large, mut bctx, mut agent_cx, secret)
    body(mut h, ck, sys)
}

AllocationPolicy(h: mut ObjectHeap, ck: mut Checks): vm.Error!void {
    h.agent_cx.agent_id = 1
    // A live bump cursor can already exist for strings before the objects' nursery is attached.
    _ = h.nursery.AllocCell(h.c, h.tbl, h.pool, mut *h.bt, mut *h.chunks, mut *h.agent_cx, 8, TestShape, 0, 0, none) else {
        fail OutOfMemory
    }
    top := h.agent_cx.alloc_top
    old := try h.Alloc(24, TestShape, KindPackedInt32)
    ck.That(h.bt.LoadState(old >> 12) == trusted.BlockStateOldPrivate && h.agent_cx.alloc_top == top)
    h.nursery.FixCapacity(1)
    h.agent_cx.stress = barrier.StressBarrierSlow
    h.nursery.Attach(h.c, mut *h.agent_cx)
    young := try h.Alloc(24, TestShape, KindPackedAny)
    ck.That(halo.IndexInNursery(&*h.bt, young) && !h.bt.HasStartBit(young))
    ck.That(h.bt.CellLoadGc(h.c, young, 24) == cage.GcBarrier && h.Kind(young) == KindPackedAny)
    v := word.EncodeObjectUnchecked(young)
    ck.That(h.InitRef32(young, 24, cage.OffElements, young) && h.InitValue(young, 24, 16, v) && h.bctx.RememberedLen() == 0)

    // Fill the rest by medium cells and then the exact tail, so the next request must spill.
    cap := Cast[int](h.nursery.OverflowCapBlocks())
    for h.nursery.BlockCount() < cap {
        _ = try h.Alloc(halo.MediumMaxBytes, TestShape, 0)
    }
    for h.agent_cx.alloc_top < h.agent_cx.alloc_limit {
        tail := u64(h.agent_cx.alloc_limit -% h.agent_cx.alloc_top)
        _ = try h.Alloc(if tail < halo.MediumMaxBytes { tail } else { halo.MediumMaxBytes }, TestShape, 0)
    }
    full := h.agent_cx.alloc_top
    h.agent_cx.barrier_state = barrier.BarrierStatePrivateMark
    spill := try h.Alloc(24, TestShape, KindPackedAny)
    ck.That(h.bt.LoadState(spill >> 12) == trusted.BlockStateOldPrivate && h.bt.HasMarkBit(spill))
    ck.That(h.InitRef32(spill, 24, cage.OffElements, young) && h.InitValue(spill, 24, 16, v))
    ck.That(h.LoadU32(spill, 24, cage.OffElements) == young && h.LoadValue(spill, 24, 16) == v)
    ck.That(h.bctx.RememberedLen() == 1 && h.bctx.SatbTotalLogged() == 0)
    h.agent_cx.barrier_state = barrier.BarrierStateIdle
    size := halo.MediumMaxBytes +% 8
    large := try h.Alloc(size, TestShape, KindPackedAny)
    ck.That(h.bt.CellLoadGc(h.c, large, size) & (cage.GcLarge | cage.GcBarrier) == (cage.GcLarge | cage.GcBarrier))
    invalid := h.Alloc(12, TestShape, 0) else { 0 }
    ck.That(invalid == 0 && h.agent_cx.alloc_top == full && h.nursery.BlockCount() == cap && h.nursery.CollectionCount() == 0)
}

AllocationPolicyBody(h: mut ObjectHeap, ck: mut Checks, sys: &System) {
    _ = sys
    AllocationPolicy(h, ck) else {
        ck.That(false)
    }
}

test "GR6 ObjectHeap uses attached nursery, old spill with BR4, and large paths" (sys: &System) {
    var ck := NoChecks
    WithHeap(sys, TestSecret, AllocationPolicyBody, mut ck)
    Assert(ck.seen > 0 && ck.failed == 0)
}

/// Allocates an object cell of `internal` internal words (an Array has one, its `length`) and no inline slots, with
/// no elements store, kind PackedInt32 and its internal words `undefined` (an Array's length 0).
NewObject(h: mut ObjectHeap, ck: mut Checks, internal: u32): u32 {
    size := cell.ObjectCellSize(internal, 0)
    obj := h.Alloc(size, TestShape, KindPackedInt32) else {
        ck.That(false)
        return 0
    }
    var i: u32 = 0
    for i < internal {
        ck.That(h.InitValue(obj, size, cage.ObjectHeaderBytes +% 8 *% u64(i), if internal == 1 { word.BoxInt32(0) } else { word.Undefined }))
        i = i +% 1
    }
    return obj
}

/// Stores `v` at `index`, which must not fail.
Put(h: mut ObjectHeap, ck: mut Checks, obj: u32, index: u32, v: word.Value) {
    SetElement(h, obj, index, v) else {
        ck.That(false)
    }
}

/// Asserts that HV1-lite passes on `obj` and on its elements store.
Verified(h: &ObjectHeap, ck: mut Checks, obj: u32) {
    ck.That(CheckElementsCell(h.Cage(), h.Blocks(), obj) == VerifyOk)
    sv := ReadStore(h, obj)
    if sv.idx != 0 {
        ck.That(CheckElementsCell(h.Cage(), h.Blocks(), sv.idx) == VerifyOk)
    }
}

Get(h: &ObjectHeap, obj: u32, index: u32): word.Value {
    return GetElement(h, obj, index) else { word.Hole }
}

test "L1-20 E4 kinds and E5 joins" {
    Assert(Layer() >= 1)
    for k in [KindPackedInt32, KindHoleyInt32, KindPackedDouble, KindHoleyDouble, KindPackedRef32, KindHoleyRef32, KindPackedAny, KindHoleyAny] {
        Assert(IsLatticeKind(k) && KindOf(CellOf(k), IsHoley(k)) == k && LayoutOfKind(k) != 0 && IsStoreLayout(LayoutOfKind(k)))
    }
    // The packed and holey kinds of a cell type share a store layout, but for Int32's bitmap (E4).
    Assert(LayoutOfKind(KindPackedDouble) == LayoutOfKind(KindHoleyDouble) && LayoutOfKind(KindPackedInt32) != LayoutOfKind(KindHoleyInt32))
    Assert(!IsLatticeKind(KindDictionary) && LayoutOfKind(KindDictionary) == LayoutDictionaryStore && LayoutOfKind(KindNone) == 0)
    Assert(JoinCell(CellInt32, CellDouble) == CellDouble && JoinCell(CellDouble, CellInt32) == CellDouble)
    Assert(JoinCell(CellInt32, CellRef32) == CellAny && JoinCell(CellDouble, CellRef32) == CellAny)
    Assert(JoinCell(CellRef32, CellRef32) == CellRef32 && JoinCell(CellAny, CellInt32) == CellAny)
    Assert(CellFor(word.BoxInt32(-3)) == CellInt32 && CellFor(word.Box(0.5)) == CellDouble)
    Assert(CellFor(word.EncodeObjectUnchecked(64)) == CellRef32 && CellFor(word.Undefined) == CellAny)
    Assert(CellFor(word.EncodeStringUnchecked(64)) == CellAny)
}

/// E5's packed widenings: Int32 to Double (exact), Int32, Double and Ref32 to Any, and each packed kind to its holey
/// kind; every element keeps its value.
WideningBody(h: mut ObjectHeap, ck: mut Checks, sys: &System) {
    _ = sys
    ref := NewObject(h, ck, 0)
    obj_word := word.EncodeObjectUnchecked(ref)
    str_word := word.EncodeStringUnchecked(ref)

    // PackedInt32 -> PackedDouble: every element converts exactly.
    a := NewObject(h, ck, 0)
    Put(h, ck, a, 0, word.BoxInt32(7))
    Put(h, ck, a, 1, word.BoxInt32(-2))
    ck.That(ReadStore(&*h, a).kind == KindPackedInt32)
    Put(h, ck, a, 2, word.Box(2.5))
    ck.That(ReadStore(&*h, a).kind == KindPackedDouble)
    ck.That(Get(&*h, a, 0) == word.Box(7.0) && Get(&*h, a, 1) == word.Box(-2.0) && Get(&*h, a, 2) == word.Box(2.5))
    Verified(&*h, ck, a)
    // PackedDouble -> PackedAny: doubles boxed as they are.
    Put(h, ck, a, 3, obj_word)
    ck.That(ReadStore(&*h, a).kind == KindPackedAny && Get(&*h, a, 2) == word.Box(2.5) && Get(&*h, a, 3) == obj_word)
    Verified(&*h, ck, a)

    // PackedInt32 -> PackedAny by an object and by a string.
    b := NewObject(h, ck, 0)
    Put(h, ck, b, 0, word.BoxInt32(1))
    Put(h, ck, b, 1, obj_word)
    ck.That(ReadStore(&*h, b).kind == KindPackedAny && Get(&*h, b, 0) == word.BoxInt32(1))
    b2 := NewObject(h, ck, 0)
    Put(h, ck, b2, 0, word.BoxInt32(1))
    Put(h, ck, b2, 1, str_word)
    ck.That(ReadStore(&*h, b2).kind == KindPackedAny && Get(&*h, b2, 1) == str_word)

    // PackedRef32 -> PackedAny by an Int32, by a double and by a string; objects keep their identity.
    for v in [word.BoxInt32(9), word.Box(1.25), str_word] {
        r := NewObject(h, ck, 0)
        Put(h, ck, r, 0, obj_word)
        ck.That(ReadStore(&*h, r).kind == KindPackedRef32)
        Put(h, ck, r, 1, v)
        ck.That(ReadStore(&*h, r).kind == KindPackedAny && Get(&*h, r, 0) == obj_word && Get(&*h, r, 1) == v)
        Verified(&*h, ck, r)
    }

    // Each packed kind -> its holey kind, by a delete and by a store past the length.
    for v in [word.BoxInt32(3), word.Box(0.5), obj_word, str_word] {
        p := NewObject(h, ck, 0)
        Put(h, ck, p, 0, v)
        Put(h, ck, p, 1, v)
        k := ReadStore(&*h, p).kind
        ck.That(!IsHoley(k))
        ck.That(DeleteElement(h, p, 0, Extensible) else { false })
        ck.That(ReadStore(&*h, p).kind == (k | 1) && GetElement(&*h, p, 0).IsNone() && Get(&*h, p, 1) == v)
        Verified(&*h, ck, p)
        q := NewObject(h, ck, 0)
        Put(h, ck, q, 0, v)
        Put(h, ck, q, 5, v)
        ck.That(ReadStore(&*h, q).kind == (k | 1) && GetElement(&*h, q, 3).IsNone() && Get(&*h, q, 5) == v)
        Verified(&*h, ck, q)
    }
}

test "L1-20 E5 packed widenings keep every element" (sys: &System) {
    var ck := NoChecks
    WithHeap(sys, TestSecret, WideningBody, mut ck)
    Assert(ck.failed == 0 && ck.seen > 0)
}

/// E5's holey widenings, holes included: HoleyInt32's clear presence bit, HoleyDouble's hole NaN and HoleyRef32's
/// index 0 each become the destination's hole (E8).
HoleyWideningBody(h: mut ObjectHeap, ck: mut Checks, sys: &System) {
    _ = sys
    ref := NewObject(h, ck, 0)
    obj_word := word.EncodeObjectUnchecked(ref)

    hi := NewObject(h, ck, 0)
    Put(h, ck, hi, 0, word.BoxInt32(4))
    Put(h, ck, hi, 2, word.BoxInt32(6))
    ck.That(ReadStore(&*h, hi).kind == KindHoleyInt32 && GetElement(&*h, hi, 1).IsNone())
    // HoleyInt32 -> HoleyDouble.
    Put(h, ck, hi, 3, word.Box(0.25))
    ck.That(ReadStore(&*h, hi).kind == KindHoleyDouble && GetElement(&*h, hi, 1).IsNone() && Get(&*h, hi, 2) == word.Box(6.0))
    Verified(&*h, ck, hi)
    // HoleyDouble -> HoleyAny.
    Put(h, ck, hi, 4, obj_word)
    ck.That(ReadStore(&*h, hi).kind == KindHoleyAny && GetElement(&*h, hi, 1).IsNone() && Get(&*h, hi, 3) == word.Box(0.25))
    Verified(&*h, ck, hi)

    // HoleyRef32 -> HoleyAny.
    hr := NewObject(h, ck, 0)
    Put(h, ck, hr, 0, obj_word)
    Put(h, ck, hr, 2, obj_word)
    ck.That(ReadStore(&*h, hr).kind == KindHoleyRef32 && GetElement(&*h, hr, 1).IsNone())
    Put(h, ck, hr, 1, word.BoxInt32(1))
    ck.That(ReadStore(&*h, hr).kind == KindHoleyAny && Get(&*h, hr, 1) == word.BoxInt32(1) && Get(&*h, hr, 2) == obj_word)
    Verified(&*h, ck, hr)

    // HoleyInt32 -> HoleyAny directly.
    hia := NewObject(h, ck, 0)
    Put(h, ck, hia, 1, word.BoxInt32(5))
    Put(h, ck, hia, 2, obj_word)
    ck.That(ReadStore(&*h, hia).kind == KindHoleyAny && GetElement(&*h, hia, 0).IsNone() && Get(&*h, hia, 1) == word.BoxInt32(5))
    Verified(&*h, ck, hia)
}

test "L1-20 E5 holey widenings and E8 holes" (sys: &System) {
    var ck := NoChecks
    WithHeap(sys, TestSecret, HoleyWideningBody, mut ck)
    Assert(ck.failed == 0 && ck.seen > 0)
}

test "L1-20, heap-access: store layouts are internal instance types whose rows size every store (O1, O10, ruling Q2)" {
    var types := trusted.InstanceTypeTable.NewDefault() else {
        Assert(false)
        return
    }
    defer types.Release()
    cell.PopulateInstanceTypeTable(mut types) else {
        Assert(false)
        return
    }
    // The six are internal layout ids below the dynamic shapes that the cell table leaves free, so no other cell type
    // takes them; this module registers them.
    Assert(types.CommittedLen() > LayoutDictionaryStore && LayoutDictionaryStore < trusted.FirstDynamicShapeId)
    var id := LayoutInt32Store
    for id <= LayoutDictionaryStore {
        Assert(IsStoreLayout(id) && !types.Get(Trunc[u16](id)).IsValid())
        id = id +% 1
    }
    Assert(!IsStoreLayout(LayoutInt32Store -% 1) && !IsStoreLayout(LayoutDictionaryStore +% 1))
    try RegisterStoreTypes(mut types)
    // O1: each row sizes its store from the capacity at byte 12 exactly as the allocation did (E3, E8's bitmap), and
    // the Dictionary store from its slot count (E9, S18).
    var k: u8 = 0
    for k <= KindHoleyAny {
        d := types.Get(Trunc[u16](LayoutOfKind(k)))
        for cap in [0, 1, 31, 32, 33, 100] {
            Assert(d.CellSize(0) +% d.VarBytes(Trunc[u32](cap)).Must() == LatticeStoreBytes(k, Trunc[u32](cap)))
        }
        k = k +% 1
    }
    dict := types.Get(Trunc[u16](LayoutDictionaryStore))
    for ecap in [4, 8, 64] {
        slots := TableSlots(Trunc[u32](ecap))
        Assert(dict.CellSize(0) +% dict.VarBytes(slots).Must() == TableCellBytes(slots))
    }
}

/// An object with no store takes its first value's cell type, holes included: a length extension or a
/// store past the end of an empty array records the holey kind without allocating a store (E5).
NoStoreBody(h: mut ObjectHeap, ck: mut Checks, sys: &System) {
    _ = sys
    ref := NewObject(h, ck, 0)
    obj_word := word.EncodeObjectUnchecked(ref)
    arr := NewObject(h, ck, 1)
    ck.That((SetArrayLength(h, arr, 5, Extensible) else { 0 }) == 5)
    holey := ReadStore(&*h, arr)
    ck.That(holey.idx == 0 && holey.kind == KindHoleyInt32 && GetElement(&*h, arr, 2).IsNone())
    Verified(&*h, ck, arr)
    Put(h, ck, arr, 3, obj_word)
    ck.That(ReadStore(&*h, arr).kind == KindHoleyRef32 && Get(&*h, arr, 3) == obj_word && GetElement(&*h, arr, 0).IsNone())
    Verified(&*h, ck, arr)
}

test "L1-20 E5 an object without a store takes its first value's cell type" (sys: &System) {
    var ck := NoChecks
    WithHeap(sys, TestSecret, NoStoreBody, mut ck)
    Assert(ck.failed == 0 && ck.seen > 0)
}
