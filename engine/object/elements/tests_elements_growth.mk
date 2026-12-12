import cell
import oct_heap.cage
import oct_heap.halo
import oct_heap.word

// growth copies: appends that outgrow a store many times over, in every lattice kind (packed and holey),
// keep every element and every hole exactly, and the store verifies: once with old stores (the per-slot copy), then
// with the agent's nursery attached, where a grown store lands in the nursery (`CopySameKindNursery`'s bulk copy); the
// test checks both happened.

const GrowthElements: u32 = 300
const GrowthHoleEvery: u32 = 5
const GrowthIntScale: i32 = 7
const GrowthIntBias: i32 = 3
const GrowthNegZeroAt: u32 = 41

// The value appended at `i` for a store of cell family `fam`, or `word.Hole` when no value is defined for it.
GrowthValue(fam: int, i: u32, objs: []u32): word.Value {
    return match fam {
        0 { word.BoxInt32(Cast[i32](i) * GrowthIntScale - GrowthIntBias) }
        1 { if i == GrowthNegZeroAt { word.Box(-0.0) } else { word.Box(f64(i) + 0.5) } }
        2 { word.EncodeObjectUnchecked(objs[Cast[int](i) % objs.Len()]) }
        _ { if (i & 1) == 0 { word.EncodeObjectUnchecked(objs[Cast[int](i) % objs.Len()]) } else { word.Box(f64(i) + 0.25) } }
    }
}

// Appends `GrowthElements` values of family `fam`, deleting every `GrowthHoleEvery`th one as it goes when `holey`, and
// checks every slot after each growth of the store and at the end; counts the growths that landed in the nursery
// (`young`) and in old space (`old`).
GrowthCase(h: mut ObjectHeap, ck: mut Checks, fam: int, holey: bool, objs: []u32, young: mut u32, old: mut u32) {
    arr := NewObject(h, ck, 0)
    var cap: u32 = 0
    var i: u32 = 0
    for i < GrowthElements {
        Put(h, ck, arr, i, GrowthValue(fam, i, objs))
        if holey && i % GrowthHoleEvery == 0 {
            ck.That(DeleteElement(h, arr, i, Extensible) else { false })
        }
        sv := ReadStore(&*h, arr)
        if sv.cap != cap || i +% 1 == GrowthElements {
            if sv.cap != cap && cap != 0 {
                if halo.IndexInNursery(&*h.bt, sv.idx) { *young = *young +% 1 } else { *old = *old +% 1 }
            }
            cap = sv.cap
            var j: u32 = 0
            for j <= i {
                got := GetElement(&*h, arr, j)
                if holey && j % GrowthHoleEvery == 0 {
                    ck.That(got.IsNone())
                } else if v := got {
                    ck.That(v == GrowthValue(fam, j, objs))
                } else {
                    ck.That(false)
                }
                j = j +% 1
            }
            Verified(&*h, ck, arr)
        }
        i = i +% 1
    }
    sv := ReadStore(&*h, arr)
    ck.That(IsLatticeKind(sv.kind) && ((sv.kind & 1) == 1) == holey && sv.len == GrowthElements)
}

GrowthBody(h: mut ObjectHeap, ck: mut Checks, sys: &System) {
    _ = sys
    objs: [3]u32 = [NewObject(h, ck, 0), NewObject(h, ck, 0), NewObject(h, ck, 0)]
    var young: u32 = 0
    var old: u32 = 0
    // Old stores first (the per-slot copy), then the same cases with the nursery attached (the bulk copy).
    for round in 0..2 {
        if round == 1 {
            h.agent_cx.agent_id = 1
            h.nursery.FixCapacity(1)
            h.nursery.Attach(h.c, mut *h.agent_cx)
        }
        for fam in 0..4 {
            GrowthCase(h, ck, fam, false, objs[..], mut young, mut old)
            GrowthCase(h, ck, fam, true, objs[..], mut young, mut old)
        }
    }
    ck.That(young > 0 && old > 0)
}

test "E5 appends growing a store keep every element and hole in each lattice kind" (sys: &System) {
    var ck := NoChecks
    WithHeap(sys, TestSecret, GrowthBody, mut ck)
    Assert(ck.failed == 0 && ck.seen > 0)
}

// Review B-1: an `unshift` with no room at the front reallocates into a fresh store whose elements start
// after a front gap (`start` > 0, E11), so `CopyElementsAt` must place the old elements at `start + at`, the slots
// `SlotOf` names, in the bulk copy too. One case per lattice kind (packed and holey): an array of `UnshiftElements`
// values (one deleted when holey) gets one more of its kind unshifted, and every element, the hole and the kind must
// survive; once with old stores (the per-slot copy), then with the nursery attached, where each new store must land in
// the nursery (`CopySameKindNursery`'s bulk copy, every kind but holey Int32).

const UnshiftElementsN: u32 = 5
const UnshiftHoleAt: u32 = 2
const UnshiftValueAt: u32 = 9
// Four cell families, packed and holey.
const UnshiftCases: u32 = 8

// Unshifts one value of family `fam` onto a fresh array of `UnshiftElementsN` (a hole at `UnshiftHoleAt` when
// `holey`) and checks the result; counts a new store in the nursery in `young`.
UnshiftCase(h: mut ObjectHeap, ck: mut Checks, fam: int, holey: bool, objs: []u32, young: mut u32) {
    arr := NewObject(h, ck, 0)
    var i: u32 = 0
    for i < UnshiftElementsN {
        Put(h, ck, arr, i, GrowthValue(fam, i, objs))
        i = i +% 1
    }
    if holey {
        ck.That(DeleteElement(h, arr, UnshiftHoleAt, Extensible) else { false })
    }
    before := ReadStore(&*h, arr)
    v := GrowthValue(fam, UnshiftValueAt, objs)
    vals := [v]
    moved := (UnshiftElements(h, arr, vals[0..1]) else { none }) else { 0 }
    after := ReadStore(&*h, arr)
    // Reallocated with a front gap, same kind, every slot written.
    ck.That(moved == UnshiftElementsN +% 1 && after.idx != before.idx && after.kind == before.kind)
    ck.That(after.start > 0 && after.len == UnshiftElementsN +% 1)
    if halo.IndexInNursery(&*h.bt, after.idx) {
        *young = *young +% 1
    }
    ck.That(Get(&*h, arr, 0) == v)
    var j: u32 = 0
    for j < UnshiftElementsN {
        got := GetElement(&*h, arr, j +% 1)
        if holey && j == UnshiftHoleAt {
            ck.That(got.IsNone())
        } else if g := got {
            ck.That(g == GrowthValue(fam, j, objs))
        } else {
            ck.That(false)
        }
        j = j +% 1
    }
    Verified(&*h, ck, arr)
}

UnshiftReallocBody(h: mut ObjectHeap, ck: mut Checks, sys: &System) {
    _ = sys
    objs: [3]u32 = [NewObject(h, ck, 0), NewObject(h, ck, 0), NewObject(h, ck, 0)]
    for round in 0..2 {
        var young: u32 = 0
        if round == 1 {
            h.agent_cx.agent_id = 1
            h.nursery.FixCapacity(1)
            h.nursery.Attach(h.c, mut *h.agent_cx)
        }
        for fam in 0..4 {
            UnshiftCase(h, ck, fam, false, objs[..], mut young)
            UnshiftCase(h, ck, fam, true, objs[..], mut young)
        }
        // Old stores first; with the nursery attached all eight new stores are young.
        ck.That(if round == 0 { young == 0 } else { young == UnshiftCases })
    }
}

test "B-1 E11 an unshift that reallocates keeps every element after the front gap in each lattice kind" (sys: &System) {
    var ck := NoChecks
    WithHeap(sys, TestSecret, UnshiftReallocBody, mut ck)
    Assert(ck.failed == 0 && ck.seen > 0)
}

FreshOverflow(h: mut ObjectHeap, ck: mut Checks, cap: u32): u32 {
    size := cell.OverflowCellSize(cap)
    store := h.Alloc(size, cell.InternalShapeOverflowStore, 0) else {
        ck.That(false)
        return 0
    }
    ck.That(h.StoreRaw32(store, size, cell.OffOverflowCap, cap))
    ck.That(h.StoreRaw32(store, size, cell.OffOverflowHash, 0))
    ck.That(h.bt.FillRawSlots(h.c, store, size, cell.OverflowHeaderBytes, cap, word.Undefined))
    return store
}

// An unpublished old destination can be reserved before attaching the
// nursery. No safepoint separates the two copies in this fixture.
OverflowCopyBody(h: mut ObjectHeap, ck: mut Checks, sys: &System) {
    _ = sys
    obj := NewObject(h, ck, 0)
    old_value := word.EncodeObjectUnchecked(NewObject(h, ck, 0))
    start_size := cell.OverflowCellSize(4)
    mid_size := cell.OverflowCellSize(8)
    last_size := cell.OverflowCellSize(16)
    start := FreshOverflow(h, ck, 4)
    last := FreshOverflow(h, ck, 16)
    ck.That(!halo.IndexInNursery(&*h.bt, start) && !halo.IndexInNursery(&*h.bt, last))
    off := cell.OverflowHeaderBytes
    ck.That(h.InitValue(start, start_size, cell.OverflowSlotOffset(0), old_value))
    ck.That(h.InitValue(start, start_size, cell.OverflowSlotOffset(2), word.True))
    ck.That(h.StoreRef32(obj, cage.ObjectHeaderBytes, cage.OffOverflow, start))

    h.agent_cx.agent_id = 1
    h.nursery.FixCapacity(1)
    h.nursery.Attach(h.c, mut *h.agent_cx)
    mid := FreshOverflow(h, ck, 8)
    ck.That(halo.IndexInNursery(&*h.bt, mid))
    ck.That(h.InitValueCopy(start, start_size, mid, mid_size, off, 4))
    ck.That(h.StoreRef32(obj, cage.ObjectHeaderBytes, cage.OffOverflow, mid))
    ck.That(h.bctx.RememberedLen() == 1)
    young := NewObject(h, ck, 0)
    ck.That(halo.IndexInNursery(&*h.bt, young))
    young_value := word.EncodeObjectUnchecked(young)
    ck.That(h.StoreValue(mid, mid_size, cell.OverflowSlotOffset(4), young_value))
    ck.That(!h.InitValueCopy(mid, mid_size, last, last_size, off, 9))
    ck.That(h.LoadValue(last, last_size, off) == word.Undefined)
    ck.That(h.InitValueCopy(mid, mid_size, last, last_size, off, 8))
    ck.That(h.bctx.RememberedLen() == 2)
    ck.That(h.StoreRef32(obj, cage.ObjectHeaderBytes, cage.OffOverflow, last))
    for i in 0..16 {
        expected := if i == 0 { old_value } else if i == 2 { word.True } else if i == 4 { young_value } else { word.Undefined }
        ck.That(h.LoadValue(last, last_size, cell.OverflowSlotOffset(Trunc[u32](i))) == expected)
    }
}

test "overflow copies remember old-to-young edges both on linking and when growing into old space" (sys: &System) {
    var ck := NoChecks
    WithHeap(sys, TestSecret, OverflowCopyBody, mut ck)
    Assert(ck.failed == 0 && ck.seen > 0)
}

SmallStackBody(h: mut ObjectHeap, ck: mut Checks, sys: &System) {
    _ = sys
    arr := NewObject(h, ck, 1)
    Put(h, ck, arr, 0, word.BoxInt32(1))
    ck.That(SetArrayLengthField(h, arr, 1))
    id := ReadStore(&*h, arr).idx
    ck.That((SetArrayLength(h, arr, 0, Extensible) else { 1 }) == 0)
    ck.That(ReadStore(&*h, arr).idx == id && GetElement(&*h, arr, 0).IsNone())
    Put(h, ck, arr, 0, word.BoxInt32(2))
    ck.That(SetArrayLengthField(h, arr, 1))
    ck.That((PopOwn(h, arr) else { word.Undefined }) == word.BoxInt32(2))
    ck.That(ReadStore(&*h, arr).idx == id && ArrayLength(&*h, arr) == 0)
    Verified(&*h, ck, arr)
}

test "a minimum array store survives truncation and pop" (sys: &System) {
    var ck := NoChecks
    WithHeap(sys, TestSecret, SmallStackBody, mut ck)
    Assert(ck.failed == 0 && ck.seen > 0)
}
