// Why: sealed and frozen arrays must report non-configurable/non-writable element attributes and block deletions across lattice and dictionary stores.
// What: tests verifying integrity-flag attribute masking and truncation stops on sealed lattice and dictionary arrays.
// How: queries GetOwnElement, DeleteElement, and SetArrayLength under ShapeFlagSealed and ShapeFlagFrozen flags.

import oct_heap.word
import shape

/// The shape flags of a sealed object, and of a frozen one (S10: the freeze edge sets sealed too).
const Sealed: u16 = shape.ShapeFlagSealed

const Frozen: u16 = shape.ShapeFlagSealed | shape.ShapeFlagFrozen

/// Returns element `index`'s attributes under `flags`, or 0xFF when it is absent.
AttrsUnder(h: &ObjectHeap, obj: u32, index: u32, flags: u16): u8 {
    p := GetOwnElement(h, obj, index, flags) else {
        return 0xFF
    }
    return p.attrs
}

/// S10 on a lattice store: a sealed object's elements read non-configurable and a frozen one's non-writable too;
/// OrdinaryDelete refuses them (10.1.10.1 step 4) but still deletes a hole or an index past the store (step 2); and
/// ArraySetLength stops one past the highest element (10.4.2.4 step 18.b), deleting nothing.
SealedLatticeBody(h: mut ObjectHeap, ck: mut Checks, sys: &System) {
    _ = sys
    arr := NewObject(h, ck, 1)
    var i: u32 = 0
    for i < 6 {
        Put(h, ck, arr, i, word.BoxInt32(Trunc[i32](i)))
        i = i +% 1
    }
    ck.That((DeleteElement(h, arr, 3, Extensible) else { false }) && SetArrayLengthField(h, arr, 8))
    ck.That(AttrsUnder(&*h, arr, 1, Extensible) == shape.AttrDefaultData && AttrsUnder(&*h, arr, 3, Sealed) == 0xFF)
    ck.That(AttrsUnder(&*h, arr, 1, Sealed) == (shape.AttrWritable | shape.AttrEnumerable))
    ck.That(AttrsUnder(&*h, arr, 1, Frozen) == shape.AttrEnumerable)
    ck.That(!(DeleteElement(h, arr, 1, Sealed) else { true }) && Get(&*h, arr, 1) == word.BoxInt32(1))
    ck.That((DeleteElement(h, arr, 3, Sealed) else { false }) && (DeleteElement(h, arr, 7, Sealed) else { false }))
    ck.That((SetArrayLength(h, arr, 2, Sealed) else { 0 }) == 6)
    ck.That(ArrayLength(&*h, arr) == 6 && Get(&*h, arr, 5) == word.BoxInt32(5) && Get(&*h, arr, 2) == word.BoxInt32(2))
    Verified(&*h, ck, arr)
    // The same truncation of an unsealed array deletes down to the new length.
    ck.That((SetArrayLength(h, arr, 2, Extensible) else { 0 }) == 2 && GetElement(&*h, arr, 2).IsNone() && Get(&*h, arr, 1) == word.BoxInt32(1))
    Verified(&*h, ck, arr)
}

test "L1-21 S10 a sealed or frozen array's lattice elements are non-configurable" (sys: &System) {
    var ck := NoChecks
    WithHeap(sys, TestSecret, SealedLatticeBody, mut ck)
    Assert(ck.failed == 0 && ck.seen > 0)
}

/// S10 on a Dictionary store, as on a lattice one; and a truncation that deletes nothing keeps the store, changing only
/// its bound (E10).
SealedDictionaryBody(h: mut ObjectHeap, ck: mut Checks, sys: &System) {
    _ = sys
    d := NewObject(h, ck, 1)
    Put(h, ck, d, 0, word.BoxInt32(10))
    Put(h, ck, d, 100_000, word.BoxInt32(11))
    ck.That(ReadStore(&*h, d).kind == KindDictionary && SetArrayLengthField(h, d, 100_001))
    ck.That(AttrsUnder(&*h, d, 100_000, Frozen) == shape.AttrEnumerable && AttrsUnder(&*h, d, 0, Extensible) == shape.AttrDefaultData)
    ck.That(!(DeleteElement(h, d, 100_000, Sealed) else { true }) && Get(&*h, d, 100_000) == word.BoxInt32(11))
    ck.That((SetArrayLength(h, d, 1, Sealed) else { 0 }) == 100_001 && Get(&*h, d, 100_000) == word.BoxInt32(11))
    ck.That((SetArrayLength(h, d, 1, Extensible) else { 0 }) == 1 && GetElement(&*h, d, 100_000).IsNone() && Get(&*h, d, 0) == word.BoxInt32(10))
    kept := ReadStore(&*h, d).idx
    ck.That(SetArrayLengthField(h, d, 50))
    ck.That((SetArrayLength(h, d, 20, Extensible) else { 0 }) == 20 && ReadStore(&*h, d).idx == kept && Get(&*h, d, 0) == word.BoxInt32(10))
    Verified(&*h, ck, d)
}

test "L1-21 S10 a sealed array's Dictionary elements are non-configurable, and a truncation deleting nothing keeps the store" (sys: &System) {
    var ck := NoChecks
    WithHeap(sys, TestSecret, SealedDictionaryBody, mut ck)
    Assert(ck.failed == 0 && ck.seen > 0)
}
