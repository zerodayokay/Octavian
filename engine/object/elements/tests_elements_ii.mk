// Why: Double hole canonicalization, sparse dictionary switches, non-configurable length truncation, and O(1) shift/unshift must hold under stress.
// What: tests for Double NaN canonicalization, planted CheckElementsCell failures, sparse-to-dictionary-to-holey transitions, sealed length truncation, and 10^6-element shift/unshift.
// How: uses WithHeap to exercise edge-case values (-0, NaNs), planted header/slot violations, and amortized O(1) front-window operations.

import oct_base.hash
import oct_heap.word
import tuning

/// E8: every NaN stored into a Double store is canonical first, so the hole NaN is never a stored double; -0 stays
/// a Double; holes are skipped by the index walk.
DoubleHolesBody(h: mut ObjectHeap, ck: mut Checks, sys: &System) {
    var arena := Arena.New(sys.heap) else {
        ck.That(false)
        return
    }
    defer arena.Free()
    a := &arena
    d := NewObject(h, ck, 0)
    Put(h, ck, d, 0, word.Box(1.5))
    Put(h, ck, d, 1, word.CanonicalPosNaN)
    Put(h, ck, d, 2, word.Box(-0.0))
    Put(h, ck, d, 3, word.Box(3.0))
    ck.That(Get(&*h, d, 1) == word.CanonicalNaN && Get(&*h, d, 2) == word.Box(-0.0))
    ck.That(DeleteElement(h, d, 0, Extensible) else { false })
    ck.That(ReadStore(&*h, d).kind == KindHoleyDouble && GetElement(&*h, d, 0).IsNone())
    var idx := List[u32].New(a)
    ElementIndexes(&*h, d, mut idx) else {
        ck.That(false)
    }
    ck.That(idx.Len() == 3 && idx.Items()[0] == 1 && idx.Items()[2] == 3)
    // Values no element may hold are refused, never stored (V7).
    var refused := false
    SetElement(h, d, 4, word.Hole) else { refused = true }
    ck.That(refused && GetElement(&*h, d, 4).IsNone())
    Verified(&*h, ck, d)
}

test "L1-20 E8 double holes, NaN canonicalization and the index walk" (sys: &System) {
    var ck := NoChecks
    WithHeap(sys, TestSecret, DoubleHolesBody, mut ck)
    Assert(ck.failed == 0 && ck.seen > 0)
}

/// The elements header, kind-byte, and hole checks each fail on a planted violation.
PlantedBody(h: mut ObjectHeap, ck: mut Checks, sys: &System) {
    _ = sys
    o := NewObject(h, ck, 0)
    Put(h, ck, o, 0, word.Undefined)
    Put(h, ck, o, 1, word.True)
    sv := ReadStore(&*h, o)
    ck.That(sv.kind == KindPackedAny)
    Verified(&*h, ck, o)

    // E3: start + length past the capacity.
    ck.That(h.StoreRaw32(sv.idx, sv.size, OffStoreStart, sv.cap))
    ck.That(CheckE3Header(h.Cage(), h.Blocks(), sv.idx) == VerifyFailE3)
    ck.That(CheckElementsCell(h.Cage(), h.Blocks(), sv.idx) == VerifyFailE3)
    ck.That(h.StoreRaw32(sv.idx, sv.size, OffStoreStart, 0))
    ck.That(CheckElementsCell(h.Cage(), h.Blocks(), sv.idx) == VerifyOk)

    // O4: the kind byte names another layout than the store's.
    ck.That(h.SetKind(o, KindPackedDouble))
    ck.That(CheckO4(h.Cage(), h.Blocks(), o) == VerifyFailO4 && CheckElementsCell(h.Cage(), h.Blocks(), o) == VerifyFailO4)
    // O4: a kind E4 does not define, None and a typed kind, none of which may have a store.
    for bad in [KindTypedLast + 1, 31, KindNone, KindTypedFirst] {
        ck.That(h.SetKind(o, bad) && CheckO4(h.Cage(), h.Blocks(), o) == VerifyFailO4)
    }
    ck.That(h.SetKind(o, KindPackedAny))
    ck.That(CheckO4(h.Cage(), h.Blocks(), o) == VerifyOk)
    // O4 for an object with no store: a lattice kind or None passes, a Dictionary kind fails.
    bare := NewObject(h, ck, 0)
    ck.That(h.SetKind(bare, KindHoleyAny) && CheckO4(h.Cage(), h.Blocks(), bare) == VerifyOk)
    ck.That(h.SetKind(bare, KindNone) && CheckO4(h.Cage(), h.Blocks(), bare) == VerifyOk)
    ck.That(h.SetKind(bare, KindDictionary) && CheckO4(h.Cage(), h.Blocks(), bare) == VerifyFailO4)

    // AL7: a slot past the length that is not the hole, then a sentinel inside the window.
    last := sv.cap -% 1
    ck.That(sv.len < sv.cap)
    ck.That(h.StoreValue(sv.idx, sv.size, StoreHeaderBytes +% 8 *% u64(last), word.BoxInt32(1)))
    ck.That(CheckAL7(h.Cage(), h.Blocks(), sv.idx) == VerifyFailAL7)
    ck.That(CheckElementsCell(h.Cage(), h.Blocks(), sv.idx) == VerifyFailAL7)
    ck.That(h.StoreValue(sv.idx, sv.size, StoreHeaderBytes +% 8 *% u64(last), word.Hole))
    ck.That(CheckAL7(h.Cage(), h.Blocks(), sv.idx) == VerifyOk)
    ck.That(h.StoreRaw64(sv.idx, sv.size, StoreHeaderBytes, word.Exc))
    ck.That(CheckAL7(h.Cage(), h.Blocks(), sv.idx) == VerifyFailAL7)
    ck.That(h.StoreRaw64(sv.idx, sv.size, StoreHeaderBytes, word.Undefined))

    // AL7 for a holey Int32 store: a presence bit set past the length.
    hi := NewObject(h, ck, 0)
    Put(h, ck, hi, 1, word.BoxInt32(2))
    hv := ReadStore(&*h, hi)
    ck.That(hv.kind == KindHoleyInt32 && CheckElementsCell(h.Cage(), h.Blocks(), hv.idx) == VerifyOk)
    ck.That(h.StoreRaw32(hv.idx, hv.size, StoreHeaderBytes +% 4 *% u64(hv.cap), 0x0000_000A))
    ck.That(CheckAL7(h.Cage(), h.Blocks(), hv.idx) == VerifyFailAL7)
}

test "L1-20 HV1-lite E3 header, O4 and AL7 checks fail on planted violations" (sys: &System) {
    var ck := NoChecks
    WithHeap(sys, TestSecret, PlantedBody, mut ck)
    Assert(ck.failed == 0 && ck.seen > 0)
}

/// E9: `a[1e9] = 1` makes a small Dictionary store, not a huge allocation; it reads and enumerates; truncating the
/// length and filling densely lets the way back return a holey kind with every value.
SparseBody(h: mut ObjectHeap, ck: mut Checks, sys: &System) {
    var arena := Arena.New(sys.heap) else {
        ck.That(false)
        return
    }
    defer arena.Free()
    a := &arena
    arr := NewObject(h, ck, 1)
    Put(h, ck, arr, 1_000_000_000, word.BoxInt32(1))
    Put(h, ck, arr, 70, word.BoxInt32(2))
    Put(h, ck, arr, 3, word.BoxInt32(3))
    sv := ReadStore(&*h, arr)
    ck.That(sv.kind == KindDictionary && sv.size < 4096)
    ck.That(Get(&*h, arr, 1_000_000_000) == word.BoxInt32(1) && Get(&*h, arr, 3) == word.BoxInt32(3))
    ck.That(GetElement(&*h, arr, 4).IsNone() && GetElement(&*h, arr, 999_999_999).IsNone())
    var idx := List[u32].New(a)
    ElementIndexes(&*h, arr, mut idx) else {
        ck.That(false)
    }
    ck.That(idx.Len() == 3 && idx.Items()[0] == 3 && idx.Items()[1] == 70 && idx.Items()[2] == 1_000_000_000)
    ck.That(SetArrayLengthField(h, arr, 1_000_000_001))

    // Truncate to 0, then fill densely: the store stays a Dictionary until the way back converts it.
    ck.That((SetArrayLength(h, arr, 0, Extensible) else { 1 }) == 0)
    ck.That(GetElement(&*h, arr, 1_000_000_000).IsNone())
    var i: u32 = 0
    for i < 100 {
        if i != 50 {
            Put(h, ck, arr, i, word.BoxInt32(Trunc[i32](i)))
        }
        i = i +% 1
    }
    ck.That(ReadStore(&*h, arr).kind == KindDictionary)
    ck.That(TryUndictionary(h, arr) else { false })
    back := ReadStore(&*h, arr)
    ck.That(back.kind == KindHoleyInt32 && back.len == 100 && GetElement(&*h, arr, 50).IsNone())
    ck.That(Get(&*h, arr, 99) == word.BoxInt32(99))
    Verified(&*h, ck, arr)

    // A store far past the capacity and under a quarter dense goes sparse; one past the largest capacity too.
    s2 := NewObject(h, ck, 0)
    Put(h, ck, s2, 0, word.BoxInt32(0))
    Put(h, ck, s2, 5000, word.BoxInt32(1))
    ck.That(ReadStore(&*h, s2).kind == KindDictionary)
    s3 := NewObject(h, ck, 0)
    Put(h, ck, s3, tuning.ElementsMaxStoreCapacity, word.BoxInt32(1))
    ck.That(ReadStore(&*h, s3).kind == KindDictionary)
    // A dense store does not.
    s4 := NewObject(h, ck, 0)
    Put(h, ck, s4, 0, word.BoxInt32(0))
    Put(h, ck, s4, 900, word.BoxInt32(1))
    ck.That(ReadStore(&*h, s4).kind == KindHoleyInt32)
}

test "L1-21 E9 a[1e9] makes a small Dictionary store and the way back returns a holey kind" (sys: &System) {
    var ck := NoChecks
    WithHeap(sys, TestSecret, SparseBody, mut ck)
    Assert(ck.failed == 0 && ck.seen > 0)
}

// ids issued, entries live at once, and the most entry slots the Dictionary store may hold for them.
const ChurnIds: u32 = 20000
const ChurnLive: u32 = 64
const ChurnMaxSlots: u32 = 1024

/// an object keyed by ever-increasing ids, each deleted `ChurnLive` ids later, moves to a Dictionary store
/// once its holey store would grow under a quarter dense, and that store stays small however many ids pass through.
IdChurnBody(h: mut ObjectHeap, ck: mut Checks, sys: &System) {
    _ = sys
    o := NewObject(h, ck, 0)
    var id: u32 = 1
    for id <= ChurnIds {
        Put(h, ck, o, id, word.BoxInt32(Trunc[i32](id)))
        if id > ChurnLive {
            ck.That(DeleteElement(h, o, id -% ChurnLive, Extensible) else { false })
        }
        id = id +% 1
    }
    sv := ReadStore(&*h, o)
    ck.That(sv.kind == KindDictionary && sv.cap <= ChurnMaxSlots)
    // The live entries read back; the deleted ones are gone.
    ck.That(Get(&*h, o, ChurnIds) == word.BoxInt32(Trunc[i32](ChurnIds)))
    ck.That(GetElement(&*h, o, ChurnIds -% ChurnLive).IsNone() && GetElement(&*h, o, 1).IsNone())
    // A dense holey store growing past the gap stays a lattice store.
    d := NewObject(h, ck, 0)
    var i: u32 = 0
    for i < ChurnIds {
        Put(h, ck, d, i +% 1, word.BoxInt32(1))
        i = i +% 1
    }
    ck.That(IsLatticeKind(ReadStore(&*h, d).kind))
    Verified(&*h, ck, o)
    Verified(&*h, ck, d)
}

test "E9 a table of ever-increasing ids with old ones deleted moves to a small Dictionary store" (sys: &System) {
    var ck := NoChecks
    WithHeap(sys, TestSecret, IdChurnBody, mut ck)
    Assert(ck.failed == 0 && ck.seen > 0)
}

// `new Array(2048)`'s length, the items pushed onto it, and the elements it holds when a push lands exactly on E9's
// quarter-density line (2048 + 1 under 4 x (512 + 1), over 4 x (511 + 1)).
const PreallocLen: u32 = 2048
const PushedItems: u32 = 3
const QuarterLive: u32 = 512

/// `push(v)` as `Array.prototype.push`'s fast path does it: the element at the length, then the length.
PushOne(h: mut ObjectHeap, ck: mut Checks, arr: u32, v: word.Value) {
    n := ArrayLength(&*h, arr)
    Put(h, ck, arr, n, v)
    ck.That(SetArrayLengthField(h, arr, n +% 1))
}

/// `new Array(PreallocLen)` with its first `live` elements stored, then one push; returns the store's kind.
QuarterPush(h: mut ObjectHeap, ck: mut Checks, live: u32): u8 {
    arr := NewObject(h, ck, 1)
    ck.That((SetArrayLength(h, arr, PreallocLen, Extensible) else { 0 }) == PreallocLen)
    var i: u32 = 0
    for i < live {
        Put(h, ck, arr, i, word.BoxInt32(Trunc[i32](i)))
        i = i +% 1
    }
    PushOne(h, ck, arr, word.BoxInt32(-1))
    ck.That(ArrayLength(&*h, arr) == PreallocLen +% 1 && Get(&*h, arr, PreallocLen) == word.BoxInt32(-1))
    ck.That(live == 0 || Get(&*h, arr, live -% 1) == word.BoxInt32(Trunc[i32](live -% 1)))
    Verified(&*h, ck, arr)
    return ReadStore(&*h, arr).kind
}

/// E9 with `push` onto `new Array(2048)`: an empty one puts the pushed items past 2048 holes, so they live in a small
/// Dictionary store (the first trigger, as before ); a filled one grows its store fully live past
/// `tuning.ElementsSparseGap` and stays a lattice kind ('s trigger counts live elements, so a dense array
/// never meets it); and the quarter line holds exactly: 512 elements stay a lattice kind, 511 go Dictionary.
PreallocPushBody(h: mut ObjectHeap, ck: mut Checks, sys: &System) {
    _ = sys
    e := NewObject(h, ck, 1)
    ck.That((SetArrayLength(h, e, PreallocLen, Extensible) else { 0 }) == PreallocLen)
    var k: u32 = 0
    for k < PushedItems {
        PushOne(h, ck, e, word.BoxInt32(Trunc[i32](k)))
        k = k +% 1
    }
    es := ReadStore(&*h, e)
    ck.That(es.kind == KindDictionary && es.cap <= ChurnMaxSlots)
    ck.That(ArrayLength(&*h, e) == PreallocLen +% PushedItems)
    ck.That(Get(&*h, e, PreallocLen) == word.BoxInt32(0) && Get(&*h, e, PreallocLen +% PushedItems -% 1) == word.BoxInt32(Trunc[i32](PushedItems -% 1)))
    ck.That(GetElement(&*h, e, 0).IsNone() && GetElement(&*h, e, PreallocLen -% 1).IsNone())
    Verified(&*h, ck, e)

    f := NewObject(h, ck, 1)
    ck.That((SetArrayLength(h, f, PreallocLen, Extensible) else { 0 }) == PreallocLen)
    var i: u32 = 0
    for i < PreallocLen {
        Put(h, ck, f, i, word.BoxInt32(Trunc[i32](i)))
        i = i +% 1
    }
    k = 0
    for k < PushedItems {
        PushOne(h, ck, f, word.BoxInt32(Trunc[i32](PreallocLen +% k)))
        k = k +% 1
    }
    fs := ReadStore(&*h, f)
    ck.That(IsLatticeKind(fs.kind) && fs.len == PreallocLen +% PushedItems)
    ck.That(Get(&*h, f, 0) == word.BoxInt32(0) && Get(&*h, f, PreallocLen +% PushedItems -% 1) == word.BoxInt32(Trunc[i32](PreallocLen +% PushedItems -% 1)))
    Verified(&*h, ck, f)

    ck.That(IsLatticeKind(QuarterPush(h, ck, QuarterLive)))
    ck.That(QuarterPush(h, ck, QuarterLive -% 1) == KindDictionary)
}

test "E9 push onto new Array(2048): empty goes Dictionary, filled stays a lattice kind, the quarter line holds" (sys: &System) {
    var ck := NoChecks
    WithHeap(sys, TestSecret, PreallocPushBody, mut ck)
    Assert(ck.failed == 0 && ck.seen > 0)
}

/// Attributes of a writable, enumerable, non-configurable element.
const AttrWritableEnumerable: u8 = 3

/// E9's attribute trigger and a non-configurable element: OrdinaryDelete refuses it, and ArraySetLength stops one
/// past it (E10).
AttributesBody(h: mut ObjectHeap, ck: mut Checks, sys: &System) {
    _ = sys
    arr := NewObject(h, ck, 1)
    var i: u32 = 0
    for i < 10 {
        Put(h, ck, arr, i, word.BoxInt32(Trunc[i32](i)))
        i = i +% 1
    }
    ck.That(SetArrayLengthField(h, arr, 10))
    DefineElement(h, arr, 7, word.BoxInt32(70), AttrWritableEnumerable) else {
        ck.That(false)
    }
    ck.That(ReadStore(&*h, arr).kind == KindDictionary)
    e := GetOwnElement(&*h, arr, 7, Extensible) else {
        ck.That(false)
        return
    }
    ck.That(e.value == word.BoxInt32(70) && e.attrs == AttrWritableEnumerable)
    ck.That(!(DeleteElement(h, arr, 7, Extensible) else { true }))
    ck.That(DeleteElement(h, arr, 8, Extensible) else { false })
    // ArraySetLength to 2 stops at 8, one past the non-configurable 7; 9 is deleted, 0 to 7 stay.
    ck.That((SetArrayLength(h, arr, 2, Extensible) else { 0 }) == 8)
    ck.That(ArrayLength(&*h, arr) == 8 && GetElement(&*h, arr, 9).IsNone() && Get(&*h, arr, 3) == word.BoxInt32(3))
    // HS2: the index hash is keyed by the cluster's secret.
    other := hash.Secret(k0: 1, k1: 2)
    ck.That(IndexHash(&*h, 12345) == hash.MixU32(12345, TestSecret) && hash.MixU32(12345, other) != IndexHash(&*h, 12345))
}

test "L1-21 E9 element attributes and E10 truncation stopped by a non-configurable element" (sys: &System) {
    var ck := NoChecks
    WithHeap(sys, TestSecret, AttributesBody, mut ck)
    Assert(ck.failed == 0 && ck.seen > 0)
}

/// E10: lengthening leaves holes (holey kind); shortening clears the tail to holes and, under a quarter of the
/// capacity, gives the array a smaller store.
LengthBody(h: mut ObjectHeap, ck: mut Checks, sys: &System) {
    _ = sys
    arr := NewObject(h, ck, 1)
    var i: u32 = 0
    for i < 100 {
        Put(h, ck, arr, i, word.BoxInt32(Trunc[i32](i)))
        i = i +% 1
    }
    ck.That(SetArrayLengthField(h, arr, 100) && ArrayLength(&*h, arr) == 100)
    ck.That((SetArrayLength(h, arr, 200, Extensible) else { 0 }) == 200)
    ck.That(ArrayLength(&*h, arr) == 200 && ReadStore(&*h, arr).kind == KindHoleyInt32)
    before := ReadStore(&*h, arr)
    ck.That((SetArrayLength(h, arr, 60, Extensible) else { 0 }) == 60)
    mid := ReadStore(&*h, arr)
    ck.That(mid.idx == before.idx && mid.len == 60 && GetElement(&*h, arr, 60).IsNone() && Get(&*h, arr, 59) == word.BoxInt32(59))
    Verified(&*h, ck, arr)
    ck.That((SetArrayLength(h, arr, 3, Extensible) else { 0 }) == 3)
    small := ReadStore(&*h, arr)
    ck.That(small.idx != before.idx && small.cap < before.cap / 4 && small.len == 3 && Get(&*h, arr, 2) == word.BoxInt32(2))
    Verified(&*h, ck, arr)
    // A length past 2^31 is an exact Double word.
    ck.That(SetArrayLengthField(h, arr, 0xFFFF_FFFF) && ArrayLength(&*h, arr) == 0xFFFF_FFFF)
}

test "L1-21 E10 array length" (sys: &System) {
    var ck := NoChecks
    WithHeap(sys, TestSecret, LengthBody, mut ck)
    Assert(ck.failed == 0 && ck.seen > 0)
}

/// Elements E11's drain test shifts.
const DrainCount: u32 = 1_000_000

/// E11: draining a 10^6-element array with `shift` is linear: each shift moves only the store's window, `start` up by
/// one and the length down by one, in the same store, so no element is ever copied; the slots before `start` hold
/// holes (AL7). A shift that moved the elements, or reallocated, fails the window check at once.
ShiftBody(h: mut ObjectHeap, ck: mut Checks, sys: &System) {
    _ = sys
    arr := NewObject(h, ck, 1)
    var i: u32 = 0
    for i < DrainCount {
        Put(h, ck, arr, i, word.BoxInt32(Trunc[i32](i)))
        i = i +% 1
    }
    store := ReadStore(&*h, arr).idx
    var moved_window: u32 = 0
    i = 0
    for i < DrainCount {
        r := ShiftElements(h, arr) else {
            ck.That(false)
            return
        }
        got := r else {
            ck.That(false)
            return
        }
        ck.That((got.value else { word.Hole }) == word.BoxInt32(Trunc[i32](i)))
        sv := ReadStore(&*h, arr)
        if sv.idx != store || sv.start != i +% 1 || sv.len != DrainCount -% i -% 1 {
            moved_window = moved_window +% 1
        }
        if i == 1000 {
            Verified(&*h, ck, arr)
        }
        i = i +% 1
    }
    ck.That(moved_window == 0)
    end := ReadStore(&*h, arr)
    ck.That(end.idx == store && end.len == 0 && end.start == DrainCount)
    Verified(&*h, ck, arr)
}

test "L1-21 E11 drains 10^6 elements with shift in linear steps" (sys: &System) {
    var ck := NoChecks
    WithHeap(sys, TestSecret, ShiftBody, mut ck)
    Assert(ck.failed == 0 && ck.seen > 0)
}

/// E11: `unshift` uses the slots before `start` when there are enough, and otherwise reallocates with room at the
/// front, so a run of unshifts stays amortized O(1).
UnshiftBody(h: mut ObjectHeap, ck: mut Checks, sys: &System) {
    _ = sys
    arr := NewObject(h, ck, 1)
    var i: u32 = 0
    for i < 8 {
        Put(h, ck, arr, i, word.BoxInt32(Trunc[i32](i)))
        i = i +% 1
    }
    i = 0
    for i < 3 {
        _ = ShiftElements(h, arr) else { none }
        i = i +% 1
    }
    before := ReadStore(&*h, arr)
    ck.That(before.start == 3 && before.len == 5)
    vals := [word.BoxInt32(100), word.BoxInt32(101)]
    moved := (UnshiftElements(h, arr, vals[0..2]) else { none }) else { 0 }
    after := ReadStore(&*h, arr)
    ck.That(moved == 2 && after.idx == before.idx && after.start == 1 && after.len == 7)
    ck.That(Get(&*h, arr, 0) == word.BoxInt32(100) && Get(&*h, arr, 1) == word.BoxInt32(101) && Get(&*h, arr, 2) == word.BoxInt32(3))
    Verified(&*h, ck, arr)
    // Not enough room: reallocate with a front gap, then the next unshifts are in place.
    var steps: u64 = 0
    i = 0
    for i < 1000 {
        one := [word.BoxInt32(-1)]
        steps = steps +% u64((UnshiftElements(h, arr, one[0..1]) else { none }) else { 0 })
        i = i +% 1
    }
    final := ReadStore(&*h, arr)
    ck.That(final.len == 1007 && Get(&*h, arr, 1006) == word.BoxInt32(7) && Get(&*h, arr, 0) == word.BoxInt32(-1))
    ck.That(steps < 8 *% 1007)
    Verified(&*h, ck, arr)

    // No values on an object without a store (`[].unshift()`): nothing is written, no store is made (G1).
    empty := NewObject(h, ck, 1)
    ck.That(((UnshiftElements(h, empty, vals[0..0]) else { none }) else { 9 }) == 0 && ReadStore(&*h, empty).idx == 0)
    // Values on an object without a store: a store with room at the front, the values in order.
    ck.That(((UnshiftElements(h, empty, vals[0..2]) else { none }) else { 0 }) == 2)
    made := ReadStore(&*h, empty)
    ck.That(made.idx != 0 && made.start > 0 && made.len == 2 && Get(&*h, empty, 0) == word.BoxInt32(100) && Get(&*h, empty, 1) == word.BoxInt32(101))
    Verified(&*h, ck, empty)
}

test "L1-21 E11 unshift uses the front room and stays amortized O(1)" (sys: &System) {
    var ck := NoChecks
    WithHeap(sys, TestSecret, UnshiftBody, mut ck)
    Assert(ck.failed == 0 && ck.seen > 0)
}
