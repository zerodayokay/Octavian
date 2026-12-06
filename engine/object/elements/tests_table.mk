// Why: the heap-cell ordered hash table must preserve insertion order through arbitrary inserts, deletes, compactions, and resizes.
// What: tests comparing TablePut/TableUpdate/TableRemove against a reference List[u64] model over randomized sequences.
// How: runs deterministic PRNG operation streams across element and property keys and verifies identity-hash preservation on growth.

import cell
import oct_base.hash
import oct_heap.cage
import oct_heap.word
import shape

/// One step of the model run: a small deterministic generator, so a failure replays.
NextRand(state: mut u64): u32 {
    *state = *state *% 6364136223846793005 +% 1442695040888963407
    return Trunc[u32](*state >> 33)
}

/// Removes `key` from the model list if present; returns whether it was.
ModelRemove(model: mut List[u64], key: u64): bool {
    items := model.Items()
    for i in 0..items.Len() {
        if items[i] == key {
            _ = model.Remove(i)
            return true
        }
    }
    return false
}

/// Asserts that table `r`'s live keys, in its insertion order, are the model's.
SameOrder(h: &ObjectHeap, ck: mut Checks, r: &TableRef, model: &List[u64]) {
    t := ViewTable(h, h.LoadU32(r.obj, cage.ObjectHeaderBytes, r.owner_off))
    ck.That(TableLive(h, &t) == Trunc[u32](model.Len()))
    var at := 0
    var i: u32 = 0
    for i < TableUsed(h, &t) {
        if e := TableEntryAt(h, &t, i) {
            ck.That(e.key == model.Items()[at])
            at += 1
        }
        i = i +% 1
    }
    ck.That(at == model.Len())
}

/// Drives `steps` random puts and removes of keys `key_of(0..range)` through table `r`, checking after each step that
/// the table's insertion order is a list model's through tombstones, in-place compaction and growth (HS4, coll's
/// property), and that every present key reads back its last value.
RunModel(h: mut ObjectHeap, ck: mut Checks, sys: &System, r0: TableRef, range: u32, steps: u32, key_of: fn(u32): u64) {
    var arena := Arena.New(sys.heap) else {
        ck.That(false)
        return
    }
    defer arena.Free()
    var model := List[u64].New(&arena)
    var seed: u64 = 0x5EED
    var grew := false
    first := r0.idx
    var s: u32 = 0
    for s < steps {
        k := NextRand(mut seed) % range
        key := key_of(k)
        key_hash := hash.MixU32(k, TestSecret)
        r := TableRef(obj: r0.obj, owner_off: r0.owner_off, idx: h.LoadU32(r0.obj, cage.ObjectHeaderBytes, r0.owner_off))
        if (NextRand(mut seed) & 3) != 0 {
            res := TablePut(h, &r, key, key_hash, word.BoxInt32(Trunc[i32](s)), 7, true) else {
                ck.That(false)
                return
            }
            if res.added {
                model.Push(key) else {
                    ck.That(false)
                }
            }
            t := ViewTable(&*h, h.LoadU32(r0.obj, cage.ObjectHeaderBytes, r0.owner_off))
            got := TableFind(&*h, &t, key, key_hash) else {
                ck.That(false)
                return
            }
            ck.That(got.value == word.BoxInt32(Trunc[i32](s)) && got.attrs == 7)
        } else {
            res := TableRemove(h, &r, key, key_hash, Extensible) else {
                ck.That(false)
                return
            }
            ck.That((res == RemoveResult.Removed) == ModelRemove(mut model, key))
        }
        grew = grew || h.LoadU32(r0.obj, cage.ObjectHeaderBytes, r0.owner_off) != first
        SameOrder(&*h, ck, &r0, &model)
        s = s +% 1
    }
    ck.That(grew)
}

ElementKey(k: u32): u64 {
    return u64(k)
}

PropertyKey(k: u32): u64 {
    return word.EncodeStringUnchecked(0x4_0000 +% k)
}

TableModelBody(h: mut ObjectHeap, ck: mut Checks, sys: &System) {
    // E9's table, owned through the elements half of word 1.
    eo := NewObject(h, ck, 0)
    es := NewTableCell(h, LayoutDictionaryStore, 4, 0, 0) else {
        ck.That(false)
        return
    }
    ck.That(h.StoreRef32(eo, cage.ObjectHeaderBytes, cage.OffElements, es.idx) && h.SetKind(eo, KindDictionary))
    RunModel(h, ck, sys, TableRef(obj: eo, owner_off: cage.OffElements, idx: es.idx), 48, 3000, ElementKey)
    // S18's table, an overflow store owned through the overflow half of word 1.
    po := NewObject(h, ck, 0)
    ps := NewTableCell(h, cell.InternalShapeOverflowStore, 4, 0x1234, 0) else {
        ck.That(false)
        return
    }
    ck.That(h.StoreRef32(po, cage.ObjectHeaderBytes, cage.OffOverflow, ps.idx))
    RunModel(h, ck, sys, TableRef(obj: po, owner_off: cage.OffOverflow, idx: ps.idx), 48, 3000, PropertyKey)
    // Growth carried the overflow store's identity hash (O5).
    t := ViewTable(&*h, h.LoadU32(po, cage.ObjectHeaderBytes, cage.OffOverflow))
    ck.That(TableAux(&*h, &t) == 0x1234 && TableVersion(&*h, &t) > 0)
    // A non-configurable entry is refused, and stays.
    pr := TableRef(obj: po, owner_off: cage.OffOverflow, idx: t.idx)
    key := PropertyKey(999)
    _ = TablePut(h, &pr, key, 5, word.True, 3, false) else {
        ck.That(false)
        return
    }
    pr2 := TableRef(obj: po, owner_off: cage.OffOverflow, idx: h.LoadU32(po, cage.ObjectHeaderBytes, cage.OffOverflow))
    ck.That((TableRemove(h, &pr2, key, 5, Extensible) else { RemoveResult.Absent }) == RemoveResult.Refused)
    t2 := ViewTable(&*h, pr2.idx)
    ck.That(TableFind(&*h, &t2, key, 5).IsSome())
}

test "L1-16 L1-21 the table keeps insertion order through deletes, compaction and growth against a list model" (sys: &System) {
    var ck := NoChecks
    WithHeap(sys, TestSecret, TableModelBody, mut ck)
    Assert(ck.failed == 0 && ck.seen > 0)
}

/// Key `k`'s hash as the model run hashes it.
KeyHashOf(k: u32): u32 {
    return hash.MixU32(k, TestSecret)
}

/// TableFill fills a fresh table in insertion order with no version change and refuses a full one; TableUpdate writes
/// only a present key and changes the version only with the attributes (S7); TableRemove refuses a configurable entry
/// of a sealed owner (S10).
TableOpsBody(h: mut ObjectHeap, ck: mut Checks, sys: &System) {
    _ = sys
    po := NewObject(h, ck, 0)
    t := NewTableCell(h, cell.InternalShapeOverflowStore, 4, 0, 0) else {
        ck.That(false)
        return
    }
    ck.That(h.StoreRef32(po, cage.ObjectHeaderBytes, cage.OffOverflow, t.idx))
    var k: u32 = 0
    for k < 4 {
        ck.That(TableFill(h, &t, PropertyKey(k), KeyHashOf(k), Property(value: word.BoxInt32(Trunc[i32](k)), attrs: 7)))
        k = k +% 1
    }
    ck.That(!TableFill(h, &t, PropertyKey(4), KeyHashOf(4), Property(value: word.True, attrs: 7)))
    ck.That(TableLive(&*h, &t) == 4 && TableVersion(&*h, &t) == 0 && (TableEntryAt(&*h, &t, 2) else { TableEntry(key: 0, prop: Property(value: 0, attrs: 0)) }).key == PropertyKey(2))
    ck.That((TableFind(&*h, &t, PropertyKey(3), KeyHashOf(3)) else { Property(value: 0, attrs: 0) }).value == word.BoxInt32(3))
    r := TableRef(obj: po, owner_off: cage.OffOverflow, idx: t.idx)
    ck.That(TableUpdate(h, &r, PropertyKey(1), KeyHashOf(1), word.BoxInt32(20), none) else { false })
    ck.That(TableVersion(&*h, &t) == 0)
    ck.That(TableUpdate(h, &r, PropertyKey(1), KeyHashOf(1), word.BoxInt32(21), some(3)) else { false })
    got := TableFind(&*h, &t, PropertyKey(1), KeyHashOf(1)) else {
        ck.That(false)
        return
    }
    ck.That(got.value == word.BoxInt32(21) && got.attrs == 3 && TableVersion(&*h, &t) == 1)
    ck.That(!(TableUpdate(h, &r, PropertyKey(9), KeyHashOf(9), word.True, none) else { true }) && TableLive(&*h, &t) == 4)
    ck.That((TableRemove(h, &r, PropertyKey(2), KeyHashOf(2), shape.ShapeFlagSealed) else { RemoveResult.Absent }) == RemoveResult.Refused)
    ck.That((TableRemove(h, &r, PropertyKey(2), KeyHashOf(2), Extensible) else { RemoveResult.Absent }) == RemoveResult.Removed)
    ck.That((TableRemove(h, &r, PropertyKey(2), KeyHashOf(2), Extensible) else { RemoveResult.Removed }) == RemoveResult.Absent)
    ck.That(TableFind(&*h, &t, PropertyKey(2), KeyHashOf(2)).IsNone() && TableVersion(&*h, &t) == 2)
}

test "L1-16 L1-21 the table's fill, update and remove" (sys: &System) {
    var ck := NoChecks
    WithHeap(sys, TestSecret, TableOpsBody, mut ck)
    Assert(ck.failed == 0 && ck.seen > 0)
}
