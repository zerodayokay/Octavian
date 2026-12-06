// Why: Fuzzes `OrderedTable` and `SmallVec` against a linear reference model to catch probing, tombstone, compaction, and spill bugs.
// What: `FuzzColl` fuzz target entry point and linear `ModelEntry` reference helpers.
// How: Decodes input bytes into insert, update, delete, lookup, compact, clear, and push/pop operations inside a fixed 32 KiB scratch heap and asserts exact equivalence with the linear model.

import hash
import std.mem

// Reference model entry for fuzzing OrderedTable.
struct ModelEntry {
    key: u32
    val: u64
}

// Finds index of key in linear reference model, or -1 if absent.
ModelFind(m: []ModelEntry, key: u32): int {
    for i in 0..m.Len() {
        if m[i].key == key {
            return i
        }
    }
    return -1
}

/// Fuzz target body for `OrderedTable` and `SmallVec`.
/// Decodes arbitrary byte commands into insert/update, delete, lookup, compact, clear,
/// and SmallVec push/pop sequences, checking exact equivalence with a linear list model.
export FuzzColl(data: []u8) {
    var scratch: [32768]u8 = [0; 32768]
    fh := mem.FixedHeap.New(mut scratch[0..32768])
    var a := Arena.NewIn(fh.Alloc()) else { return }
    defer a.Free()

    secret := hash.Secret.New(0x0123_4567_89AB_CDEF, 0xFEDC_BA98_7654_3210)
    var tbl := OrderedTable[u32, u64, ArenaTableStore[u32, u64]].New(ArenaTableStore[u32, u64].New(&a))
    var model := List[ModelEntry].New(&a)
    var vec := SmallVec[u32, 4].New(&a)
    var vec_model := List[u32].New(&a)

    var i := 0
    for i < data.Len() {
        op := data[i] % 6
        i += 1
        key_b := if i < data.Len() { data[i] } else { 0 }
        if i < data.Len() {
            i += 1
        }
        val_b := if i < data.Len() { data[i] } else { 0 }
        if i < data.Len() {
            i += 1
        }
        // Keep key domain small (0..31) in fuzzing so updates, deletes, and compactions trigger densely.
        k := u32(key_b & 31)
        v := u64(val_b) | (Trunc[u64](i) << 8)
        kh := hash.MixU32(k, secret)

        if op == 0 || op == 1 {
            // Insert / update
            inserted := tbl.Set(TableEntry[u32, u64](key: k, val: v), kh) else { return }
            midx := ModelFind(model.Items(), k)
            if midx >= 0 {
                // INVARIANT coll-fuzz: updating an existing key returns false
                Assert(!inserted)
                model.ItemsMut()[midx].val = v
            } else {
                // INVARIANT coll-fuzz: inserting a new key returns true
                Assert(inserted)
                model.Push(ModelEntry(key: k, val: v)) else { return }
            }
            vec.Push(k) else { return }
            vec_model.Push(k) else { return }
        } else if op == 2 {
            // Delete
            got := tbl.Delete(&k, kh)
            midx := ModelFind(model.Items(), k)
            if midx >= 0 {
                if gv := got {
                    // INVARIANT coll-fuzz: deleting a present key returns its stored value
                    Assert(gv == model.Items()[midx].val)
                } else {
                    // INVARIANT coll-fuzz: deleting a present key never returns none
                    Assert(false)
                }
                _ = model.Remove(midx)
            } else {
                // INVARIANT coll-fuzz: deleting an absent key returns none
                Assert(got.IsNone())
            }
            popped := vec.Pop()
            mpop := vec_model.Pop()
            // INVARIANT coll-fuzz: SmallVec Pop presence matches linear list model
            Assert(popped.IsSome() == mpop.IsSome())
            if pv := popped {
                if mv := mpop {
                    // INVARIANT coll-fuzz: SmallVec Pop value matches linear list model
                    Assert(pv == mv)
                }
            }
        } else if op == 3 {
            // Lookup
            got := tbl.Get(&k, kh)
            midx := ModelFind(model.Items(), k)
            if midx >= 0 {
                if gv := got {
                    // INVARIANT coll-fuzz: Get returns exact value for live key
                    Assert(gv == model.Items()[midx].val)
                } else {
                    // INVARIANT coll-fuzz: Get never returns none for live key
                    Assert(false)
                }
            } else {
                // INVARIANT coll-fuzz: Get returns none for absent key
                Assert(got.IsNone())
            }
        } else if op == 4 {
            // Explicit compact
            tbl.Compact()
        } else {
            // Clear
            tbl.Clear()
            model.Clear()
            vec.Clear()
            vec_model.Clear()
        }

        // Verify live count, tombstone bound (<= 50% of used), and exact insertion order after every step.
        // INVARIANT coll-fuzz: OrderedTable live count matches reference model length
        Assert(tbl.Len() == model.Len())
        if tbl.Used() > 0 {
            tombstones := tbl.Used() - tbl.Len()
            // INVARIANT coll-fuzz: tombstones never exceed 50% of used slots after any operation
            Assert(tombstones * 2 <= tbl.Used())
        }
        var order_idx := 0
        for slot in 0..tbl.Used() {
            if ent := tbl.EntryAt(slot) {
                // INVARIANT coll-fuzz: live entry count during iteration cannot exceed model length
                Assert(order_idx < model.Len())
                m := model.Items()[order_idx]
                // INVARIANT coll-fuzz: iteration order and values match insertion-order model
                Assert(ent.key == m.key && ent.val == m.val)
                order_idx += 1
            }
        }
        // INVARIANT coll-fuzz: iteration visits every live entry in model
        Assert(order_idx == model.Len())
        // INVARIANT coll-fuzz: SmallVec length matches linear list model
        Assert(vec.Len() == vec_model.Len())
    }
}
