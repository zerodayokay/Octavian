// Why: sparse arrays and elements with non-default property attributes need a hash-backed store that can still shrink back to dense storage.
// What: IndexHash, ToDictionary, ShouldTryUndictionary, and TryUndictionary.
// How: wraps TableView (table.mk) keyed by index with the exclusive upper bound stored in the auxiliary field, and converts back to a holey lattice store when density recovers.

import oct_base.hash
import oct_heap.cage
import oct_heap.word
import oct_platform.vm
import shape
import tuning

// The Dictionary store: a table cell (`table.mk`) of layout `LayoutDictionaryStore` keyed by
// element index, hashed by HS2's keyed integer mix; its auxiliary field is the bound, one past the largest index an
// entry may hold, for `length` checks.

/// HS2's hash of element index `index` under the cluster secret.
export IndexHash(h: &ObjectHeap, index: u32): u32 {
    return hash.MixU32(index, h.Secret())
}

/// A Dictionary store's view: its entry capacity and size (its counts are the table's, TableLive).
DictStoreView(t: &TableView): StoreView {
    return StoreView(idx: t.idx, kind: KindDictionary, len: 0, cap: t.cap, start: 0, size: t.size)
}

/// The table of Dictionary store `sv`.
TableOf(sv: &StoreView): TableView {
    return TableView(idx: sv.idx, cap: sv.cap, size: sv.size)
}

/// Returns element `index` of Dictionary store `sv`, or none. No allocation; one probe sequence.
DictFind(h: &ObjectHeap, sv: &StoreView, index: u32): ?Property {
    t := TableOf(sv)
    return TableFind(h, &t, u64(index), IndexHash(h, index))
}

/// Stores element `index` of object `obj`'s Dictionary store `sv` (E9), in one probe sequence: a new element gets
/// `attrs`, an existing one keeps its own when `keep_attrs`. Raises the bound past `index`.
DictPut(h: mut ObjectHeap, obj: u32, sv: &StoreView, index: u32, value: word.Value, attrs: u8, keep_attrs: bool): vm.Error!void {
    r := TableRef(obj: obj, owner_off: cage.OffElements, idx: sv.idx)
    res := try TablePut(h, &r, u64(index), IndexHash(&*h, index), value, attrs, keep_attrs)
    // The put may have grown the store: the bound is raised on the table it ends on.
    if res.added && index >= TableAux(&*h, &res.table) && !TableSetAux(&*h, &res.table, index +% 1) {
        fail vm.RangeError
    }
}

/// Removes element `index` from object `obj`'s Dictionary store unless it is non-configurable, its attributes read
/// under the object's shape flags `flags` (S10): the storage half of OrdinaryDelete (ECMA-262 10.1.10.1, esid
/// sec-ordinarydelete, steps 2 to 4, in one probe sequence).
DictDelete(h: mut ObjectHeap, obj: u32, sv: &StoreView, index: u32, flags: u16): vm.Error!bool {
    r := TableRef(obj: obj, owner_off: cage.OffElements, idx: sv.idx)
    return (try TableRemove(h, &r, u64(index), IndexHash(&*h, index), flags)) != RemoveResult.Refused
}

/// Appends every live index of Dictionary store `sv`, in insertion order, to `out`.
DictIndexes(h: &ObjectHeap, sv: &StoreView, out: mut List[u32]): OutOfMemory!void {
    t := TableOf(sv)
    used := TableUsed(h, &t)
    var i: u32 = 0
    for i < used {
        if e := TableEntryAt(h, &t, i) {
            try out.Push(Trunc[u32](e.key))
        }
        i = i +% 1
    }
}

/// Allocates and installs on object `obj` an empty Dictionary store for at least `n` elements with bound `bound`. The
/// caller fills it with TableFill before the next safepoint.
NewDictStore(h: mut ObjectHeap, obj: u32, n: u32, bound: u32): vm.Error!TableView {
    t := try NewTableCell(h, LayoutDictionaryStore, try TableCapFor(n +% (n >> 1)), bound, 0)
    if !h.StoreRef32(obj, cage.ObjectHeaderBytes, cage.OffElements, t.idx) || !h.SetKind(obj, KindDictionary) {
        fail vm.RangeError
    }
    return t
}

/// Adds element `index` with `p` to fresh Dictionary store `t` (NewDictStore's, sized for every element).
DictFill(h: mut ObjectHeap, t: &TableView, index: u32, p: Property): vm.Error!void {
    if !TableFill(h, t, u64(index), IndexHash(&*h, index), p) {
        fail vm.RangeError
    }
}

/// Converts object `obj`'s lattice store `sv` into a Dictionary store holding its elements with default attributes
/// (E9; E5: any lattice kind widens to Dictionary), sized for the elements present, not the length: a mostly-holes
/// store becomes a small table. Allocates, so a safepoint (E7). Returns the new store's view.
export ToDictionary(h: mut ObjectHeap, obj: u32, sv: &StoreView): vm.Error!StoreView {
    if sv.kind == KindDictionary {
        return *sv
    }
    var live: u32 = 0
    var j: u32 = 0
    for j < sv.len {
        if v := ReadSlot(&*h, sv, SlotOf(sv, j)) {
            _ = v
            live = live +% 1
        }
        j = j +% 1
    }
    t := try NewDictStore(h, obj, live, sv.len)
    var i: u32 = 0
    for i < sv.len {
        if v := ReadSlot(&*h, sv, SlotOf(sv, i)) {
            try DictFill(h, &t, i, Property(value: v, attrs: shape.AttrDefaultData))
        }
        i = i +% 1
    }
    return DictStoreView(&t)
}

/// O(1) density precheck for `TryUndictionary`: true iff `obj` has a Dictionary elements store
/// whose live count meets the `1 / tuning.ElementsUndictionaryDensityDen` density threshold within max store capacity.
export ShouldTryUndictionary(h: &ObjectHeap, obj: u32): bool {
    sv := ReadStore(h, obj)
    if sv.kind != KindDictionary {
        return false
    }
    t := TableOf(&sv)
    bound := TableAux(h, &t)
    if bound == 0 || bound > tuning.ElementsMaxStoreCapacity {
        return false
    }
    return u64(TableLive(h, &t)) *% tuning.ElementsUndictionaryDensityDen >= u64(bound)
}

/// E9's way back: converts object `obj`'s Dictionary store to the least holey lattice kind holding its values, when
/// every attribute is the default and the elements are at least `1 / tuning.ElementsUndictionaryDensityDen` dense; the
/// collector calls it under E6's conditions. Returns true when it converted.
export TryUndictionary(h: mut ObjectHeap, obj: u32): vm.Error!bool {
    sv := ReadStore(&*h, obj)
    if sv.kind != KindDictionary {
        return false
    }
    t := TableOf(&sv)
    bound := TableAux(&*h, &t)
    if bound > tuning.ElementsMaxStoreCapacity || u64(TableLive(&*h, &t)) *% tuning.ElementsUndictionaryDensityDen < u64(bound) {
        return false
    }
    used := TableUsed(&*h, &t)
    var c := CellInt32
    var i: u32 = 0
    for i < used {
        if e := TableEntryAt(&*h, &t, i) {
            if e.prop.attrs != shape.AttrDefaultData {
                return false
            }
            c = JoinCell(c, CellFor(e.prop.value))
        }
        i = i +% 1
    }
    // Every slot a hole first (an empty window), then each entry written once at its index.
    var dst := try NewLatticeStore(h, KindOf(c, true), bound, 0, 0)
    i = 0
    for i < used {
        if e := TableEntryAt(&*h, &t, i) {
            if !WriteSlot(h, &dst, Trunc[u32](e.key), e.prop.value, true) {
                fail vm.RangeError
            }
        }
        i = i +% 1
    }
    if !SetStoreLength(&*h, mut dst, bound) || !InstallStore(h, obj, &dst) {
        fail vm.RangeError
    }
    return true
}

/// Truncates Dictionary store `sv` to indexes below `new_len` (E10): an element at or above it that is
/// non-configurable under the object's shape flags `flags` (S10) stops the deletion one past itself, and every other
/// element at or above the result is deleted. Survivors move into a store sized for them (E10: a shorter length gets a
/// smaller store); when nothing is deleted only the bound changes. Returns the resulting length (ECMA-262 10.4.2.4
/// ArraySetLength, esid sec-arraysetlength, step 18).
DictTruncate(h: mut ObjectHeap, obj: u32, sv: &StoreView, old_len: u32, new_len: u32, flags: u16): vm.Error!u32 {
    t := TableOf(sv)
    used := TableUsed(&*h, &t)
    var keep := new_len
    var i: u32 = 0
    for i < used {
        if e := TableEntryAt(&*h, &t, i) {
            index := Trunc[u32](e.key)
            // 18. For each own property key P of A such that P is an array index and ! ToUint32(P) >= newLen, in
            // descending numeric index order: 18.a. Let deleteSucceeded be ! A.[[Delete]](P). 18.b. If
            // deleteSucceeded is false, set newLenDesc.[[Value]] to ! ToUint32(P) + 1 and stop: the highest
            // non-configurable index decides.
            if index >= keep && index < old_len && (shape.EffectiveAttrs(flags, e.prop.attrs) & shape.AttrConfigurable) == 0 {
                keep = index +% 1
            }
        }
        i = i +% 1
    }
    var survivors: u32 = 0
    i = 0
    for i < used {
        if e := TableEntryAt(&*h, &t, i) {
            if Trunc[u32](e.key) < keep {
                survivors = survivors +% 1
            }
        }
        i = i +% 1
    }
    if survivors == TableLive(&*h, &t) {
        if !TableSetAux(&*h, &t, keep) {
            fail vm.RangeError
        }
        return keep
    }
    dst := try NewDictStore(h, obj, survivors, keep)
    i = 0
    for i < used {
        if e := TableEntryAt(&*h, &t, i) {
            if Trunc[u32](e.key) < keep {
                try DictFill(h, &dst, Trunc[u32](e.key), e.prop)
            }
        }
        i = i +% 1
    }
    return keep
}
