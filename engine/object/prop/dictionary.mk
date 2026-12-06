// Why: objects that exceed shape transition limits must transition to dictionary mode and preserve property creation order during own-key enumeration.
// What: ToDictionaryMode, StressDictionaryAtBirth, and OwnPropertyKeys.
// How: copies fast-mode properties in creation order into a hashed TableView overflow store, clears vacated inline slots to undefined, and assigns a dictionary shape.

import cell
import elements
import oct_heap.cage
import oct_heap.word
import oct_platform.vm
import shape

/// Moves fast object `obj` into dictionary mode: its properties, in creation order, move
/// into a property dictionary in a new overflow store that keeps its identity hash (O5), the vacated inline slots are
/// cleared to `undefined` (AL7), and it takes the dictionary shape (shared, or unique for a prototype). The table is
/// sized for every property and filled before anything else allocates, with one write per slot (TableFill). Allocates,
/// so a safepoint. `keys` gives each descriptor key's word and cached hash.
export ToDictionaryMode[K: KeySource](h: mut elements.ObjectHeap, ss: &shape.ShapeSpace, agent: ?&shape.AgentShapes, keys: &K, obj: u32): vm.Error!void {
    o := ViewObject(&*h, ss, obj)
    if o.IsDictionary() {
        return
    }
    dict_shape := try ss.DictionaryShape(agent, o.shape_id)
    n := u32(o.rec.prop_count)
    old := OverflowOf(&*h, obj)
    hash32 := if old == 0 { u32(0) } else { h.LoadU32(old, cell.OverflowHeaderBytes, cell.OffOverflowHash) }
    t := try elements.NewTableCell(h, cell.InternalShapeOverflowStore, try elements.TableCapFor(n +% (n >> 1) +% 1), hash32, 0)
    // The descriptors as stored: the dictionary keeps each property's own attributes, and the dictionary shape's flags
    // apply the integrity level on every read (S10).
    var i: u32 = 0
    for i < n {
        d := o.rec.descriptors.At(i)
        k := keys.Key(CellsOf(&*h), shape.DescriptorKey(d))
        p := elements.Property(value: LoadSlot(&*h, &o, shape.DescriptorSlot(d)), attrs: shape.DescriptorAttrs(d))
        if !elements.TableFill(h, &t, k.word, k.hash, p) {
            fail vm.RangeError
        }
        i = i +% 1
    }
    if !h.StoreRef32(obj, cage.ObjectHeaderBytes, cage.OffOverflow, t.idx) {
        fail vm.RangeError
    }
    var s: u32 = 0
    for s < u32(o.rec.inline_cap) {
        if !h.StoreValue(obj, o.size, cell.InlineSlotOffset(u32(o.rec.internal_words), s), word.Undefined) {
            fail vm.RangeError
        }
        s = s +% 1
    }
    if !h.SetShapeId(obj, dict_shape) {
        fail vm.RangeError
    }
}

/// S16: under the shape stress mode, every fourth object (counted in the caller's `counter`) goes to dictionary mode
/// as soon as it is made. Returns true when this one did.
export StressDictionaryAtBirth[K: KeySource](
    h: mut elements.ObjectHeap,
    ss: &shape.ShapeSpace,
    agent: ?&shape.AgentShapes,
    keys: &K,
    obj: u32,
    counter: mut u32,
): vm.Error!bool {
    if !shape.ShapeStress(h.Cx().stress) || !shape.StressDictionaryNow(mut *counter) {
        return false
    }
    try ToDictionaryMode[K](h, ss, agent, keys, obj)
    return true
}

/// Appends object `obj`'s own string keys in creation order, then its symbol keys in creation order, to `out`: steps 3
/// and 4 of OrdinaryOwnPropertyKeys (ECMA-262 10.1.11.1, esid sec-ordinaryownpropertykeys); step 2's integer keys are
/// the elements' (`elements.ElementIndexes`). A dictionary object's order is its table's insertion order, never hash
/// order (HS4). Private names are not property keys (PN2) and are skipped.
export OwnPropertyKeys[K: KeySource](h: &elements.ObjectHeap, ss: &shape.ShapeSpace, keys: &K, obj: u32, out: mut List[word.Value]): OutOfMemory!void {
    o := ViewObject(h, ss, obj)
    // 3. For each own property key P of O such that P is a String and P is not an array index, in ascending
    // chronological order of property creation, append P. 4. Then each Symbol, in the same order: a second walk, made
    // only when the first met a symbol.
    if try AppendOwnKeys[K](h, &o, keys, false, out) {
        _ = try AppendOwnKeys[K](h, &o, keys, true, out)
    }
}

/// Appends object `o`'s own string keys (`symbols` false) or symbol keys, in creation order, to `out`, skipping
/// private names (PN2). Returns true when it met a key of the other kind.
AppendOwnKeys[K: KeySource](h: &elements.ObjectHeap, o: &ObjectView, keys: &K, symbols: bool, out: mut List[word.Value]): OutOfMemory!bool {
    var other := false
    if o.IsDictionary() {
        t := elements.ViewTable(h, OverflowOf(h, o.obj))
        used := elements.TableUsed(h, &t)
        var i: u32 = 0
        for i < used {
            if e := elements.TableEntryAt(h, &t, i) {
                if (e.prop.attrs & shape.AttrPrivate) == 0 {
                    if word.IsSymbol(e.key) != symbols {
                        other = true
                    } else {
                        try out.Push(e.key)
                    }
                }
            }
            i = i +% 1
        }
        return other
    }
    var i: u32 = 0
    for i < u32(o.rec.prop_count) {
        d := o.rec.descriptors.At(i)
        if (shape.DescriptorAttrs(d) & shape.AttrPrivate) == 0 {
            k := keys.Word(CellsOf(h), shape.DescriptorKey(d))
            if word.IsSymbol(k) != symbols {
                other = true
            } else {
                try out.Push(k)
            }
        }
        i = i +% 1
    }
    return other
}
