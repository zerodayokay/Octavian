// Why: own named-property lookup, mutation, overflow growth, and own-key hash-table construction sit between shapes and exotic wrappers.
// What: PropKey, KeySource, CellsOf, ObjectView, ViewObject, OverflowOf, OverflowSize, LoadSlot, StoreSlot, OverflowGrowth, AllocOverflow, InstallOverflow, GetOwnProperty, IsExoticGet, SetOwnValue, DictionaryVersion, and Layer.
// How: provides KeySource-generic lookups over both fast shapes (lazily building own-key tables with cached hashes) and dictionary overflow tables.

import cell
import elements
import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_platform.vm
import shape
import string
import symbol
import tuning

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + shape.Layer() + string.Layer() + symbol.Layer() + elements.Layer()
}

/// A property key: a String- or Symbol-tagged reference to an atom or a symbol, and its cached hash.
export struct PropKey {
    /// The key's value word; its cage index is what a shape descriptor holds (S13).
    export word: word.Value
    /// The key's hash under the cluster secret (HS1).
    export hash: u32
    /// True for a private cell (a private symbol or a private name): an edge adding it from a cluster shape goes in
    /// the agent's overlay and makes an agent-local shape (S11, S12).
    export private_cell: bool
}

/// Returns the key's cage index, as a shape descriptor names it (S13).
export PropKey.Index(&self): u32 {
    return word.RefIndex(self.word)
}

/// Gives the value word and cached hash of a descriptor's key (a cage index): moving a fast object's properties into
/// its property dictionary, listing its keys and building a shape's own-key table (S14) need them. `CellKeys` reads
/// real atoms and symbols (`key.mk`) through `cl`, the caller's read view of the cells; unit tests
/// stand in index-numbered keys for them. The view is an argument, not a field, so a key source holds no loan on the
/// block table and can sit beside the `mut` object heap that every mutating path takes.
export interface KeySource {
    /// Returns key `key`'s word and hash.
    Key(&self, cl: string.Cells, key: u32): PropKey
    /// Returns key `key`'s word alone, for listing keys, which needs no hash (one cell read for `CellKeys`, not three).
    Word(&self, cl: string.Cells, key: u32): word.Value
}

/// The read view of the cells of object heap `h`, for a key source (KeySource).
export CellsOf(h: &elements.ObjectHeap): string.Cells from h {
    return string.Cells(c: h.Cage(), bt: h.Blocks())
}

/// An object as the property layer reads it: its index, its shape id and record, and its cell's byte size (O1).
struct ObjectView {
    obj: u32
    shape_id: u32
    rec: trusted.ShapeRecord
    size: u64
}

/// Reads object `obj`'s shape once (S1: immutable; O1: the cell's size from it).
ViewObject(h: &elements.ObjectHeap, ss: &shape.ShapeSpace, obj: u32): ObjectView {
    id := h.ShapeId(obj)
    rec := ss.GetShape(id)
    return ObjectView(obj: obj, shape_id: id, rec: rec, size: cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap)))
}

/// Returns true when the object is in dictionary mode (S18).
ObjectView.IsDictionary(&self): bool {
    return (self.rec.flags & shape.ShapeFlagDictionary) != 0
}

/// Returns the object's overflow store, 0 for none (O7).
OverflowOf(h: &elements.ObjectHeap, obj: u32): u32 {
    return h.LoadU32(obj, cage.ObjectHeaderBytes, cage.OffOverflow)
}

/// Returns overflow store `ov`'s byte size, from its capacity (O1, O7).
OverflowSize(h: &elements.ObjectHeap, ov: u32): u64 {
    return cell.OverflowCellSize(h.LoadU32(ov, cell.OverflowHeaderBytes, cell.OffOverflowCap))
}

/// Reads property slot `slot` of a fast object (O7: inline below the inline capacity, else in the overflow store).
LoadSlot(h: &elements.ObjectHeap, o: &ObjectView, slot: u32): word.Value {
    loc := shape.ResolveSlot(&o.rec, slot)
    if loc.is_inline {
        return h.LoadValue(o.obj, o.size, loc.inline_byte_offset)
    }
    ov := OverflowOf(h, o.obj)
    return h.LoadValue(ov, OverflowSize(h, ov), cell.OverflowSlotOffset(loc.overflow_slot_index))
}

/// Writes property slot `slot` of a fast object through the barrier (BR1); its overflow store, if the slot is there,
/// already holds it.
StoreSlot(h: mut elements.ObjectHeap, o: &ObjectView, slot: u32, v: word.Value): bool {
    loc := shape.ResolveSlot(&o.rec, slot)
    if loc.is_inline {
        return h.StoreValue(o.obj, o.size, loc.inline_byte_offset, v)
    }
    ov := OverflowOf(&*h, o.obj)
    return h.StoreValue(ov, OverflowSize(&*h, ov), cell.OverflowSlotOffset(loc.overflow_slot_index), v)
}

/// The capacity object `obj`'s overflow store must grow to so it holds `need` slots, or none when it holds them:
/// Pre-allocation query for `AddProperty`. Reads only.
export OverflowGrowth(h: &elements.ObjectHeap, obj: u32, need: u32): ?u32 {
    old := OverflowOf(h, obj)
    old_cap := if old == 0 { u32(0) } else { h.LoadU32(old, cell.OverflowHeaderBytes, cell.OffOverflowCap) }
    if old_cap >= need {
        return none
    }
    return some(cell.NextOverflowCapacity(old_cap, need))
}

/// Allocates an overflow store of `cap` slots, each undefined: the allocation step of a property add whose store must
/// grow, made with no raw word live; `InstallOverflow` then fills and links it.
export AllocOverflow(h: mut elements.ObjectHeap, cap: u32): vm.Error!u32 {
    size := cell.OverflowCellSize(cap)
    ov := try h.Alloc(size, cell.InternalShapeOverflowStore, 0)
    if !h.StoreRaw32(ov, size, cell.OffOverflowHash, 0) || !h.StoreRaw32(ov, size, cell.OffOverflowCap, cap) {
        fail vm.RangeError
    }
    for i in 0..cap {
        if !h.InitValue(ov, size, cell.OverflowSlotOffset(i), word.Undefined) {
            fail vm.RangeError
        }
    }
    return ov
}

/// Copies object `obj`'s overflow slots and hash into `ov` (AllocOverflow's, of `cap` slots) and links it as `obj`'s
/// store: the install step, with no allocation, over `obj` read again from its rooted place. Nothing allocates between
/// AllocOverflow and this, so the copies are initializing stores (BR4).
export InstallOverflow(h: mut elements.ObjectHeap, obj: u32, ov: u32, cap: u32): vm.Error!void {
    old := OverflowOf(&*h, obj)
    old_cap := if old == 0 { u32(0) } else { h.LoadU32(old, cell.OverflowHeaderBytes, cell.OffOverflowCap) }
    if old_cap > cap {
        fail vm.RangeError
    }
    size := cell.OverflowCellSize(cap)
    hash32 := if old == 0 { u32(0) } else { h.LoadU32(old, cell.OverflowHeaderBytes, cell.OffOverflowHash) }
    if !h.StoreRaw32(ov, size, cell.OffOverflowHash, hash32) {
        fail vm.RangeError
    }
    old_size := cell.OverflowCellSize(old_cap)
    for i in 0..old_cap {
        if !h.InitValue(ov, size, cell.OverflowSlotOffset(i), h.LoadValue(old, old_size, cell.OverflowSlotOffset(i))) {
            fail vm.RangeError
        }
    }
    if !h.StoreRef32(obj, cage.ObjectHeaderBytes, cage.OffOverflow, ov) {
        fail vm.RangeError
    }
}

/// The table an object in dictionary mode names: its overflow store (S18).
DictTable(obj: u32, ov: u32): elements.TableRef {
    return elements.TableRef(obj: obj, owner_off: cage.OffOverflow, idx: ov)
}

/// Returns object `obj`'s own property `key` with its attributes as the object's integrity level gives them (S10),
/// or none: the storage half of OrdinaryGetOwnProperty (ECMA-262 10.1.5.1, esid sec-ordinarygetownproperty). A fast
/// object's lookup is its shape's (S14); a dictionary object's is one probe of its property dictionary with the key's
/// cached hash (S7, S18). No allocation, but a fast shape's first lookup above S14's scan limit builds its own-key
/// table from `keys`.
export GetOwnProperty[K: KeySource](h: &elements.ObjectHeap, ss: &shape.ShapeSpace, keys: &K, obj: u32, key: PropKey): ?elements.Property {
    o := ViewObject(h, ss, obj)
    if o.IsDictionary() {
        t := elements.ViewTable(h, OverflowOf(h, obj))
        p := elements.TableFind(h, &t, key.word, key.hash) else {
            return none
        }
        return some(elements.Property(value: p.value, attrs: shape.EffectiveAttrs(o.rec.flags, p.attrs)))
    }
    d := o.Lookup[K](ss, CellsOf(h), keys, key) else {
        return none
    }
    return some(elements.Property(value: LoadSlot(h, &o, d.slot), attrs: d.attrs))
}

/// Looks up `key` in a fast object's shape from the record its view already holds: one record read per operation (S14).
ObjectView.Lookup[K: KeySource](&self, ss: &shape.ShapeSpace, cl: string.Cells, keys: &K, key: PropKey): ?shape.PropertyDescriptor {
    return LookupKey[K](ss, cl, keys, self.shape_id, &self.rec, key)
}

/// Looks up `key` in shape `shape_id`, whose record `rec` the caller has read (S14): a shape above the scan limit gets
/// its own-key table after this lookup, which scanned, when the lookup says it has none yet (one read of the table
/// word per lookup, review R7).
LookupKey[K: KeySource](ss: &shape.ShapeSpace, cl: string.Cells, keys: &K, shape_id: u32, rec: &trusted.ShapeRecord, key: PropKey): ?shape.PropertyDescriptor {
    r := ss.LookupOwn(shape_id, rec, key.Index(), key.hash)
    if r.no_table {
        BuildOwnKeyTable[K](ss, cl, keys, shape_id, rec)
    }
    return r.found
}

/// S14: a shape above the scan limit with no own-key table gets one on its first lookup, built here because only this
/// layer reads the keys' cached hashes (`shape.LookupProperty`'s hand-off). O(n) once per shape; a lookup
/// of a shape that has its table pays one word load (the table word sits beside the record). A failed build
/// (out of trusted memory) or a lost race leaves the lookups to scan or to the winner's table, which find the same
/// descriptor.
/// OCT: a shape past S18's chain limit (`tuning.DictMaxChainProperties`) is never built through this layer, which
/// sends such an object to dictionary mode; one built elsewhere scans.
BuildOwnKeyTable[K: KeySource](ss: &shape.ShapeSpace, cl: string.Cells, keys: &K, shape_id: u32, rec: &trusted.ShapeRecord) {
    n := u32(rec.prop_count)
    if n > u32(tuning.DictMaxChainProperties) {
        return
    }
    var hashes: [OwnKeyBuildMax]u32 = [0; OwnKeyBuildMax]
    var i: u32 = 0
    for i < n {
        hashes[i] = keys.Key(cl, shape.DescriptorKey(rec.descriptors.At(i))).hash
        i = i +% 1
    }
    _ = ss.BuildOwnKeyTable(shape_id, hashes[0..Cast[int](n)]) else {}
}

/// The most keys BuildOwnKeyTable hashes at once: S18's chain limit.
const OwnKeyBuildMax: int = int(tuning.DictMaxChainProperties)

/// PR4: true when object `obj`'s shape has the exotic-get flag (3.1), which its instance type gives its root shape
/// and every transition and dictionary shape keeps: such an object takes no plain shape-keyed property stub, only a
/// kind-specific one or the generic runtime path.
export IsExoticGet(h: &elements.ObjectHeap, ss: &shape.ShapeSpace, obj: u32): bool {
    return ss.IsExoticGet(h.ShapeId(obj))
}

/// Writes `value` into object `obj`'s existing own data property `key`, keeping its attributes: the storage half of
/// OrdinarySet's step for an existing writable data property (the caller checked writability, S10). Returns false when
/// the object has no such property. A dictionary object's version does not change: its layout did not (S7).
export SetOwnValue[K: KeySource](
    h: mut elements.ObjectHeap,
    ss: &shape.ShapeSpace,
    keys: &K,
    obj: u32,
    key: PropKey,
    value: word.Value,
): vm.Error!bool {
    o := ViewObject(&*h, ss, obj)
    if o.IsDictionary() {
        r := DictTable(obj, OverflowOf(&*h, obj))
        return try elements.TableUpdate(h, &r, key.word, key.hash, value, none)
    }
    d := o.Lookup[K](ss, CellsOf(&*h), keys, key) else {
        return false
    }
    if !StoreSlot(h, &o, d.slot, value) {
        fail vm.RangeError
    }
    return true
}

/// Returns the version word of dictionary object `obj` (S7): it changes on every add, delete and attribute change,
/// and only then. None for a fast object.
export DictionaryVersion(h: &elements.ObjectHeap, ss: &shape.ShapeSpace, obj: u32): ?u32 {
    if !ViewObject(h, ss, obj).IsDictionary() {
        return none
    }
    t := elements.ViewTable(h, OverflowOf(h, obj))
    return some(elements.TableVersion(h, &t))
}
