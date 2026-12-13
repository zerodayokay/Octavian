// Why: exotic objects whose elements kind byte identifies MappedArguments or StringWrapper cannot use the lattice kind byte to name their store layout.
// What: ExoticStoreFind, ExoticStorePut, ExoticStoreDelete, and ExoticStoreIndexes.
// How: reads the backing store's own shape id to distinguish an Any store from a Dictionary store, promoting to Dictionary when attributes or out-of-range indices require it.

import elements
import oct_heap.cage
import oct_heap.word
import oct_platform.vm
import shape

// The elements store of an object whose kind byte names an exotic kind (MappedArguments,
// StringWrapper) rather than its store's layout, so every inline cache and fast path that tests the kind byte (O4)
// leaves the object to these functions. The store is an Any store (a mapped arguments object's argument values, EX4)
// or a Dictionary store (a String wrapper's extra indices, EX5; any element with non-default attributes or past the
// Any store, E9); its own layout id tells which, and the kind byte never changes. O4's check passes these kinds over
// (`elements.CheckO4`). The object-level functions of `oct_object.elements` read the kind byte, so they are not used
// here; the store-level ones are. An object of a lattice kind (an unmapped arguments object is ordinary, 10.4.4.6) is
// `elements`' own: a store of another layout is never read here, and a lattice kind is never written here (O4).

/// The exotic store of object `obj`: none, an Any store (`sv`, read as holey) or a Dictionary store (`t`).
struct ExoticStore {
    /// The store's cage index, 0 for none.
    idx: u32
    /// True for a Dictionary store.
    dict: bool
    /// The Any store's view (holey Any: a hole is an absent element, E8).
    sv: elements.StoreView
    /// The Dictionary store's table.
    t: elements.TableView
}

/// Reads object `obj`'s exotic store: its index, then its layout id and header once; none for a store that is
/// neither an Any nor a Dictionary store, which these functions never read with another layout's size (HV4).
ReadExoticStore(h: &elements.ObjectHeap, obj: u32): ?ExoticStore {
    idx := h.LoadU32(obj, cage.ObjectHeaderBytes, cage.OffElements)
    no_t := elements.TableView(idx: 0, cap: 0, size: 0)
    if idx == 0 {
        return some(ExoticStore(idx: 0, dict: false, sv: AnyStoreView(h, 0), t: no_t))
    }
    layout := h.ShapeId(idx)
    if layout == elements.LayoutDictionaryStore {
        return some(ExoticStore(idx: idx, dict: true, sv: AnyStoreView(h, 0), t: elements.ViewTable(h, idx)))
    }
    if layout != elements.LayoutAnyStore {
        return none
    }
    return some(ExoticStore(idx: idx, dict: false, sv: AnyStoreView(h, idx), t: no_t))
}

/// Reads the exotic store of object `obj` for a write: none unless its kind byte is an exotic one (E4), so a write
/// never replaces a lattice object's store behind its kind byte (O4).
WritableExoticStore(h: &elements.ObjectHeap, obj: u32): ?ExoticStore {
    k := h.Kind(obj)
    if k != elements.KindMappedArguments && k != elements.KindStringWrapper {
        return none
    }
    return ReadExoticStore(h, obj)
}

/// True for a value a JavaScript-visible place may hold: no sentinel (CT9.1) and no special 4 to 7 (V7).
IsVisibleValue(v: word.Value): bool {
    return !word.IsSentinel(v) && !word.IsInternalSpecial(v)
}

/// A view of Any store `idx` (E3's header read once), as holey Any: a hole is an absent element (E8). Index 0 gives the
/// empty view.
AnyStoreView(h: &elements.ObjectHeap, idx: u32): elements.StoreView {
    if idx == 0 {
        return elements.StoreView(idx: 0, kind: elements.KindHoleyAny, len: 0, cap: 0, start: 0, size: 0)
    }
    cap := h.LoadU32(idx, elements.StoreHeaderBytes, elements.OffStoreCapacity)
    return elements.StoreView(
        idx: idx,
        kind: elements.KindHoleyAny,
        len: h.LoadU32(idx, elements.StoreHeaderBytes, elements.OffStoreLength),
        cap: cap,
        start: h.LoadU32(idx, elements.StoreHeaderBytes, elements.OffStoreStart),
        size: elements.LatticeStoreBytes(elements.KindHoleyAny, cap),
    )
}

/// Returns the slot of element `i` of Any store `sv` (E3: a wrapping add, so a corrupted start stays below 2^32).
SlotIn(sv: &elements.StoreView, i: u32): u32 {
    return sv.start +% i
}

/// Allocates an Any store holding `values` as elements 0 to n - 1 (EX4: the argument values), or 0 for none. The
/// caller installs it before the next safepoint (AL7).
NewAnyStore(h: mut elements.ObjectHeap, values: []word.Value): vm.Error!u32 {
    n := Trunc[u32](Cast[u64](values.Len()))
    if n == 0 {
        return 0
    }
    for v in values {
        if !IsVisibleValue(v) { fail vm.RangeError }
    }
    sv := try elements.NewLatticeStore(h, elements.KindPackedAny, n, n, 0)
    if elements.InitPackedValues(h, &sv, values) { return sv.idx }
    var i: u32 = 0
    for v in values {
        if !elements.WriteSlot(h, &sv, i, v, true) {
            fail vm.RangeError
        }
        i = i +% 1
    }
    return sv.idx
}

/// Returns own element `index` of object `obj`'s exotic store, or none (the storage half of OrdinaryGetOwnProperty):
/// one slot read for an Any store, one probe sequence for a Dictionary store; no allocation.
export ExoticStoreFind(h: &elements.ObjectHeap, obj: u32, index: u32): ?elements.Property {
    st := ReadExoticStore(h, obj) else {
        return none
    }
    if st.dict {
        return elements.TableFind(h, &st.t, u64(index), elements.IndexHash(h, index))
    }
    if st.idx == 0 || index >= st.sv.len {
        return none
    }
    v := elements.ReadSlot(h, &st.sv, SlotIn(&st.sv, index)) else {
        return none
    }
    return some(elements.Property(value: v, attrs: shape.AttrDefaultData))
}

/// Stores own element `index` of exotic-kind object `obj` as `value` (the storage half of OrdinaryDefineOwnProperty
/// and of [[Set]]): a new element gets `attrs`, an existing one keeps its own when `keep_attrs`. In place in an Any
/// store for a default-attribute element inside its window; otherwise the store becomes a Dictionary store first
/// (E9). May allocate, so a safepoint (E7).
export ExoticStorePut(h: mut elements.ObjectHeap, obj: u32, index: u32, value: word.Value, attrs: u8, keep_attrs: bool): vm.Error!void {
    if !IsVisibleValue(value) {
        // V7: no sentinel or internal special reaches an element.
        fail vm.RangeError
    }
    val_r := elements.PushWordRoot(h.root_scope, value)
    defer val_r.Pop()
    st := WritableExoticStore(&*h, obj) else {
        fail vm.RangeError
    }
    // An Any store's elements all have the default attributes, so an existing one keeps them in place.
    in_place := !st.dict && st.idx != 0 && index < st.sv.len
    if in_place && (attrs == shape.AttrDefaultData || (keep_attrs && elements.ReadSlot(&*h, &st.sv, SlotIn(&st.sv, index)).IsSome())) {
        if !elements.WriteSlot(h, &st.sv, SlotIn(&st.sv, index), val_r.Get(), false) {
            fail vm.RangeError
        }
        return
    }
    t := if st.dict { st.t } else { try ToExoticDictionary(h, obj, &st) }
    r := elements.TableRef(obj: obj, owner_off: cage.OffElements, idx: t.idx)
    res := try elements.TablePut(h, &r, u64(index), elements.IndexHash(&*h, index), val_r.Get(), attrs, keep_attrs)
    // The bound, one past the largest index (E9), on the table the put ends on.
    if res.added && index >= elements.TableAux(&*h, &res.table) && !elements.TableSetAux(&*h, &res.table, index +% 1) {
        fail vm.RangeError
    }
}

/// Replaces object `obj`'s Any store (or no store) by a Dictionary store holding its elements with default attributes
/// (E9), leaving the kind byte as it is. Allocates, so a safepoint (E7).
/// OCT: `elements.ToDictionary` does the same for a lattice kind but also sets the kind byte to Dictionary, which an
/// exotic kind must keep.
ToExoticDictionary(h: mut elements.ObjectHeap, obj: u32, st: &ExoticStore): vm.Error!elements.TableView {
    n := st.sv.len
    t := try elements.NewTableCell(h, elements.LayoutDictionaryStore, try elements.TableCapFor(n +% (n >> 1)), n, 0)
    var i: u32 = 0
    for i < n {
        if v := elements.ReadSlot(&*h, &st.sv, SlotIn(&st.sv, i)) {
            p := elements.Property(value: v, attrs: shape.AttrDefaultData)
            if !elements.TableFill(h, &t, u64(i), elements.IndexHash(&*h, i), p) {
                fail vm.RangeError
            }
        }
        i = i +% 1
    }
    if !h.StoreRef32(obj, cage.ObjectHeaderBytes, cage.OffElements, t.idx) {
        fail vm.RangeError
    }
    return t
}

/// Deletes own element `index` of exotic-kind object `obj`, its attributes read under the object's shape flags `flags`
/// (S10): the storage half of OrdinaryDelete (ECMA-262 10.1.10.1, esid sec-ordinarydelete). False only for a
/// non-configurable element.
export ExoticStoreDelete(h: mut elements.ObjectHeap, obj: u32, index: u32, flags: u16): vm.Error!bool {
    st := WritableExoticStore(&*h, obj) else {
        fail vm.RangeError
    }
    if st.dict {
        r := elements.TableRef(obj: obj, owner_off: cage.OffElements, idx: st.idx)
        return (try elements.TableRemove(h, &r, u64(index), elements.IndexHash(&*h, index), flags)) != elements.RemoveResult.Refused
    }
    // 1. Let desc be O.[[GetOwnProperty]](P). 2. If desc is undefined, return true.
    if st.idx == 0 || index >= st.sv.len || elements.ReadSlot(&*h, &st.sv, SlotIn(&st.sv, index)).IsNone() {
        return true
    }
    // 3. If desc.[[Configurable]] is true: an Any store's element is, unless the object is sealed or frozen (S10).
    if (shape.EffectiveAttrs(flags, shape.AttrDefaultData) & shape.AttrConfigurable) == 0 {
        // 4. Return false.
        return false
    }
    // 3.a. Remove the own property: the Any store's hole (E8). 3.b. Return true.
    if !elements.WriteHole(h, &st.sv, SlotIn(&st.sv, index)) {
        fail vm.RangeError
    }
    return true
}

/// Appends object `obj`'s own element indexes at or above `from`, ascending, to `out` (OrdinaryOwnPropertyKeys, ECMA-262
/// 10.1.11.1, esid sec-ordinaryownpropertykeys, step 2).
export ExoticStoreIndexes(h: &elements.ObjectHeap, obj: u32, from: u32, out: mut List[u32]): OutOfMemory!void {
    st := ReadExoticStore(h, obj) else {
        return
    }
    if st.dict {
        start := out.Len()
        used := elements.TableUsed(h, &st.t)
        var i: u32 = 0
        for i < used {
            if e := elements.TableEntryAt(h, &st.t, i) {
                if Trunc[u32](e.key) >= from {
                    try out.Push(Trunc[u32](e.key))
                }
            }
            i = i +% 1
        }
        end := out.Len()
        // A Dictionary store's order is insertion order, not the ascending order the specification asks for.
        (mut out.ItemsMut()[start..end]).Sort(LessIndex)
        return
    }
    var i := from
    for i < st.sv.len {
        if elements.ReadSlot(h, &st.sv, SlotIn(&st.sv, i)).IsSome() {
            try out.Push(i)
        }
        i = i +% 1
    }
}

LessIndex(a: &u32, b: &u32): bool {
    return *a < *b
}
