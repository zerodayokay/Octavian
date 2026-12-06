// Why: the heap verifier needs cell-level invariant checks for elements store headers, object kind bytes, and out-of-window hole invariants.
// What: VerifyOk, VerifyFailE3, VerifyFailO4, VerifyFailAL7, CheckElementsCell, CheckDeadElementsCell, CheckE3Header, CheckO4, and CheckAL7.
// How: validates store start+length <= capacity, checks kind/layout agreement between objects and stores, and verifies every slot outside [start, start + len) holds the kind's hole.

import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import tuning

// Object-side element verification checks: each returns 0 when the cell
// passes, else the code of the invariant it breaks; `octavian` composes them behind `VerifyHooks.check_object(ctx, cell)`
// over the cage and block table its context names.

/// Check passed.
export const VerifyOk: u32 = 0

/// E3: a store's header is inconsistent (`start + length > capacity`, or a capacity whose cell does not fit).
export const VerifyFailE3: u32 = 0x0E03

/// O4: an object's kind byte names a layout other than its elements store's, a kind E4 does not define, or a store
/// its kind cannot have.
export const VerifyFailO4: u32 = 0x0004

/// AL7: a store slot outside `[start, start + length)` is not the kind's hole, or a traced word is not a valid value.
export const VerifyFailAL7: u32 = 0x0A07

/// Heap-verifier entry for cell `cell` (E3, O4, AL7): an elements store gets E3 and AL7, an object (a dynamic shape)
/// gets O4; every other cell passes here.
export CheckElementsCell(c: &cage.Cage, bt: &trusted.BlockTable, cell: u32): u32 {
    return CheckElementsCellMode(c, bt, cell, true)
}

/// Checks the local E3, AL7 and O4 facts on an unswept dead cell, whose elements store may have been reclaimed.
export CheckDeadElementsCell(c: &cage.Cage, bt: &trusted.BlockTable, cell: u32): u32 {
    return CheckElementsCellMode(c, bt, cell, false)
}

CheckElementsCellMode(c: &cage.Cage, bt: &trusted.BlockTable, cell: u32, follow: bool): u32 {
    layout := bt.CellLoadShapeId(c, cell, cage.CellHeaderBytes)
    if layout >= trusted.FirstDynamicShapeId {
        return CheckO4Mode(c, bt, cell, follow)
    }
    if !IsStoreLayout(layout) || layout == LayoutDictionaryStore {
        return VerifyOk
    }
    e3 := CheckE3Header(c, bt, cell)
    return if e3 != VerifyOk { e3 } else { CheckAL7(c, bt, cell) }
}

/// The kind that a lattice store of `layout` holds for the checks: its cell type, holey (a packed kind's store has the
/// same layout and holes outside its window).
KindForLayout(layout: u32): u8 {
    return if layout == LayoutInt32Store { KindPackedInt32 } else if layout == LayoutHoleyInt32Store { KindHoleyInt32 } else if layout == LayoutDoubleStore { KindHoleyDouble } else if layout == LayoutRef32Store { KindHoleyRef32 } else { KindHoleyAny }
}

/// Store header check: `start + length <= capacity`, in u64 so a corrupted header cannot wrap, and the cell's size
/// from its capacity is within the largest store.
export CheckE3Header(c: &cage.Cage, bt: &trusted.BlockTable, store: u32): u32 {
    len := bt.CellLoadRef32(c, store, StoreHeaderBytes, OffStoreLength)
    cap := bt.CellLoadRef32(c, store, StoreHeaderBytes, OffStoreCapacity)
    start := bt.CellLoadRef32(c, store, StoreHeaderBytes, OffStoreStart)
    if cap > tuning.ElementsMaxStoreCapacity || u64(start) +% u64(len) > u64(cap) {
        return VerifyFailE3
    }
    return VerifyOk
}

/// O4: object `obj`'s kind byte is one E4 defines and agrees with its elements store (E5: they agree outside a
/// collection pause). A lattice kind or None may have no store (an object with no elements); a Dictionary
/// kind always has one; None and the typed kinds never do (TA2); MappedArguments and StringWrapper keep stores their
/// own sections check (EX4, EX5).
export CheckO4(c: &cage.Cage, bt: &trusted.BlockTable, obj: u32): u32 {
    return CheckO4Mode(c, bt, obj, true)
}

CheckO4Mode(c: &cage.Cage, bt: &trusted.BlockTable, obj: u32, follow: bool): u32 {
    kind := bt.CellLoadAux8(c, obj, cage.ObjectHeaderBytes) & cage.KindMask
    if kind > KindTypedLast {
        return VerifyFailO4
    }
    if kind == KindMappedArguments || kind == KindStringWrapper {
        return VerifyOk
    }
    store := bt.CellLoadRef32(c, obj, cage.ObjectHeaderBytes, cage.OffElements)
    if store == 0 {
        return if kind == KindDictionary { VerifyFailO4 } else { VerifyOk }
    }
    want := LayoutOfKind(kind)
    if want == 0 || (follow && bt.CellLoadShapeId(c, store, cage.CellHeaderBytes) != want) {
        return VerifyFailO4
    }
    return VerifyOk
}

/// AL7 for lattice store `store` (its E3 header already checked): every slot outside `[start, start + length)` holds
/// the kind's hole (E8, E11), and every Any slot inside holds a valid value word and every Double slot a safe double
/// or the hole NaN (V1, V7).
export CheckAL7(c: &cage.Cage, bt: &trusted.BlockTable, store: u32): u32 {
    layout := bt.CellLoadShapeId(c, store, cage.CellHeaderBytes)
    k := KindForLayout(layout)
    len := bt.CellLoadRef32(c, store, StoreHeaderBytes, OffStoreLength)
    cap := bt.CellLoadRef32(c, store, StoreHeaderBytes, OffStoreCapacity)
    start := bt.CellLoadRef32(c, store, StoreHeaderBytes, OffStoreStart)
    size := LatticeStoreBytes(k, cap)
    var s: u32 = 0
    for s < cap {
        inside := s >= start && u64(s) < u64(start) +% u64(len)
        if !SlotValid(c, bt, store, size, k, cap, s, inside) {
            return VerifyFailAL7
        }
        s = s +% 1
    }
    return VerifyOk
}

/// Returns true when slot `s` of a store of kind `k` holds what AL7 allows: outside the window, the kind's hole; inside,
/// a valid word of the kind.
SlotValid(c: &cage.Cage, bt: &trusted.BlockTable, store: u32, size: u64, k: u8, cap: u32, s: u32, inside: bool): bool {
    cell := CellOf(k)
    off := StoreHeaderBytes +% SlotWidth(cell) *% u64(s)
    if cell == CellAny {
        w := bt.CellLoadValue(c, store, size, off)
        return if inside { !word.IsSentinel(w) && (w == word.Hole || !word.IsInternalSpecial(w)) } else { w == word.Hole }
    }
    if cell == CellDouble {
        w := bt.CellLoadValue(c, store, size, off)
        return w == HoleNaN || (inside && word.IsValidBoxedDouble(w))
    }
    if inside {
        return true
    }
    if k == KindHoleyInt32 {
        return (bt.CellLoadRef32(c, store, size, BitmapWordOffset(cap, s)) & (u32(1) << (s & 31))) == 0
    }
    return bt.CellLoadRef32(c, store, size, off) == 0
}
