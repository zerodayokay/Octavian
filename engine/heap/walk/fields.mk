// Why: `walk` must validate every reference, `ref32`, and NaN-boxed value slot inside each cell layout without trusting potentially corrupted cell headers.
// What: module-private `Place`, `RefTarget`, `SlotAt`, and `Walker` field/value/ref32 verification helpers.
// How: dispatches over fixed internal fields, variable parts (`Any`, `Ref32`, raw bytes), and inline property slots, checking tags, internal specials, and accessor-pair constraints.

import cage
import trusted
import word

/// Where a value word sits, which decides what V7 allows there.
enum Place {
    /// A JavaScript-visible property slot. A PR2 pair needs separate accessor evidence.
    Slot
    /// An internal field (O9): engine-internal, specials 4 to 7 allowed.
    Internal
    /// A capture word (CL1): engine-internal, and may name a closure cell (CL3).
    Capture
    /// An element of an `Any` store (E4): JavaScript-visible, but may hold the hole (V7, E8).
    Element
}

/// What a reference names.
enum RefTarget {
    /// No cell start in a live block.
    Dangling
    /// A cell whose shape names an object instance type.
    Object
    /// An internal layout's cell (shape ids 1 to 255): a closure cell, a `DynEnv`, a store, a string form.
    Internal
}

/// Checks every traced field of a sized cell by its layout: word 1's two `ref32` halves when the instance
/// type has them, each fixed internal word by its field kind, the variable part by its kind, and the inline property
/// slots.
Walker.CheckFields(mut self, idx: u32, lay: &Layout, dead: bool) {
    // Placement bounded the cell inside its block or its large run, so it lies in the cage and this resize holds.
    fr := lay.cell.Resize(u64(lay.granules) << 3) else {
        return
    }
    t := &lay.itype
    in_internal := (t.flags & trusted.InstFlagInternalLayout) != 0
    if lay.header == cage.ObjectHeaderBytes && t.has_word1_refs != 0 {
        self.CheckRef32(idx, &fr, cage.OffElements, dead)
        self.CheckRef32(idx, &fr, cage.OffOverflow, dead)
    }
    var off := lay.header
    for i in 0..Cast[int](lay.fixed) {
        kind := t.FieldKindAt(i)
        if kind == trusted.FieldKindValue {
            self.CheckValue(idx, fr.Value(off), Place.Internal, in_internal, NoSlotAt, dead)
        } else if kind == trusted.FieldKindRef32Lo || kind == trusted.FieldKindRef32Pair {
            self.CheckRef32(idx, &fr, off, dead)
        }
        if kind == trusted.FieldKindRef32Hi || kind == trusted.FieldKindRef32Pair {
            self.CheckRef32(idx, &fr, off +% 4, dead)
        }
        off = off +% 8
    }
    self.CheckVarPart(idx, &fr, off, lay, in_internal, dead)
    off = off +% lay.var_bytes
    // An object's own shape says which of its slots are accessors (PR2); an internal layout has no descriptors.
    owner := if in_internal { trusted.InvalidShapeId } else { lay.cell.U32(cage.OffShapeId) }
    var s: u32 = 0
    for s < lay.slots {
        self.CheckValue(idx, fr.Value(off), Place.Slot, in_internal, SlotAt(shape: owner, slot: s), dead)
        off = off +% 8
        s = s +% 1
    }
}

/// The variable part at byte `off` by its kind (QR6): `value` words checked in their place (captures, property slots,
/// `Any` elements), `ref32` units as `ref32` fields, raw units not at all.
Walker.CheckVarPart(mut self, idx: u32, fr: &trusted.CellReader, off: u64, lay: &Layout, in_internal: bool, dead: bool) {
    kind := lay.itype.var_kind
    if kind == trusted.VarRef32 {
        var j: u32 = 0
        for j < lay.var_count {
            self.CheckRef32(idx, fr, off +% (u64(j) << 2), dead)
            j = j +% 1
        }
        return
    }
    if kind != trusted.VarCaptures && kind != trusted.VarSlots && kind != trusted.VarElements {
        // VarNone and VarRaw: nothing traced.
        return
    }
    place := if kind == trusted.VarCaptures { Place.Capture } else if kind == trusted.VarSlots { Place.Slot } else { Place.Element }
    inst := u32(lay.itype.instance_type)
    dictionary := kind == trusted.VarSlots && inst == DictionaryElementsLayout
    overflow := kind == trusted.VarSlots && inst == OverflowStoreLayout
    overflow_table := overflow && IsDictionaryTableSlots(lay.var_count)
    var j: u32 = 0
    for j < lay.var_count {
        w := fr.Value(off +% (u64(j) << 3))
        fault := self.ValueFault(w, place, in_internal, dead)
        if fault != Fault.None {
            exempt := fault == Fault.NonObjectRef && self.IsDictionaryAccessorPair(idx, lay.gc, word.RefIndex(w)) && (
                (dictionary && IsDictionaryAccessorSlot(fr, lay.var_count, j)) ||
                (overflow && (!overflow_table || IsPropertyDictionaryAccessorSlot(fr, lay.var_count, j)))
            )
            if !exempt {
                self.report.Add(fault, idx, 0)
            }
        }
        j = j +% 1
    }
}

/// An inline property slot's location in its owner's shape (O7). `NoSlotAt` for fixed internal fields.
struct SlotAt {
    shape: u32
    slot: u32
}

const NoSlotAt: SlotAt = SlotAt(shape: trusted.InvalidShapeId, slot: 0)

/// The accessor pair's internal layout (`oct_object.cell.InstanceInternalAccessorPair`): its shape id is its
/// instance type. `oct_heap` sits below `oct_object`, so the number is repeated here; prop's HV1 test over a real
/// accessor property ties the two.
const AccessorPairLayout: u32 = 131

/// An S13 descriptor's accessor attribute and slot field, as `oct_object.shape.PackDescriptor` packs them: key in bits
/// 0 to 31, attributes in 32 to 39 (accessor is attribute bit 3), slot in 40 to 63.
const DescAccessorBit: u64 = 1 << 35

const DescSlotShift: u64 = 40

// O7 overflow store & S18 property dictionary layout (`oct_object.cell.InstanceInternalOverflow`), and E9's Dictionary
// elements layout (`oct_object.elements.table`): three header slots, two buckets per entry, then (key, value, metadata)
// triples. The object-layer walk test uses the real store.
const OverflowStoreLayout: u32 = 130
const DictionaryElementsLayout: u32 = 255
const TableHeaderSlots: u64 = 3
const TableLiveBit: u64 = 1 << 40
const TableAccessorBits: u64 = TableLiveBit | DescAccessorBit
// The hash and the optional enumerable, configurable and watched attributes (elements cannot be private).
const TableAccessorMetaMask: u64 = TableAccessorBits | (0x16 << 32) | 0xFFFF_FFFF
// Property dictionaries additionally permit private accessors (`shape.AttrPrivate = 1 << 5`).
const PropertyTableAccessorMetaMask: u64 = TableAccessorMetaMask | (0x20 << 32)

/// True when `slots` has the exact `3 + 5 * cap` geometry of an E9/S18 hash-table cell (power-of-two `cap >= 4`).
IsDictionaryTableSlots(slots: u32): bool {
    n := u64(slots)
    if n < TableHeaderSlots {
        return false
    }
    cap := (n -% TableHeaderSlots) / 5
    return cap >= 4 && cap <= 0x1000_0000 && (cap & (cap -% 1)) == 0 && n == TableHeaderSlots +% 5 *% cap
}

/// True only for the value of a used, live E9 entry with the accessor attribute (PR2). Read auxiliary words through
/// the sized cell reader; a malformed size, count, key or meta word cannot establish accessor custody.
IsDictionaryAccessorSlot(fr: &trusted.CellReader, slots: u32, slot: u32): bool {
    if !IsDictionaryTableSlots(slots) {
        return false
    }
    cap := (u64(slots) -% TableHeaderSlots) / 5
    first_value := TableHeaderSlots +% 2 *% cap +% 1
    s := u64(slot)
    if s < first_value || (s -% first_value) % 3 != 0 {
        return false
    }
    used := fr.Value(cage.ObjectHeaderBytes +% 16)
    live := fr.Value(cage.ObjectHeaderBytes +% 8)
    if live == 0 || live > used || used > cap || (s -% first_value) / 3 >= used {
        return false
    }
    key := fr.Value(cage.ObjectHeaderBytes +% ((s -% 1) << 3))
    meta := fr.Value(cage.ObjectHeaderBytes +% ((s +% 1) << 3))
    return key < u64(fr.U32(cage.OffElements)) && (meta & ~TableAccessorMetaMask) == 0 && (meta & TableAccessorBits) == TableAccessorBits
}

/// True only for the value of a used, live S18 property-dictionary entry (`InstanceInternalOverflow`) with a String or
/// Symbol key and the accessor attribute (PR2, O07A-TD4).
IsPropertyDictionaryAccessorSlot(fr: &trusted.CellReader, slots: u32, slot: u32): bool {
    if !IsDictionaryTableSlots(slots) {
        return false
    }
    cap := (u64(slots) -% TableHeaderSlots) / 5
    first_value := TableHeaderSlots +% 2 *% cap +% 1
    s := u64(slot)
    if s < first_value || (s -% first_value) % 3 != 0 {
        return false
    }
    used := fr.Value(cage.ObjectHeaderBytes +% 16)
    live := fr.Value(cage.ObjectHeaderBytes +% 8)
    if live == 0 || live > used || used > cap || (s -% first_value) / 3 >= used {
        return false
    }
    key := fr.Value(cage.ObjectHeaderBytes +% ((s -% 1) << 3))
    meta := fr.Value(cage.ObjectHeaderBytes +% ((s +% 1) << 3))
    return (word.IsString(key) || word.IsSymbol(key)) && (meta & ~PropertyTableAccessorMetaMask) == 0 && (meta & TableAccessorBits) == TableAccessorBits
}

/// Checks a fixed field or inline slot, including PR2's exception for a descriptor-marked inline accessor slot.
Walker.CheckValue(mut self, idx: u32, w: word.Value, place: Place, in_internal: bool, at: SlotAt, dead: bool) {
    fault := self.ValueFault(w, place, in_internal, dead)
    if fault != Fault.None && !(fault == Fault.NonObjectRef && self.IsInlineAccessorPair(at, word.RefIndex(w))) {
        self.report.Add(fault, idx, 0)
    }
}

/// Value-word encoding and internal-special validation before a property slot proves it holds an accessor pair
/// pair. Every reference must name a cell start in a live block, even when an accessor slot admits an internal cell.
Walker.ValueFault(mut self, w: word.Value, place: Place, in_internal: bool, dead: bool): Fault {
    if word.IsDouble(w) {
        return if word.IsValidBoxedDouble(w) { Fault.None } else { Fault.BadValue }
    }
    if word.IsInt32(w) {
        return Fault.None
    }
    if word.IsSpecial(w) {
        if w > word.ArgumentsMarker {
            return Fault.BadValue
        }
        if word.IsInternalSpecial(w) && (place == Place.Slot || (place == Place.Element && w != word.Hole)) {
            return Fault.InternalSpecial
        }
        return Fault.None
    }
    if !word.IsReference(w) {
        // The reserved tag, the sentinels among it (CT9.1): never stored in a cell.
        return Fault.BadValue
    }
    idx := word.RefIndex(w)
    if dead {
        return if OutsideNullRegion(idx) { Fault.None } else { Fault.DanglingRef }
    }
    target := self.TargetOf(idx)
    if target == RefTarget.Dangling {
        return Fault.DanglingRef
    }
    if target == RefTarget.Internal && word.IsObject(w) && place != Place.Capture && !(place == Place.Internal && in_internal) {
        return Fault.NonObjectRef
    }
    return Fault.None
}

/// Reads the pair's header after TargetOf proved the cell start.
Walker.AccessorPair(&self, target: u32): ?trusted.CellReader {
    cell := self.v.bt.ReadCell(self.v.c, target, cage.CellHeaderBytes) else {
        return none
    }
    return if cell.U32(cage.OffShapeId) == AccessorPairLayout { some(cell) } else { none }
}

/// The live E9 entry can name only an exact PR2 pair with visibility that satisfies H1 and H2.
Walker.IsDictionaryAccessorPair(&self, idx: u32, gc: u8, target: u32): bool {
    cell := self.AccessorPair(target) else {
        return false
    }
    tb := target >> 12
    sb := idx >> 12
    if tb >= self.committed_len || sb >= self.committed_len {
        return false
    }
    dst := &self.blocks[Cast[int](tb)]
    if dst.state == trusted.BlockStateImage {
        return true
    }
    if (cell.U8(cage.OffGc) & cage.GcPublic) != 0 {
        return dst.state == trusted.BlockStatePublic || dst.state == trusted.BlockStateMixed
    }
    src := &self.blocks[Cast[int](sb)]
    return src.owner != 0 && src.owner == dst.owner && (gc & cage.GcPublic) == 0
}

/// For an inline slot, PR2 requires an exact pair and an accessor descriptor (S13) for the slot.
Walker.IsInlineAccessorPair(&self, at: SlotAt, target: u32): bool {
    if at.shape < trusted.FirstDynamicShapeId || self.AccessorPair(target).IsNone() {
        return false
    }
    r := self.v.shapes.RefExact(at.shape) else {
        return false
    }
    rec := r.LookupView()
    var i := u32(rec.prop_count)
    for i > 0 {
        i = i -% 1
        d := rec.descriptors.At(i)
        if Trunc[u32](d >> DescSlotShift) == at.slot {
            return (d & DescAccessorBit) != 0
        }
    }
    return false
}

/// Checks that a `ref32` field is 0 or names a cell start in a live block.
Walker.CheckRef32(mut self, idx: u32, fr: &trusted.CellReader, off: u64, dead: bool) {
    r := fr.U32(off)
    if r != 0 && (if dead { !OutsideNullRegion(r) } else { self.TargetOf(r) == RefTarget.Dangling }) {
        self.report.Add(Fault.DanglingRef, idx, 0)
    }
}

OutsideNullRegion(idx: u32): bool {
    return u64(idx) >= (cage.NullRegionSize >> 3)
}

/// Classifies cage index `t`: a cell start in a live block (its start bit, or the nursery index for a nursery
/// block, IM4; in a large block also the first page of a recorded run, AL6, so nothing uncommitted is read), and then
/// an object or an internal layout by its shape id (01 section 2). A filler is no target.
Walker.TargetOf(mut self, t: u32): RefTarget {
    if !OutsideNullRegion(t) {
        return RefTarget.Dangling
    }
    b := t >> 12
    if b >= self.committed_len {
        return RefTarget.Dangling
    }
    bm := self.blocks[Cast[int](b)]
    if bm.state == trusted.BlockStateFree {
        return RefTarget.Dangling
    }
    if bm.state == trusted.BlockStateNursery {
        self.cell_has_young = true
        if !self.nursery.IsStartInSlot(Cast[int](bm.nursery_slot), t) {
            return RefTarget.Dangling
        }
    } else {
        if (bm.flags & trusted.BlockFlagLarge) != 0 && self.v.bt.LoadLargeRun(t) == 0 {
            return RefTarget.Dangling
        }
        if bm.unswept != 0 && !self.v.bt.HasMarkBit(t) {
            return RefTarget.Dangling
        }
    }
    // HV4's check: a live block, and a start bit outside the nursery.
    cell := self.v.bt.ReadCell(self.v.c, t, cage.CellHeaderBytes) else {
        return RefTarget.Dangling
    }
    sid := cell.U32(cage.OffShapeId)
    if sid == trusted.InvalidShapeId {
        return RefTarget.Dangling
    }
    if sid < trusted.FirstDynamicShapeId {
        return RefTarget.Internal
    }
    return RefTarget.Object
}
