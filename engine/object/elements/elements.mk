// Why: the engine classifies object element backing stores by a 5-bit kind byte and registers their variable-sized layouts with the collector.
// What: element kind constants (KindPackedInt32..KindTypedLast), cell type constants (CellInt32..CellAny), store layout constants (LayoutInt32Store..LayoutDictionaryStore), IsLatticeKind, IsHoley, CellOf, KindOf, LayoutOfKind, IsStoreLayout, RegisterStoreTypes, and Layer.
// How: maps each element kind to its cell representation and collector InstanceTypeDesc so the heap walker sizes and traces lattice stores, bitmaps, and dictionary tables accurately.

import cell
import oct_base.coll
import oct_heap.barrier
import oct_heap.halo
import oct_heap.trusted
import oct_platform.vm
import shape

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + cell.Layer() + shape.Layer() + coll.Layer() + barrier.Layer() + halo.Layer()
}

// Elements kinds: the five low bits of an object's kind byte. Values 0 to 7 are the
// lattice kinds, a cell type in bits 1 and 2 and the holey flag in bit 0, so a widening is a join of cell types and an
// or of the holey bit (E5).

/// E4: packed Int32 (4-byte slots, no holes).
export const KindPackedInt32: u8 = 0

/// E4: holey Int32 (4-byte slots and a presence bitmap, E8).
export const KindHoleyInt32: u8 = 1

/// E4: packed Double (8-byte safe doubles, E8).
export const KindPackedDouble: u8 = 2

/// E4: holey Double (the hole NaN marks a hole, E8).
export const KindHoleyDouble: u8 = 3

/// E4: packed Ref32 (4-byte cage indexes of objects).
export const KindPackedRef32: u8 = 4

/// E4: holey Ref32 (index 0 marks a hole, E8).
export const KindHoleyRef32: u8 = 5

/// E4: packed Any (8-byte value words).
export const KindPackedAny: u8 = 6

/// E4: holey Any (the hole special marks a hole, E8).
export const KindHoleyAny: u8 = 7

/// E4: sparse elements in a Dictionary store (E9).
export const KindDictionary: u8 = 8

/// E4: a mapped arguments object's elements (EX4).
export const KindMappedArguments: u8 = 9

/// E4: a String wrapper's elements (EX5).
export const KindStringWrapper: u8 = 10

/// E4: no indexed storage: indexed properties are named ones on the dictionary path.
export const KindNone: u8 = 11

/// E4: the first of TA1's twelve typed kinds (Int8 to BigUint64, in TA1's order).
export const KindTypedFirst: u8 = 12

/// TA1 typed kind: Int8Array (12).
export const KindTypedInt8: u8 = 12

/// TA1 typed kind: Uint8Array (13).
export const KindTypedUint8: u8 = 13

/// TA1 typed kind: Uint8ClampedArray (14).
export const KindTypedUint8Clamped: u8 = 14

/// TA1 typed kind: Int16Array (15).
export const KindTypedInt16: u8 = 15

/// TA1 typed kind: Uint16Array (16).
export const KindTypedUint16: u8 = 16

/// TA1 typed kind: Int32Array (17).
export const KindTypedInt32: u8 = 17

/// TA1 typed kind: Uint32Array (18).
export const KindTypedUint32: u8 = 18

/// TA1 typed kind: Float16Array (19).
export const KindTypedFloat16: u8 = 19

/// TA1 typed kind: Float32Array (20).
export const KindTypedFloat32: u8 = 20

/// TA1 typed kind: Float64Array (21).
export const KindTypedFloat64: u8 = 21

/// TA1 typed kind: BigInt64Array (22).
export const KindTypedBigInt64: u8 = 22

/// TA1 typed kind: BigUint64Array (23).
export const KindTypedBigUint64: u8 = 23

/// E4: the last typed kind.
export const KindTypedLast: u8 = 23

/// Cell type of a lattice kind (E4): Int32.
export const CellInt32: u8 = 0

/// Cell type: Double.
export const CellDouble: u8 = 1

/// Cell type: Ref32.
export const CellRef32: u8 = 2

/// Cell type: Any.
export const CellAny: u8 = 3

/// Returns true for the eight lattice kinds (E5).
export IsLatticeKind(k: u8): bool {
    return k <= KindHoleyAny
}

/// Returns true for a holey lattice kind (E8).
export IsHoley(k: u8): bool {
    return (k & 1) != 0
}

/// Returns a lattice kind's cell type.
export CellOf(k: u8): u8 {
    return (k >> 1) & 3
}

/// Returns the lattice kind of cell type `c`, holey or packed.
export KindOf(c: u8, holey: bool): u8 {
    hole_bit: u8 = if holey { 1 } else { 0 }
    return ((c & 3) << 1) | hole_bit
}

// Layout ids of the elements stores: a store's shape id names its layout for
// the collector, and an internal cell's shape id is its internal instance type.
// They take the top of the internal range, 250 to 255, which `oct_object.cell`'s ids counting up from 128 never reach,
// and this module registers their rows (`RegisterStoreTypes`), as the strings module does its own.
const FirstStoreLayout: u32 = 250

/// Layout of an Int32 store (packed Int32).
export const LayoutInt32Store: u32 = FirstStoreLayout

/// Layout of a holey Int32 store: an Int32 store plus its presence bitmap (E8).
export const LayoutHoleyInt32Store: u32 = LayoutInt32Store + 1

/// Layout of a Double store (packed and holey Double).
export const LayoutDoubleStore: u32 = LayoutInt32Store + 2

/// Layout of a Ref32 store, whose slots are `ref32` fields.
export const LayoutRef32Store: u32 = LayoutInt32Store + 3

/// Layout of an Any store, whose slots are `value` fields.
export const LayoutAnyStore: u32 = LayoutInt32Store + 4

/// Layout of a Dictionary store (E9): the table cell of `table.mk`, its auxiliary field the bound.
export const LayoutDictionaryStore: u32 = LayoutInt32Store + 5

/// Returns the store layout that agrees with kind `k` (O4), or 0 for a kind with no store of this module.
export LayoutOfKind(k: u8): u32 {
    if k == KindPackedInt32 {
        return LayoutInt32Store
    }
    if k == KindHoleyInt32 {
        return LayoutHoleyInt32Store
    }
    if !IsLatticeKind(k) {
        return if k == KindDictionary { LayoutDictionaryStore } else { 0 }
    }
    c := CellOf(k)
    return if c == CellDouble { LayoutDoubleStore } else if c == CellRef32 { LayoutRef32Store } else { LayoutAnyStore }
}

/// Returns true iff `layout` is one of this module's store layouts.
export IsStoreLayout(layout: u32): bool {
    return layout >= LayoutInt32Store && layout <= LayoutDictionaryStore
}

/// The row of store layout `layout`: an internal layout whose capacity, the raw 32-bit field at byte 12, counts
/// `unit`-byte units of `kind` from byte 24 (E3, O1; QR6). Word 1 (length | capacity) and word 2 (start | 0) are raw,
/// described as two fixed words after an 8-byte header, so the units follow them.
StoreLayout(layout: u32, flags: u8, unit: u8, kind: u8): trusted.InstanceTypeDesc {
    raw := trusted.FieldKindRaw
    return cell.InternalVarLayout(Trunc[u16](layout), 2, [raw, raw, 0, 0, 0, 0, 0, 0], flags, OffStoreCapacity, unit, kind)
}

/// Registers the six store layouts' rows in `tbl`, so the heap walk sizes and traces every store:
/// Int32 and Double slots are raw, the holey Int32 store's presence bitmap follows its slots, Ref32 slots are `ref32`
/// fields, Any slots `value` elements (V7 lets them hold the hole), and the Dictionary store is O7's table cell, the
/// overflow store's row (`table.mk`; S18, E9).
export RegisterStoreTypes(tbl: mut trusted.InstanceTypeTable): vm.Error!void {
    try tbl.Register(StoreLayout(LayoutInt32Store, 0, 4, trusted.VarRaw))
    try tbl.Register(StoreLayout(LayoutHoleyInt32Store, trusted.InstFlagVarPresence, 4, trusted.VarRaw))
    try tbl.Register(StoreLayout(LayoutDoubleStore, 0, 8, trusted.VarRaw))
    try tbl.Register(StoreLayout(LayoutRef32Store, 0, 4, trusted.VarRef32))
    try tbl.Register(StoreLayout(LayoutAnyStore, 0, 8, trusted.VarElements))
    try tbl.Register(cell.SlotTableLayout(Trunc[u16](LayoutDictionaryStore)))
}

// JIT contract: compiled code that uses an elements kind fact across a safepoint (a guard on the kind
// byte, or the store's cell width) keeps the array in a frame root across that safepoint (a stack-map slot or a Lumen
// register) and reloads the elements store's index after it, because the nursery may move the store (CT3.3); a kind
// check redone after the safepoint is the alternative. E6's narrowing relies on it: the collector narrows only arrays
// no root of its pause names, so an array a frame holds keeps its kind across the pause. Every widening of this module
// allocates (E5) and so is a safepoint: a caller re-reads the kind and the store after any call here that may widen,
// grow, shrink or convert a store (SetElement, DefineElement, DeleteElement, SetArrayLength, UnshiftElements,
// ToDictionary, TryUndictionary). (Check, for 12: the IR verifier rejects a kind fact used after a safepoint whose
// array is not in its stack map.)
